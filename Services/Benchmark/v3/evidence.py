import argparse
from pathlib import Path

import numpy as np
from scipy.stats import t

from ..benchmark import digest
from .blocks import DIF_PROTOCOL, MEAN_GAPS
from .calibration import anchor_drift
from .design import pool
from .pilot import read, save
from .private import audit, load
from .dif_power import summarize as power_summary
from .statistics import dif_bh


def precision_subgroups(settings):
    from .registry import AXES
    if 'precision_subgroups' not in settings:
        return {}
    groups = settings['precision_subgroups']
    if not isinstance(groups, list) or not groups:
        raise ValueError('empty precision subgroups')
    selectors = {}
    for group in groups:
        if (not isinstance(group, dict) or not group
                or any(axis not in AXES or value not in AXES[axis] for axis, value in group.items())):
            raise ValueError('invalid precision subgroup')
        label = 'subgroup:' + ','.join(f'{k}={group[k]}' for k in sorted(group))
        if label in selectors:
            raise ValueError('duplicate precision subgroup')
        selectors[label] = group
    return selectors


def register(items, settings):
    if settings is None:
        return None
    precision_subgroups(settings)
    if settings.get('null_scenario', 'normal') not in ('normal', 'missing'):
        raise ValueError('unknown null design')
    if settings['model'] not in ('rasch','2pl') or settings['nodes'] != 61:
        raise ValueError('unsupported calibration design')
    if any(type(settings[k]) is not int or settings[k] < 3 for k in ('models','items')):
        raise ValueError('invalid calibration quota')
    ids = {i['id'] for i in items if i['form'] == 'reference'}
    if len(set(settings['anchors'])) != len(settings['anchors']) or not set(settings['anchors']) <= ids:
        raise ValueError('anchors must be distinct reference items')
    if len(settings['anchors']) < 3 or not settings['simulation_digest']:
        raise ValueError('missing anchor or simulation registration')
    return settings


def criterion(available, passed, evidence):
    return dict(status=('通过' if passed else '未通过') if available else '证据不足', evidence=evidence)


def prediction_power(families, settings):
    if families <= 2 or "prediction_design" not in settings:
        return None
    design = settings["prediction_design"]
    effect, sd = design["minimum_gain"], design["family_sd"]
    if not (0 < effect < float("inf") and 0 < sd < float("inf")):
        raise ValueError("invalid prediction power assumptions")
    rng = np.random.default_rng(73)
    estimates = rng.normal(effect, sd, size=(5000,families))
    lower = estimates.mean(1)-t.ppf(.975,families-1)*estimates.std(1,ddof=1)/np.sqrt(families)
    return float(np.mean(lower>0))


def prediction_criterion(stable, actual, held, settings):
    coverage = actual.get('prediction_coverage', {})
    by_family = actual.get('prediction', {})
    missing = [name for name, row in coverage.items() if not row['eligible'] or not row['predicted_n']]
    eligible = len(coverage)-len(missing)
    power = prediction_power(eligible, settings)
    joint = by_family.get('all')
    delta = joint['delta'] if joint else {}
    ci = delta.get('ci')
    complete = (not missing and 'all' not in coverage and set(by_family) == set(coverage) | {'all'}
                and sum(row['registered'] for row in coverage.values()) == held
                and delta.get('families') == eligible and delta.get('n') == sum(row['predicted_n'] for row in coverage.values())
                and all(by_family[name] and by_family[name]['delta']['n'] == row['predicted_n']
                        for name, row in coverage.items()))
    available = bool(stable and complete and (power or 0) >= .80 and delta.get('degenerate') is False
                     and delta.get('sources', 0) > 1 and ci and ci[1] > ci[0])
    return criterion(available, available and ci[1] < 0 and joint['irt']['ece'] <= .05,
                     dict(by_family=by_family, coverage=coverage, missing_families=missing,
                          eligible_families=eligible, power=power))


def quota_report(primary, design, settings):
    retained = set(primary.get('calibrated_items', []))
    rows = [r for r in primary.get('items', []) if r['item'] in retained]
    n = primary.get('lineages', 0)
    counts = primary.get('allocation', {})
    expected = min((r['assigned'] for r in rows), default=0)
    observed = min((r['n'] for r in rows), default=0)
    anchors = {r['item'] for r in rows if r['n']==n and r['validation']['n']==primary['held']}
    absent = sorted(set(settings.get('anchors', []))-anchors)
    scenario = settings.get('null_scenario', 'normal')
    if scenario == 'missing':
        matched = bool(counts.get('balanced') and design.get('blocks') == counts)
    else:
        matched = not design.get('blocks') and expected == n
    sources = len({r['source'] for r in rows})
    incomplete = [r['item'] for r in rows if r['n']!=r['assigned'] or r['validation']['infrastructure']]
    ready = bool(primary.get('connected') and primary.get('complete') and not incomplete and not absent
                 and matched and n==settings['models'] and sources==len(rows)==settings['items'])
    return dict(required_models=settings['models'], lineages=n, minimum_assigned=expected, minimum_observed=observed,
                required_items=settings['items'], retained=len(rows), retained_sources=sources,
                models_short=max(0,settings['models']-n), items_short=max(0,settings['items']-len(rows)),
                sources_short=max(0,settings['items']-sources), connected=primary.get('connected',False),
                incomplete=incomplete, missing_anchors=absent, scenario=scenario, allocation=counts,
                assignment_matches=matched, ready=ready)


def dif_metrics(summary):
    rates = summary.get('pairs', [summary])
    alternatives = [r[s] for r in rates for s in ('uniform', 'interaction')]
    minima = {k:min(row[k]['estimate'] for row in alternatives) for k in ('detected', 'material')}
    return dict(power=minima['detected'], rates=minima, null_fdr=max(r['null']['fdr'] for r in rates),
                alternative_fdr=max(row['fdr'] for row in alternatives))


def aligned_dif_tests(tests, pairs, items):
    if not pairs or not items or len(tests) != len(pairs)*len(items):
        return False
    expected = []
    for pair in pairs:
        labels = pair.get('comparison')
        if (not isinstance(labels, list) or len(labels) != 2
                or not all(isinstance(label, str) and label.strip() for label in labels)
                or labels[0] >= labels[1]):
            return False
        expected.extend((pair['dimension'], labels, item) for item in items)
    observed = [(row['dimension'], row.get('comparison'), row.get('item')) for row in tests]
    return observed == expected and len({digest(key) for key in expected}) == len(expected)


def verified_dif_correction(tests):
    if not tests or any(not {'p', 'q', 'matched_difference', 'material'} <= row.keys() for row in tests):
        return False
    try:
        adjusted = dif_bh([row['p'] for row in tests])
    except ValueError:
        return False
    for row, q in zip(tests, adjusted, strict=True):
        difference = row['matched_difference']
        if row['q'] != q or isinstance(row['q'], bool) or (difference is None) != (q is None):
            return False
        if difference is not None and (type(difference) not in (int, float) or not -1 <= difference <= 1):
            return False
        material = None if q is None else q <= .05 and abs(difference) >= .10
        if row['material'] is not material:
            return False
    return True


def dif_criterion(ready, tests, evidence):
    verified = verified_dif_correction(tests)
    gaps = [r['ability_gap'] for r in tests if r.get('ability_gap') is not None]
    covered = bool(tests and len(gaps) == len(tests) and all(0 <= gap <= max(MEAN_GAPS) for gap in gaps))
    dimensions = {r['dimension'] for r in tests}
    evidence.update(total=len(tests), unestimated=sum(r.get('q') is None for r in tests),
                    material=sum(r.get('material') is True for r in tests), dimensions=sorted(dimensions),
                    max_ability_gap=max(gaps, default=None), within_stress_range=covered, correction_verified=verified)
    return criterion(ready and verified and covered and dimensions == {'family','format','adapter'} and not evidence['unestimated'],
                     not evidence['material'] and (evidence['power'] or 0) >= .8
                     and max(evidence['null_fdr'], evidence['alternative_fdr']) <= .05, evidence)


def evaluate(primary, repeat, design, settings, power_report=None):
    checks = {}
    model = settings['model']
    fits = primary.get('fits', {})
    actual = fits.get(model, {})
    alarms = design['alerts']
    scenarios = ('testlet','multidimensional','extreme','mixture')
    nulls = ('normal','missing')
    measured = design['complete'] and all(k in alarms for k in (*scenarios, *nulls))
    measured = measured and all(not alarms[k]['independent'] or alarms[k]['runs'] >= 500 for k in nulls)
    reference = 'missing' if design.get('blocks') else 'normal'
    checks['recovery'] = criterion(measured, measured and design['recovery'] and all(
        alarms[k]['ci'][0] > alarms[reference]['ci'][1] for k in scenarios), design)
    retained = set(primary.get('calibrated_items', []))
    quota = quota_report(primary, design, settings)
    active = bool(actual and quota['ready'])
    stable = active and actual['stable'] and not actual['residual_alerts'] and bool(actual['residual_limits'])
    checks['estimable'] = criterion(active, stable, quota)
    predicted = [r for r in actual.get('validation', []) if r['theta'] is not None and np.isfinite(r['theta'])
                 and r.get('reference_n', 0) > 0 and r.get('target_n', 0) > 0]
    abilities = [r['theta'] for r in predicted]
    zones = [sum(v < -.75 for v in abilities), sum(abs(v) <= .75 for v in abilities), sum(v > .75 for v in abilities)]
    information = actual.get('information', {})
    coverage = actual.get('calibration_zones', {})
    gaps = [item for item, counts in coverage.items() if min(counts)==0]
    covered = set(coverage)==retained and not gaps
    checks['information'] = criterion(stable and bool(abilities) and covered,
                                      information.get('adequate') and min(zones)>0,
                                      dict(held_counts=zones, held_target_n=sum(r['target_n'] for r in predicted),
                                           fractions=information.get('zone_fractions'),
                                           calibration_counts=coverage, incomplete_zones=gaps))
    checks['prediction'] = prediction_criterion(stable, actual, primary.get('held', 0), settings)
    drift = None
    if (stable and repeat and repeat.get('fits', {}).get(model, {}).get('stable')
            and not repeat['fits'][model]['residual_alerts'] and quota_report(repeat, design, settings)['ready']):
        try:
            drift = anchor_drift(primary, repeat, settings['anchors'], model)
        except (KeyError, ValueError):
            pass
    checks['anchors'] = criterion(bool(drift), bool(drift) and drift['stable_fraction'] >= .9, drift)
    tests = actual.get('dif', [])
    minimum = min((r['minimum_group'] for r in tests), default=0)
    ready = False
    expected = primary.get('dif_design', {})
    aligned = aligned_dif_tests(tests, expected.get('pairs', []), primary.get('calibrated_items', []))
    evidence = dict(minimum_group=minimum, power=None, aligned_tests=aligned)
    if power_report is not None:
        if (power_report.get("schema") != "musiclib.benchmark.v3.dif_power"
                or digest(power_report) != settings.get("dif_power_digest")):
            raise ValueError("DIF simulation identity mismatch")
        d = power_report["design"]
        summary = power_summary(d, power_report["trials"])
        if digest(summary) != digest(power_report["summary"]):
            raise ValueError("DIF summary differs from trials")
        ready = (stable and aligned and d.get('protocol') == expected.get('protocol') == DIF_PROTOCOL
                 and digest({k:d.get(k) for k in expected}) == digest(expected)
                 and d['runs'] >= 500 and d['model'] == model and d['items'] == len(retained)
                 and d['comparisons'] == len(tests) and minimum == d['per_group'] >= 5
                 and d['missing'] == (settings.get('null_scenario') == 'missing'))
        evidence.update(design=d, summary=summary, **dif_metrics(summary))
    checks['dif'] = dif_criterion(ready, tests, evidence)
    outstanding = [k for k, v in checks.items() if v['status'] != '通过']
    return dict(checks=checks, statistical_criteria=not outstanding, outstanding=outstanding,
                calibration=primary, replication=repeat)


def verify(args):
    manifest, _ = load(args.root, args.binding)
    settings = manifest.get('settings')
    if not settings:
        raise ValueError("missing registered calibration design")
    simulations = pool(args.simulation, args.controls)
    if digest(simulations) != settings['simulation_digest']:
        raise ValueError('simulation summary changed')
    selected = [d for d in simulations if all(d[k] == settings[k] for k in ('model','models','items','nodes'))]
    if len(selected) != 1:
        raise ValueError('unmatched simulation design')
    design = selected[0]
    thresholds = {}
    scenario = settings.get('null_scenario', 'normal')
    if scenario not in ('normal', 'missing'):
        raise ValueError('unknown null design')
    for d in simulations:
        null = d['scenarios'].get(scenario)
        if null and null.get('joint_limits') and all(d[k] == settings[k] for k in ('models','items','nodes')):
            thresholds[d['model']] = null['joint_limits']
    first = audit(args.root, args.binding, read(args.receipts), thresholds)
    repeat = None
    if args.replicate:
        path, binding, receipts = args.replicate
        other, _ = load(Path(path), binding)
        for key in ('lineage', 'weights'):
            if {m[key] for m in manifest['roster']} & {m[key] for m in other['roster']}:
                raise ValueError('replication shares models')
        for name in settings['anchors']:
            matches = [next((r for r in source['records'] if r['id']==name), None) for source in (manifest, other)]
            if not all(matches) or digest(matches[0]) != digest(matches[1]):
                raise ValueError('anchor identity changed')
        repeat = audit(Path(path), binding, read(Path(receipts)), thresholds)
    return evaluate(first, repeat, design, settings, read(args.dif_power) if args.dif_power else None)


def arguments():
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("binding")
    parser.add_argument("receipts", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--simulation", nargs="+", type=Path, required=True)
    parser.add_argument("--dif-power", type=Path)
    parser.add_argument("--controls", nargs="+", type=Path, default=[])
    parser.add_argument("--replicate", nargs=3, metavar=("ROOT","BINDING","RECEIPTS"))
    return parser


def main():
    args = arguments().parse_args()
    print(save(args.output, verify(args)))


if __name__ == '__main__':
    main()
