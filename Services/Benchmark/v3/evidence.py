import argparse
from pathlib import Path

import numpy as np
from scipy.stats import t

from ..benchmark import digest
from .calibration import anchor_drift
from .design import pool
from .pilot import read, save
from .private import audit, load
from .dif_power import summarize as power_summary


def register(items, settings):
    if settings is None:
        return None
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
    checks['recovery'] = criterion(measured, measured and design['recovery'] and all(
        alarms[k]['ci'][0] > alarms['normal']['ci'][1] for k in scenarios), design)
    retained = set(primary.get('calibrated_items', []))
    n = min((r['n'] for r in primary.get('items', []) if r['item'] in retained), default=0)
    quota = dict(required_models=settings['models'], minimum_observed=n, required_items=settings['items'],
                 retained=len(retained), models_short=max(0,settings['models']-n),
                 items_short=max(0,settings['items']-len(retained)))
    active = bool(actual and primary.get('complete') and not quota['items_short'] and not quota['models_short'])
    stable = active and actual['stable'] and not actual['residual_alerts'] and bool(actual['residual_limits'])
    checks['estimable'] = criterion(active, stable, quota)
    abilities = [r['theta'] for r in actual.get('validation', []) if r['theta'] is not None]
    zones = [sum(v < -.75 for v in abilities), sum(abs(v) <= .75 for v in abilities), sum(v > .75 for v in abilities)]
    information = actual.get('information', {})
    checks['information'] = criterion(stable and bool(abilities), information.get('adequate') and min(zones)>0,
                                      dict(held_counts=zones, fractions=information.get('zone_fractions')))
    prediction = actual.get('prediction', {}).get('all')
    family_power = prediction_power(prediction["delta"]["families"],settings) if prediction else None
    available = bool(stable and prediction and (family_power or 0)>=.80 and prediction["delta"]["ci"])
    checks['prediction'] = criterion(available, available and prediction['delta']['ci'][1] < 0 and prediction['irt']['ece'] <= .05,
                                     dict(by_family=actual.get("prediction", {}), power=family_power))
    drift = None
    if stable and repeat and repeat.get('fits', {}).get(model, {}).get('stable'):
        try:
            drift = anchor_drift(primary, repeat, settings['anchors'], model)
        except (KeyError, ValueError):
            pass
    checks['anchors'] = criterion(bool(drift), bool(drift) and drift['stable_fraction'] >= .9, drift)
    tests = actual.get('dif', [])
    by_dimension = {r['dimension'] for r in tests}
    evidence = dict(total=len(tests), unestimated=sum(r['q'] is None for r in tests),
                    material=sum(r['material'] is True for r in tests), dimensions=sorted(by_dimension))
    minimum = min((r['minimum_group'] for r in tests), default=0)
    ready = False
    evidence.update(minimum_group=minimum, power=None)
    if power_report is not None:
        if (power_report.get("schema") != "musiclib.benchmark.v3.dif_power"
                or digest(power_report) != settings.get("dif_power_digest")):
            raise ValueError("DIF simulation identity mismatch")
        d = power_report["design"]
        summary = power_summary(d, power_report["trials"])
        if digest(summary) != digest(power_report["summary"]):
            raise ValueError("DIF summary differs from trials")
        ready = (d["runs"] >= 500 and d["model"] == model and d["items"] == len(retained)
                 and d["comparisons"] >= len(tests) and minimum >= d["per_group"] >= 5
                 and d["missing"] == (settings.get("null_scenario") == "missing"))
        evidence.update(design=d, summary=summary, power=min(summary[s]["detected"]["estimate"]
                                                            for s in ("uniform", "interaction")))
    checks["dif"] = criterion(ready and by_dimension == {"family","format","adapter"} and not evidence["unestimated"],
                              not evidence["material"] and (evidence["power"] or 0) >= .8, evidence)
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
