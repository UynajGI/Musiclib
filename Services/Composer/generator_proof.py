from __future__ import annotations

from itertools import combinations
from pathlib import Path
import re

from . import composer as c, parallel_proof
from .generator_check import midi, verify_plan
from .generator_plan import Plan, q


def _expected(data):
    names = ['form_checked', 'allocation_checked']
    if data['rules']:
        names += [f'pair_{b}_{a}_checked' for a, b in combinations(range(len(data['names'])), 2)]
    if any(x['kind'] == 'root' for x in data['controls']):
        names.append('bass_checked')
    if data['native']:
        names.append('mode_checked')
    names.extend(f'return_{i}_checked' for i in range(len(data['shares'])))
    return names


def check_coverage(plan, source):
    names = re.findall(r'^theorem (\w+)', source, re.MULTILINE)
    expected = _expected(plan.data)
    if sorted(names) != sorted(expected):
        raise ValueError('declaration coverage mismatch: ' + str(sorted(set(expected) ^ set(names))))
    return expected


def _test(lines, name, expr, result):
    lines.extend([f'theorem {name}_checked :', f'    ({expr}) = {str(result).lower()} := by decide +kernel'])


def _ints(items):
    return '([' + ', '.join(str(x) for x in items) + '] : List Int)'


def _all(exprs):
    return '(' + ' &&\n      '.join(exprs or ['true']) + ')'


def _theme(events, fields, offset):
    values = []
    for e in events:
        k = midi(e)
        if 'pitch' in fields or 'theme' in fields:
            values.extend([int(k is not None), 0 if k is None else k + offset])
        if 'rhythm' in fields or 'theme' in fields:
            d = q(e['duration'])
            values.extend([int(k is not None), d.numerator, d.denominator])
    return _ints(values)


def generator_certificate(plan, score, harmony):
    data = plan.data
    report = verify_plan(plan, score, harmony)
    lines = ['import Services.Validation.Check', 'open Musiclib.Core Musiclib.Syntax Musiclib.Syntax.Counterpoint',
             'namespace ComposerProof', 'set_option maxRecDepth 16384', 'set_option maxHeartbeats 20000000',
             f'def certifiedScore : Score := {c.lean_score_literal(score)}']
    beats = q(data['width']) * data['bars']
    lines.append(f'def expectedBeats : Duration := NNRat.divNat {beats.numerator} {beats.denominator}')
    _test(lines, 'form', 'certifiedScore.voices.all (fun v ↦ decide (Voice.elapsed v.events = expectedBeats))',
          all(q(x) == beats for x in report['totals']))
    ranges = []
    for part, voice in zip(data['names'], score['voices']):
        lo, hi = data['parts'][part]
        values = _ints([midi(e) for e in voice if midi(e) is not None])
        ranges.append(f'({values}.all (fun k ↦ decide ({lo} ≤ k ∧ k ≤ {hi})))')
    _test(lines, 'allocation', _all(ranges), not any(x['kind'] == 'range' for x in report['violations']))
    if data['rules']:
        weight = c._parallel_weight(data['rules'][0])
        lines.extend(parallel_proof.declarations(score, report['parallels'], weight))
    if 'bass_checked' in _expected(data):
        checks = []
        for row in report['harmony']:
            values, low, root = _ints(row['actual']), row['bass'], row['chord'][0]
            checks.append('false' if low is None else
                          f'({values}.contains ({low}) && {values}.all (fun k ↦ decide (({low}) ≤ k)) && '
                          f'decide ((({low}) : Int) % 12 = {root}))')
        _test(lines, 'bass', _all(checks), not any(x['kind'] == 'actual_bass' for x in report['violations']))
    for i, row in enumerate(report['returns']):
        link = row['link']
        fields = link['fields']
        a = _theme(row['source'], fields, link['transpose'])
        b = _theme(row['target'], fields, 0)
        _test(lines, f'return_{i}', f'decide ({a} = {b})', row['valid'])
    if data['native']:
        cfg = data['native']
        names = list(cfg['degrees'])
        checks = []
        for i, row in enumerate(report['native']):
            degree = row['degree']
            pc = cfg['degrees'].get(degree, -1)
            index = names.index(degree) if degree in names else -1
            onset = q(row['onset']) / q(cfg['cycle'])
            checks.append(f'decide ((({row["key"]}) : Int) % 12 = ({pc}))')
            checks.append(f'decide ({onset.numerator} % {onset.denominator} ≠ 0 ∨ (({index}) : Int) = {names.index(cfg["landing"])})')
            if i:
                checks.append(f'({_ints([names.index(x) for x in row["allowed"]])}.contains ({index}))')
        _test(lines, 'mode', _all(checks or ['false']), bool(checks) and all(x['valid'] for x in report['native']))
    lines.append('end ComposerProof')
    source = '\n'.join(lines) + '\n'
    expected = check_coverage(plan, source)
    projected = ['range']
    if any(name.startswith('return_') for name in expected):
        projected.append('transformed_events')
    if 'bass_checked' in expected:
        projected.append('actual_bass')
    if 'mode_checked' in expected:
        projected.append('native_path_and_cycle')
    direct = ['form_length']
    if any(name.startswith('pair_') for name in expected):
        direct.append('parallel-perfect')
    return dict(source=source, expected=expected, source_sha256=c.digest(source),
                status='source_generated', program=report['status'], score_sha256=c.digest(score),
                plan_sha256=c.digest(data), harmony=harmony, scope=dict(score=direct, projected=projected,
                python_only=['grammar', 'performance', 'allocation_identity', 'section_connections'],
                uncovered=['full_cadence', 'domain_optimality', 'listening']))


def audit_generator(plan, score, harmony, target, lean_root):
    from .acceptance import audit
    cert = generator_certificate(plan, score, harmony)
    names = check_coverage(plan, cert['source'])
    axioms = audit(cert['source'], Path(target), Path(lean_root))
    if set(axioms) != {'ComposerProof.' + x for x in names}:
        raise ValueError('missing axiom report')
    return dict(cert, status='kernel_and_axioms_checked', axioms=axioms)


def replay_generator(version, parent):
    frozen = version['spec']['generator']
    if frozen['version'] != 1 or frozen['identity'] != c.digest([version['version_id'], {k: v for k, v in frozen.items() if k != 'identity'}]):
        raise ValueError('generator version mismatch')
    plan = Plan.restore(frozen['plan'])
    edit = plan.data['edit']
    if parent is not None and (not edit or edit['parent'] != parent['spec']['generator']['identity'] or
                               edit['score'] != parent['score'] or edit['harmony'] != parent['spec']['generator']['harmony']):
        raise ValueError('stale generator revision')
    if parent is None and edit:
        raise ValueError('missing generator parent')
    score, harmony = version['score'], frozen['harmony']
    evidence = verify_plan(plan, score, harmony)
    if evidence != frozen['evidence'] or evidence['status'] != 'passed':
        raise ValueError('stale generator verification')
    record = frozen['record']
    if record['plan_sha256'] != c.digest(plan.data) or not any(
            row['assignment'] == frozen['assignment'] and row['score_sha256'] == c.digest(score)
            and row['cost'] == evidence['exact_cost'] and not row['violations'] for row in record['complete']):
        raise ValueError('inconsistent generator decision')
    return generator_certificate(plan, score, harmony)
