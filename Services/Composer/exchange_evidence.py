from __future__ import annotations

from . import composer as c
from .generator_check import _material, midi
from .generator_harmony import tones
from .generator_plan import boundary, pair, q


_SPELLED = {'parallel-perfect', 'leap-recovery', 'strict_satb', 'polyphony'}
_SEGMENTED = {'grammar', 'phrase', 'pattern', 'motive', 'return', 'relative_transform'}
_CLOCK = {'workload', 'instrument_change', 'string_fingering', 'path_workload', 'path_instrument_change',
          'path_breath', 'path_playability', 'frame'}


def _projection(score, imported):
    changes = []
    rests = []
    if len(score['voices']) != len(imported['voices']):
        changes.append(dict(field='voice_count', expected=len(score['voices']), actual=len(imported['voices'])))
    for index, (before, after) in enumerate(zip(score['voices'], imported['voices'])):
        lines = [c._time_voice(v) for v in (before, after)]
        for field, (a, b) in (
            ('concert_pitch', [[midi(e) for _, _, e in line if e['pitch']] for line in lines]),
            ('onset', [[pair(t) for t, _, e in line if e['pitch']] for line in lines]),
            ('duration', [[pair(u - t) for t, u, e in line if e['pitch']] for line in lines]),
            ('end_time', [pair(line[-1][1]) for line in lines]),
        ):
            if a != b:
                changes.append(dict(voice=index, field=field, expected=a, actual=b))
        gaps = [[(t, u) for t, u, e in line if e['pitch'] is None] for line in lines]
        if gaps[0] != gaps[1] and not any(x.get('voice') == index for x in changes):
            rests.append(index)
    return dict(status='failed' if changes else 'passed', changes=changes, rest_segmentation=rests)


def _project_item(item, fmt, missing):
    result = dict(item)
    if result.pop('id', None) is not None:
        missing.add('event_identity')
    fixed = result.pop('fixed', None)
    if fixed is not None:
        missing.add('event_identity')
        missing.update(set(fixed) - {'id', 'pitch', 'duration'})
        result['pitch'] = fixed['pitch']
    if fmt == 'midi' and result.get('pitch'):
        missing.add('enharmonic_spelling')
        result['domain'] = [c._midi_pitch(result.pop('pitch'))]
    return result


def _material_result(data, lines, harmony, params, fmt, rest_loss):
    index = data['names'].index(params['part'])
    if index in rest_loss:
        return None, ['rest_segmentation']
    segment = lines[index]
    previous = None
    bar = params['bar']
    if bar is not None:
        a, b = boundary(data, bar), boundary(data, bar + 1)
        if data['version'] >= 2:
            previous = next((midi(e) for t, _, e in reversed(segment) if t < a and e['pitch']), None)
        segment = [(t, u, e) for t, u, e in segment if a <= t < b]
        if data['version'] >= 3 and (not segment or segment[0][0] != a or segment[-1][1] != b):
            return False, []
    chords = [tones(data, i, h) for i, h in enumerate(harmony)]
    unknown: set[str] = set()
    lost: set[str] = set()
    for choice in params['choices']:
        missing: set[str] = set()
        projected = [_project_item(item, fmt, missing) for item in choice]
        if not _material(projected, segment, chords, data, previous):
            lost.update(missing)
            continue
        if not missing:
            return True, []
        unknown.update(missing)
    return (None, sorted(unknown)) if unknown else (False, sorted(lost))


def _result(row, data, lines, harmony, fmt, rest_loss):
    rule = row['rule']
    kind = rule.get('kind', rule['id'])
    if kind in ('material', 'rhythm'):
        return _material_result(data, lines, harmony, rule['parameters'], fmt, rest_loss)
    missing = []
    if not row['count']:
        missing.append('no_applicable_events')
    elif row['truth'] is None:
        missing.append('missing_declaration')
    if kind == 'transition' and rest_loss and row['truth'] is False:
        edge, = row['instances']
        for index, voice in enumerate(edge['voices']):
            if voice['valid']:
                continue
            lost = index in rest_loss and any(
                e['pitch'] is None and (a < q(edge['end']) < b or a < q(edge['start']) < b)
                for a, b, e in lines[index])
            if not lost:
                return False, []
        missing.append('rest_segmentation')
    if kind == 'edit_lock':
        missing.append('event_identity')
    if kind == 'native_path_and_cycle':
        missing.extend(['source.degree', 'native_tuning'])
        cfg = rule['parameters']
        degrees = cfg['degrees']
        if not row['instances'] or any(
                note['key'] % 12 not in degrees.values()
                or note['landing'] and note['key'] % 12 != degrees[cfg['landing']]
                for note in row['instances']):
            return False, missing
    if kind == 'lyric_text':
        missing.append('source.syllable')
    if kind in _CLOCK:
        missing.append('performance_clock')
        if row['truth'] is False:
            return False, missing
    if fmt == 'midi' and kind in _SPELLED:
        missing.append('enharmonic_spelling')
        if kind == 'strict_satb' and any(
                not check['valid'] and check['kind'] in ('actual_inversion', 'chord_tone', 'distribution', 'cadence')
                for item in row['instances'] for check in item['checks']):
            return False, missing
    if rest_loss and kind in _SEGMENTED:
        params = rule.get('parameters', {})
        part = params.get('part') if isinstance(params, dict) else None
        if not part or part in [data['names'][i] for i in rest_loss]:
            missing.append('rest_segmentation')
    return (None, missing) if missing else (row['truth'], [])


def _base(data, lines):
    total = boundary(data, data['bars'])
    totals, keys = [], []
    for part, line in zip(data['names'], lines, strict=True):
        totals.append(dict(part=part, expected=pair(total), actual=pair(line[-1][1]), valid=line[-1][1] == total))
        lo, hi = data['parts'][part]
        for _, _, event in line:
            key = midi(event)
            if key is not None:
                keys.append(dict(part=part, event=event['id'], key=key, bounds=[lo, hi], valid=lo <= key <= hi))
    for kind, declaration, tests in [('form_length', 'form_checked', totals), ('range', 'allocation_checked', keys)]:
        errors = sum(not t['valid'] for t in tests)
        yield dict(rule=dict(id=kind, kind=kind, severity='hard'), count=len(tests), generation='hard',
                   declaration=declaration, instances=tests, truth=not errors if tests else None,
                   violations=errors, cost=[0, 1])


def exchange_evidence(plan, score, harmony, imported, fmt):
    from .generator_proof import evidence_coverage

    if fmt not in ('midi', 'musicxml', 'lilypond'):
        raise ValueError('unsupported exchange format')
    c.validate_score(score)
    c.validate_score(imported)
    data = plan.data
    if len(score['voices']) != len(data['names']):
        raise ValueError('source voice count does not match plan')
    projection = _projection(score, imported)
    report = dict(version=1, format=fmt, plan_sha256=c.digest(data), score_sha256=c.digest(score),
                  imported_sha256=c.digest(imported), harmony=harmony, context=['plan', 'harmony'],
                  projection=projection, rules=[], missing=[], violations=[], audit='not_run', compliance='failed')
    if projection['changes']:
        report['violations'].append(dict(kind='exchange_projection', changes=projection['changes']))
    if len(imported['voices']) != len(data['names']):
        report['missing'].append(dict(reason='voice_assignment'))
        return report
    # Local references identify decoded events without assuming any original event identity.
    voices = [[dict(e, id=f'imported:{i}:{j}') for j, e in enumerate(voice)]
              for i, voice in enumerate(imported['voices'])]
    lines = [c._time_voice(voice) for voice in voices]
    report['events'] = [dict(id=e['id'], part=part, onset=pair(a), duration=pair(b - a), key=midi(e),
                             spelling=e['pitch'] if fmt != 'midi' else None)
                        for part, line in zip(data['names'], lines, strict=True) for a, b, e in line]
    coverage = evidence_coverage(plan, dict(version=1, voices=voices), harmony)
    for row in [*_base(data, lines), *coverage['rules']]:
        rule = row['rule']
        truth, missing = _result(row, data, lines, harmony, fmt, projection['rest_segmentation'])
        failed = truth is False and row['generation'] == 'hard'
        status = 'failed' if failed else 'incomplete' if missing else 'passed'
        kind = rule.get('kind', rule['id'])
        instances = row['instances']
        if missing and kind in ('material', 'rhythm'):
            instances = [dict(events=item['events'], valid=truth) for item in instances]
        elif missing and kind == 'native_path_and_cycle':
            instances = [{k: item[k] for k in ('id', 'onset', 'key', 'landing')} for item in instances]
        elif missing and kind == 'edit_lock':
            instances = [dict(event=e['id']) for e in report['events'] if e['part'] == rule['parameters']['part']]
        elif truth is None:
            instances = [{k: v for k, v in item.items() if k != 'valid'} for item in instances]
        violations = int(not truth) if missing and failed else row['violations']
        report['rules'].append(dict(rule=rule, declaration=row['declaration'], generation=row['generation'],
                                    status=status, missing=missing, truth=truth, count=len(instances),
                                    instances=instances, source=row.get('source', 'imported.events'),
                                    context='plan_clock' if kind in _CLOCK else 'plan',
                                    violations=violations if truth is not None else None,
                                    cost=row['cost'] if truth is not None else None))
        if failed:
            report['violations'].append(dict(rule=rule['id'], kind=rule.get('kind', rule['id']),
                                             declaration=row['declaration']))
        report['missing'].extend(dict(rule=rule['id'], reason=reason, declaration=row['declaration'])
                                 for reason in missing)
    for gap in coverage['missing']:
        if not any(x.get('rule') == gap.get('rule') and x['reason'] == gap['reason'] for x in report['missing']):
            report['missing'].append(gap)
    for hit in coverage['violations']:
        if hit['kind'] in ('harmony_at', 'edit_harmony'):
            report['violations'].append(hit)
    if not report['violations']:
        report['compliance'] = 'incomplete' if report['missing'] else 'passed'
    return report
