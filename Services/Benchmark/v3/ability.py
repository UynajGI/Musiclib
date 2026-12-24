from itertools import pairwise

from Services.Composer.ensemble import _MODELS
from Services.Composer.generator_check import verify_plan
from Services.Composer.generator_plan import Plan, boundary, q, rhythm_options, scale, section_bars, spell
from ..benchmark import _inside_window, _locate, digest
from .bank import imported_task, key
from .task_contract import SCHEMA, MissingEvidence
from .task_protocol import compile_task


class Witness:
    def __init__(self, task, score, report):
        self.plan = task['input']['plan']
        self.report = report
        self.events = _locate(score)
        self.lines = {p: [] for p in self.plan['names']}
        self.writable = set()
        protected = set(task['locked_event_ids'])
        if task['task_type'] == 'continuation':
            protected.update(_locate(task['input']['score']))
        for eid, (vi, start, end, event) in self.events.items():
            part = self.plan['names'][vi]
            self.lines[part].append((start, end, event))
            if eid in protected or not _inside_window(start, end, task['writable_window']):
                continue
            if event['pitch'] is not None and part not in self.plan['lines']:
                self.writable.add(eid)

    def checks(self, kind):
        return [row['variables'] for row in self.report.get('part_writing', [])
                if row['kind'] == kind and row['valid'] is True]

    def segment(self, part, start, stop):
        rows = [(a, b, e) for a, b, e in self.lines[part] if start <= a < b <= stop]
        if not rows or rows[0][0] != start or rows[-1][1] != stop:
            return []
        return [e for _, _, e in rows]

    def section(self, part, section):
        bars = section_bars(self.plan, section)
        return self.segment(part, boundary(self.plan, bars.start), boundary(self.plan, bars.stop))


def _mode(w):
    data, rows = w.plan, w.report['native']
    cfg = data.get('native')
    if not cfg or not rows or any(not row['valid'] for row in rows):
        raise MissingEvidence('native degree, direction and landing checks required')
    pcs = scale(data['key'])
    degrees = cfg['degrees']
    if (len(degrees) != 7 or any(type(v) is not int for v in degrees.values())
            or [degrees[d] for d in cfg['ascending']] != pcs
            or [degrees[d] for d in cfg['descending']] != pcs[::-1]
            or degrees[cfg['landing']] != pcs[0] or q(cfg['cycle']) <= 0):
        raise MissingEvidence('unsupported modal scale or direction')
    if not rows[-1]['landing'] or rows[-1]['id'] not in w.writable:
        raise MissingEvidence('editable terminal landing required')
    if not any(r['key'] % 12 == pcs[2] and r['id'] in w.writable for r in rows):
        raise MissingEvidence('missing mode-defining third')
    for row in rows:
        if spell(data['key'], row['key']) != w.events[row['id']][3]['pitch']:
            raise ValueError('mode spelling mismatch')
    return dict(rule='native', events=[r['id'] for r in rows], checks=len(rows))


def _rhythm_meter(w):
    data = w.plan
    if data.get('part_meters'):
        raise MissingEvidence('independent part meters unsupported')
    for part in data['rhythms']:
        for bar in range(data['bars']):
            a, b = boundary(data, bar), boundary(data, bar + 1)
            events = w.segment(part, a, b)
            if len(events) < 2 or not any(e['id'] in w.writable for e in events[1:]):
                continue
            observed = [(q(e['duration']), e['pitch'] is None) for e in events]
            for pattern in rhythm_options(data, part, bar):
                if observed == [(q(e['duration']), e['rest']) for e in pattern]:
                    return dict(rule='rhythm', part=part, bar=bar + 1, start=str(a), end=str(b),
                                events=[e['id'] for e in events], checks=len(events))
    raise MissingEvidence('missing checked within-bar rhythm and editable attack')


def _modulation(w):
    data = w.plan
    if not data.get('track') or not data.get('functional'):
        raise MissingEvidence('functional key regions required')
    rows = w.report['harmony']
    for i, (left, right) in enumerate(pairwise(rows)):
        a, b = left['analysis'], right['analysis']
        if not a['dominant'] or not b['tonic'] or a['key'] != b['key']:
            continue
        if i == 0 or scale(rows[i - 1]['analysis']['key'])[0] == scale(b['key'])[0]:
            continue
        home = rows[i - 1]
        if not home['analysis']['tonic'] or [f'h:{i}', f'h:{i + 1}'] not in w.checks('function'):
            continue
        spans = (home, left, right)
        if any(set(r['chord']) != {pitch % 12 for pitch in r['actual']} for r in spans):
            continue
        if any(r['bass'] % 12 != r['chord'][0] for r in spans):
            continue
        attacks = [[eid for eid in w.writable if w.events[eid][1] == q(row['start'])] for row in (left, right)]
        if all(attacks):
            return dict(rule='function', slots=[i - 1, i, i + 1], checks=3,
                        events=sorted(attacks[0] + attacks[1]))
    raise MissingEvidence('missing realized change of tonic and dominant-tonic confirmation')


def _distinct(events):
    return len({key(e) for e in events if e['pitch'] is not None}) >= 2


def _motif_theme(w):
    checks = w.checks('motive')
    for link in w.plan.get('motives', []):
        a, b, t, factor = (q(link[k]) for k in ('start', 'end', 'at', 'stretch'))
        if t < b or factor <= 0 or 'anchors' in link:
            continue
        source = w.segment(link['part'], a, b)
        target = w.segment(link['target'], t, t + (b - a) * factor)
        if not _distinct(source) or len(source) != len(target):
            continue
        if link['reverse']:
            source.reverse()
        pairs = [(x['id'], y['id']) for x, y in zip(source, target) if x['pitch'] is not None]
        if all(['p:' + x, 'p:' + y] in checks for x, y in pairs) and any(y in w.writable for _, y in pairs):
            return dict(rule='motive', pairs=pairs, checks=len(pairs))
    raise MissingEvidence('missing distinct, nonoverlapping checked motive windows')


def _form(w):
    for row in w.report['returns']:
        link = row['link']
        if not row['valid'] or 'theme' not in link['fields'] or link['part'] != link['target_part']:
            continue
        part = link['part']
        first, last = (section_bars(w.plan, link[k]) for k in ('source', 'target'))
        if first.stop >= last.start:
            continue
        original = w.section(part, link['source'])
        middle = w.segment(part, boundary(w.plan, first.stop), boundary(w.plan, last.start))
        reprise = w.section(part, link['target'])
        if not _distinct(original) or not _distinct(middle) or not any(e['id'] in w.writable for e in reprise):
            continue
        if _shape(original) != _shape(reprise) or _shape(original) == _shape(middle):
            continue
        return dict(rule='return', part=part, source=link['source'], target=link['target'],
                    events=[e['id'] for e in reprise], checks=len(reprise))
    raise MissingEvidence('missing contrast and verified thematic return')


def _shape(events):
    root = next(key(e) for e in events if e['pitch'] is not None)
    return [(None if e['pitch'] is None else key(e) - root, q(e['duration'])) for e in events]


def _texture(w):
    for high, low in w.checks('texture_melody'):
        x, y = high[2:], low[2:]
        if not w.writable.intersection((x, y)):
            continue
        if key(w.events[x][3]) > key(w.events[y][3]):
            return dict(rule='texture_melody', events=[x, y], checks=1)
    raise MissingEvidence('missing checked simultaneous melody and lower voice')


def _instruments(w):
    assignments = w.plan.get('ensemble')
    if not assignments or set(assignments) != set(w.lines):
        raise MissingEvidence('missing player assignments')
    for part, cfg in assignments.items():
        model = _MODELS.get(cfg['instrument'])
        if not model or digest(model) != digest(cfg['model']) or cfg['technique'] not in model['techniques']:
            raise MissingEvidence('unsupported instrument model or technique')
        if not w.checks('player_range:' + part) or not w.checks('polyphony:' + cfg['player']):
            raise MissingEvidence('missing range and polyphony checks')
    return assignments


def _orchestration(w):
    assignments = _instruments(w)
    for row in w.report['returns']:
        link = row['link']
        part, target = link['part'], link['target_part']
        if (not row['valid'] or 'theme' not in link['fields'] or link['source'] != link['target']
                or link['transpose'] % 12 or assignments[part]['instrument'] == assignments[target]['instrument']):
            continue
        source = w.section(part, link['source'])
        copy = w.section(target, link['target'])
        if not source or len(source) != len(copy) or not any(e['id'] in w.writable for e in copy):
            continue
        if any(e['id'] in w.writable for e in source):
            continue
        if all((e['pitch'] is None and f['pitch'] is None) or
               (e['pitch'] and f['pitch'] and dict(e['pitch'], octave=e['pitch']['octave'] + link['transpose'] // 12)
                == f['pitch']) for e, f in zip(source, copy)):
            return dict(rule='instrument_doubling', parts=[part, target], checks=len(copy),
                        events=[e['id'] for e in copy])
    raise MissingEvidence('missing checked instrument doubling of fixed material')


def _playability(w):
    for part, cfg in _instruments(w).items():
        player = cfg['player']
        ids = [row['event'] for row in w.report['players'] if row['part'] == part and row['event'] in w.writable]
        if not ids:
            continue
        for name in ('breath', 'hand_span', 'workload'):
            checks = w.checks(name + ':' + player)
            if name == 'hand_span':
                checks = [pair for pair in checks if any(x[2:] in ids for x in pair)]
            if checks:
                return dict(rule=name, player=player, part=part, events=ids, checks=len(checks))
    raise MissingEvidence('missing breath, hand-span or workload constraint on editable notes')


_CRITERIA = dict(mode=_mode, rhythm_meter=_rhythm_meter, modulation=_modulation,
                 motif_theme=_motif_theme, form=_form, texture=_texture,
                 orchestration=_orchestration, playability=_playability)
ABILITIES = frozenset(_CRITERIA)


def _assess(ability, record, task, score):
    axes = record['axes']
    if ability not in ABILITIES:
        raise MissingEvidence('unsupported ability')
    if not record.get('specification') or not record.get('score') or not record.get('sha256'):
        raise MissingEvidence('imported source, specification and digest required')
    if (record.get('evaluation') is not True or not record.get('work') or not record.get('license')
            or not record.get('uri') or not record.get('permission')):
        raise MissingEvidence('source identity and evaluation permission required')
    if digest(score) != record['sha256'] or digest(record['score']) != record['sha256']:
        raise ValueError('source score digest mismatch')
    if axes.get('tradition') != task['domain'] or axes.get('task') != task['task_type']:
        raise ValueError('axis and task mismatch')
    if task['domain'] != 'western_tonal':
        raise MissingEvidence('unsupported tradition')
    if any(e.get('tie') for voice in score['voices'] for e in voice):
        raise MissingEvidence('tied attack semantics unsupported')
    expected = compile_task(record) if task.get('schema') == SCHEMA else imported_task(record)
    if digest(expected) != digest(task):
        raise ValueError('source specification and task mismatch')
    plan = Plan.restore(task['input']['plan'])
    data = plan.data
    if data.get('drum_parts') or data.get('edit') or data['version'] < 2:
        raise MissingEvidence('unsupported plan representation')
    if (q(data['width']) != 4 * q(data['meter']) or len(set(data['names'])) != len(data['names'])
            or set(data['names']) != set(data['parts'])):
        raise ValueError('inconsistent meter or parts')
    report = verify_plan(plan, score, task['harmony'])
    if report['status'] != 'passed' or report['violations']:
        raise ValueError('composer verification failed')
    result = _CRITERIA[ability](Witness(task, score, report))
    return dict(result, plan_sha256=digest(data), score_sha256=digest(score), task_sha256=digest(task))


def assess_ability(record, task, score):
    ability = None
    try:
        ability = record.get('axes', {}).get('ability')
        evidence = _assess(ability, record, task, score)
    except MissingEvidence as error:
        status, reason, evidence = 'missing', str(error), {}
    except (ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, StopIteration) as error:
        status, reason, evidence = 'failed', str(error), {}
    else:
        status, reason = 'passed', None
    return dict(ability=ability, status=status, passed=status == 'passed', reason=reason, evidence=evidence)
