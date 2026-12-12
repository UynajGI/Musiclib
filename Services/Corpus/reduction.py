"""BWV 436 的局部归约与全曲事件索引。"""
import argparse
import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import groupby, pairwise
from pathlib import Path

from audit_report import Piece, check, fraction, load
from details import height, sonorities, vertical


SUPPORT = {'20': [21, 23, 23, 23], '22': [22, 26, 24, 24], '23': [23, 27, 26, 25],
           '52': [46, 55, 53, 56], '54': [47, 57, 55, 58], '55': [48, 58, 57, 59]}


def motions(piece, voice):
    line = piece.score[voice]
    notes = [height(e['pitch']) if e['pitch'] else None for e in line]
    labels = [[] for _ in notes]
    for i, (a, b) in enumerate(pairwise(notes), 1):
        if a is None or b is None:
            continue
        if a == b:
            labels[i].append('reattack')
        if a != b and (a - b) % 12 == 0 and all(line[i]['pitch'][k] == line[i - 1]['pitch'][k]
                                                 for k in ('letter', 'alter')):
            labels[i].append('register')
        if i + 1 == len(notes) or notes[i + 1] is None:
            continue
        c = notes[i + 1]
        if 0 < abs(a - b) <= 2 and 0 < abs(b - c) <= 2:
            if a == c:
                labels[i].append('neighbor')
            if (a - b) * (b - c) > 0:
                labels[i].append('passing')
                if i > 1 and 'passing' in labels[i - 1]:
                    labels[i].append('linear')
        if voice == 3 and a == c and (b - a) % 12 == 7:
            labels[i].append('bass-I-V-I?')
    return labels


def frame(piece, t, labels):
    voices = []
    for v in range(4):
        item = piece.describe(v, t)
        index = item['event']
        onset = piece.starts[v][index]
        chord = piece.score[v][index]
        item.update(attack=onset == t, start=str(onset), duration=str(fraction(chord['duration'])),
                    motions=labels[v][index] if onset == t else ['held'])
        voices.append(item)
    pitches = vertical(piece, t)
    low = min((p for p in pitches if p is not None), default=None)
    chords = sonorities(pitches)
    bass = pitches[3]
    figures = [None if p is None or bass is None else (p - bass) % 12 for p in pitches[:3]]
    offset = Fraction(voices[0]['offsetAtTime'])
    return dict(beat=str(t), voices=voices, pitches=pitches, lowest=low, aboveBass=figures,
                chords=chords, bassDegrees=[(low - r) % 12 for r, _ in chords],
                meter=piece.measures[voices[0]['measureIndex']]['meter'],
                strength=2 if offset == 0 else int(offset.denominator == 1),
                support=SUPPORT.get(str(t)), exchange=[], resolutions=[])


def evidence(rows):
    for a, b in pairwise(rows):
        p, q = a['pitches'], b['pitches']
        for i in range(4):
            for j in range(i):
                if None not in (p[i], p[j]) and p[i] != p[j] and (p[i], p[j]) == (q[j], q[i]):
                    b['exchange'].append([i, j])
    for a, b, c in zip(rows, rows[1:], rows[2:]):
        for i in range(3):
            p, q, r = (x['pitches'][i] for x in (a, b, c))
            if None in (p, q, r) or p != q or not 1 <= q - r <= 2:
                continue
            if (b['aboveBass'][i], c['aboveBass'][i]) not in ((5, 4), (5, 3), (2, 0), (10, 9), (11, 9)):
                continue
            if b['voices'][3]['event'] != c['voices'][3]['event'] or a['aboveBass'][i] not in (0, 3, 4, 7, 8, 9):
                continue
            b['resolutions'].append(dict(voice=i, at=c['beat'],
                                         kind='repeated' if b['voices'][i]['attack'] else 'suspended'))


def chain(rows):
    current = rows
    stages = []
    for stage in ('inner', 'outer'):
        decisions = []
        keep = []
        for j, row in enumerate(current):
            attacks = [v for v, note in enumerate(row['voices']) if note['attack']]
            reason = 'unresolved'
            if row['support']:
                reason = 'support'
            elif j == 0 or j + 1 == len(current):
                reason = 'endpoint'
            elif row['exchange'] or row['resolutions']:
                reason = 'contrapuntal evidence'
            elif (stage == 'inner') == all(i in (1, 2) for i in attacks):
                motions = [row['voices'][i]['motions'] for i in attacks]
                if all({'passing', 'neighbor'} & set(tags) for tags in motions):
                    reason = 'stepwise ornament'
                elif all('reattack' in tags for tags in motions):
                    reason = 'repeated attack'
            kept = reason not in ('stepwise ornament', 'repeated attack')
            if kept:
                keep.append(row)
            decisions.append(dict(beat=row['beat'], input=[v['event'] for v in row['voices']],
                                  attacks=attacks, keep=kept, reason=reason))
        current = keep
        stages.append(dict(stage=stage, decisions=decisions, retained=[r['beat'] for r in keep]))
    return stages


def tree(items, preference):
    if len(items) == 1:
        return {'head': items[0]['beat']}
    cut = len(items) // 2
    for width in (1, Fraction(1, 2), Fraction(1, 4)):
        cuts = [i for i, (a, b) in enumerate(pairwise(items), 1)
                if Fraction(a['beat']) // width != Fraction(b['beat']) // width]
        if cuts:
            cut = min(cuts, key=lambda i: abs(len(items) - 2*i))
            break
    left, right = tree(items[:cut], preference), tree(items[cut:], preference)
    winner = max(items, key=preference)
    return dict(head=winner['beat'], children=[left, right])


def meter(row):
    return row['strength']


def harmonic(row):
    return bool(row['support']), 0 in row['bassDegrees']


def combine(groups, key, preference, frames):
    if len(groups) == 1:
        return groups[0][key]
    pivot = len(groups) // 2
    children = [combine(items, key, preference, frames) for items in (groups[:pivot], groups[pivot:])]
    winner = max((frames[c['head']] for c in children), key=preference)
    return dict(head=winner['beat'], children=children)


def relation(a, b):
    roots = [{c[0] for c in row['chords']} for row in (a, b)]
    if any(len(r) != 1 for r in roots):
        return 'unknown'
    if roots[0] != roots[1]:
        return 'progression'
    return 'strong' if all(a['voices'][i]['pitch'] == b['voices'][i]['pitch'] for i in (0, 3)) else 'weak'


def inspect_tree(root, rows, groups, preference):
    frames = {r['beat']: r for r in rows}
    parents, spans, importance = {}, set(), Counter()
    def inspect(node):
        head = node['head']
        importance[head] += 1
        if 'children' not in node:
            check(head in frames, f'{head} leaf')
            spans.add((head,))
            return [head]
        left, right = node['children']
        beats = inspect(left) + inspect(right)
        heads = (left['head'], right['head'])
        check(head in heads and head == max(beats, key=lambda t: preference(frames[t])), f'{head} head')
        child = heads[1] if head == heads[0] else heads[0]
        check(child not in parents, f'{child} multiple parents')
        parents[child] = head
        spans.add(tuple(beats))
        return beats
    times = inspect(root)
    check(times == [r['beat'] for r in rows], 'leaf order')
    check(parents.keys() == set(times) - {root['head']}, 'child coverage')
    for group in groups:
        check(tuple(group['beats']) in spans, 'group coverage')
        for width in (1, Fraction(1, 2), Fraction(1, 4)):
            for _, cell in groupby(group['beats'], key=lambda t: Fraction(t) // width):
                check(tuple(cell) in spans, 'pulse coverage')
    branches = []
    for child, parent in parents.items():
        lo, hi = sorted((times.index(child), times.index(parent)))
        for t in times[lo+1:hi]:
            check(t in parents and lo <= times.index(parents[t]) <= hi, f'{t} projectivity')
        branches.append(dict(child=child, parent=parent, connection=relation(frames[parent], frames[child])))
    return dict(root=root, importance=importance, branches=branches)


def hierarchy(rows, groups):
    frames = {r['beat']: r for r in rows}
    result = {}
    for key, preference in [('timeSpan', meter), ('prolongation', harmonic)]:
        root = combine(groups, key, preference, frames)
        result[key] = inspect_tree(root, rows, groups, preference)
    importance = result['timeSpan']['importance']
    result['preferenceConflicts'] = [b for b in result['prolongation']['branches']
                                     if importance[b['child']] > importance[b['parent']]]
    parents = [{b['child']: b['parent'] for b in result[k]['branches']} for k in ('timeSpan', 'prolongation')]
    result['firstDifferentParent'] = next((dict(beat=t, timeSpan=parents[0].get(t), prolongation=parents[1].get(t))
                                           for t in frames if parents[0].get(t) != parents[1].get(t)), None)
    return result


def spelled_step(p, q):
    degree = 7 * (q['octave'] - p['octave']) + 'CDEFGAB'.index(q['letter']) - 'CDEFGAB'.index(p['letter'])
    return degree == 1 and height(q) - height(p) in (1, 2)


def final_phrase(piece, rows):
    frames = [row for row in rows if 47 <= Fraction(row['beat']) < 56]
    attacks = [[r['voices'][v] for r in frames if r['voices'][v]['attack']] for v in range(4)]
    check([xs[0]['event'] for xs in attacks] == [41, 49, 47, 49], 'final phrase origins')
    upper = [n['event'] for n in attacks[0]]
    foreground = [n['event'] for n in attacks[3]]
    check(upper == list(range(41, 49)) and foreground == list(range(49, 60)), 'final phrase range')
    check([n['pitch'] for n in attacks[0]] == ['E5', 'D#5', 'C#5', 'B4', 'A4', 'G#4', 'F#4', 'E4'],
          'final phrase octave descent')
    check([n['pitch'] for n in attacks[3]] ==
          ['C#3', 'D#3', 'E#3', 'F##3', 'G#3', 'C#3', 'D#3', 'E3', 'A#2', 'B2', 'E3'],
          'final phrase bass spelling')
    readings = {}
    for name, first in [('early', 50), ('late', 52)]:
        levels, steps = [foreground], []
        for removed in (first, 55):
            previous = levels[-1]
            i = previous.index(removed)
            span = previous[i-1:i+2]
            a, b, c = [piece.score[3][n]['pitch'] for n in span]
            check(spelled_step(a, b) and spelled_step(b, c), f'passing motion B{removed}')
            kept = previous[:i] + previous[i+1:]
            steps.append(dict(input=previous, retained=kept, removed=removed, reason='ascending passing tone',
                              span=span, beat=str(piece.starts[3][removed])))
            levels.append(kept)
        readings[name] = dict(bass=levels, soprano=[upper] * 3, steps=steps)
    difference = next(n for n in foreground if (n in readings['early']['bass'][1]) !=
                      (n in readings['late']['bass'][1]))
    check(difference == 50 and piece.starts[3][difference] == 48, 'first hierarchy divergence')
    anchors = [r for r in frames if r['beat'] in ('52', '54', '55')]
    supports = [dict(beat=r['beat'], soprano=r['voices'][0], bass=r['voices'][3]) for r in anchors]
    check([(s['soprano']['event'], s['bass']['event']) for s in supports] == [(46, 56), (47, 58), (48, 59)],
          'local closing contacts')
    check(not supports[1]['soprano']['attack'] and supports[1]['bass']['attack'], 'held soprano and new bass')
    endpoints = [attacks[3][i]['pitch'] for i in (0, -1)]
    return dict(start=47, stop=56, source=attacks, readings=readings, localSupport=supports,
                firstDifference=dict(event=difference, beat=str(piece.starts[3][difference])),
                bassEndpoints=endpoints, sameTonicPossible=endpoints[0] == endpoints[1])


def study(piece):
    labels = [motions(piece, v) for v in range(4)]
    rows = [frame(piece, t, labels) for t in sorted(set().union(*piece.starts))]
    evidence(rows)
    groups = []
    for measure, group in groupby(rows, key=lambda r: r['voices'][0]['measureIndex']):
        notes = list(group)
        groups.append(dict(measure=measure, beats=[n['beat'] for n in notes],
                           timeSpan=tree(notes, meter), prolongation=tree(notes, harmonic)))
    return dict(source=piece.entry['source']['member'], frames=rows, layers=chain(rows), groups=groups,
                hierarchy=hierarchy(rows, groups), finalPhrase=final_phrase(piece, rows))


def replay(piece, result):
    rows = result['frames']
    check(len(rows) == 75, 'R278 boundaries')
    for voice, events in enumerate(piece.score):
        i, start = 0, Fraction(0)
        for row in rows:
            t = Fraction(row['beat'])
            while t >= start + fraction(events[i]['duration']):
                start += fraction(events[i]['duration'])
                i += 1
            ref = row['voices'][voice]
            check((i, t == start) == (ref['event'], ref['attack']), f'{t} voice {voice} identity')
            check(row['support'] == SUPPORT.get(str(t)), f'{t} support')
            if row['support']:
                check(i == row['support'][voice], f'{t} support voice {voice}')
    for n in (20, 52):
        selected = [r for r in rows if r['beat'] in map(str, (n, n + 2, n + 3))]
        check([[r['voices'][v]['pitch'] for r in selected] for v in (0, 3)] ==
              [['G#4', 'F#4', 'E4'], ['E3', 'B2', 'E3']], f'{n} descent and bass')
    for key, preference in [('timeSpan', meter), ('prolongation', harmonic)]:
        item = result['hierarchy'][key]
        check(inspect_tree(item['root'], rows, result['groups'], preference) == item, f'{key} branches')
    phrase = result['finalPhrase']
    for name, first in [('early', 50), ('late', 52)]:
        reading = phrase['readings'][name]
        for j, removed in enumerate((first, 55)):
            previous, kept = reading['bass'][j:j+2]
            check(kept == [n for n in previous if n != removed], f'{name} bass layer {j+1}')
    check([s['beat'] for s in phrase['localSupport']] == ['52', '54', '55'], 'local support coverage')
    check(phrase['localSupport'][1]['bass']['attack'], 'B58 onset')
    reference = json.loads(json.dumps(study(piece)))
    for stage, expected in reference.items():
        check(result[stage] == expected, f'{stage} replay')


def controls(piece, result):
    for reason in ('early bass layer 1', 'local support coverage', 'B58 onset'):
        changed = deepcopy(result)
        phrase = changed['finalPhrase']
        if reason == 'early bass layer 1':
            phrase['readings']['early']['bass'][1][1] = 50
        elif reason == 'local support coverage':
            phrase['localSupport'].pop(1)
        else:
            phrase['localSupport'][1]['bass']['attack'] = False
        try:
            replay(piece, changed)
        except ValueError as exc:
            check(str(exc) == reason, str(exc))
            continue
        raise ValueError(f'accepted {reason}')
    for t, voice, field, value in [('22', 1, 'event', 25), ('22', 3, 'attack', True),
                                  ('54', 3, 'attack', False), ('55', None, 'support', None)]:
        changed = deepcopy(result)
        row = next(r for r in changed['frames'] if r['beat'] == t)
        obj = row if voice is None else row['voices'][voice]
        obj[field] = value
        try:
            replay(piece, changed)
        except ValueError as exc:
            check(str(exc).startswith(t + ' '), str(exc))
            continue
        raise ValueError(f'accepted {t} {field}')
    for key in ('timeSpan', 'prolongation'):
        changed = deepcopy(result)
        changed['hierarchy'][key]['root']['head'] = '-1'
        try:
            replay(piece, changed)
        except ValueError as exc:
            check(str(exc) == '-1 head', str(exc))
            continue
        raise ValueError(f'accepted invalid {key} root')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    opts = parser.parse_args()
    score = Piece(opts.corpus, load(opts.corpus / 'manifest.json')['entries'][277])
    data = study(score)
    opts.output.write_text(json.dumps(data, indent=2) + '\n', encoding='utf-8')
    restored = load(opts.output)
    replay(score, restored)
    controls(score, restored)
    print([len(layer['retained']) for layer in data['layers']],
          Counter(d['reason'] for layer in data['layers'] for d in layer['decisions']),
          'groups', len(data['groups']), 'first', data['hierarchy']['firstDifferentParent'],
          'preferences', len(data['hierarchy']['preferenceConflicts']),
          Counter(b['connection'] for b in data['hierarchy']['prolongation']['branches']))
