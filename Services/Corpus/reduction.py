"""BWV 436 的局部归约与全曲事件索引。"""
import argparse
import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, groupby, pairwise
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


def inspect_structure(root, rows, required):
    frames = {r['beat']: r for r in rows}
    parents, spans, importance = {}, {}, Counter()
    def inspect(node):
        head = node['head']
        importance[head] += 1
        if 'children' not in node:
            check(head in frames, f'{head} leaf')
            spans[head,] = head
            return [head]
        left, right = node['children']
        beats = inspect(left) + inspect(right)
        heads = (left['head'], right['head'])
        check(head in heads, f'{head} head')
        child = heads[1] if head == heads[0] else heads[0]
        check(child not in parents, f'{child} multiple parents')
        parents[child] = head
        spans[tuple(beats)] = head
        return beats
    times = inspect(root)
    check(times == [r['beat'] for r in rows], 'leaf order')
    check(parents.keys() == set(times) - {root['head']}, 'child coverage')
    for kind, beats in required:
        check(beats in spans, f'{kind} coverage {beats[0]}–{beats[-1]}')
    branches = []
    for child, parent in parents.items():
        lo, hi = sorted((times.index(child), times.index(parent)))
        for t in times[lo+1:hi]:
            check(t in parents and lo <= times.index(parents[t]) <= hi, f'{t} projectivity')
        branches.append(dict(child=child, parent=parent, connection=relation(frames[parent], frames[child])))
    return dict(root=root, importance=importance, branches=branches), spans


def inspect_tree(root, rows, groups, preference):
    required = []
    for group in groups:
        required.append(('group', tuple(group['beats'])))
        for width in (1, Fraction(1, 2), Fraction(1, 4)):
            for _, cell in groupby(group['beats'], key=lambda t: Fraction(t) // width):
                required.append(('pulse', tuple(cell)))
    item, spans = inspect_structure(root, rows, required)
    frames = {r['beat']: r for r in rows}
    for beats, head in spans.items():
        check(head == max(beats, key=lambda t: preference(frames[t])), f'{head} head')
    return item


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


def interval(p, q):
    degree = 7 * (q['octave'] - p['octave']) + 'CDEFGAB'.index(q['letter']) - 'CDEFGAB'.index(p['letter'])
    return [degree, height(q) - height(p)]


def spelled_step(p, q):
    return interval(p, q) in ([1, 1], [1, 2])


def passing(p, q, r):
    return (spelled_step(p, q) and spelled_step(q, r)) or (spelled_step(r, q) and spelled_step(q, p))


def projected_line(piece, voice, indices):
    line = piece.score[voice]
    pairs, triples, runs = [], [], []
    for i, j in pairwise(indices):
        p, q = line[i]['pitch'], line[j]['pitch']
        if p is None or q is None:
            pairs.append(dict(events=[i, j], rest=True, direction=0))
            continue
        distance = interval(p, q)
        direction = int(spelled_step(p, q)) - int(spelled_step(q, p))
        transfer = (p['letter'] == q['letter'] and p['alter'] == q['alter'] and
                    p['octave'] != q['octave'])
        pairs.append(dict(events=[i, j], rest=False, interval=distance, direction=direction,
                          repeated=p == q, transfer=transfer))
    for direction, group in groupby(pairs, key=lambda pair: pair['direction']):
        steps = list(group)
        if direction and len(steps) >= 2:
            events = [steps[0]['events'][0]] + [step['events'][1] for step in steps]
            runs.append(dict(direction=direction, events=events))
    for i, j, k in zip(indices, indices[1:], indices[2:]):
        p, q, r = (line[n]['pitch'] for n in (i, j, k))
        if None in (p, q, r):
            triples.append(dict(events=[i, j, k], rest=True))
            continue
        first, span = interval(p, q), interval(p, r)
        triad = first in ([2, 3], [2, 4]) and span == [4, 7]
        bass = voice == 3 and p == r and first in ([4, 7], [-3, -5])
        triples.append(dict(events=[i, j, k], rest=False, first=first, second=interval(q, r), span=span,
                            passing=passing(p, q, r), neighbor=p == r and (spelled_step(p, q) or spelled_step(q, p)),
                            arpeggiation=triad, bassLine=bass, tonicCandidate=p if bass else None))
    return dict(pairs=pairs, triples=triples, runs=runs)


def project_voice(piece, voice, rows, decisions):
    sources = {}
    for row, decision in zip(rows, decisions, strict=True):
        note = row['voices'][voice]
        n = note['event']
        check(row['beat'] == decision['beat'] and decision['input'][voice] == n, 'voice projection')
        event = sources.setdefault(n, dict(event=n, start=note['start'], pitch=note['pitch'], frames=[]))
        event['frames'].append(dict(beat=row['beat'], attack=note['attack'], keep=decision['keep'],
                                    reason=decision['reason'], motions=note['motions']))
    retained, removed, held = [], [], []
    for n, event in sources.items():
        kept = [frame for frame in event['frames'] if frame['keep']]
        if not kept:
            removed.append(n)
            continue
        retained.append(n)
        if not kept[0]['attack']:
            held.append(n)
    return dict(voice=voice, input=list(sources), retained=retained, removed=removed,
                retainedBySustain=held, sources=list(sources.values()),
                line=projected_line(piece, voice, retained))


def resolution(rows, part, voice):
    a, b, c = rows
    p, q, r = part
    i, j, k = [row['voices'][voice]['event'] for row in rows]
    figures = [row['aboveBass'][voice] for row in rows]
    fixed = [v for v in range(4) if b['voices'][v]['event'] == c['voices'][v]['event']]
    onset = b['voices'][voice]['attack']
    criteria = dict(samePitch=p == q, preparation=figures[0] in (0, 3, 4, 7, 8, 9),
                    dissonance=figures[1:] in ([5, 4], [5, 3], [2, 0], [10, 9], [11, 9]),
                    descending=spelled_step(r, q), sameBass=3 in fixed)
    repeated = onset and i + 1 == j
    sustained = not onset and i == j
    kind = None
    if all(criteria.values()) and (repeated or sustained):
        kind = 'repeated' if repeated else 'suspended'
    fourth = (p == q and i + 1 == j and j + 1 == k and figures == [0, 5, 4] and
              spelled_step(r, q) and all(v in fixed for v in range(4) if v != voice))
    return dict(voice=voice, figures=figures, tests=criteria, sameEvent=i == j, attack=onset,
                kind=kind, repeatedFourth=fourth)


def satb_window(piece, rows):
    beats = [r['beat'] for r in rows]
    events = [[n['event'] for n in row['voices']] for row in rows]
    rests = [r['beat'] for r in rows if None in r['pitches']]
    if rests:
        return dict(beats=beats, events=events, rests=rests)
    parts = [[piece.score[v][frame[v]]['pitch'] for frame in events] for v in range(4)]
    linear = [v for v, part in enumerate(parts) if passing(*part)]
    held = [v for v, (a, b, c) in enumerate(parts) if a == b == c]
    a, b, c = (r['pitches'] for r in rows)
    bass = (b[3] - a[3]) % 12 == 7 and (c[3] - a[3]) % 12 == 0
    exchanges = []
    for i, j in combinations(range(4), 2):
        criteria = dict(firstLinear=i in linear, secondLinear=j in linear,
                        distinct=(a[i] - a[j]) % 12 != 0, firstCross=(a[i] - c[j]) % 12 == 0,
                        secondCross=(a[j] - c[i]) % 12 == 0, opposite=(c[i] - a[i]) * (c[j] - a[j]) < 0)
        blocked = [k for k in range(4) if k not in (i, j) and k not in held and k not in linear
                   and not (k == 3 and bass)]
        exchanges.append(dict(pair=[i, j], tests=criteria, exchange=all(criteria.values()),
                              blocked=blocked, rewrite=all(criteria.values()) and not blocked))
    line_moves = [v for v in linear if all(j in held for j in range(4) if j != v)]
    bass_move = bass and all(v in held for v in range(3))
    rewrite = bool(line_moves) or bass_move or any(swap['rewrite'] for swap in exchanges)
    resolutions = [resolution(rows, parts[v], v) for v in range(3)]
    return dict(beats=beats, events=events, rests=[], linear=linear, held=held, bass=bass,
                exchanges=exchanges, lineMoves=line_moves, bassMove=bass_move, rewrite=rewrite,
                resolutions=resolutions)


def projected_layers(piece, rows, layers):
    surface = [dict(beat=r['beat'], input=[n['event'] for n in r['voices']], keep=True, reason='source')
               for r in rows]
    result = []
    current = rows
    for layer in [dict(stage='foreground', decisions=surface), *layers]:
        decisions = layer['decisions']
        voices = [project_voice(piece, v, current, decisions) for v in range(4)]
        current = [r for r, d in zip(current, decisions, strict=True) if d['keep']]
        windows = [satb_window(piece, triple) for triple in zip(current, current[1:], current[2:])]
        valid = [w for w in windows if not w['rests']]
        totals = dict(frames=len(current), voices=[len(v['retained']) for v in voices], valid=len(valid),
                      linear=sum(len(w['linear']) for w in valid), bass=sum(w['bass'] for w in valid),
                      exchange=sum(s['exchange'] for w in valid for s in w['exchanges']),
                      rewrite=sum(w['rewrite'] for w in valid))
        result.append(dict(stage=layer['stage'], voices=voices, windows=windows, totals=totals))
    return result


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
    layers = chain(rows)
    return dict(source=piece.entry['source']['member'], frames=rows, layers=layers, groups=groups,
                projections=projected_layers(piece, rows, layers), hierarchy=hierarchy(rows, groups),
                finalPhrase=final_phrase(piece, rows))


def verify_projections(result):
    levels = result['projections']
    sizes = [(75, [49, 59, 58, 60], 70, 52, 3), (64, [49, 55, 51, 60], 59, 37, 3),
             (51, [46, 50, 48, 49], 46, 22, 1)]
    frames = {r['beat']: r for r in result['frames']}
    before = [list(range(size)) for size in sizes[0][1]]
    for level, (count, sizes_by_voice, valid, linear, swaps) in zip(levels, sizes, strict=True):
        stage, totals = level['stage'], level['totals']
        check(totals == dict(frames=count, voices=sizes_by_voice, valid=valid, linear=linear, bass=1,
                             exchange=swaps, rewrite=0), f'{stage} totals {totals}')
        for v, voice in enumerate(level['voices']):
            label = f'{stage} {"SATB"[v]}'
            check(voice['input'] == before[v] == [s['event'] for s in voice['sources']], f'{label} input')
            check(voice['retained'] == [n for n in before[v] if n not in voice['removed']], f'{label} order')
            held = []
            for source in voice['sources']:
                n = source['event']
                for frame in source['frames']:
                    note = frames[frame['beat']]['voices'][v]
                    check((note['event'], note['attack']) == (n, frame['attack']), f'{label}{n} source')
                kept = [f for f in source['frames'] if f['keep']]
                check(bool(kept) == (n in voice['retained']), f'{label}{n} selection')
                if kept and not kept[0]['attack']:
                    held.append(n)
            check(voice['retainedBySustain'] == held, f'{label} sustain')
            before[v] = voice['retained']
        windows = level['windows']
        check([w['rests'] for w in windows if w['rests']] == [['24']] * 3, f'{stage} rest')
        check([w['beats'] for w in windows if w.get('bass')] == [['27', '29', '31']], f'{stage} bass')
        check(not any(w.get('rewrite') for w in windows), f'{stage} rewrite')
    final = levels[-1]['voices']
    check(39 in final[0]['retainedBySustain'] and 46 in final[3]['retainedBySustain'], 'retained attacks')
    voices = levels[0]['voices']
    transfers = [(v, p['events'][1]) for v, voice in enumerate(voices)
                 for p in voice['line']['pairs'] if p.get('transfer')]
    check(transfers == [(0, 41), (3, 16), (3, 40)], f'foreground transfers {transfers}')
    bass = [t['events'] for t in voices[3]['line']['triples'] if t.get('bassLine')]
    check(bass == [[23, 24, 25], [28, 29, 30]], f'foreground bass line {bass}')
    check(not any(t.get('arpeggiation') for v in voices for t in v['line']['triples']), 'foreground triad')
    windows = [w for w in levels[0]['windows'] if not w['rests']]
    swaps = [(w['beats'], s['pair']) for w in windows for s in w['exchanges'] if s['exchange']]
    check(swaps == [(['2', '5/2', '3'], [0, 2]), (['35/2', '18', '19'], [0, 3]),
                    (['33', '34', '35'], [0, 3])], 'foreground exchange')
    first = next(s for w in windows for s in w['exchanges'] if s['exchange'])
    check(first['blocked'] == [1, 3] and not first['rewrite'], 'exchange other parts')
    fourth = next(w for w in windows if w['beats'][1] == '21')
    alto = fourth['resolutions'][1]
    check(alto['kind'] == 'repeated' and alto['repeatedFourth'] and not alto['sameEvent'] and
          fourth['events'][1][1] == 25 and fourth['events'][1][3] == fourth['events'][2][3] == 24,
          'A25 repeated fourth')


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
    verify_projections(result)
    reference = json.loads(json.dumps(study(piece)))
    for level, expected in zip(result['projections'], reference['projections'], strict=True):
        stage = level['stage']
        for voice, ref in zip(level['voices'], expected['voices'], strict=True):
            label = f'{stage} {"SATB"[ref["voice"]]}'
            for key, group in ref['line'].items():
                actual = voice['line'][key]
                check(len(group) == len(actual), f'{label} {key} count')
                for item, original in zip(actual, group, strict=True):
                    if item == original:
                        continue
                    fields = [k for k, value in original.items() if item.get(k) != value]
                    raise ValueError(f'{label} {key} {original["events"]} {fields}')
        for window, original in zip(level['windows'], expected['windows'], strict=True):
            check(window == original, f'{stage} window {original["beats"]}')
    for stage, expected in reference.items():
        check(result[stage] == expected, f'{stage} replay')


def projection_controls(piece, result):
    def reject(reason, target, field, value):
        original = target[field]
        target[field] = value
        try:
            replay(piece, result)
        except ValueError as exc:
            check(str(exc).startswith(reason), str(exc))
            return
        finally:
            target[field] = original
        raise ValueError(f'accepted {reason}')

    levels = result['projections']
    for v, n in [(0, 39), (3, 46)]:
        source = next(s for s in levels[-1]['voices'][v]['sources'] if s['event'] == n)
        held = next(f for f in source['frames'] if f['keep'])
        reject(f'outer {"SATB"[v]}{n} source', held, 'attack', True)
    windows = [w for w in levels[0]['windows'] if not w['rests']]
    first = next(s for w in windows for s in w['exchanges'] if s['exchange'])
    reject('foreground exchange', first, 'exchange', False)
    reject('exchange other parts', first, 'rewrite', True)
    fourth = next(w for w in windows if w['beats'][1] == '21')
    reject('A25 repeated fourth', fourth['resolutions'][1], 'sameEvent', True)
    lines = [v['line'] for v in levels[0]['voices']]
    for kind, field in [('pairs', 'transfer'), ('triples', 'bassLine'), ('triples', 'passing'),
                        ('triples', 'neighbor'), ('pairs', 'repeated'), ('runs', 'direction')]:
        v, item = next((v, p) for v, line in enumerate(lines) for p in line[kind] if p.get(field))
        position = f'foreground {"SATB"[v]} {kind} {item["events"]} {[field]}'
        reason = {'transfer': 'foreground transfers', 'bassLine': 'foreground bass line'}.get(field, position)
        reject(reason, item, field, -item[field] if field == 'direction' else False)
    first_triple = next(p for line in lines for p in line['triples'] if not p['rest'])
    reject('foreground triad', first_triple, 'arpeggiation', True)


def controls(piece, result):
    projection_controls(piece, result)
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
