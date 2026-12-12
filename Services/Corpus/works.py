"""按原始行号建立四重奏和赋格的乐段、动机及声部对双向索引。"""
import argparse
import csv
import hashlib
import io
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, pairwise, product
from pathlib import Path

from audit_report import check
from kern import parse


ABC = {
    'measures': 'dd60e48b50f1ca190a4ff296fb7dfe3629b459d84051cbe9ff352bc3814b078f',
    'notes': '15aa6aee9ed0a86e19668cd24c198bd6ae2b8d440ac8e3cf3b4dcc14d2fb6e6d',
    'harmonies': 'b7c17c63df65c0f7d53bfe93db4a04ece2b9e858ec39defe42fbc64b4a832361'}
WTC = '182bfc7a05c759b4a327879a362672f9e4fb6b3128ba218ac5ea8d104c6e99ce'


def original(path, digest):
    raw = path.read_bytes()
    check(hashlib.sha256(raw).hexdigest() == digest, f'{path} digest')
    return raw.decode('utf-8-sig')


def table(root, name):
    path = root / name / f'n01op18-1_01.{name}.tsv'
    text = original(path, ABC[name])
    rows = list(csv.DictReader(io.StringIO(text), delimiter='\t', quoting=csv.QUOTE_NONE))
    for i, row in enumerate(rows, 2):
        row['line'] = i
        row['measure'] = int(row['mc'])
        row['t'] = Fraction(row['quarterbeats'])
    return rows


def index(events, spans):
    reverse = defaultdict(list)
    for i, row in enumerate(events):
        row['sections'] = [name for name, a, b in spans if a <= row['t'] < b]
        check(row['sections'], f"line {row['line']} uncovered")
        for name in row['sections']:
            reverse[name].append(i)
    for name, _, _ in spans:
        check(reverse[name] and all(name in events[i]['sections'] for i in reverse[name]), name)
    check({i for indices in reverse.values() for i in indices} == set(range(len(events))), 'partition')
    return reverse


def derivation(events, spans, meter):
    order = sorted(range(len(events)), key=lambda i: (events[i]['t'], i))
    leaves = []
    for i in order:
        r = events[i]
        roles = [role for role, start, end in spans if start <= r['t'] < end]
        check(roles, f'no leaf at {i}')
        if not leaves or leaves[-1]['roles'] != roles:
            leaves.append(dict(roles=roles, onset=r['t'], events=[]))
        r['leaf'] = len(leaves) - 1
        leaves[-1]['events'].append(i)
    check([i for leaf in leaves for i in leaf['events']] == order, 'surface order')
    def join(xs):
        if len(xs) == 1:
            return xs[0]
        pivot = len(xs) // 2
        return dict(children=[join(xs[:pivot]), join(xs[pivot:])])
    positions = defaultdict(set)
    for r in events:
        if r.get('midi') is None or r.get('tied') in (True, '-1', '0'):
            continue
        positions[r['t']].add(r.get('staff', r.get('track')))
    counts = Counter(len(tracks) for tracks in positions.values())
    profile = dict(meter=meter, attacksByStaffCount=counts, commonDownbeats=sum(t % 12 == 0 for t in positions),
                   offbeat=sum(t.denominator > 1 for t in positions), tempo=None)
    return join(leaves), profile


def mismatch(expected, actual):
    return next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                None if len(expected) == len(actual) else min(len(expected), len(actual)))


def silences(notes, end):
    occupied = []
    for note in notes:
        length = Fraction(note['duration_qb'])
        check(length >= 0 and 0 <= note['t'] <= end - length, f"note span {note['line']}")
        if length:
            occupied.append((note['t'], note['t'] + length))
    gaps = []
    cursor = 0
    for start, stop in sorted(occupied):
        if start > cursor:
            gaps.append((cursor, start))
        cursor = max(cursor, stop)
    if cursor < end:
        gaps.append((cursor, end))
    return gaps


def secondary(notes, harmony):
    gaps = silences(notes, 939)
    ends = [r for r in harmony if r['phraseend']]
    expected = [8, 20, 29, 55, 64, 68, 72, 84, 92, 114, 186, 191, 216, 225, 233, 245, 253, 262, 302, 313]
    check([r['measure'] for r in ends] == expected, 'phrase markers')
    check(len(gaps) == 15 and gaps[-1] == (938, 939), 'internal and terminal rests')
    check(ends[-1]['t'] == 937 and ends[-1]['localkey'] == 'I', 'final phrase marker')
    passages = []
    for mc, local, target, shift in [(55, 'v', 'V', 0), (216, 'i', 'I', 5)]:
        fill = mc * 3
        start = fill + 3
        boundary = next(r for r in ends if r['measure'] == mc)
        check(boundary['localkey'] == local, f'phrase ending {mc}')
        check(not any(a < start and fill < b for a, b in gaps), f'silent fill {mc + 1}')
        labels = [h for h in harmony if fill <= h['t'] <= start]
        check(any(r['t'] == fill and '@none' in r['label'] for r in labels), f'unlabelled fill {fill}')
        goal = next(r for r in labels if r['t'] == start)
        check(goal['localkey'] == target and goal['label'] == 'ii', f'secondary harmony at {start}')
        excerpt = sorted((n for n in notes if fill <= n['t'] < start + 3), key=lambda n: n['t'])
        check(all(int(n['staff']) == 1 for n in excerpt), f'other staves at {fill}')
        pattern = [(n['t'] - fill, Fraction(n['duration_qb']), int(n['midi'])) for n in excerpt]
        half = Fraction(1, 2)
        expectedNotes = [(t, d, 80 + shift) for t, d in zip((0, half, 1 + half, 2 + half),
                                                             (half, 1, 1, half), strict=True)]
        expectedNotes += [(3 + i * half, half, p + shift) for i, p in enumerate([81, 81, 77, 77, 74, 74])]
        check(pattern == expectedNotes, f'wrong event at {fill}, index {mismatch(expectedNotes, pattern)}')
        passages.append(dict(phraseLine=boundary['line'], fill=fill, start=start, key=goal['localkey'],
                             label=goal['label'], goalLine=goal['line'], lines=[r['line'] for r in excerpt],
                             notes=pattern))
    before, after = passages
    transposed = [(t, d, p + 5) for t, d, p in before['notes']]
    check(mismatch(transposed, after['notes']) is None, 'paired windows')
    wrongKey = [(t, d, p + (5 if t < 3 else 0)) for t, d, p in before['notes']]
    wrong = mismatch(transposed, wrongKey)
    check(wrong == 4, 'wrong secondary transposition')
    return dict(phrases=[dict(line=r['line'], onset=r['t'], measure=r['measure'], label=r['label'],
                              marker=r['phraseend'], localKey=r['localkey']) for r in ends],
                silences=gaps, passages=passages, firstMismatch=dict(index=wrong, at=after['start'],
                                                                  line=after['lines'][wrong]))


def closing_comparison(notes, earlier, later):
    def window(mc):
        rows = [(n['measure'] - mc, n['t'] - 3 * (mc - 1), int(n['staff']), Fraction(n['duration_qb']),
                 int(n['midi']), n['line']) for n in notes if mc <= n['measure'] < mc + 4]
        return sorted(rows)
    first, repeat = window(earlier), window(later)
    check(len(first) == len(repeat) == 55, f'closing window {earlier}')
    pairs = []
    for a, b in zip(first, repeat, strict=True):
        check(a[:4] == b[:4], f'closing rhythm or staff at {a[-1]} and {b[-1]}')
        pairs.append(dict(sourceLine=a[-1], returnLine=b[-1], semitones=b[4] - a[4]))
    offsets = Counter(p['semitones'] for p in pairs)
    expected = {5: 49, -7: 6} if earlier == 84 else {5: 39, -7: 15, 7: 1}
    check(offsets == expected, f'closing transposition {earlier}: {offsets}')
    return dict(first=earlier, repeat=later, pairs=pairs, offsets=offsets,
                firstPitchClassDifference=next((p for p in pairs if p['semitones'] % 12 != 5), None))


def sounding_at(notes, t, before):
    sounding = []
    for n in notes:
        start = n['t']
        stop = start + Fraction(n['duration_qb'])
        active = start < t <= stop if before else start <= t < stop
        if active:
            sounding.append((int(n['staff']), int(n['midi']), n['line']))
    return sorted(sounding)


def extremes(frame):
    if not frame:
        return None
    pitches = [p for _, p, _ in frame]
    return {part: dict(midi=value, staves=[s for s, p, _ in frame if p == value],
                       lines=[line for _, p, line in frame if p == value])
            for part, value in [('low', min(pitches)), ('high', max(pitches))]}


def pac_motion(bass, top):
    if bass is None or top is None:
        return None
    return bass == [7, 0] and top[0] in (11, 2) and top[1] == 0


def phrase_cadences(notes, harmony):
    tonic = {'I': 5, 'i': 5, 'V': 0, 'v': 0, 'bVI': 1}
    rows = []
    for previous, goal in pairwise(harmony):
        if not goal['phraseend']:
            continue
        key = tonic.get(goal['localkey'])
        before = sounding_at(notes, goal['t'], before=True)
        arrival = sounding_at(notes, goal['t'], before=False)
        outer = [extremes(before), extremes(arrival)]
        bass = top = pcs = complete = None
        if key is not None and all(outer):
            bass = [(side['low']['midi'] - key) % 12 for side in outer]
            top = [(side['high']['midi'] - key) % 12 for side in outer]
            pcs = {(p - key) % 12 for _, p, _ in arrival}
            complete = {0, 4} <= pcs <= {0, 4, 7}
        pac = pac_motion(bass, top)
        rows.append(dict(measure=goal['measure'], beat=goal['t'], key=goal['localkey'], tonic=key,
                         approachLine=previous['line'], goalLine=goal['line'], originalCadence=goal['cadence'],
                         labels=[previous['label'], goal['label']], before=before, arrival=arrival, outer=outer,
                         bass=bass, soprano=top, pitchClasses=sorted(pcs) if pcs else None,
                         pac=pac, majorWithThird=complete, accepted=pac and complete))
    check(len(rows) == 20 and not any(r['originalCadence'] for r in rows), 'phrase-end coverage')
    check([r['measure'] for r in rows if r['pac']] == [20, 29, 72, 84, 92, 245, 253, 262], 'outer voices')
    check([r['measure'] for r in rows if r['accepted']] == [20, 29, 84, 92, 245, 253, 262], 'third at arrival')
    return rows


def closing_sections(notes, harmony, phrases):
    controls = [(72, 104, 212, 213, [84, 72, 60, 79]), (84, 112, 246, 249, [72, 72, 64, 48]),
                (92, 125, 272, 273, [72, 64, 60, 48]), (233, 319, 695, 696, [89, 77, 65, 60]),
                (245, 328, 729, 732, [77, 65, 57, 53]), (253, 340, 755, 756, [65, 57, 53, 41])]
    cadences = []
    for mc, line, approach, t, expected in controls:
        dominant, goal = harmony[line - 3:line - 1]
        key, tonic = ('V', 0) if mc < 115 else ('I', 5)
        check((dominant['t'], dominant['label'], goal['t'], goal['measure'], goal['localkey']) ==
              (approach, 'V7', t, mc, key) and goal['phraseend'] and goal['numeral'] == 'I',
              f'cadence hypothesis at {mc}')
        row, = [r for r in phrases if r['goalLine'] == line]
        sounding = row['arrival']
        pitches = [p for _, p, _ in sounding]
        check([staff for staff, _, _ in sounding] == [1, 2, 3, 4] and pitches == expected,
              f'closing voicing at {mc}: {sounding}')
        pcs = row['pitchClasses']
        outer = min(pitches) % 12 == max(pitches) % 12 == tonic
        cadences.append(dict(row, events=[r[-1] for r in sounding], pitches=pitches, lowest=min(pitches),
                             outerTonic=outer, third=4 in pcs, fifth=7 in pcs))
    check([r['pac'] for r in cadences] == [True, True, True, False, True, True], 'closing outer voices')
    check([r['accepted'] for r in cadences] == [False, True, True, False, True, True], 'closing anchors')
    check(cadences[1]['outer'][1]['high']['lines'] == [1303, 1304], 'unison at beat 249')
    wrong = dict(beat=cadences[1]['beat'], lines=cadences[1]['outer'][0]['high']['lines'],
                 bass=cadences[1]['bass'], soprano=[7, 0])
    check(not pac_motion(wrong['bass'], wrong['soprano']), 'wrong approaching soprano')
    boundaries = [(249, 273), (732, 756)]
    disagreements = [[i for i, n in enumerate(notes) if a <= n['t'] < b] for a, b in boundaries]
    return dict(cadences=cadences, rejectedApproach=wrong, competingBoundaries=boundaries, disagreements=disagreements,
                windows=[closing_comparison(notes, a, b) for a, b in [(84, 245), (92, 253)]])


def quartet_attacks(notes):
    voices, pending = defaultdict(list), {}
    for n in sorted(notes, key=lambda r: (r['t'], r['line'])):
        staff, midi = int(n['staff']), int(n['midi'])
        key = (staff, n['voice'], midi)
        tie = n['tied']
        check(tie in ('', '1', '0', '-1'), f"tie code at {n['line']}")
        if tie in ('-1', '0'):
            attack = pending.pop(key, None)
            check(attack and attack['end'] == n['t'], f"orphan tie at {n['line']}")
        else:
            attack = dict(t=n['t'], measure=n['measure'], voice=n['voice'], midi=midi, lines=[])
            voices[staff].append(attack)
        attack['end'] = n['t'] + Fraction(n['duration_qb'])
        attack['lines'].append(n['line'])
        if tie in ('0', '1'):
            check(key not in pending, f"overlapping ties at {n['line']}")
            pending[key] = attack
    check(not pending, 'open quartet ties')
    return voices


def motif_class(pitches, seed):
    if pitches == seed:
        return 'transposition'
    if pitches[::2] == [0, 0, 0] and pitches[1] in (1, 2) and pitches[3] in (-1, -2):
        return 'neighbors'
    return 'rhythmOnly'


def motif_samples(voice, start, stop, offsets, durations):
    parts = defaultdict(lambda: defaultdict(list))
    for n in voice:
        if start <= n['t'] < stop:
            parts[n['voice']][n['t']].append(n)
    for attacks in parts.values():
        times = sorted(attacks)
        for i, t in enumerate(times):
            if [s - t for s in times[i:i + 5]] != offsets[:5]:
                continue
            options = [[n for n in attacks[s] if n['end'] - s == d and n['end'] <= stop]
                       for s, d in zip(times[i:i + 5], durations[:5], strict=True)]
            for five in product(*options):
                following = attacks[times[i+5]] if i+5 < len(times) else []
                yield five, following


def motif_hits(voices, harmony, seed, offsets, pitches, durations, start, stop):
    hits = []
    for staff, voice in voices.items():
        for five, following in motif_samples(voice, start, stop, offsets, durations):
            first = five[0]
            intervals = [n['midi'] - first['midi'] for n in five]
            kind = motif_class(intervals, pitches[:5])
            retained = (0, 2, 4) if kind != 'rhythmOnly' else range(5)
            labels = [next(h for h in reversed(harmony) if h['t'] <= n['t']) for n in five]
            difference = mismatch(pitches[:5], intervals)
            changed = None if difference is None else dict(index=difference, lines=five[difference]['lines'],
                                                           expected=pitches[difference], actual=intervals[difference])
            sixth = [n for n in following if n['t'] == first['t'] + offsets[5] and n['end'] <= stop]
            full = [n for n in sixth if kind == 'transposition' and n['midi'] - first['midi'] == pitches[5]]
            hits.append(dict(measure=first['measure'], staff=staff, voice=first['voice'], t=first['t'],
                             lines=[n['lines'] for n in five], harmonyLines=[h['line'] for h in labels],
                             keys=[h['localkey'] for h in labels], labels=[h['label'] for h in labels],
                             retained=[line for i in retained for line in five[i]['lines']],
                             removed=[line for i in (1, 3) if i not in retained for line in five[i]['lines']],
                             shift=first['midi'] - seed[0]['midi'], offsets=offsets[:5], pitches=intervals,
                             durations=durations[:5], firstDifference=changed, kind=kind,
                             fiveExact=kind == 'transposition', sixOnsets=bool(sixth), following=following,
                             sixTransposed=bool(full), strict=any(n['end'] - n['t'] == durations[5] for n in full)))
    return sorted(hits, key=lambda r: (r['t'], r['staff']))


def development(notes, harmony):
    start, stop = 342, 498
    voices = quartet_attacks(notes)
    seed = voices[1][:6]
    offsets = [n['t'] - seed[0]['t'] for n in seed]
    pitches = [n['midi'] - seed[0]['midi'] for n in seed]
    durations = [n['end'] - n['t'] for n in seed]
    check(pitches == [0, 2, 0, -1, 0, -5] and seed[0]['lines'] == [4, 8], 'tied opening motif')
    check([4*t for t in offsets[:5]] == [0, 6, 7, 8, 10] and
          [4*d for d in durations[:5]] == [6, 1, 1, 2, 2], 'opening five-note rhythm')
    changes = []
    for h in harmony:
        if start <= h['t'] < stop and (not changes or h['localkey'] != changes[-1]['key']):
            changes.append(dict(t=h['t'], key=h['localkey'], line=h['line']))
    check([(r['t'], r['key']) for r in changes] == [(342, 'III'), (354, 'IV'), (378, 'vi'),
          (405, 'ii'), (423, 'v'), (438, 'i'), (444, 'iv'), (474, 'i')], 'development keys')
    hits = motif_hits(voices, harmony, seed, offsets, pitches, durations, start, stop)
    later = motif_hits(voices, harmony, seed, offsets, pitches, durations, stop, 534)
    check(not later, 'motif after return to tonic')
    classes = ('transposition', 'neighbors', 'rhythmOnly')
    by_staff = {s: {k: sum(h['staff'] == s and h['kind'] == k for h in hits) for k in classes}
                for s in range(1, 5)}
    check([tuple(row.values()) for row in by_staff.values()] == [(9, 2, 3), (9, 2, 2), (5, 0, 2), (5, 0, 2)],
          f'five-note classification {by_staff}')
    changed = next(h for h in hits if not h['fiveExact'])
    check(changed['t'] == 396 and changed['firstDifference'] ==
          dict(index=1, lines=[2033], expected=2, actual=3), 'first development variation')
    wrong = [0, 2, 1, -1, 0]
    check(motif_class(wrong, pitches[:5]) == 'rhythmOnly', 'broken neighbor return')
    counts = {k: sum(r[k] for r in hits) for k in ('fiveExact', 'sixOnsets', 'sixTransposed', 'strict')}
    counts.update(rhythm=len(hits), notes=sum(start <= n['t'] < stop for n in notes),
                  attacks=sum(start <= n['t'] < stop for voice in voices.values() for n in voice))
    check(counts == dict(rhythm=41, notes=782, attacks=753, fiveExact=28, sixOnsets=39,
                         sixTransposed=6, strict=0), f'development counts {counts}')
    counts['classes'] = Counter(r['kind'] for r in hits)
    transposed = [r for r in hits if r['sixTransposed']]
    check([(r['t'], r['staff']) for r in transposed] ==
          [(354, 3), (354, 4), (453, 1), (462, 2), (474, 1), (486, 2)], 'development returns')
    ends = [n['end'] - n['t'] for r in transposed for n in r['following']
            if n['midi'] == seed[-1]['midi'] + r['shift']]
    check(durations[-1] == 1 and ends == [3, 3] + [Fraction(3, 2)] * 4, 'lengthened final notes')
    return dict(start=start, stop=stop, seed=seed, keys=changes, hits=hits, counts=counts, byStaff=by_staff,
                rejectedNeighbor=wrong, comparison=dict(start=stop, stop=534, hits=later))


def quartet(root):
    measures, notes, harmony = [table(root, name) for name in ABC]
    check([len(measures), len(notes), len(harmony)] == [313, 4722, 405], 'ABC rows')
    check(all(m['t'] == 3 * i and Fraction(m['duration_qb']) == 3 for i, m in enumerate(measures)),
          'written order')
    check(measures[113]['repeats'] == 'end', 'repeat at 114')
    for event in notes:
        check((event['measure'] - 1) * 3 <= event['t'] < event['measure'] * 3, f"note {event['line']}")
    evidence = secondary(notes, harmony)
    cadences = phrase_cadences(notes, harmony)
    middle = development(notes, harmony)
    closing = closing_sections(notes, harmony, cadences)
    blocks = [('opening motif', 0, 6), ('continuation unresolved', 6, 117),
              ('transition?', 117, Fraction(327, 2)), ('transition ending', Fraction(327, 2), 165),
              ('violin fill', 165, 168), ('secondary?', 168, 249), ('closing?', 249, 342),
              ('closing reaffirmation', 273, 342), ('development?', 342, 498),
              ('tonic return?', 498, 534), ('octave return', 534, 552),
              ('transition return?', 552, Fraction(1291, 2)), ('transition ending return', Fraction(1291, 2), 648),
              ('violin fill return', 648, 651), ('secondary return?', 651, 732), ('closing return?', 732, 937),
              ('closing reaffirmation return', 756, 937), ('final tonic', 937, 939)]
    forms = [('exposition?', 0, 342), ('middle?', 342, 498), ('return?', 498, 939)]
    sections = index(notes, [*forms, *blocks])
    annotated = index(harmony, forms)
    first = [r for r in notes if int(r['staff']) == 1]
    first.sort(key=lambda r: (r['t'], r['line']))
    target = [(Fraction(t), p) for t, p in [('0', 0), ('1', 0), ('3/2', 2),
                                             ('7/4', 0), ('2', -1), ('5/2', 0)]]
    returns = []
    for i, start in enumerate(first):
        sample = first[i:i + len(target)]
        relative = [(r['t'] - start['t'], int(r['midi']) - int(start['midi'])) for r in sample]
        if relative == target:
            returns.append(dict(measure=start['measure'], onset=start['t'], shift=int(start['midi']) - 65,
                                lines=[r['line'] for r in sample], ties=[r['tied'] for r in sample]))
    check({1, 3, 183} <= {r['measure'] for r in returns}, 'octave return of the opening')
    a = first[:7]
    b = [r for r in first if r['t'] >= 534][:6]
    check(a[0]['tied'] == '1' and a[1]['tied'] == '-1' and a[0]['midi'] == a[1]['midi'], 'opening tie')
    for j, (x, y) in enumerate(zip([a[0], *a[2:]], b, strict=True)):
        length = Fraction(x['duration']) + (Fraction(a[1]['duration']) if not j else 0)
        check(int(y['midi']) == int(x['midi']) + 12 and y['t'] == x['t'] + 534 and
              Fraction(y['duration']) == length, f'measure 179 motif at {j}')
    returns.append(dict(measure=179, onset=534, shift=12, lines=[r['line'] for r in b],
                        tiedSource=[r['line'] for r in a]))
    reductions = []
    for motif in ([a[0], *a[2:]], b):
        kept = [motif[i]['line'] for i in (0, 2, 4, 5)]
        ornaments = []
        for i in (1, 3):
            previous, ornament, following = motif[i - 1:i + 2]
            step = int(ornament['midi']) - int(previous['midi'])
            check(previous['midi'] == following['midi'] and step in (-1, 2), 'neighbor motion')
            label = max((h for h in harmony if h['t'] <= ornament['t']), key=lambda h: h['t'])
            ornaments.append(dict(line=ornament['line'], step=step, left=previous['line'],
                                  right=following['line'], harmonyLine=label['line'], key=label['localkey']))
        reductions.append(dict(retained=kept, neighbors=ornaments))
    anchors = [(r['t'], r['localkey']) for r in harmony if r['t'] in (Fraction('163.5'), Fraction('645.5'))]
    signature = [(Fraction('163.5'), 'V'), (Fraction('645.5'), 'I')]
    check(all(r in anchors for r in signature), f'key at parallel breaks {anchors}')
    check(mismatch(signature, [signature[0], (signature[1][0], 'V')]) == 1, 'wrong return key')
    check(mismatch(target, [(Fraction(1, 4), 0), *target[1:]]) == 0, 'wrong entry')
    tree, profile = derivation(notes, [*forms, *blocks], 3)
    variants = [i for i, n in enumerate(notes) if 498 <= n['t'] < 534]
    check(variants and all('return?' in notes[i]['sections'] for i in variants), 'boundary disagreement')
    return dict(tree=tree, texture=profile, competingReturn=dict(key=498, motif=534, disagreement=variants),
                events=notes, harmony=harmony, measures=measures, sections=sections, labels=annotated,
                motifs=returns, spans=blocks, secondary=evidence, closing=closing, reductions=reductions,
                phraseCadences=cadences, development=middle,
                summary=dict(events=len(notes), harmonies=len(harmony), measures=len(measures),
                             outerPAC=[r['measure'] for r in cadences if r['pac']],
                             withThird=[r['measure'] for r in cadences if r['accepted']], development=middle['counts'],
                             closingDisagreements=[len(xs) for xs in closing['disagreements']],
                             changedNote=closing['windows'][1]['firstPitchClassDifference'],
                             motifs=len(returns), cadences=sum(bool(r['cadence']) for r in harmony),
                             phrases=len(evidence['phrases']), silences=len(evidence['silences']),
                             firstMismatch=evidence['firstMismatch']))


def exchanges(events):
    active = defaultdict(list)
    attacks = defaultdict(list)
    for n in events:
        attacks[n['t']].append(n)
    outcomes = defaultdict(Counter)
    failures = {}
    for t, onset in sorted(attacks.items()):
        for v in range(4):
            active[v] = [x for x in active[v] if x['t'] + x['d'] > t]
        for n in onset:
            if n['pitch']:
                active[n['track']].append(n)
        for low, high in combinations(range(4), 2):
            for a in active[low]:
                for b in active[high]:
                    def degree(x):
                        return x['pitch']['octave'] * 7 + 'CDEFGAB'.index(x['pitch']['letter'])
                    distance = degree(b) - degree(a)
                    for span in (8, 10, 12):
                        inverted = span - 1 - distance
                        key = f'{low+1}/{high+1}@{span}'
                        ok = (0 <= distance < span and distance % 7 in (0, 2, 4, 5) and
                              inverted % 7 in (0, 2, 4, 5))
                        outcomes[key]['tested'] += 1
                        outcomes[key]['genericConsonant'] += int(ok)
                        if not ok:
                            failures.setdefault(key, [a['line'], b['line'], t, distance, inverted])
    check(len(outcomes) == 18, 'all six pairs at three spans')
    return dict(counts=outcomes, firstFailure=failures)


def parallels(boundaries, frames, lo, hi, size):
    counts = Counter(missingOrDivided=0, outOfRange=0, bothClear=0, created=0, removed=0, retained=0)
    first = {}
    for j, (a, b) in enumerate(pairwise(frames)):
        if any(len(frame[v]) != 1 for frame in (a, b) for v in (lo, hi)):
            counts['missingOrDivided'] += 1
            continue
        x, y, u, v = a[lo][0], a[hi][0], b[lo][0], b[hi][0]
        d, e = y['midi'] - x['midi'], v['midi'] - u['midi']
        if not (0 <= d <= size and 0 <= e <= size):
            counts['outOfRange'] += 1
            continue
        similar = (u['midi'] - x['midi']) * (v['midi'] - y['midi']) > 0
        before = similar and d % 12 == e % 12 and d % 12 in (0, 7)
        after = similar and (size - d) % 12 == (size - e) % 12 and (size - d) % 12 in (0, 7)
        kind = {(False, False): 'bothClear', (True, False): 'removed',
                (True, True): 'retained', (False, True): 'created'}[before, after]
        counts[kind] += 1
        if kind != 'bothClear' and kind not in first:
            first[kind] = dict(t=boundaries[j:j + 2], original=[d, e], inverted=[size - d, size - e],
                               origins=[[n['line'], n['column'], n['event']] for n in (x, y, u, v)])
    check(sum(counts.values()) == len(boundaries) - 1, 'transition coverage')
    return dict(counts=counts, first=first)


def fugue_frames(events):
    boundaries = sorted({e['t'] for e in events} | {e['t'] + e['d'] for e in events})
    frames = [{v: [e for e in events if e['track'] == v and e['pitch'] and e['t'] <= t < e['t'] + e['d']]
               for v in range(4)} for t in boundaries]
    return boundaries, frames


def dissonance_status(boundaries, frames, j, lo, hi):
    context = frames[j-1:j+2] if j else []
    if len(context) != 3 or any(len(f[v]) != 1 for f in context for v in (lo, hi)):
        return 'missingOrDivided'

    def motion(v):
        a, b, c = [f[v][0]['midi'] for f in context]
        return a == b == c, (b - a) * (c - b) > 0 and max(abs(b-a), abs(c-b)) <= 2

    left, right = motion(lo), motion(hi)
    passed = (left[0] and right[1]) or (right[0] and left[1])
    return 'treated' if boundaries[j].denominator > 1 and passed else 'untreated'


def semitone_tests(events):
    boundaries, frames = fugue_frames(events)
    outcomes = {}
    for lo, hi in combinations(range(4), 2):
        for size in (12, 16, 19):
            counts, failures = Counter(), {}
            for j, frame in enumerate(frames):
                if not frame[lo] or not frame[hi]:
                    continue
                for x in frame[lo]:
                    for y in frame[hi]:
                        d = y['midi'] - x['midi']
                        counts['tested'] += 1
                        reason = 'consonant'
                        if not 0 <= d <= size:
                            reason = 'range'
                        elif {d % 12, (size - d) % 12} & {1, 2, 5, 6, 10, 11}:
                            reason = dissonance_status(boundaries, frames, j, lo, hi)
                        counts[reason] += 1
                        if reason not in ('consonant', 'treated'):
                            failures.setdefault(reason, [boundaries[j], x['line'], y['line'], d, size - d])
            transitions = parallels(boundaries[:-1], frames[:-1], lo, hi, size)
            outcomes[f'{lo+1}/{hi+1}@{size}'] = dict(counts=counts, first=failures, transitions=transitions)
    return outcomes


def pair_profile(boundaries, frames, lo, hi, size):
    counts, first = Counter(), {}
    for j, frame in enumerate(frames[:-1]):
        if not frame[lo] or not frame[hi]:
            counts['silent'] += 1
            continue
        if max(len(frame[lo]), len(frame[hi])) > 1:
            counts['divided'] += 1
            if 'divided' not in first:
                first['divided'] = dict(t=boundaries[j], origins=[
                    [n['track'] + 1, n['line'], n['column'], n['event']]
                    for k in (lo, hi) for n in frame[k]])
        else:
            counts['single'] += 1
        counts['sounding'] += 1
        for x in frame[lo]:
            for y in frame[hi]:
                d = y['midi'] - x['midi']
                counts['tested'] += 1
                if d < 0:
                    reason = 'crossing'
                elif d > size:
                    reason = 'wide'
                elif d % 12 in (1, 2, 5, 6, 10, 11):
                    reason = dissonance_status(boundaries, frames, j, lo, hi)
                else:
                    reason = 'consonant'
                counts[reason] += 1
                if reason not in first:
                    first[reason] = dict(t=boundaries[j], interval=d, pitches=[x['midi'], y['midi']],
                                         origins=[[n['track'] + 1, n['line'], n['column'], n['event']]
                                                  for n in (x, y)])
    check(counts['single'] + counts['divided'] == counts['sounding'], 'divided frame coverage')
    check(counts['silent'] + counts['sounding'] == len(boundaries) - 1, 'sounding frame coverage')
    check(counts['tested'] == sum(counts[k] for k in ('crossing', 'wide', 'consonant', 'treated',
                                                       'untreated', 'missingOrDivided')), 'interval coverage')
    return dict(counts=counts, first=first)


def parallel_motion(a, b, lo, hi):
    if any(len(f[v]) != 1 for f in (a, b) for v in (lo, hi)):
        return None
    x, y, u, v = [f[k][0]['midi'] for f in (a, b) for k in (lo, hi)]
    return (u - x) * (v - y) > 0 and (y - x) % 12 == (v - u) % 12 and (y - x) % 12 in (0, 7)


def exchange_transitions(boundaries, original, changed, lo, hi):
    counts, first, excluded = Counter(), {}, Counter()
    for j in range(len(boundaries) - 2):
        before = parallel_motion(original[j], original[j + 1], lo, hi)
        after = parallel_motion(changed[j], changed[j + 1], lo, hi)
        if None in (before, after):
            kind = 'missingOrDivided'
            silent = any(not frame[k] for frames in (original, changed)
                         for frame in frames[j:j + 2] for k in (lo, hi))
            excluded['silent' if silent else 'divided'] += 1
        else:
            kind = {(False, False): 'bothClear', (True, False): 'removed',
                    (True, True): 'retained', (False, True): 'created'}[before, after]
        counts[kind] += 1
        if kind in ('created', 'retained', 'removed') and kind not in first:
            def trace(frames):
                return [[n['track'] + 1, n['line'], n['column'], n['event'], n['midi']]
                        for f in frames[j:j + 2] for k in (lo, hi) for n in f[k]]
            first[kind] = dict(t=boundaries[j:j + 2], before=trace(original), after=trace(changed))
    check(sum(counts.values()) == len(boundaries) - 2, 'four-part transition coverage')
    check(sum(excluded.values()) == counts['missingOrDivided'], 'exclusion coverage')
    return dict(counts=counts, first=first, excluded=excluded)


def swap_frame(frame, lo, hi, size):
    shifted = [dict(n, midi=n['midi'] + size) for n in frame[lo]]
    return {**frame, lo: frame[hi], hi: shifted}


def crossing_example():
    pitches = [60, 64, 67, 76]
    frame = {k: [dict(track=k, midi=p, line=None, column=None, event=None)] for k, p in enumerate(pitches)}
    swapped = swap_frame(frame, 0, 1, 16)
    result = [swapped[k][0]['midi'] for k in range(4)]
    check(result == [64, 76, 67, 76], 'tenth exchange')
    for state in (frame, swapped):
        pair = pair_profile([0, 1], [state, {}], 0, 1, 16)
        check(pair['counts']['consonant'] == 1, 'legal selected pair')
    conflict = pair_profile([0, 1], [swapped, {}], 1, 2, 16)
    check(conflict['counts']['crossing'] == 1, 'crossing with an unchanged voice')
    return dict(original=pitches, exchanged=result, pair=[1, 2], crossing=[2, 3])


def single_voice_profile(boundaries, frames, lo, hi):
    counts = Counter(silent=0, divided=0, crossing=0, consonant=0, missingOrDivided=0, treated=0, untreated=0)
    first = {}
    previous = False
    transitions = parallels_found = 0
    for j, frame in enumerate(frames[:-1]):
        low, high = frame[lo], frame[hi]
        if not low or not high:
            reason = 'silent'
        elif len(low) != 1 or len(high) != 1:
            reason = 'divided'
        else:
            d = high[0]['midi'] - low[0]['midi']
            if d < 0:
                reason = 'crossing'
            elif d % 12 in (1, 2, 5, 6, 10, 11):
                reason = dissonance_status(boundaries, frames, j, lo, hi)
            else:
                reason = 'consonant'
        counts[reason] += 1
        if reason not in first:
            first[reason] = dict(t=boundaries[j], origins=[
                [n['track'] + 1, n['line'], n['column'], n['event'], n['midi']] for n in low + high])
        eligible = reason not in ('silent', 'divided', 'crossing')
        if eligible and previous:
            transitions += 1
            if parallel_motion(frames[j - 1], frame, lo, hi):
                parallels_found += 1
                if 'parallel' not in first:
                    first['parallel'] = dict(t=boundaries[j-1:j+1], origins=[
                        [n['track'] + 1, n['line'], n['column'], n['event'], n['midi']]
                        for f in frames[j-1:j+1] for k in (lo, hi) for n in f[k]])
        previous = eligible
    check(sum(counts.values()) == len(boundaries) - 1, 'single-voice classification')
    return dict(counts=counts, first=first, transitions=transitions, parallels=parallels_found)


def four_part_exchanges(events):
    boundaries, original = fugue_frames(events)
    pairs = list(combinations(range(4), 2))
    versions = {}
    for size in (12, 16, 19):
        baseline = {(i, j): pair_profile(boundaries, original, i, j, size) for i, j in pairs}
        for lo, hi in pairs:
            changed = [swap_frame(frame, lo, hi, size) for frame in original]
            profiles = {}
            for i, j in pairs:
                affected = len({lo, hi} & {i, j})
                result = pair_profile(boundaries, changed, i, j, size)
                if not affected:
                    check(result == baseline[i, j], 'unaffected pair')
                result['singleVoices'] = single_voice_profile(boundaries, changed, i, j)
                result['transitions'] = exchange_transitions(boundaries, original, changed, i, j)
                result['involved'] = affected
                result['original'] = baseline[i, j]['counts']
                profiles[f'{i+1}/{j+1}'] = result
            versions[f'{lo+1}/{hi+1}@{size}'] = profiles
    check(len(versions) == 18 and sum(map(len, versions.values())) == 108, 'four-part coverage')
    totals = {}
    for size in (12, 16, 19):
        results = [p for name, version in versions.items() if name.endswith(f'@{size}') for p in version.values()]
        vertical = sum((p['counts'] for p in results), Counter())
        transitions = sum((p['transitions']['counts'] for p in results), Counter())
        others = sum(p['transitions']['counts']['created'] for p in results if p['involved'] == 1)
        check(vertical['tested'] == 10116 and transitions['missingOrDivided'] == 5964,
              f'four-part denominators at {size}')
        positions = sum((p['singleVoices']['counts'] for p in results), Counter())
        parallel = sum(p['singleVoices']['parallels'] for p in results)
        selected = sum(p['singleVoices']['parallels'] for p in results if p['involved'] == 2)
        check((sum(positions.values()), positions['silent'], positions['divided']) == (14364, 4392, 144),
              f'single-voice frame counts at {size}: {positions}')
        check((positions['crossing'], parallel, selected) ==
              {12: (2263, 3, 2), 16: (2053, 29, 8), 19: (2009, 3, 0)}[size],
              f'single-voice counts at {size}: {positions}, {parallel}, {selected}')
        single = dict(counts=positions, transitions=sum(p['singleVoices']['transitions'] for p in results),
                      parallels=parallel, selected=selected, otherPairs=parallel - selected)
        totals[size] = dict(tested=vertical['tested'], crossings=vertical['crossing'], singleVoices=single,
                            silent=vertical['silent'], divided=vertical['divided'], treated=vertical['treated'],
                            untreated=vertical['untreated'], unknown=vertical['missingOrDivided'], wide=vertical['wide'],
                            transitions=sum(transitions.values()), excluded=transitions['missingOrDivided'],
                            created=transitions['created'], otherPairs=others)
    check([(r['crossings'], r['created'], r['otherPairs']) for r in totals.values()] ==
          [(2349, 11, 7), (2132, 34, 23), (2103, 9, 9)], 'four-part exchange counts')
    return dict(versions=versions, totals=totals, frames=len(boundaries) - 1, counterexample=crossing_example())


def sustained(event, events):
    end = event['t'] + event['d']
    lines = [event['line']]
    while event['continues']:
        following = [n for n in events if n['t'] == end and n['track'] == event['track'] and
                     n['tied'] and n['pitch'] == event['pitch']]
        check(len(following) == 1, f"tie at {event['line']}")
        event, = following
        end += event['d']
        lines.append(event['line'])
    return end, lines


def answer_types(seed, reply, events):
    def degree(n):
        return 7 * n['pitch']['octave'] + 'CDEFGAB'.index(n['pitch']['letter'])
    actual = [(degree(y) - degree(x), y['midi'] - x['midi']) for x, y in zip(seed, reply, strict=True)]
    real = [(4, 7)] * len(seed)
    tonal = [(3, 5) if x['midi'] % 12 == 7 else (4, 7) for x in seed]
    lengths = [[sustained(n, events)[0] - n['t'] for n in theme] for theme in (seed, reply)]
    register = (actual[0][1] - 7) // 12
    transposed = [(steps - 7 * register, change - 12 * register) for steps, change in actual]
    return dict(intervals=actual, firstRealMismatch=mismatch(real, actual),
                firstTonalMismatch=mismatch(tonal, actual), firstDurationMismatch=mismatch(*lengths),
                register=register if actual[0][1] % 12 == 7 else None,
                realAfterOctaveShift=mismatch(real, transposed), tonalAfterOctaveShift=mismatch(tonal, transposed))


def held_across(line, events, t):
    held = []
    for note in line:
        if note['t'] >= t:
            break
        end, sources = sustained(note, events)
        if t < end:
            held.append(dict(track=note['track'] + 1, event=note['event'], t=note['t'], end=end,
                             midi=note['midi'], lines=sources, column=note['column']))
    return held


def recurrence(rows, field):
    groups = defaultdict(list)
    for row in rows:
        pattern = tuple(row[field])
        if len(pattern) >= 3:
            groups[pattern].append([row['entry'], row['track']])
    pairs = [pair for windows in groups.values() for pair in combinations(windows, 2)]
    return dict(windows=sum(map(len, groups.values())), distinct=len(groups), pairs=pairs)


def countersubjects(entries, lines, events):
    rows = []
    for i, entry in enumerate(entries):
        for v, line in enumerate(lines, 1):
            if v == entry['track']:
                continue
            notes = [n for n in line if entry['onset'] <= n['t'] < entry['end']]
            durations = [sustained(n, events) for n in notes]
            signature = [(n['t'] - entry['onset'], n['midi'] - notes[0]['midi'], end - n['t'])
                         for n, (end, _) in zip(notes, durations, strict=True)]
            overlaps = [j for j, other in enumerate(entries) if other['track'] == v and
                        other['onset'] < entry['end'] and entry['onset'] < other['end']]
            covered = {event for j in overlaps for event in entries[j]['events']}
            residual = [s for s, n in zip(signature, notes, strict=True) if n['event'] not in covered]
            remaining = [(t, pitch - residual[0][1], d) for t, pitch, d in residual]
            rows.append(dict(entry=i, track=v, lines=[n['line'] for n in notes], signature=signature,
                             heldIn=held_across(line, events, entry['onset']),
                             heldOut=held_across(line, events, entry['end']),
                             subjectEvents=[n['event'] for n in notes if n['event'] in covered],
                             remaining=remaining, overlaps=overlaps, events=[n['event'] for n in notes],
                             tiedLines=[source for _, source in durations],
                             firstPitch=notes[0]['midi'] if notes else None))
    reference = next(r for r in rows if r['entry'] == 1 and r['track'] == 3)
    check(len(reference['signature']) >= 3, 'answer accompaniment')
    groups = defaultdict(list)
    for r in rows:
        r['firstDifference'] = mismatch(reference['signature'], r['signature'])
        groups[tuple(r['signature'])].append(r)
    empty = [[r['entry'], r['track']] for r in groups.pop((), [])]
    repeated = []
    for pattern, copies in groups.items():
        if len(copies) < 2:
            continue
        repeated.append(dict(length=len(pattern), windows=[[r['entry'], r['track']] for r in copies],
                             shifts=[r['firstPitch'] - copies[0]['firstPitch'] for r in copies],
                             overlaps=[r['overlaps'] for r in copies],
                             covered=[len(r['subjectEvents']) for r in copies]))
    check(len(empty) == 14 and len(groups) == 41, 'nonempty accompaniment classes')
    check([(r['length'], r['windows']) for r in repeated] == [
        (9, [[4, 2], [7, 3], [10, 2]]), (12, [[5, 4], [8, 1], [11, 3], [14, 4]])], 'recurrences')
    check([r['overlaps'] for r in repeated] == [[[5], [8], [11]], [[4], [7], [10], [13]]],
          'recurrences overlapping subject entries')
    check([r['covered'] for r in repeated] == [[9] * 3, [8] * 4], 'overlapping subject attacks')
    short = [[r['entry'], r['track']] for r in rows if 0 < len(r['signature']) < 3]
    check(short == [[10, 1]] and any(len(r['signature']) == 2 for r in rows), 'short accompaniment')
    held = dict(left=sum(bool(r['heldIn']) for r in rows), right=sum(bool(r['heldOut']) for r in rows),
                withoutAttacks=sum(bool(r['heldIn']) and not r['signature'] for r in rows))
    check(held == dict(left=16, right=39, withoutAttacks=5), 'held accompaniment')
    full = recurrence(rows, 'signature')
    independent = recurrence([r for r in rows if not r['overlaps']], 'signature')
    trimmed = recurrence(rows, 'remaining')
    check([(r['windows'], r['distinct'], len(r['pairs'])) for r in (full, independent, trimmed)] ==
          [(45, 40, 9), (28, 28, 0), (37, 34, 6)], 'accompaniment recurrence')
    return dict(reference=reference['lines'], comparisons=rows, empty=empty, short=short, held=held,
                distinct=len(groups), full=full, withoutOverlap=independent, withoutSubjectNotes=trimmed,
                repeated=repeated, matches=[[r['entry'], r['track']] for r in rows if r['firstDifference'] is None])


def entry_roles(entries):
    seen, groups = set(), defaultdict(list)
    for i, row in enumerate(entries):
        comparison = row['comparison']
        row['firstInTrack'] = row['track'] not in seen
        seen.add(row['track'])
        exact = comparison['firstDurationMismatch'] is None
        if i == 0:
            role = 'subject'
        elif exact and comparison['realAfterOctaveShift'] is None:
            role = 'realAnswer'
        elif exact and comparison['tonalAfterOctaveShift'] is None:
            role = 'tonalAnswer'
        elif exact and row['kind'] == 'exact' and row['root'] == entries[0]['root']:
            role = 'tonicReturn'
        else:
            role = 'transposedOrVaried'
        row['role'] = role
        groups[role].append(i)
    check(1 in groups['realAnswer'], 'first answer after octave normalization')
    return {k: groups[k] for k in ('subject', 'realAnswer', 'tonalAnswer', 'tonicReturn', 'transposedOrVaried')}


def interludes(spans, seed, lines, events, entries):
    def fragment(notes):
        return [(n['t'] - notes[0]['t'], n['midi'] - notes[0]['midi'],
                 sustained(n, events)[0] - n['t']) for n in notes]
    patterns = defaultdict(list)
    for i in range(len(seed) - 2):
        patterns[tuple(fragment(seed[i:i + 3]))].append(i)
    rows = []
    for name, start, stop in spans:
        if not name.startswith('unresolved'):
            continue
        matches, attacks = [], []
        for v, line in enumerate(lines, 1):
            notes = [n for n in line if start <= n['t'] < stop]
            attacks.extend((v, n['event']) for n in notes)
            for j in range(len(notes) - 2):
                sample = notes[j:j + 3]
                motif = tuple(fragment(sample))
                if motif not in patterns or sustained(sample[-1], events)[0] > stop:
                    continue
                matches.append(dict(track=v, onset=sample[0]['t'], seedIndices=patterns[motif],
                                    events=[n['event'] for n in sample], lines=[n['line'] for n in sample]))
        kind = 'edge' if start == 0 or stop == 108 else 'interludeCandidate'
        previous = [i for i, e in enumerate(entries) if e['end'] == start]
        following = [i for i, e in enumerate(entries) if e['onset'] == stop]
        check((start == 0 or previous) and (stop == 108 or following), f'interlude bounds {name}')
        sources = [[n['track'] + 1, n['event'], n['line'], n['column']] for n in events
                   if n['t'] < stop and start < n['t'] + n['d']]
        rows.append(dict(section=name, start=start, stop=stop, kind=kind, attacks=attacks,
                         previous=previous, following=following, sources=sources,
                         heldIn=[n for line in lines for n in held_across(line, events, start)],
                         heldOut=[n for line in lines for n in held_across(line, events, stop)],
                         subjectFragments=matches))
    check(Counter(r['kind'] for r in rows) == {'edge': 2, 'interludeCandidate': 12}, 'interlude coverage')
    check(sum(len(r['attacks']) for r in rows) == sum(1 for line in lines for n in line
          if not any(a <= n['t'] < b for name, a, b in spans if name.startswith('entry-'))),
          'uncovered attacks')
    return rows


def fugue(root):
    text = original(root / 'kern/wtc1f01.krn', WTC)
    events, bars, meta = parse(text)
    check(meta['tracks'] == 4 and max(e['t'] + e['d'] for e in events) == 108, 'WTC length')
    check(all(t == 4 * (m - 1) for m, (_, t) in bars.items() if 1 <= m <= 27), 'bar starts')
    lines = [[e for e in events if e['track'] == v and e['pitch'] and not e['tied']] for v in range(4)]
    seed = lines[2][:10]
    check([r['midi'] % 12 for r in seed] == [0, 2, 4, 5, 7, 5, 4, 9, 2, 7], 'subject')
    def signature(xs):
        return [(x['t'] - xs[0]['t'], x['midi'] - xs[0]['midi']) for x in xs]
    subject = signature(seed)
    entries = []
    for v, line in enumerate(lines):
        for i in range(len(line) - len(seed) + 1):
            xs = line[i:i + len(seed)]
            sig = signature(xs)
            if [p[0] for p in sig] != [p[0] for p in subject]:
                continue
            diffs = [b[1] - a[1] for a, b in zip(subject, sig, strict=True)]
            if sum(d != 0 for d in diffs) > 2 or max(map(abs, diffs)) > 2:
                continue
            end, tied = sustained(xs[-1], events)
            entries.append(dict(track=v + 1, onset=xs[0]['t'], end=end, tail=tied,
                                comparison=answer_types(seed, xs, events),
                                root=xs[0]['midi'] % 12, lines=[x['line'] for x in xs],
                                events=[x['event'] for x in xs],
                                kind='exact' if not any(diffs) else 'modified', differences=diffs))
    entries.sort(key=lambda x: x['onset'])
    check(len(entries) >= 2, 'missing answer')
    initial = [(x['track'], x['onset'], x['root']) for x in entries[:2]]
    check(initial == [(3, Fraction(1, 2), 0), (4, Fraction(13, 2), 7)], f'first answer {initial}')
    check(mismatch(initial, [initial[0], (4, Fraction(13, 2), 6)]) == 1, 'answer interval')
    check(mismatch(initial, [initial[0], (4, 6, 7)]) == 1, 'answer entry')
    spans, cursor, overlaps = [], 0, []
    for i, entry in enumerate(entries):
        a, b = entry['onset'], entry['end']
        if cursor < a:
            spans.append((f'unresolved-{i}', cursor, a))
        if cursor > a:
            overlaps.append(i)
        spans.append((f'entry-{i}', a, b))
        cursor = max(cursor, b)
    if cursor < 108:
        spans.append(('unresolved-end', cursor, 108))
    sections = index(events, spans)
    tree, profile = derivation(events, spans, 4)
    counter = countersubjects(entries, lines, events)
    tests = semitone_tests(events)
    full = four_part_exchanges(events)
    generic = exchanges(events)
    for key, result in generic['counts'].items():
        pair, span = key.split('@')
        size = {'8': 12, '10': 16, '12': 19}[span]
        check(result['tested'] == tests[f'{pair}@{size}']['counts']['tested'], key)
    stretto = [(i, j) for i, j in combinations(range(len(entries)), 2)
               if entries[i]['track'] != entries[j]['track'] and
               entries[i]['onset'] < entries[j]['onset'] < entries[i]['end']]
    check(len(entries) == 20 and len(counter['comparisons']) == 60, 'WTC occurrence count')
    roles = entry_roles(entries)
    gaps = interludes(spans, seed, lines, events, entries)
    created = {size: sum(test['transitions']['counts']['created'] for key, test in tests.items()
                         if key.endswith(f'@{size}')) for size in (12, 16, 19)}
    return dict(tree=tree, texture=profile, events=events, entries=entries, sections=sections, bars=bars, spans=spans,
                overlap=overlaps, stretto=stretto, countersubject=counter, exchanges=generic, semitones=tests,
                interludes=gaps, roles=roles, fourPart=full,
                summary=dict(**meta, entries=len(entries), overlaps=len(overlaps), strettoPairs=len(stretto),
                             repeated=counter['repeated'], held=counter['held'], fourPart=full['totals'],
                             recurrencePairs={k: len(counter[k]['pairs'])
                                              for k in ('full', 'withoutOverlap', 'withoutSubjectNotes')},
                             roles={k: len(v) for k, v in roles.items()}, newParallels=created,
                             interludes=sum(r['kind'] == 'interludeCandidate' for r in gaps),
                             fragments=sum(len(r['subjectFragments']) for r in gaps),
                             counterMatches=counter['matches'], firstAnswer=entries[1]['comparison'],
                             exact=sum(e['kind'] == 'exact' for e in entries)))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('root', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for name, read in [('ABC', quartet), ('bach-wtc-fugues', fugue)]:
        result = read(args.root / name)
        print(name, result['summary'], flush=True)
        (args.output / f'{name}.json').write_text(json.dumps(result, default=str) + '\n', encoding='utf-8')
