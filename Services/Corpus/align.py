"""按 WJD 的事件序号和独立拍点时间线对照每个旋律事件。"""
import argparse
import json
import re
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from contextlib import closing
from fractions import Fraction
from math import lcm
from pathlib import Path

from details import NATURAL
from world import connect, require, source


FORMS = {'': (0, 4, 7), '-': (0, 3, 7), '7': (0, 4, 7, 10), '-7': (0, 3, 7, 10),
         'j7': (0, 4, 7, 11), '6': (0, 4, 7, 9), '-6': (0, 3, 7, 9), 'o7': (0, 3, 6, 9)}


def decode(raw):
    text = (raw or '').strip()
    if not text:
        return 'blank', None
    if text == 'NC':
        return 'NC', None
    match = re.fullmatch(r'([A-G])([b#]?)(.*)', text)
    if not match or match[3] not in FORMS:
        return 'unknown', None
    root = (NATURAL[match[1]] + {'b': -1, '#': 1, '': 0}[match[2]]) % 12
    return 'parsed', (root, FORMS[match[3]])


def role(raw, pitch):
    kind, chord = decode(raw)
    if chord is None or pitch is None or pitch != int(pitch):
        return kind, None
    degree = (int(pitch) - chord[0]) % 12
    if degree in chord[1]:
        return kind, 'member'
    return kind, {2: '9?', 6: '#11?', 9: '13?'}.get(degree, 'other')


def groups(db, query):
    rows = defaultdict(list)
    for melid, *data in db.execute(query):
        rows[melid].append(data)
    return rows


def time(value):
    return Fraction(str(value))


def spans(rows, n, melid):
    cursor = 0
    for start, end, label in rows:
        require(start == cursor and start <= end < n, f'{melid} section {start}..{end} after {cursor}')
        cursor = end + 1
    require(cursor == n, f'{melid} section coverage')


def held_note(melody, index, changes, crossing):
    pitch = melody[index][3]
    row = changes[crossing]
    before = role(changes[crossing - 1][4], pitch) if crossing else ('blank', None)
    after = role(row[4], pitch)
    data = dict(beat=row, role=after, previousRole=before, nextEvent=None, resolution=None)
    if not before[1] or not after[1]:
        return {**data, 'status': 'unknownChord'}
    if before[1] != 'member' or after[1] == 'member':
        return {**data, 'status': 'other'}
    if index + 1 == len(melody):
        return {**data, 'status': 'noNextEvent'}
    following = melody[index + 1]
    event, onset, _, target, _, _ = following
    data['nextEvent'] = event
    if time(onset) <= time(row[1]):
        return {**data, 'status': 'overlap'}
    if crossing + 1 < len(changes) and time(onset) >= time(changes[crossing + 1][1]):
        return {**data, 'status': 'nextLabel'}
    if role(row[4], target)[1] is None:
        return {**data, 'status': 'unknownPitch'}
    resolves = pitch - target in (1, 2) and role(row[4], target)[1] == 'member'
    return {**data, 'status': 'stepDown' if resolves else 'unresolved', 'resolution': resolves,
            'motion': target - pitch, 'gap': str(time(onset) - time(melody[index][1]) - time(melody[index][2]))}


def events(melid, melody, beats, sections):
    spans(sections, len(melody), melid)
    ends = [row[1] for row in sections]
    beat_times = [time(row[1]) for row in beats]
    changes = [row for row in beats if (row[4] or '').strip()]
    times = [time(row[1]) for row in changes]
    require(len({r[0] for r in melody}) == len(melody), f'{melid} duplicate eventid')
    for i, (event_id, onset, duration, pitch, bar, beat) in enumerate(melody):
        t = time(onset)
        stop = t + time(duration)
        require(stop >= t, f'{melid} event {event_id} negative duration')
        section = sections[bisect_left(ends, i)]
        j = bisect_right(beat_times, t)
        k = bisect_right(times, t)
        direct = beats[j - 1] if j else None
        active = changes[k - 1] if k else None
        label = active[4] if active else None
        across = changes[k:bisect_left(times, stop)]
        parsed, note = role(section[2], pitch)
        inferred, beat_note = role(label, pitch)
        passing = False
        if 0 < i < len(melody) - 1 and section[0] < i < section[1] and note not in (None, 'member'):
            a, b = melody[i - 1][3], melody[i + 1][3]
            passing = (role(section[2], a)[1] == role(section[2], b)[1] == 'member' and
                       0 < (a - pitch) * (pitch - b) and max(abs(a - pitch), abs(b - pitch)) <= 2)
        yield dict(melid=melid, index=i, eventid=event_id, pitch=pitch, interval=[str(t), str(stop)],
                   notated=[bar, beat], section=section, beat=direct, lastNonempty=active,
                   sectionStatus=parsed, beatStatus=inferred, memberBySection=note,
                   memberByBeat=beat_note, passingCandidate=passing, accompaniment=None,
                   crossed=[held_note(melody, i, changes, j) for j in range(k, k + len(across))],
                   uncovered=active is None, conflict=active is not None and
                   parsed != 'blank' and section[2].strip() != label.strip())


def audit(db, out):
    melody = groups(db, 'SELECT melid,eventid,onset,duration,pitch,bar,beat FROM melody ORDER BY melid,eventid')
    beats = groups(db, 'SELECT melid,beatid,onset,bar,beat,chord FROM beats ORDER BY melid,onset,beatid')
    sections = groups(db, "SELECT melid,start,end,value FROM sections WHERE type='CHORD' ORDER BY melid,start")
    require(len(melody) == 456 and melody.keys() == beats.keys() == sections.keys(), 'solo coverage')
    total = Counter(agree=0, unmatched=0, conflict=0)
    giant = total.copy()
    with out.open('x', encoding='utf-8') as stream:
        for m, rows in melody.items():
            total.update(solos=1, beats=len(beats[m]), sections=len(sections[m]), adjacent=len(sections[m]) - 1)
            for event in events(m, rows, beats[m], sections[m]):
                stream.write(json.dumps(event, separators=(',', ':')) + '\n')
                bin_name = ('unmatched' if event['uncovered'] or event['sectionStatus'] == 'blank' else
                            'conflict' if event['conflict'] else 'agree')
                stats = Counter(events=1, crossing=int(bool(event['crossed'])),
                                passing=int(event['passingCandidate']), changes=len(event['crossed']))
                stats[bin_name] += 1
                stats['section/' + event['sectionStatus']] += 1
                stats['active/' + event['beatStatus']] += 1
                stats['direct/' + (decode(event['beat'][4])[0] if event['beat'] else 'beforeFirst')] += 1
                stats['note/' + (event['memberBySection'] or 'unknown')] += 1
                for change in event['crossed']:
                    stats['held/' + change['status']] += 1
                    if change['resolution']:
                        require(change['previousRole'][1] == 'member' and change['role'][1] != 'member' and
                                change['motion'] in (-1, -2), f"{m} resolution {event['eventid']}")
                total.update(stats)
                if m == 222:
                    giant.update(stats)
    require([total[k] for k in ('events', 'beats', 'sections', 'adjacent')] ==
            [200809, 132329, 27102, 26646], 'WJD denominator')
    require(total['agree'] + total['unmatched'] + total['conflict'] == 200809, 'event partition')
    labels = [(b, k, label) for _, _, b, k, label in beats[222] if 8 <= b <= 13 and (label or '').strip()]
    require(labels == [(8, 1, 'F-7'), (8, 3, 'Bb7'), (9, 1, 'Ebj7'), (10, 1, 'A-7'), (10, 3, 'D7'),
                       (11, 1, 'Gj7'), (12, 1, 'Db-7'), (12, 3, 'Gb7'), (13, 1, 'Cbj7')], 'Giant Steps')
    def matches(rows, direction):
        pos = [(8 + i * 2 + d, b) for i in range(3) for d, b in [(0, 1), (0, 3), (1, 1)]]
        roots = [(3 + direction * 4 * i + step) % 12 for i in range(3) for step in (2, 7, 0)]
        return ([(b, k) for b, k, _ in rows] == pos and
                [decode(s)[1][0] for _, _, s in rows] == roots)
    shifted = [(b, k + 1, s) for b, k, s in labels]
    require(matches(labels, 1) and not matches(labels, -1) and not matches(shifted, 1), 'cycle')
    require([total[k] for k in ('agree', 'crossing', 'changes', 'passing')] ==
            [200809, 18149, 18325, 7587], 'alignment regression')
    categories = ('stepDown', 'unresolved', 'unknownChord', 'other', 'nextLabel', 'noNextEvent',
                  'overlap', 'unknownPitch')
    for counts, expected in [(total, [974, 2156, 4865, 10168, 147, 14, 1, 0]),
                             (giant, [28, 38, 1, 125, 3, 0, 0, 0])]:
        observed = [counts.setdefault('held/' + key, 0) for key in categories]
        require(sum(observed) == counts['changes'] and observed == expected,
                f'held note partition {observed}')
    return dict(total=total, melid222=giant)


def fits_bars(rows, length):
    start = rows[0][2]
    return all(1 <= row[3] <= length and i == (row[2] - start) * length + row[3] - 1
               for i, row in enumerate(rows))


def periodic(entries, period):
    return len(entries) > 1 and all(v - u == period for u, v in zip(entries, entries[1:]))


def performance(db, melid):
    meta, = db.execute('SELECT performer,title,style,rhythmfeel,signature,avgtempo '
                       'FROM solo_info WHERE melid=?', (melid,))
    beats = list(db.execute('SELECT beatid,onset,bar,beat,form,chorus_id,signature '
                            'FROM beats WHERE melid=? ORDER BY beatid', (melid,)))
    notes = list(db.execute('SELECT eventid,onset,duration FROM melody WHERE melid=? '
                            'ORDER BY onset,eventid', (melid,)))
    length = int(meta[4].split('/')[0])
    require(meta[4] == f'{length}/4' and fits_bars(beats, length) and not fits_bars(beats, 7 - length),
            f'{melid} bar numbering')
    marks = [(i, row[4].strip()) for i, row in enumerate(beats) if (row[4] or '').strip()]
    if melid == 214:
        shape = (3, 260, 298)
        expected = [(k + offset, name) for k in (0, 84, 168) for offset, name in [(0, 'A1'), (60, 'B1')]]
        counts, first_tempo, average = [53, 130, 60, 16], 184.99076561, 196.48648176
    else:
        shape = (4, 724, 1127)
        expected = [(0, 'I1')] + [(8 + 64 * k, 'A1') for k in range(11)] + [(712, 'I1')]
        counts, first_tempo, average = [90, 183, 390, 50, 2], 290.65477880, 290.2423649316518
    require((length, len(beats), len(notes)) == shape and marks == expected, f'{melid} form {marks}')
    entries = [i for i, label in marks if label == 'A1']
    first, period = entries[0], entries[1] - entries[0]
    require(periodic(entries, period) and not periodic([first + 1] + entries[1:], period), 'A1 returns')
    times = [time(row[1]) for row in beats]
    attacks = [time(row[1]) for row in notes]
    require(all(a < b for a, b in zip(times, times[1:])), f'{melid} beat order')
    require(all(time(row[2]) > 0 for row in notes) and all(
        attacks[i] + time(notes[i][2]) <= t + Fraction(1, 10**6) for i, t in enumerate(attacks[1:])),
        f'{melid} overlapping melody events')
    cuts = [bisect_left(attacks, t) for t in times]
    windows = []
    for i in range(first, len(times) - 1):
        ids = [row[0] for row in notes[cuts[i]:cuts[i + 1]]]
        windows.append(dict(index=i, beatid=beats[i][0], bar=beats[i][2], beat=beats[i][3],
                            start=str(times[i]), stop=str(times[i + 1]), eventids=ids, count=len(ids),
                            secondsPerBeat=str(times[i + 1] - times[i])))
    histogram = Counter(w['count'] for w in windows)
    require(histogram == dict(enumerate(counts)), f'{melid} attacks {histogram}')
    require(sum(w['count'] for w in windows) == cuts[-1] - cuts[first], f'{melid} event coverage')
    tempos = [dict(start=i, stop=i + 12, bpm=float(720 / (times[i + 12] - times[i])))
              for i in range(first, len(times) - 12)]
    rate = float(60 * len(windows) / (times[-1] - times[first]))
    whole = float(60 * (len(times) - 1) / (times[-1] - times[0]))
    require(abs(tempos[0]['bpm'] - first_tempo) < 1e-7 and abs(rate - average) < 1e-7 and
            abs(whole - (average if first == 0 else 290.28896761)) < 1e-7,
            f'{melid} tempo {tempos[0]} {rate} {whole}')
    sections = []
    for (i, name), j in zip(marks, [m[0] for m in marks[1:]] + [len(times) - 1], strict=True):
        sections.append(dict(form=name, start=i, stop=j, beats=j-i, attacks=cuts[j]-cuts[i],
                             bpm=float(60 * (j-i) / (times[j] - times[i]))))
    return dict(melid=melid, performer=meta[0], title=meta[1], style=meta[2], feel=meta[3],
                signature=meta[4], annotatedTempo=meta[5], barLength=length, period=period, phase=first,
                beatRows=beats, windows=windows, sections=sections, contour=tempos,
                excludedBefore=[r[0] for r in notes[:cuts[first]]], excludedAfter=[r[0] for r in notes[cuts[-1]:]],
                histogram=histogram, bpm=rate, wholeBpm=whole, accompaniment=None)


def meter_study(db):
    a, b = (performance(db, melid) for melid in (214, 222))
    p, q = a['period'], b['period']
    bars, cycle = lcm(a['barLength'], b['barLength']), lcm(p, q)
    matches = [t for t in range(cycle) if (t - a['phase']) % p == (t - b['phase']) % q == 0]
    require((bars, cycle, matches) == (12, 1344, [840]), 'beat alignment')
    span = min(len(piece['windows']) for piece in (a, b))
    require(span < cycle and all(matches[0] > len(piece['beatRows']) - 1 for piece in (a, b)), 'extrapolation')
    aligned = []
    for i in range(0, span - bars + 1, bars):
        row = [piece['contour'][i] for piece in (a, b)]
        aligned.append(dict(relative=i, bpm=[point['bpm'] for point in row],
                            attacks=[sum(w['count'] for w in piece['windows'][i:i+bars]) for piece in (a, b)]))
    return dict(solos=[a, b], commonBars=bars, commonChorus=cycle, initialOffsetMatch=matches[0],
                sharedBeatWindows=span, alignedBlocks=aligned, observedJointReturn=None)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--meter', type=Path)
    opts = parser.parse_args()
    with closing(connect(source(opts.root, 'weimar'))) as database:
        if opts.meter:
            study = meter_study(database)
            with opts.meter.open('x', encoding='utf-8') as out:
                json.dump(study, out, allow_nan=False, indent=2)
        print(json.dumps(audit(database, opts.output)))
