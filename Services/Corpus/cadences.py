"""从原谱拼写与乐句标记筛查正格终止，按同一盲审范围比较两套筛查。"""
import argparse
import hashlib
import json
import sqlite3
from bisect import bisect_right
from collections import Counter, defaultdict
from contextlib import closing
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

import boundaries
import roman
from audit_report import check, fraction
from details import cadence, height
from import_chorales import SHA256, catalog, fermata_starts, project_score, read_source, write_json
from reduction import interval


SCREENS = ('legacy', 'spelled')
ANSWERS = ('reviewer', *boundaries.REVIEW_FIELDS, 'reason')


def name(pitch):
    if pitch is None:
        return None
    alter = pitch['alter']
    return pitch['letter'] + '#' * max(0, alter) + 'b' * max(0, -alter)


def degrees(root, pitches):
    if root is None:
        return []
    return [(i % 7, d % 12) for p in pitches if p is not None for i, d in [interval(root, p)]]


def arrival(pitches):
    root = pitches[-1]
    options = []
    if root is None:
        return options
    sounds = set(degrees(root, pitches))
    for mode, third in [('major', 4), ('minor', 3)]:
        if sounds <= {(0, 0), (2, third), (4, 7)} and len(sounds) >= 2:
            key = name(root)
            options.append(key if mode == 'major' else key[0].lower() + key[1:])
    return options


def movement(before, now, voice):
    if not before or before[voice] is None or now[voice] is None:
        return None
    return interval(before[voice], now[voice])


def screen(before, now, phrase):
    bass = movement(before, now, -1)
    soprano = movement(before, now, 0)
    tonic = now[-1]
    melodic = degrees(tonic, [now[0]])
    dominant = set(degrees(before[-1], before)) if before else set()
    possible = arrival(now)
    documented = sorted({m['localKey'].replace('-', 'b') for m in phrase['marks'] if m['localKey']})
    conflict = bool(documented and possible and not set(documented) <= set(possible))
    supported = sorted(set(possible).intersection(documented)) if documented else possible
    tests = dict(bass=bass in ([3, 5], [-4, -7]),
                 soprano=melodic == [(0, 0)] and soprano in ([1, 1], [-1, -2]),
                 dominant=(2, 4) in dominant and dominant <= {(0, 0), (2, 4), (4, 7), (6, 10)},
                 tonic=bool(possible), localKey=bool(supported),
                 phrase=bool(phrase['fermata'] or phrase['marks'] or phrase['beforeRest'] or phrase['final']))
    return dict(spelled=all(tests.values()), tests=tests, bassMotion=bass, sopranoMotion=soprano,
                keys=dict(arrival=possible, documented=documented, supported=supported, conflict=conflict,
                          ambiguous=len(possible) > 1 or len(documented) > 1 or conflict), phrase=phrase)


def source_frames(root, score, mapping, readings):
    voices = score['voices']
    starts = [[fraction(e['start']) for e in v['events']] for v in mapping['voices']]
    times = set().union(*starts)
    bars = [fraction(m['start']) for m in mapping['measures']]
    fermatas = set(fermata_starts(root, mapping, 0))
    marks = defaultdict(list)
    for document, number, member in readings:
        _, labels, _, _ = roman.annotations(document, number, member, mapping, times, fermatas)
        for label in labels:
            mark = dict(number=number, path=document[0], **label)
            marks[label['time'] if label['status'] == 'located' else None].append(mark)
    records = {}
    before = []
    for t in sorted(times):
        indices = [bisect_right(s, t) - 1 for s in starts]
        now = [v[i]['pitch'] for v, i in zip(voices, indices, strict=True)]
        i = indices[0]
        onset = now[0] is not None and starts[0][i] == t
        phrase = dict(fermata=t in fermatas, marks=marks.get(str(t), []),
                      beforeRest=onset and i+1 < len(voices[0]) and voices[0][i+1]['pitch'] is None,
                      final=onset and i+1 == len(voices[0]))
        pitches = [None if p is None else height(p) for p in now]
        spellings = ['rest' if p is None else name(p) + str(p['octave']) for p in now]
        bar = bisect_right(bars, t) - 1
        records[str(t)] = dict(events=indices, pitches=pitches, spellings=spellings,
                               measureIndex=bar, measure=mapping['measures'][bar]['number'],
                               offset=str(t - bars[bar]), **screen(before, now, phrase))
        before = now
    return records, marks.get(None, [])


def compare_source(db, source, records):
    member = source['member']
    old = {t: (flag, json.loads(data)) for t, flag, data in db.execute(
        'SELECT beat,candidate,data FROM frame WHERE member=?', (member,))}
    check(records.keys() == old.keys(), f'{member} boundary coverage')
    previous = None
    for beat, record in records.items():
        flag, frame = old[beat]
        voices = frame['voices']
        key = f'{member} {beat}'
        check(record['events'] == [v['event'] for v in voices] and record['pitches'] == frame['pitches']
              and record['spellings'] == [v['pitch'] for v in voices], f'{key} source')
        before = records[previous]['pitches'] if previous is not None else []
        legacy = cadence(before, record['pitches'])
        check(frame['previousTime'] == previous and frame['previousPitches'] == before and
              frame['cadence'] == legacy and flag == int(legacy != 'unknown'), f'{key} legacy')
        check(all((v['measureIndex'], v['measure'], v['offsetAtTime']) ==
                  (record['measureIndex'], record['measure'], record['offset']) for v in voices), f'{key} bar')
        record.update(member=member, beat=beat, previousTime=previous, legacy=bool(flag))
        previous = beat


def scan(wheel_path, archive, database):
    with wheel_path.open('rb') as stream:
        check(hashlib.file_digest(stream, 'sha256').hexdigest() == SHA256, 'music21 wheel')
    sources, records, unmatched = {}, {}, []
    with ZipFile(wheel_path) as wheel, closing(sqlite3.connect(database.resolve().as_uri() + '?mode=ro', uri=True)) as db:
        db.execute('PRAGMA trusted_schema=OFF')
        members = dict(db.execute('SELECT number,member FROM catalog'))
        check(sorted(members) == list(range(1, 372)), 'catalog numbers')
        readings = defaultdict(list)
        for row, document in zip(catalog(wheel), roman.documents(wheel, archive), strict=True):
            number = row['number']
            readings[members[number]].append((row, document))
        for member, editions in readings.items():
            root, source = read_source(wheel, editions[0][0])
            check(source['member'] == member, f'catalog {member}')
            for row, _ in editions[1:]:
                check(read_source(wheel, row)[1] == source, f'duplicate {member}')
            score, mapping = project_score(root)
            frames, missing = source_frames(root, score, mapping,
                [(doc, row['number'], member) for row, doc in editions])
            compare_source(db, source, frames)
            sources[member] = dict(**source, numbers=[row['number'] for row, _ in editions],
                                   parts=[v['partId'] for v in mapping['voices']])
            records.update({(member, t): r for t, r in frames.items()})
            unmatched.extend(missing)
        check(db.execute('SELECT count(*) FROM frame').fetchone() == (len(records),), 'database coverage')
    marked = [r for r in records.values() if r['phrase']['marks']]
    counts = (len(sources), len(records), sum(r['legacy'] for r in records.values()), len(marked),
              sum(len(r['phrase']['marks']) for r in marked), len(unmatched))
    check(counts == (350, 28911, 823, 1804, 1912, 118), f'source totals {counts}')
    return sources, records, unmatched


def stratum(row):
    return tuple(row[k] for k in SCREENS)


def scope(records, mode, selection):
    strata = {(old, new): {} for old in (False, True) for new in (False, True)}
    available = defaultdict(list)
    for key, row in records.items():
        available[stratum(row)].append(key)
    if selection is not None:
        with selection.open(encoding='utf-8') as stream:
            chosen = [(r['member'], str(Fraction(r['beat']))) for r in map(json.loads, stream)]
        check(len(chosen) == len(set(chosen)) and set(chosen) <= records.keys(), 'invalid review scope')
    elif mode == 'all':
        chosen = list(records)
    else:
        chosen = boundaries.select(available, strata)
    check(chosen, 'empty review scope')
    return sorted(chosen, key=lambda k: boundaries.rank('order', *k))


def sheet(records, chosen):
    tasks = {}
    for key in chosen:
        row = records[key]
        fields = {k: row[k] for k in ('member', 'beat', 'measure', 'offset', 'events')}
        ticket = boundaries.rank('spelled-v1', SHA256, roman.ANALYSES, json.dumps(fields)).hex()
        tasks[key] = dict(ticket=ticket, **fields)
    return tasks


def reviews(tasks, paths):
    grouped, seen = defaultdict(list), set()
    for path in paths:
        with path.open(encoding='utf-8') as stream:
            for line, row in enumerate(map(json.loads, stream), 1):
                key = row['member'], row['beat']
                where = f'{path.name} line {line} {key}'
                check(key in tasks, f'{where} outside scope')
                task = tasks[key]
                check(row.keys() == task.keys() | set(ANSWERS) and
                      all(row[k] == v for k, v in task.items()), f'{where} changed task')
                if all(row[k] is None for k in ANSWERS):
                    continue
                boundaries.validate_review(row)
                check(all(row[k] == row[k].strip() for k in ('localKey', 'bassMotion', 'melodicGoal')),
                      f'{where} review whitespace')
                identity = key, row['reviewer']
                check(identity not in seen, f'{where} duplicate reviewer')
                seen.add(identity)
                grouped[key].append(dict(line=line, file=path.name, **{k: row[k] for k in ANSWERS}))
    return grouped


def matrix(pairs):
    counts = Counter(tp=0, tn=0, fp=0, fn=0)
    for predicted, positive in pairs:
        counts[('t' if predicted == positive else 'f') + ('p' if predicted else 'n')] += 1
    pos = counts['tp'] + counts['fn']
    neg = counts['tn'] + counts['fp']
    return dict(**counts, reviewedPositive=pos, reviewedNegative=neg,
                falsePositiveRate=counts['fp'] / neg if neg else None,
                falseNegativeRate=counts['fn'] / pos if pos else None)


def evaluate(records, tasks, grouped):
    states = dict(unreviewed=0, disputed=0, indeterminate=0, decided=0)
    counts = Counter(states)
    strata = {(o, n): Counter(boundaries=0, assigned=0, **states) for o in (False, True) for n in (False, True)}
    for row in records.values():
        strata[stratum(row)]['boundaries'] += 1
    people, agreements, decisions, details = defaultdict(dict), {}, {}, []
    for key, task in tasks.items():
        opinions = sorted(grouped.get(key, []), key=lambda r: r['reviewer'])
        status, diff = boundaries.review_status(opinions)
        counts[status] += 1
        layer = strata[stratum(records[key])]
        layer['assigned'] += 1
        layer[status] += 1
        for opinion in opinions:
            if boundaries.review_status([opinion])[0] == 'decided':
                people[opinion['reviewer']][key] = opinion['cadence'] == 'authentic'
            else:
                people[opinion['reviewer']][key] = None
        if status == 'decided':
            decisions[key] = opinions[0]['cadence'] == 'authentic'
            if len(opinions) >= 2:
                agreements[key] = decisions[key]
        details.append(dict(**task, status=status, differingFields=diff, opinions=opinions))
    def metrics(results):
        return {method: matrix((records[k][method], v) for k, v in results.items() if v is not None)
                for method in SCREENS}
    check(sum(counts.values()) == len(tasks), 'review partition')
    return dict(boundaries=len(records), assigned=len(tasks), outsideScope=len(records)-len(tasks),
                states=counts, strata=[dict(legacy=o, spelled=n, **v) for (o, n), v in strata.items()],
                decided=metrics(decisions), multipleAgreed=metrics(agreements),
                reviewers={person: dict(submitted=len(items), matrices=metrics(items)) for person, items in people.items()},
                details=details)


def export(output, sources, records, unmatched, tasks, grouped):
    report = evaluate(records, tasks, grouped)
    output.mkdir()
    with (output / 'blind.jsonl').open('x', encoding='utf-8', newline='\n') as stream:
        for task in tasks.values():
            stream.write(json.dumps({**task, **dict.fromkeys(ANSWERS)}) + '\n')
    with (output / 'boundaries.jsonl').open('x', encoding='utf-8', newline='\n') as stream:
        for row in records.values():
            stream.write(json.dumps(row, ensure_ascii=False) + '\n')
    write_json(output / 'sources.json', dict(wheel=SHA256, rome=roman.COMMIT, analyses=roman.ANALYSES,
               metadata=roman.METADATA, scores=sources, unmatched=unmatched))
    write_json(output / 'opinions.json', report.pop('details'))
    report.update(ambiguous=sum(r['keys']['ambiguous'] for r in records.values()),
                  conflicting=sum(r['keys']['conflict'] for r in records.values()),
                  marked=sum(bool(r['phrase']['marks']) for r in records.values()), unmatched=len(unmatched))
    write_json(output / 'summary.json', report)
    return report


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('wheel', type=Path)
    cli.add_argument('database', type=Path)
    cli.add_argument('rome', type=Path)
    cli.add_argument('output', type=Path)
    choose = cli.add_mutually_exclusive_group()
    choose.add_argument('--all', action='store_true')
    choose.add_argument('--scope', type=Path)
    cli.add_argument('--reviews', nargs='+', type=Path, default=[])
    args = cli.parse_args()
    sources, records, unmatched = scan(args.wheel, args.rome, args.database)
    tasks = sheet(records, scope(records, 'all' if args.all else 'sample', args.scope))
    result = export(args.output, sources, records, unmatched, tasks, reviews(tasks, args.reviews))
    print(json.dumps({k: v for k, v in result.items() if k != 'reviewers'}))
