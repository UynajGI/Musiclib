"""逐源谱建立事件边界与两份逐命中报告的可逆索引。"""
import argparse
import json
import sqlite3
from collections import Counter, defaultdict
from contextlib import closing
from fractions import Fraction
from pathlib import Path

from audit_report import PARALLEL, Piece, check, load
from details import harmony, sonorities


SCHEMA = '''
PRAGMA foreign_keys=ON;
CREATE TABLE catalog(number INTEGER PRIMARY KEY, member TEXT NOT NULL, UNIQUE(number, member));
CREATE TABLE frame(member TEXT, beat TEXT, candidate INTEGER, data TEXT, PRIMARY KEY(member, beat));
CREATE TABLE hit(stream TEXT, ordinal INTEGER, number INTEGER, member TEXT, beat TEXT, raw BLOB,
  PRIMARY KEY(stream, ordinal), FOREIGN KEY(number, member) REFERENCES catalog(number, member),
  FOREIGN KEY(member, beat) REFERENCES frame(member, beat));
CREATE INDEX by_source ON hit(member, beat);
CREATE INDEX by_number ON hit(number, beat);
CREATE TABLE review(member TEXT, beat TEXT, reviewer TEXT, data TEXT,
  PRIMARY KEY(member, beat, reviewer), FOREIGN KEY(member, beat) REFERENCES frame(member, beat));
'''


def frames(db, corpus):
    entries = load(corpus / 'manifest.json')['entries']
    check([e['number'] for e in entries] == list(range(1, 372)), 'catalog order')
    seen = set()
    for entry in entries:
        member = entry['source']['member']
        db.execute('INSERT INTO catalog VALUES (?,?)', (entry['number'], member))
        previous = None
        piece = Piece(corpus, entry)
        times = sorted(set().union(*piece.starts))
        for t in times:
            frame = harmony(piece, t, previous)
            before = frame['previousPitches']
            now = frame['pitches']
            frame.update(bassMotion=[before[-1] if before else None, now[-1]],
                         sopranoMotion=[before[0] if before else None, now[0]],
                         previousChords=sonorities(before) or 'unknown')
            key = (member, str(t))
            data = json.dumps(frame, separators=(',', ':'))
            if member in seen:
                row = db.execute('SELECT data FROM frame WHERE member=? AND beat=?', key).fetchone()
                check(row == (data,), f'duplicate source mismatch {key}')
            else:
                db.execute('INSERT INTO frame VALUES (?,?,?,?)',
                           (*key, int(frame['cadence'] != 'unknown'), data))
            previous = t
        check(len(times) == db.execute('SELECT count(*) FROM frame WHERE member=?',
                                       (member,)).fetchone()[0], f'coverage {member}')
        seen.add(member)
    check(len(seen) == 350, 'source count')


def index_hits(db, detail):
    members = dict(db.execute('SELECT number, member FROM catalog'))
    for stream, size in [('hard', 59), ('soft', 37061)]:
        path = detail / f'{stream}-events.jsonl'
        with path.open('rb') as source:
            for ordinal, raw in enumerate(source):
                event = json.loads(raw)
                number = event['number']
                key = members[number], str(Fraction(event['time']))
                data, = db.execute('SELECT data FROM frame WHERE member=? AND beat=?', key).fetchone()
                frame = json.loads(data)
                check(all(event[k] == v for k, v in frame.items()
                          if k not in ('bassMotion', 'sopranoMotion', 'previousChords')),
                      f'{stream} {ordinal} frame at {key}')
                db.execute('INSERT INTO hit VALUES (?,?,?,?,?,?)', (stream, ordinal, number, *key, raw))
        expanded = db.execute('''SELECT raw FROM frame JOIN hit USING(member,beat)
                                 WHERE stream=? ORDER BY ordinal''', (stream,))
        with path.open('rb') as source:
            check(all(line == row[0] for line, row in zip(source, expanded, strict=True)), stream)
        check(db.execute('SELECT count(*) FROM hit WHERE stream=?', (stream,)).fetchone()[0] == size,
              f'{stream} denominator')


def query(db, kind, value, position):
    if kind == 'hit':
        key = db.execute('SELECT member,beat FROM hit WHERE stream=? AND ordinal=?',
                         (value, int(position))).fetchone()
        check(key is not None, 'unknown hit')
    else:
        if kind == 'number':
            row = db.execute('SELECT member FROM catalog WHERE number=?', (int(value),)).fetchone()
            check(row is not None, 'unknown number')
            member = row[0]
        else:
            member = value
        key = member, str(Fraction(position))
    row = db.execute('SELECT data FROM frame WHERE member=? AND beat=?', key).fetchone()
    check(row is not None, f'unknown boundary {key}')
    hits = []
    for stream, ordinal, raw in db.execute('''SELECT stream,ordinal,raw FROM hit
            WHERE member=? AND beat=? ORDER BY stream,ordinal''', key):
        event = json.loads(raw)
        if kind == 'number' and event['number'] != int(value):
            continue
        if kind == 'hit' and (stream, ordinal) != (value, int(position)):
            continue
        hits.append(dict(stream=stream, ordinal=ordinal, profile=event.get('profile', 'palestrina'),
                         weight=event.get('weight'), event=event))
    reviews = db.execute('SELECT data FROM review WHERE member=? AND beat=? ORDER BY reviewer', key)
    return dict(member=key[0], beat=key[1], frame=json.loads(row[0]), hits=hits,
                reviews=[json.loads(r[0]) for r in reviews])


def judgments(db, path):
    if path is None:
        return
    with path.open(encoding='utf-8') as source:
        for line in source:
            rec = json.loads(line)
            check(type(rec['phraseEnd']) in (bool, type(None)), 'phraseEnd')
            check(rec['cadence'] in ('authentic', 'other', 'none', 'unknown'), 'cadence')
            check(all(isinstance(rec[k], str) and rec[k].strip()
                      for k in ('reviewer', 'localKey', 'reason', 'beat')), 'missing review field')
            db.execute('INSERT INTO review VALUES (?,?,?,?)',
                       (rec['member'], str(Fraction(rec['beat'])), rec['reviewer'], line))


def summary(db, sample):
    counts = Counter(confirmed=0, unreviewed=0, disputed=0, indeterminate=0, tp=0, fp=0, tn=0, fn=0)
    grouped = defaultdict(list)
    for m, t, data in db.execute('SELECT member,beat,data FROM review'):
        grouped[m, t].append(json.loads(data))
    sampled = Counter()
    disagreements = []
    with sample.open('w', encoding='utf-8') as out:
        for m, t, candidate, hits, numbers in db.execute('''
            SELECT member,beat,candidate,count(raw),count(DISTINCT number)
            FROM frame LEFT JOIN hit USING(member,beat) GROUP BY member,beat ORDER BY member,beat'''):
            counts.update(boundaries=1, withoutHits=int(not hits), candidates=candidate,
                          hitCandidates=candidate * hits, numberCandidates=candidate * numbers,
                          sourceCandidates=candidate * bool(hits))
            rows = grouped[m, t]
            if not rows:
                counts['unreviewed'] += 1
                counts['unreviewedCandidates'] += candidate
                stratum = (candidate, bool(hits))
                if sampled[stratum] < 25:
                    out.write(json.dumps(dict(member=m, beat=t)) + '\n')
                    sampled[stratum] += 1
                continue
            diff = [k for k in ('phraseEnd', 'localKey', 'cadence') if len({r[k] for r in rows}) > 1]
            if diff:
                disagreements.append(dict(member=m, beat=t, fields=diff))
                counts['disputed'] += 1
                continue
            if rows[0]['cadence'] == 'unknown':
                counts['indeterminate'] += 1
                continue
            positive = rows[0]['cadence'] == 'authentic'
            counts['confirmed'] += positive
            counts[('t' if positive == candidate else 'f') + ('p' if candidate else 'n')] += 1
    check([counts[k] for k in ('boundaries', 'withoutHits', 'hitCandidates', 'numberCandidates',
                               'sourceCandidates', 'candidates')] == [28911, 8645, 883, 879, 823, 823],
          'source and catalog counts')
    counts.update(reviewedPositive=counts['tp'] + counts['fn'], reviewedNegative=counts['tn'] + counts['fp'])
    return dict(counts=counts, disagreements=disagreements,
                falsePositiveRate=counts['fp'] / counts['reviewedNegative'] if counts['reviewedNegative'] else None,
                falseNegativeRate=counts['fn'] / counts['reviewedPositive'] if counts['reviewedPositive'] else None)


def controls(db):
    def at(n, t):
        return query(db, 'number', n, t)
    hit = at(3, '48/2')['hits']
    check({(h['profile'], h['weight']) for h in hit if h['event']['rule'] == PARALLEL and
           (h['event']['cf'], h['event']['cp']) == (3, 2)} == {('chorale', 3), ('palestrina', None)},
          'R003 parallel')
    for h in hit:
        check(query(db, 'hit', h['stream'], h['ordinal'])['hits'] == [h], 'ordinal')
    check(at(8, '11/2')['frame']['chords'] == 'unknown', 'R008')
    first, second = at(64, '0'), at(256, '0')
    check(first['member'] == second['member'], 'R064/R256 source')
    merged = query(db, 'source', first['member'], '0')
    check(merged['frame'] == first['frame'] == second['frame'], 'R064/R256 frame')
    frame = at(278, '23')['frame']
    check(frame['previousTime'] == '45/2' and [11, 'dominant7'] in frame['previousChords']
          and [4, 'major'] in frame['chords'], 'R278 B7 to E')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('database', type=Path)
    parser.add_argument('--build', nargs=2, metavar=('CORPUS', 'DETAIL'), type=Path)
    parser.add_argument('--reviews', type=Path)
    parser.add_argument('--query', choices=('number', 'source', 'hit'))
    parser.add_argument('key', nargs='*')
    opts = parser.parse_intermixed_args()
    if opts.build:
        check(not opts.database.exists(), 'choose a fresh database')
        with closing(sqlite3.connect(opts.database)) as db, db:
            db.executescript(SCHEMA)
            frames(db, opts.build[0])
            index_hits(db, opts.build[1])
            judgments(db, opts.reviews)
            controls(db)
            stats = summary(db, opts.database.with_suffix('.sample.jsonl'))
            print(json.dumps(stats))
    if opts.query:
        check(opts.database.is_file() and len(opts.key) == 2, 'database and two query keys required')
        with closing(sqlite3.connect(opts.database)) as db:
            print(json.dumps(query(db, opts.query, *opts.key), indent=2))
