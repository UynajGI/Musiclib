"""定位五份土耳其 seyir 乐谱和 DiArMaqAr 的旋法路径及页码。"""
import argparse
import csv
import hashlib
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, zip_longest
from pathlib import Path

from audit_report import check
from world import json_file


SYMBTR = '246bbe362ef17cf9d200b5296e06473f29768be3'
DIARMAQAR = 'f05803941445fb110fe61f2cd5a59d26bd90cf1a'
SCORES = {
    'acem--seyir--sofyan--1--erol_bingol.txt':
        ('e06c188389f38bcd5a2278e75dee0c59deb1285e6893cfc78ee3f462e3720007', 100, 1, 16),
    'acem--seyir--sofyan--1--sefik_gurmeric.txt':
        ('851c660b93baec47817b8bff41ec488638b7ba97acae014d14e9fb6c3584035f', 101, 2, 16),
    'rast--seyir--duyek--1--sefik_gurmeric.txt':
        ('36f257bea8df8d344965a971d626fd52ab4244b7f2aeabfaf758020e23ee3046', 106, 6, 16),
    'rast--seyir--semai--1--rauf_yekta.txt':
        ('9dfbbd23dc76dd3d1cfb455afe600f244d6df97f4b0522ac1f43df7331b19e41', 75, 6, 24),
    'rast--seyir--senginsemai--1--erol_bingol.txt':
        ('c82b811f3b4a19dfc7dbe82493bac0e09b2d3788f041dadd56269969f2d56925', 85, 0, 12)}
TABLES = {'maqamat.json': 'f2ab6d97a6c85ff6a3232029ab2d1a375d06c9c80d5e1260222f03bbf561a1b2',
          'sources.json': '6f7344b5578786b44f87547cf25f7c56b1ad7332eddafe5965c03ba5dcd2408d',
          'ajnas.json': '74d4fbb274424d528e7f6b74866485120b976fbc905c21ef2d0e214c9f61eace'}


def checked(path, digest):
    raw = path.read_bytes()
    check(hashlib.sha256(raw).hexdigest() == digest, f'{path.name} SHA256')
    return raw


def parse_score(name, raw):
    rows = csv.DictReader(raw.decode('utf-8-sig').splitlines(), delimiter='\t')
    header = next(rows)
    check(header['Kod'] == '51' and header['Sira'] == '1' and header['Soz1'], f'{name} usul')
    meter = [int(header[k]) for k in ('Pay', 'Payda')]
    check(min(meter) > 0, f'{name} meter')
    elapsed, events = Fraction(0), []
    for row in rows:
        line = rows.line_num
        where = f'{name} line {line}'
        check(row['Kod'] == '9' and int(row['Sira']) == len(events)+2, f'{where} event order')
        values = {k: int(row[k]) for k in ('Sira', 'Kod', 'Koma53', 'KomaAE', 'Pay', 'Payda', 'Ms')}
        check(min(values[k] for k in ('Pay', 'Payda', 'Ms')) > 0, f'{where} duration')
        duration = Fraction(values['Pay'], values['Payda'])
        stop = elapsed + duration
        check(abs(Fraction(row['Offset'])-stop/Fraction(*meter)) <= Fraction(1, 10**9), f'{where} Offset')
        rest = row['Nota53'] == 'Es'
        check(rest == (row['NotaAE'] == 'Es') == (values['Koma53'] == -1) == (values['KomaAE'] == -1),
              f'{where} rest')
        distance = None if rest or not name.startswith('rast--') else (values['Koma53']-296) % 53
        events.append(dict(line=line, **values, Nota53=row['Nota53'], NotaAE=row['NotaAE'], Offset=row['Offset'],
                           start=str(elapsed), duration=str(duration), end=str(stop), rest=rest, fromSol4=distance))
        elapsed = stop
    return dict(path='txt/' + name, meter=meter, usul=header['Soz1'], meterLine=2, events=events, total=str(elapsed))


def score_summary(score):
    events = score['events']
    notes = [r for r in events if not r['rest']]
    cadence = [{k: r[k] for k in ('line', 'Sira', 'Koma53', 'start', 'duration')} for r in notes[-3:]]
    result = dict(path=score['path'], meter=score['meter'], usul=score['usul'], events=len(events),
                  rests=len(events)-len(notes), total=score['total'], lastSounding=cadence)
    if score['path'].startswith('txt/rast--'):
        result['classes'] = {str(i): [r['line'] for r in notes if r['fromSol4'] == i] for i in (16, 17)}
    return result


def turkish(directory):
    scores, summary = [], []
    for name, (digest, n, rests, length) in SCORES.items():
        score = parse_score(name, checked(directory / name, digest))
        stats = score_summary(score)
        check((stats['events'], stats['rests'], stats['total']) == (n, rests, str(length)), f'{name} coverage')
        scores.append(score)
        summary.append(dict(sha256=digest, **stats))
    for stats, length in zip(summary[:2], ('3/4', '1/2'), strict=True):
        last = stats['lastSounding']
        check([n['Koma53'] for n in last] == [312, 305, 305] and last[-1]['duration'] == length, 'Acem close')
    for stats, count in zip(summary[2:], (20, 9, 14), strict=True):
        check(stats['lastSounding'][-1]['Koma53'] == 296 and not stats['classes']['16'] and
              len(stats['classes']['17']) == count, f'{stats["path"]} Rast')
    return scores, summary


def index(rows, name):
    result = {row['id']: i for i, row in enumerate(rows, 1)}
    check(len(result) == len(rows) and all(result), f'{name} identifiers')
    return result


def reference(row, sources):
    source = row['sourceId']
    check(source in sources, f'unknown source {source}')
    page = row.get('page')
    status = 'missing' if not page else 'single' if str(page).isdigit() else 'compound'
    return dict(sourceId=source, sourceIndex=sources[source], page=page, pageStatus=status)


def stops(path, refs, label):
    result = []
    for position, stop in enumerate(path['stops'], 1):
        kind, value = stop['type'], stop['value']
        check(kind in ('note', 'jins', 'direction', 'maqam'), f'{label} stop {position} type')
        item = dict(position=position, type=kind, value=value, startingNote=stop.get('startingNote'),
                    direction=stop.get('direction'))
        if kind in refs:
            check(value in refs[kind], f'{label} stop {position} {kind} {value}')
            item['targetIndex'] = refs[kind][value]
        result.append(item)
    return result


def paths(tables):
    maqamat, ajnas = tables['maqamat.json'], tables['ajnas.json']
    sources = index(tables['sources.json'], 'sources')
    refs = {'maqam': index(maqamat, 'maqamat'), 'jins': index(ajnas, 'ajnas')}
    entries = []
    for kind, rows in [('maqam', maqamat), ('jins', ajnas)]:
        for i, row in enumerate(rows, 1):
            pages = [reference(r, sources) for r in row['sourcePageReferences']]
            readings = row['suyur'] if kind == 'maqam' else []
            index(readings, row['idName'])
            routes = []
            for j, reading in enumerate(readings, 1):
                ref = reference(reading, sources)
                matches = [p for p in pages if p['sourceId'] == ref['sourceId']]
                status = 'absent' if not matches else 'exact' if ref in matches else 'different'
                items = stops(reading, refs, f'{row["idName"]} path {j}')
                routes.append(dict(position=j, id=reading['id'], **ref, catalogReference=status, stops=items))
            entries.append(dict(type=kind, position=i, id=row['id'], idName=row['idName'],
                                references=pages, suyur=routes))
    return entries


def first_difference(a, b):
    for i, (left, right) in enumerate(zip_longest(a['stops'], b['stops']), 1):
        if left == right:
            continue
        if left is None or right is None:
            return dict(position=i, fields=['length'])
        fields = [k for k in ('type', 'value', 'startingNote', 'direction') if left[k] != right[k]]
        return dict(position=i, fields=fields)
    return None


def arabic(directory):
    tables = {name: json.loads(checked(directory / name, digest)) for name, digest in TABLES.items()}
    entries = paths(tables)
    maqamat = [r for r in entries if r['type'] == 'maqam']
    routes = [route for entry in maqamat for route in entry['suyur']]
    counts = Counter(s['type'] for r in routes for s in r['stops'])
    links = Counter(r['catalogReference'] for r in routes)
    covered = sum(bool(e['suyur']) for e in maqamat)
    check((len(maqamat), covered, len(routes), len(entries)-len(maqamat), len(tables['sources.json'])) ==
          (145, 134, 193, 44, 19), 'DiArMaqAr coverage')
    check(counts == dict(note=604, jins=559, direction=335, maqam=84), f'stop types {counts}')
    check(links == dict(exact=129, different=9, absent=55), f'catalog references {links}')
    rast, = (r['suyur'] for r in maqamat if r['idName'] == 'maqam_rast')
    keys = [(r['sourceId'], r['page'], len(r['stops'])) for r in rast]
    check(keys == [('alshawwa_1946', '42', 6), ('alsabbagh_1954', '24', 4), ('alhilu_1961', '107', 13)],
          'maqam_rast readings')
    comparisons = [dict(left=a['position'], right=b['position'], firstDifference=first_difference(a, b))
                   for a, b in combinations(rast, 2)]
    pages = {kind: Counter(p['pageStatus'] for r in entries if r['type'] == kind for p in r['references'])
             for kind in ('maqam', 'jins')}
    return entries, dict(sha256=TABLES, maqamat=len(maqamat), withPaths=covered, paths=len(routes),
                         sources=len(tables['sources.json']), ajnas=len(entries)-len(maqamat), stops=counts,
                         catalogPages=pages, catalogReferences=links, rast=keys, comparisons=comparisons)


def study(directory, output):
    scores, symbtr = turkish(directory)
    entries, diarmaqar = arabic(directory)
    output.mkdir()
    summary = dict(symbtr=dict(commit=SYMBTR, scores=symbtr), diarmaqar=dict(commit=DIARMAQAR, **diarmaqar))
    json_file(output / 'summary.json', summary)
    for name, rows in [('scores', scores), ('paths', entries)]:
        with (output / f'{name}.jsonl').open('x', encoding='utf-8', newline='\n') as stream:
            for row in rows:
                stream.write(json.dumps(row, ensure_ascii=False) + '\n')
    return summary


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sources', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    result = study(args.sources, args.output)
    print([s['events'] for s in result['symbtr']['scores']], result['diarmaqar']['stops'])
