import argparse
import gzip
import json
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import chain, zip_longest
from pathlib import Path

from ..benchmark import canonical, digest
from .bank_plan import registration
from .dcml import COLLECTIONS
from .pilot import save
from .rebuild import BINDINGS, checked, write_rows
from .structure import parse, project, verify, voice


def sample(groups, count):
    pools = defaultdict(list)
    for group in sorted(groups, key=lambda g: digest(g['work'])):
        pools[group['collection']].append(group)
    ordered = [g for g in chain.from_iterable(zip_longest(*(pools[k] for k in sorted(pools)))) if g]
    if not 0 < count <= len(ordered):
        raise ValueError('invalid group count')
    return ordered[:count]


def windows(record):
    by_bar = defaultdict(set)
    for e in record['events']:
        if not e['rest'] and not e['grace'] and not e['cue']:
            by_bar[e['mc']].add(voice(e))
    found, attempts = {}, Counter()
    starts = [m for m in sorted(by_bar) if m+1 in by_bar]
    for first in starts[:12]:
        available = []
        for key in sorted(by_bar[first] & by_bar[first+1]):
            test = project(record, first, first+1, [key])
            if test['losses'] or test['counts']['tracks'] != 1:
                attempts.update(test['losses'] or ['split_chord'])
                continue
            available.append(key)
        for size in (1, 2, 4):
            if size in found or len(available) < size:
                continue
            projection = project(record, first, first+1, available[:size])
            if projection['losses'] or projection['counts']['tracks'] != size:
                attempts.update(projection['losses'] or ['split_chord'])
                continue
            result = verify(record, projection)
            if not result['ok'] or not result['checked_events']:
                raise ValueError('failed selected window replay')
            found[size] = projection
        if len(found) == 3:
            break
    return list(found.values()), attempts


def process(args):
    group, root, directory = args
    rows = []
    for info in group['files']:
        key = group['collection']
        row = dict(work=group['work'], collection=key, path=info['path'], sha256=info['sha256'],
                   status='excluded', reason=info['excluded'], windows=[])
        rows.append(row)
        if info['excluded']:
            continue
        path = root/key/info['path']
        checked(path, info['sha256'])
        try:
            record = parse(path, key)
        except ValueError as exc:
            row.update(status='parse_error', reason=str(exc))
            continue
        if record['sha256'] != info['sha256'] or record.get('companions'):
            raise ValueError('source not bound to inventory: '+info['path'])
        if record['fidelity']['ok'] and not verify(record, record)['ok']:
            raise ValueError('failed full projection replay')
        selected, reasons = windows(record)
        record['selections'] = selected
        contents = canonical(record)
        checksum = digest(record)
        with (directory/(checksum+'.json.gz')).open('xb') as out:
            out.write(gzip.compress(contents, compresslevel=1, mtime=0))
        row.update(status='parsed', structure=checksum, counts=record['counts'], events=len(record['events']),
                   measures=len(record['measures']), missing=record['missing'], losses=record['losses'],
                   complete_projection=record['fidelity']['ok'], rejected_windows=reasons,
                   windows=[p['counts']['scoring_voices'] for p in selected])
    return rows


def summarize(rows, groups):
    works = defaultdict(list)
    for row in rows:
        works[row['work']].append(row)
    stats = {}
    for key in sorted({g['collection'] for g in groups}):
        entries = [works[g['work']] for g in groups if g['collection'] == key]
        totals = Counter()
        for files in entries:
            parsed = [f for f in files if f['status'] == 'parsed']
            totals['groups'] += 1
            totals['parsed'] += bool(parsed)
            totals['complete_file'] += any(f['complete_projection'] for f in parsed)
            totals['multi_notated'] += any(f['counts']['notated_voices'] > 1 for f in parsed)
            for size in (1, 2, 4):
                totals[str(size)] += any(size in f['windows'] for f in parsed)
        stats[key] = totals
    return dict(collections=stats, groups=len(groups), files=sum(bool(r['path']) for r in rows),
                statuses=Counter(r['status'] for r in rows), events=sum(r.get('events', 0) for r in rows),
                parse_errors=Counter(r['reason'] for r in rows if r['status'] == 'parse_error'),
                projection_losses=Counter(x for r in rows for x in r.get('losses', [])), eligible_new=0,
                selection='first 12 adjacent sounding measure pairs; first faithful notated voices per size')


def run(inventory, binding, dcml, openscore, output, pilot, workers):
    index = json.loads(checked(inventory/'index.json', binding))
    if index['inputs'] != BINDINGS:
        raise ValueError('inventory source mismatch')
    data = checked(inventory/'inventory.jsonl', index['files']['inventory.jsonl'])
    groups = [json.loads(line) for line in data.splitlines()]
    if pilot:
        groups = sample(groups, 100)
    output.mkdir(mode=0o700, exist_ok=False)
    directory = output/'structures'
    directory.mkdir(mode=0o700)
    args = [(g, dcml if g['collection'] in COLLECTIONS else openscore, directory) for g in groups]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        rows = list(chain.from_iterable(pool.map(process, args)))
    report = summarize(rows, groups)
    eligibility = []
    for g in groups:
        files = [f for f in rows if f['work'] == g['work']]
        sizes = sorted({size for f in files for size in f['windows']})
        eligibility.append(dict(work=g['work'], collection=g['collection'], window_voices=sizes,
                                eligible_new=False, reason=g['reason']))
    checks = {'movements.jsonl': write_rows(output/'movements.jsonl', rows),
              'eligibility.jsonl': write_rows(output/'eligibility.jsonl', eligibility),
              'fidelity.json': save(output/'fidelity.json', report)}
    return save(output/'index.json', dict(schema='musiclib.benchmark.p0.structure.1', inventory=binding,
                                          registry=digest(registration()), pilot=pilot, files=checks))


def main():
    parser = argparse.ArgumentParser()
    for name in ('inventory', 'binding', 'dcml', 'openscore', 'output'):
        parser.add_argument(name, type=str if name == 'binding' else Path)
    parser.add_argument('--pilot', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    print(run(**vars(parser.parse_args())))


if __name__ == '__main__':
    main()
