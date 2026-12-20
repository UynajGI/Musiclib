import argparse
import csv
import hashlib
import io
import re
import unicodedata
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from urllib.parse import quote

from Services.Composer.composer import build_score
from ..benchmark import digest
from .bank import develops, signatures, synthetic
from .human import proportion
from .learners import FAMILIES, SEVEN, train
from .pilot import evaluate, prepare, read, save
from .statistics import crossed

COLLECTIONS = {"mozart": "mozart_piano_sonatas", "beethoven": "beethoven_piano_sonatas",
               "chopin": "chopin_mazurkas", "chorales": "bach_chorales", "scarlatti": "scarlatti_sonatas"}
REVISIONS = {
    'mozart': '5337257a5318711e6302cfe85c3f1a6ade3c6271',
    'beethoven': 'ea7181bff88abc8713257234f7ec4033178c57a9',
    'chopin': '5931135e614985023b96de2a291c74b7ef90b287',
    'scarlatti': '7750a6086db69c48e5e65f71565d24bd0f68513a',
    'chorales': 'b8169ca06d9e183c59f317cce3b3b1e369f70d78',
}
OPTIONAL = {"chorales", "scarlatti"}
REQUIRED = {"mc", "quarterbeats", "duration_qb", "staff", "voice", "midi", "tied"}
LICENSES = {name: "CC0-1.0" if name == "chorales" else "CC-BY-NC-SA-4.0" for name in COLLECTIONS}


def work_id(collection, path):
    title = path.name.removesuffix('.tsv').removesuffix('.notes')
    if collection in ("chopin", "scarlatti"):
        return collection+'/'+title
    if collection == "chorales":
        match = re.fullmatch(r"\d+(?:bis)?\s+(.+)", title)
        if not match:
            raise ValueError("unrecognized chorale title: "+path.name)
        normalized = unicodedata.normalize('NFC', match.group(1)).casefold()
        return collection+"/"+" ".join(normalized.replace(",", " ").split())
    pattern = r'(K\d+)[-_]\d+' if collection == 'mozart' else r'(\d+)[-_]\d+'
    match = re.fullmatch(pattern, title, re.IGNORECASE)
    if not match:
        raise ValueError('unrecognized sonata movement: '+path.name)
    return collection+'/'+match.group(1)


def movement(path, collection):
    data = path.read_bytes()
    rows = csv.DictReader(io.StringIO(data.decode('utf-8-sig')), delimiter='\t')
    if not rows.fieldnames or REQUIRED-set(rows.fieldnames):
        raise ValueError('missing DCML notes columns: '+path.name)
    voices, removed = defaultdict(dict), Counter()
    intervals = defaultdict(list)
    total = 0
    for line, row in enumerate(rows, 2):
        total += 1
        if row.get("gracenote", "").strip():
            removed['grace'] += 1
            continue
        if not row['quarterbeats'].strip() or not row['duration_qb'].strip():
            removed['missing_time'] += 1
            continue
        start = Fraction(row['quarterbeats'])
        duration = Fraction(row['duration_qb'])
        pitch = Fraction(row['midi'])
        if duration <= 0 or pitch.denominator != 1 or not 0 <= pitch <= 127:
            removed['invalid_note'] += 1
            continue
        track = (int(row['staff']), int(row['voice']))
        intervals[track].append((start, start+duration, line))
        if row['tied'].strip() in ('-1', '0', '-1.0', '0.0'):
            removed['tie_continuation'] += 1
            continue
        voice = voices[track]
        if start in voice:
            removed['chord_lower'] += 1
            if voice[start]['midi'] >= pitch:
                continue
        voice[start] = dict(line=line, mc=row['mc'], quarterbeats=str(start), duration_qb=str(duration),
                            staff=track[0], voice=track[1], tied=row['tied'], midi=int(pitch))
    for track, voice in voices.items():
        events = sorted(intervals[track])
        last_end = None
        for i, (start, end, line) in enumerate(events):
            note = voice.get(start)
            overlap = ((last_end is not None and last_end > start)
                       or (i+1 < len(events) and events[i+1][0] < end))
            if overlap and note and note['line'] == line:
                note['overlap'] = True
                removed['overlapping_attack'] += 1
            last_end = end if last_end is None else max(last_end, end)
    uri = f"https://github.com/DCMLab/{COLLECTIONS[collection]}/blob/{REVISIONS[collection]}/notes/{quote(path.name)}"
    summary = dict(path=f'{collection}/notes/{path.name}', uri=uri, sha256=hashlib.sha256(data).hexdigest(),
                   rows=total, removed=dict(removed), attacks=sum(map(len, voices.values())),
                   gracenote_column="gracenote" in rows.fieldnames)
    return summary, [[v[k] for k in sorted(v)] for _,v in sorted(voices.items())]


def original_score(notes):
    starts = [Fraction(n['quarterbeats']) for n in notes]
    durations = [Fraction(n['duration_qb']) for n in notes]
    if any(n.get('overlap') or n['tied'].strip() in ('1', '1.0') for n in notes):
        return None
    if any(b-a != d for a,b,d in zip(starts[:-1], starts[1:], durations[:-1], strict=True)):
        return None
    return build_score([[dict(pitch=n['midi'], duration=[d.numerator,d.denominator])
                         for n,d in zip(notes,durations,strict=True)]])


def excerpt(voices, used, rhythm):
    for voice in voices:
        for i in range(len(voice)-7):
            notes = voice[i:i+8]
            pitches = [v['midi'] for v in notes]
            if not develops(pitches) or min(pitches) < 2 or max(pitches) > 125:
                continue
            if any(int(b['mc'])-int(a['mc']) not in (0,1) for a,b in zip(notes, notes[1:])):
                continue
            score = original_score(notes) if rhythm == 'original' else build_score([pitches])
            if score is None:
                continue
            keys = set(signatures(score))
            if keys & used:
                continue
            used.update(keys)
            return notes, score
    return None


def import_scores(root, synthetic_training, rhythm="quarters"):
    if rhythm not in ("quarters", "original"):
        raise ValueError("unknown DCML rhythm projection")
    used = {signature for r in synthetic_training for signature in signatures(r['score'])}
    groups = defaultdict(list)
    for collection in COLLECTIONS:
        if collection in OPTIONAL and not (root/collection).exists():
            continue
        paths = sorted((root/collection/'notes').glob('*.tsv'))
        if not paths:
            raise ValueError('no notes/*.tsv under '+collection)
        for path in paths:
            groups[work_id(collection, path)].append(path)
    records, inventory = [], []
    # Preserve the original corpus selections when optional collections are added.
    for work, paths in sorted(groups.items(), key=lambda pair: (pair[0].split("/")[0] in OPTIONAL, pair[0])):
        collection = work.split('/')[0]
        sources, chosen = [], None
        for path in paths:
            info, voices = movement(path, collection)
            sources.append(info)
            if chosen is None:
                candidate = excerpt(voices, used, rhythm)
                if candidate:
                    chosen = (info, *candidate)
        entry = dict(work=work, movements=sources, origin='score', attribution='DCMLab/'+COLLECTIONS[collection],
                     license=LICENSES[collection], training=False, evaluation=True, source_digest=digest(sources))
        inventory.append(entry)
        if chosen is None:
            entry['excluded'] = 'no eligible distinct eight-attack passage'
            continue
        info, notes, score = chosen
        entry.update(selected=info['path'], notes=notes, transformed=digest(score),
                     transformation='single_staff_voice_highest_attack_without_grace_or_tie_continuations; MIDI; two_4/4_bars_equal_quarters')
        if rhythm == "original":
            entry["transformation"] = "continuous_eight_attack_window_original_quarterbeats_and_durations"
        records.append(dict(id="dcml-"+digest(work)[:16], work=work, parent=work, collection=collection, rhythm=rhythm,
                            origin="score", adaptations=[], uri=info["uri"], license=LICENSES[collection],
                            permission='noncommercial research evaluation only', training=False, evaluation=True,
                            redistribute=False, split='ood', score=score, sha256=digest(score), kind='continuation', level='L1'))
    if not records:
        raise ValueError('no eligible works')
    return records, inventory


def summary(records, runs):
    counts = Counter(r['collection'] for r in records)
    report = {}
    for family, rows in runs.items():
        if [r['id'] for r in rows] != [r['id'] for r in records]:
            raise ValueError('response roster mismatch')
        by_collection = {}
        for group in sorted(counts):
            values = [row['success'] for r,row in zip(records,rows) if r['collection'] == group]
            by_collection[group] = proportion(sum(values),len(values))
        report[family] = dict(collections=by_collection, first=crossed(
            [row['success'] for row in rows], [family]*len(records), [r['work'] for r in records],
            5000, 17, [r['collection'] for r in records]),
            failures=dict(Counter(d['rule'] for row in rows for d in row['audit']['diagnostics'])))
    return dict(works=len(records), collections=dict(counts), models=report, scale='uncalibrated_ood')


def run(root, output, seed, binding, rhythm="quarters", families=FAMILIES):
    if binding is None:
        output.mkdir(parents=True, mode=0o700, exist_ok=False)
    else:
        if hashlib.sha256((output/'index.json').read_bytes()).hexdigest() != binding:
            raise ValueError('index mismatch')
        index = read(output/'index.json')
        for name in ('sources','inventory','protocol','weights','responses','summary'):
            if hashlib.sha256((output/(name+'.json')).read_bytes()).hexdigest() != index[name]:
                raise ValueError('archive mismatch: '+name)
        frozen_protocol = read(output/'protocol.json')
        seed = frozen_protocol['seed']
        families = tuple(frozen_protocol['families'])
        rhythm = frozen_protocol['rhythm']
    training = [r for r in synthetic(100, seed) if r['split']=='train']
    weights = {family:train(family, training) for family in families}
    records, inventory = import_scores(root, training, rhythm)
    tasks, protocol = prepare(training+records, seed, families)
    protocol.update(schema='musiclib.benchmark.v3.dcml', selection='fixed-initial', feedback='none', holdout=None,
                    inventory=digest(inventory), weights=digest(weights), purpose='noncommercial research evaluation only')
    protocol["rhythm"] = rhythm
    frozen = dict(sources=training+records, inventory=inventory, protocol=protocol, weights=weights)
    if binding is None:
        index = {k:save(output/(k+'.json'), v) for k,v in frozen.items()}
    else:
        for name, value in frozen.items():
            if digest(read(output/(name+'.json'))) != digest(value):
                raise ValueError('source, protocol or training changed: '+name)
    batch = [tasks[r['id']] for r in records]
    archived = read(output/'responses.json') if binding else None
    runs = {family:evaluate(model, batch, 'ood', archived[family] if archived else None) for family,model in weights.items()}
    report = summary(records, runs)
    report["rhythm"] = rhythm
    report["nonuniform_works"] = sum(len({tuple(e["duration"]) for e in r["score"]["voices"][0]}) > 1 for r in records)
    groups = Counter(row["work"].split("/")[0] for row in inventory)
    files = Counter(row["work"].split("/")[0] for row in inventory for _ in row["movements"])
    report.update(files=sum(len(r['movements']) for r in inventory), inventoried=len(inventory),
                  inventory_by_collection={name: dict(files=files[name], groups=groups[name],
                                                      selected=report["collections"].get(name, 0)) for name in groups},
                  excluded=[r["work"] for r in inventory if "excluded" in r],
                  licenses={r["work"].split("/")[0]: r["license"] for r in inventory},
                  training_count=len(training), training_origins=sorted({r['origin'] for r in training}))
    if binding is None:
        index['responses'] = save(output/'responses.json', runs)
        index['summary'] = save(output/'summary.json', report)
        return save(output/'index.json', index)
    if digest(read(output/'summary.json')) != digest(report):
        raise ValueError('result mismatch')
    return binding


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--seed', type=int, default=20261220)
    parser.add_argument('--replay')
    parser.add_argument("--rhythm", choices=("quarters", "original"), default="quarters")
    parser.add_argument("--families", type=int, choices=(3,7), default=3)
    args = parser.parse_args()
    print(run(args.directory, args.output, args.seed, args.replay, args.rhythm, SEVEN if args.families==7 else FAMILIES))


if __name__ == '__main__':
    main()
