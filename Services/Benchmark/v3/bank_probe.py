import argparse
import gzip
import json
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

from Services.Composer.generator_plan import Plan
from ..benchmark import canonical, digest
from .bank_plan import FORMS, registration
from .pilot import save
from .rebuild import checked, write_rows
from .structure import verify
from .task_protocol import TASK_TYPES, adapter_request, compile_task, evaluate, witness_response


SIZES = {'solo': 1, 'duo': 2, 'four': 4}


def probe_record(original, projection, cell):
    window = projection['window']
    parts = {name[0] for name in window['voices']}
    bars = [m for m in original['measures'] if m['part'] in parts and window['first_mc'] <= m['mc'] <= window['last_mc']]
    if (not bars or len({m['meter'] for m in bars}) != 1 or any(m['pickup'] for m in bars)
            or not verify(original, projection)['ok']):
        raise ValueError('requires two aligned complete measures')
    score = deepcopy(projection['score'])
    size = len(score['voices'])
    if size != SIZES[cell['voices']] or size != projection['counts']['scoring_voices']:
        raise ValueError('voice mismatch')
    if any('tie' in e for v in score['voices'] for e in v):
        raise ValueError('ties not supported by task adapter')
    for vi, line in enumerate(score['voices']):
        for ei, event in enumerate(line):
            event['id'] = f'v{vi}-e{ei}'
    meter = [int(n.strip('()')) for n in bars[0]['meter'].split('/')]
    if len(meter) != 2:
        raise ValueError('compound meter not supported by task adapter')
    width = Fraction(bars[0]['duration_qb'])
    # This is a transport check only. The legacy plan requires a key and harmony even for range checks.
    plan = Plan(key='C major', meter=tuple(meter), sections=[('A', 2)],
                parts={f'p{i}': (0, 127) for i in range(size)})
    spec = dict(plan=plan.data, rules=['range', 'form_length'], harmony=['I', 'I'], tradition=cell['tradition'])
    kind = cell['task']
    if kind in ('continuation', 'local_edit'):
        parent = deepcopy(score)
        for line in parent['voices']:
            time = Fraction(0)
            for i, event in enumerate(line):
                if time == width:
                    if kind == 'continuation':
                        del line[i:]
                    else:
                        for item in line[i:]:
                            item['pitch'] = None
                    break
                time += Fraction(*event['duration'])
            else:
                raise ValueError('missing second measure')
        spec['input_score'] = parent
        if kind == 'local_edit':
            spec['window'] = dict(start=[width.numerator, width.denominator],
                                  end=[2*width.numerator, width.denominator])
    return dict(id='development-probe', kind=kind, split='dev', level=cell['level'], difficulty='unrated',
                axes=cell, evaluation=True, training=False, score=score, sha256=digest(score), specification=spec)


def probe(original, projection, cell):
    record = probe_record(original, projection, cell)
    task = compile_task(record)
    public = json.loads(canonical(adapter_request(task)))
    if original['sha256'][:24] in str(public) or record['sha256'] in str(public):
        raise ValueError('private identifier in public projection')
    response = witness_response(record, task)
    result = evaluate(public, response)
    if result['success'] != 1 or result['missing_evidence']:
        raise ValueError('public task replay failed')
    if evaluate(public, {'version': 1, 'voices': []})['success'] != 0:
        raise ValueError('invalid response accepted')
    return task['task_id']


def run(scan, binding, output):
    index = json.loads(checked(scan/'index.json', binding))
    plan = registration()
    if index['registry'] != digest(plan) or index['schema'] != 'musiclib.benchmark.p0.structure.1':
        raise ValueError('inconsistent scan registration')
    rows = checked(scan/'movements.jsonl', index['files']['movements.jsonl'])
    cells = plan['requirements']
    probes = {k: r['axes'] for k, r in cells.items() if k[0] in 'MCH' and r['axes']['extent'] == 'bars'}
    candidates, tested, errors = defaultdict(set), defaultdict(set), defaultdict(Counter)
    records = []
    for row in map(json.loads, rows.splitlines()):
        if not row['windows']:
            continue
        sha = row['structure']
        with gzip.open(scan/'structures'/(sha+'.json.gz'), 'rb') as stream:
            original = json.load(stream)
        if digest(original) != sha or original['sha256'] != row['sha256']:
            raise ValueError('changed structure')
        for projection in original['selections']:
            for name, cell in probes.items():
                if SIZES[cell['voices']] != projection['counts']['scoring_voices']:
                    continue
                work = row['work']
                candidates[name].add(work)
                if work in tested[name]:
                    continue
                entry = dict(work=work, structure=sha, cell=name, source_window=projection['window'],
                             purpose='development_io_only', eligible_new=False)
                try:
                    entry['task_digest'] = probe(original, projection, cell)
                except ValueError as exc:
                    entry['reason'] = str(exc)
                    errors[name][str(exc)] += 1
                else:
                    tested[name].add(work)
                records.append(entry)
    support = {name: dict(task=cell['task'], candidates=len(candidates[name]), replayed=len(tested[name]),
                          excluded=len(candidates[name]-tested[name]), attempt_errors=errors[name])
               for name, cell in probes.items()}
    static = {}
    for name, config in cells.items():
        cell = config['axes']
        missing = ['independent_source', 'difficulty_rubric', 'rule_binding', 'model_responses']
        if cell['tradition'] != 'western_tonal':
            missing.append('tradition_specific_scoring')
        if cell['extent'] not in {'bars', 'notes_chords'}:
            missing.append('structural_evidence')
        static[name] = dict(axes=cell, required=config['required'], missing=missing,
                            counts={f: 0 for f in FORMS}, deficit={f: plan['minimum']['per_cell'] for f in FORMS})
    output.mkdir(mode=0o700, exist_ok=False)
    hashes = {'probes.jsonl': write_rows(output/'probes.jsonl', records),
              'task-support.json': save(output/'task-support.json', dict(task_types=sorted(TASK_TYPES),
                                        scope='development_io_only', probes=support)),
              'coverage-static.json': save(output/'coverage-static.json', static)}
    return save(output/'index.json', dict(schema='musiclib.benchmark.p0.probe.1', scan=binding, files=hashes))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('scan', type=Path)
    parser.add_argument('binding')
    parser.add_argument('output', type=Path)
    print(run(**vars(parser.parse_args())))


if __name__ == '__main__':
    main()
