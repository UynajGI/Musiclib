"""Run the optional upstream comparison and Lean certificate checks on the audit host."""

import argparse
import ast
import copy
import hashlib
import json
import math
from pathlib import Path

from Services.Composer.composer import build_score, digest as composer_digest
from Services.Composer.generator import solve
from Services.Composer.generator_example import plans
from Services.Composer.generator_plan import Plan
from .benchmark import add_composer_rule, audit_candidate, make_task, score_distribution


def metrics(path):
    import numpy as np
    import pretty_midi

    sha = hashlib.sha256(path.read_bytes()).hexdigest()
    if sha != '8977edef8b8247193268bd34883921a3cffe1b3e63034419359a6e2602d488df':
        raise ValueError('mgeval source hash mismatch')
    source = '\n'.join(line if not line.lstrip().startswith('print ') else line.replace('print ', 'print(', 1) + ')'
                       for line in path.read_text(encoding='utf-8').splitlines())
    cls = next(node for node in ast.parse(source).body if isinstance(node, ast.ClassDef) and node.name == 'metrics')
    methods = [node for node in cls.body if isinstance(node, ast.FunctionDef)
               and node.name in ('pitch_range', 'total_used_pitch')]
    namespace = {'np': np}
    exec(compile(ast.Module(body=methods, type_ignores=[]), str(path), 'exec'), namespace)
    generated = [[60, 62, 65], [55, 55, 55], [60, 72, 67, 72]]
    reference = [[60, 61, 62], [67, 68, 69]]
    train = [[48, 49, 50], [48, 50, 52]]
    result = score_distribution(generated, reference, train)
    samples = []
    for notes in generated + reference:
        midi = pretty_midi.PrettyMIDI()
        track = pretty_midi.Instrument(0)
        midi.instruments.append(track)
        for i, note in enumerate(notes):
            track.notes.append(pretty_midi.Note(80, note, i * 0.25, (i + 1) * 0.25))
        row = {'pitches': notes}
        for method, expected in [('pitch_range', max(notes) - min(notes)), ('total_used_pitch', len(set(notes)))]:
            value = int(namespace[method](None, {'pretty_midi': midi}))
            if value != expected:
                raise ValueError((method, value, expected))
            row[method] = value
        samples.append(row)
    for key, muspy in [('pitch_range', 'pitch_range'), ('total_used_pitch', 'n_pitches_used')]:
        gap = abs(np.mean([x[key] for x in samples[:3]]) - np.mean([x[key] for x in samples[3:]]))
        for name in ('mgeval_' + key, 'muspy_' + muspy):
            if not math.isclose(result[name + '_mean_gap'], gap, abs_tol=1e-10):
                raise ValueError(name)
    def project(seq):
        steps = [(b - a) % 12 for a, b in zip(seq, seq[1:])]
        return (steps.count(1) - steps.count(2)) / len(steps) / math.sqrt(2)
    x, y = [project(s) for s in generated], [project(s) for s in reference]
    expected = (np.mean(x) - np.mean(y)) ** 2 + (np.std(x, ddof=1) - np.std(y, ddof=1)) ** 2
    if not math.isclose(result['symbolic_frechet_distance'], expected, abs_tol=1e-10):
        raise ValueError('analytic one-dimensional Frechet check failed')
    return {'commit': '1059c5a4c4128a15812376e2f62dce650e55cd96', 'sha256': sha, 'samples': samples,
            'training': train, 'generated_count': len(generated), 'analytic_distance': expected, 'actual': result}


def fixtures():
    mono = Plan(key='C major', meter=(3, 4), sections=[('A', 1)], parts={'lead': (60, 72)}).harmony(['I'])
    steps = add_composer_rule(mono, 'steps', 'melodic', 'lead', allowed=[-2, -1, 0, 1, 2])
    mode = add_composer_rule(mono, 'pentatonic', 'pitch', 'lead', allowed=[0, 2, 4, 7, 9], modulo_octave=True)
    duo = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
               parts={'hi': (60, 76), 'lo': (48, 60)}).harmony(['I'])
    space = add_composer_rule(duo, 'space', 'vertical', 'hi', 'lo', allowed=[12, 16, 19])
    four = Plan(key='C major', meter=(2, 4), sections=[('close', 1)],
                parts={'s': (60, 79), 'a': (55, 74), 't': (48, 67), 'b': (40, 60)}).progression(
                    [(1, 'V7'), (1, 'I')], cadence='perfectAuthentic', chorale=True)
    yield 'range', mono, ['I'], [[60, 64, 72]], [[60, 64, 73]]
    yield 'steps', steps, ['I'], [[60, 62, 64]], [[60, 63, 64]]
    yield 'pentatonic', mode, ['I'], [[60, 64, 72]], [[60, 65, 72]]
    yield 'space', space, ['I'], [[60, 67], [48, 48]], [[60, 68], [48, 48]]
    yield 'resolution', four, ['V7', 'I'], [[71, 72], [65, 64], [62, 60], [43, 48]], [[71, 72], [65, 67], [62, 60], [43, 48]]


def check_case(root, name, plan, harmony, score, rule, valid):
    task = make_task(name, 'constrained_generation', plan, source_group=name, split='dev',
                     rules=[rule], harmony=harmony, lean_audit={'target': str(root / (name + '.lean')),
                                                               'lean_root': str(Path(__file__).resolve().parents[2])})
    result = audit_candidate(task, score)
    if (result.reward != int(valid) or not result.rule_results[0]['applicable']
            or result.rule_results[0]['valid'] != valid or result.audit['status'] != 'kernel_and_axioms_checked'
            or result.audit['score_sha256'] != composer_digest(score)
            or result.audit['source_sha256'] != result.certificate['source_sha256']):
        raise ValueError((name, result.status, result.rule_results, result.counterexamples[:2]))
    catalog = json.loads(Path(__file__).with_name('rules.json').read_text(encoding='utf-8'))
    entry = next(item for item in catalog['entries'] if item['id'] == rule)
    if entry['declaration'].format(index=0) not in result.certificate['expected']:
        raise ValueError(f'{name}: missing catalog declaration')
    if not valid:
        failures = result.rule_results[0]['violations']
        if not any(v.get('events') or v.get('event') or v.get('variables') for v in failures):
            raise ValueError(f'{name}: missing event location')
    (root / (name + '.json')).write_text(json.dumps({'task': task, 'score': score, 'result': result.to_dict()},
                                                   ensure_ascii=False, indent=2), encoding='utf-8')
    return {'id': name, 'reward': result.reward, 'declarations': len(result.audit['axioms']),
            'expected': result.certificate['expected'], 'score_hash': result.audit['score_sha256'],
            'source_hash': result.audit['source_sha256']}


def kernel(root):
    rows = []
    for rule, plan, harmony, good, bad in fixtures():
        original = build_score(good)
        changed = build_score(bad)
        rows.append(check_case(root, rule + '-pass', plan, harmony, original, rule, True))
        rows.append(check_case(root, rule + '-fail', plan, harmony, changed, rule, False))
        if any(rows[-1][k] == rows[-2][k] for k in ('score_hash', 'source_hash')):
            raise ValueError('stale certificate accepted')
        missing = copy.deepcopy(original)
        del missing['voices'][0][0]['pitch']
        task = make_task(rule, 'constrained_generation', plan, source_group=rule, split='dev', rules=[rule], harmony=harmony)
        if audit_candidate(task, missing).parseable:
            raise ValueError('missing pitch accepted')
    plan = plans()[1]
    work = solve(plan, seed=0, max_nodes=50000, max_solutions=1).candidates[0]
    rows.append(check_case(root, 'composer-example', plan, work.harmony, work.score, 'range', True))
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--mgeval-core', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    if args.mgeval_core:
        values = metrics(args.mgeval_core)
        (args.output / 'metrics.json').write_text(json.dumps(values, indent=2), encoding='utf-8')
        print('metrics', values['analytic_distance'], flush=True)
    records = kernel(args.output)
    (args.output / 'kernel.json').write_text(json.dumps(records, indent=2), encoding='utf-8')
    print('kernel', len(records), sum(r['declarations'] for r in records))
