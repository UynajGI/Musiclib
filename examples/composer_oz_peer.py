import argparse
from collections import Counter
from dataclasses import asdict
import hashlib
from importlib import import_module
import json
import os
from pathlib import Path
from statistics import median
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
TASKS = {'S3': 'canon', 'S4': 'harmonisation', 'S5': 'microtonal', 'S6': 'rhythm', 'S7': 'lsystem'}
SIDES = ('musiclib', 'oz')
AUX = '09e6ac736009e8aa926c83ef9eead978e5d0c5688319b66a15807d5c338f8bd5'


def task_module(task):
    return import_module(f'examples.composer_{TASKS[task]}_peer')


def problems(task, source, args):
    peer = task_module(task)
    if task == 'S3':
        raw = source.read_bytes()
        if hashlib.sha256(raw).hexdigest() != peer.SOURCE:
            raise ValueError('unexpected Strasheela canon source')
        text = raw.decode('latin1')
        model = text[text.index('proc {Canon Args MyScore}'):text.index('%% Call solver')]
        for name, spec in peer.CASES.items():
            yield dict(name=name, spec=asdict(spec), max_nodes=args.nodes), peer._program(model, spec, None)
    elif task == 'S4':
        cases = list(peer.examples(source))
        if len(cases) != 3:
            raise ValueError('expected three harmonisation examples')
        for i, (prefix, melody, width) in enumerate(cases, 1):
            bars = sum(d for d, _ in melody) // width
            search = 'one' if bars > 4 else 'all'
            case = dict(name=str(i), melody=melody, width=width, bars=bars, search=search)
            yield case, peer.oz_program(prefix, melody, width, search)
    elif task == 'S5':
        text = peer.read_source(source, peer.SOURCE)
        aux = peer.read_source(source.parent / 'AuxDefs/AuxDefs.oz', AUX)
        db = source.parents[1] / 'contributions/anders/HarmonisedScore/source/databases/Partch.oz'
        intervals, _ = peer.database(peer.read_source(db, peer.PARTCH))
        base = peer.native_program(text, aux)
        for name, minimum in [('default', 2), ('max_two_skips', 7)]:
            program = base if minimum == 2 else base.replace('{MakeScript unit}',
                                                              '{MakeScript unit(maxMelodicSkipsPerVoice:7)}')
            yield dict(name=name, min_steps=minimum, intervals=intervals), program
    elif task == 'S6':
        for i, (body, lengths, repetitions) in enumerate(peer.problems(source.read_bytes()), 1):
            case = dict(name=str(i), lengths=lengths, repetitions=repetitions, budget_ms=args.budget_ms,
                        lower_bound=len(lengths)-1)
            yield case, peer.oz_program(peer.oz_prefix(body, lengths, repetitions), args.budget_ms)
    elif task == 'S7':
        prefix = peer.prefix(source)
        for n, reverse in ((2, False), (3, False), (4, True), (4, False)):
            case = dict(name=str(n) + ('_reverse' if reverse else ''), generation=n, reverse=reverse)
            yield case, peer.oz_program(prefix, n, reverse)


def motifs(case):
    peer = task_module('S7')
    axiom = (peer.Motif('down', 2, True), peer.Motif('repeat', 3, False))
    sequence = peer.parallel_rewrite(axiom, peer.rewrite, case['generation'])[-1]
    return sequence[::-1] if case['reverse'] else sequence


def solve(task, case):
    if task == 'S5':
        from Services.Composer import partch_progression
        return partch_progression(min_steps=case['min_steps'])
    if task == 'S6':
        from Services.Composer import optimize_rhythm
        return optimize_rhythm(case['lengths'], case['repetitions'], timeout_ms=case['budget_ms'])
    peer = task_module(task)
    if task == 'S3':
        result = peer.solve(peer.CASES[case['name']], max_nodes=case['max_nodes'])
        return dict(status=result.status, nodes=result.nodes, rhythms=result.rhythms,
                    notes=peer.extract(result.score) if result.status == 'solved' else None)
    if task == 'S4':
        return peer.solve_rows(case['melody'], case['width'], case['search'])
    if task == 'S7':
        score = peer.harmonize_motifs(motifs(case))
        return dict(status='feasible', **score) if score else dict(status='infeasible')
    raise ValueError(task)


def python_command(task, case):
    code = ('import json, sys; from examples.composer_oz_peer import solve; '
            'print(json.dumps(solve(sys.argv[1], json.loads(sys.argv[2])), allow_nan=False))')
    return [sys.executable, '-c', code, task, json.dumps(case)]


def parse_oz(task, case, output):
    peer = task_module(task)
    data = list(map(int, output.split()))
    if task == 'S3':
        return dict(status='solved', notes=peer.unpack(data, peer.CASES[case['name']]))
    if task == 'S4':
        return peer.unpack(data, case['bars'])
    if task == 'S5':
        return peer.unpack(data)
    if task == 'S6':
        return peer.unpack(data, case['lengths'], case['repetitions'], case['budget_ms'])
    if task == 'S7':
        return peer.unpack(data)
    raise ValueError(task)


def verify(task, case, result):
    peer = task_module(task)
    if task == 'S3':
        if result['status'] != 'solved':
            raise ValueError(result['status'])
        lines = [[tuple(note) for note in line] for line in result['notes']]
        return dict(feasible=True, **peer.check(peer.CASES[case['name']], lines))
    if task == 'S4':
        rows = sorted(map(tuple, result))
        peer.validate(case['melody'], case['width'], case['search'], rows)
        return dict(feasible=True, count=len(rows))
    if task == 'S5':
        summary = peer.verify(result, case['intervals'])
        if min(summary['upper_steps']) < case['min_steps']:
            raise ValueError('insufficient steps for variant')
        return dict(feasible=True, **summary)
    if task == 'S6':
        summary = peer.summarize(case['lengths'], case['repetitions'], result)
        if summary['best'] is None:
            return dict(feasible=False, **summary)
        return dict(feasible=True, optimal=summary['best']['cost'] == case['lower_bound'], **summary)
    if task == 'S7':
        if result == {'status': 'infeasible'} and case['reverse']:
            return dict(feasible=False)
        if case['reverse'] or result['status'] != 'feasible':
            raise ValueError('unexpected feasibility')
        peer.check(motifs(case), result)
        return dict(feasible=True, chords=len(result['chords']), notes=len(result['notes']))
    raise ValueError(task)


def measured(task, case, command, timeout):
    from examples.composer_fux_peer import measure_process
    record, result = measure_process(*command[:3], timeout, command[3])
    if record['status'] != 'ok':
        return record
    record['result'] = result
    if task == 'S3' and isinstance(result, dict) and result.get('status') == 'node_limit':
        record.update(status='node_limit')
        return record
    try:
        record['check'] = verify(task, case, result)
    except (ValueError, IndexError, KeyError, TypeError, ArithmeticError) as exc:
        record.update(status='invalid', error=repr(exc))
    else:
        if task == 'S6' and not record['check']['feasible']:
            record.update(status='timeout' if result['stop'] == 'timeout' else 'no_solution')
    return record


def match(task, case, pair):
    if any(pair[name]['status'] != 'ok' for name in SIDES):
        return False
    left, right = (pair[name] for name in SIDES)
    if task == 'S4' and case['search'] == 'all':
        return sorted(map(tuple, left['result'])) == sorted(map(tuple, right['result']))
    return left['check']['feasible'] == right['check']['feasible']


def summarize(rounds):
    from examples.composer_fux_peer import statistics
    summary = {}
    for name in SIDES:
        rows = [pair[name] for pair in rounds]
        summary[name] = dict(statistics(rounds, name), statuses=dict(Counter(r['status'] for r in rows)),
                             feasible=sum(r['status'] == 'ok' and r['check']['feasible'] for r in rows))
    differences = [pair['musiclib']['seconds'] - pair['oz']['seconds'] for pair in rounds if pair['matched']]
    return dict(attempts=len(rounds), matched=len(differences),
                median_musiclib_minus_oz_seconds=median(differences) if differences else None, **summary)


def paired(task, case, program, args):
    from examples.composer_fux_peer import measure_process, oz_environment
    env = oz_environment(args.build, args.engine, args.modules)
    rounds = []
    with TemporaryDirectory() as folder:
        src = Path(folder) / 'peer.oz'
        binary = src.with_suffix('.ozf')
        src.write_text(program, encoding='utf-8')
        compile_cmd = [args.engine, args.build / 'share/lib/ozc', '-c', src, '-o', binary]
        compilation, _ = measure_process(compile_cmd, folder, env, args.timeout, None)
        commands = dict(musiclib=(python_command(task, case), ROOT, None, json.loads),
                        oz=([args.engine, binary], folder, env, lambda data: parse_oz(task, case, data)))
        for i in range(args.process_runs):
            order = SIDES[::-1] if i % 2 else SIDES
            pair = dict(round=i+1, order=order)
            for name in order:
                if name == 'oz' and compilation['status'] != 'ok':
                    pair[name] = dict(status='compile_failed')
                else:
                    pair[name] = measured(task, case, commands[name], args.timeout)
            pair['matched'] = match(task, case, pair)
            if pair['matched'] and task == 'S6':
                costs = [pair[name]['check']['best']['cost'] for name in SIDES]
                pair['musiclib_minus_oz_cost'] = costs[0]-costs[1]
            rounds.append(pair)
    return dict(task=task, source_sha256=task_module(task).SOURCE, case=case, compile=compilation,
                program_sha256=hashlib.sha256(program.encode()).hexdigest(), rounds=rounds,
                summary=summarize(rounds))


def main():
    parser = argparse.ArgumentParser(description='Paired Linux subprocess measurements for Strasheela S3–S7')
    parser.add_argument('sources', type=Path, help='Strasheela examples directory')
    parser.add_argument('output', type=Path)
    for name in ('build', 'engine', 'modules'):
        parser.add_argument('--'+name, type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument('--tasks', nargs='+', choices=TASKS, default=list(TASKS))
    parser.add_argument('--process-runs', type=int, default=6)
    parser.add_argument('--timeout', type=float, default=60, help='wall seconds per process on both sides')
    parser.add_argument('--nodes', type=int, default=1000000, help='additional Musiclib S3 node ceiling')
    parser.add_argument('--budget-ms', type=int, default=5000, help='S6 optimization budget for both engines')
    args = parser.parse_args()
    if not hasattr(os, 'pidfd_open') or not sys.platform.startswith('linux'):
        parser.error('requires Linux with pidfd_open')
    if min(args.process_runs, args.nodes, args.budget_ms) < 1 or not 0 < args.timeout <= 2147483:
        parser.error('expected positive rounds and budgets, timeout at most 2147483 seconds')
    import resource
    report = dict(timeout_seconds=args.timeout, process_runs=args.process_runs, python=sys.version,
                  cpu_affinity=sorted(os.sched_getaffinity(0)), address_space_bytes=resource.getrlimit(resource.RLIMIT_AS)[0],
                  timing='process_start_through_exit_read_and_parse', cases=[])
    with args.output.open('x', encoding='utf-8') as out:
        for task in args.tasks:
            source, = args.sources.resolve().glob(f'0{task[1]}-*.oz')
            for case, program in problems(task, source, args):
                item = paired(task, case, program, args)
                report['cases'].append(item)
                print(task, case['name'], json.dumps(item['summary']), flush=True)
        report['passed'] = all(pair['matched'] for item in report['cases'] for pair in item['rounds'])
        json.dump(report, out, separators=(',', ':'), allow_nan=False)
    if not report['passed']:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
