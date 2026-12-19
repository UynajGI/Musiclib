import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import hashlib
import json
from math import ceil
from pathlib import Path
from shlex import quote
from statistics import median
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from time import perf_counter

from examples.composer_series_peer import run_oz
from Services.Composer import interval_series, optimize_sequence, search_sequence
from Services.Composer.budget_search import run_partitioned


SOURCES = {
    'Parallel-Search.oz': 'd7e9494c22df8b76f596a2922b6c3090b2e59f6ab2ad3e5d829f9bd924fb0c6f',
    'Heuristic-Constraints.oz': '74cb138325fff5dbdeb19329b1187588d091306ce26520f895ed7fb76784e8e7',
}
SCALE = (60, 62, 64, 65, 67, 69, 71, 72)


def sample(n, start, peak, end):
    return [round(start+(peak-start)*x/0.75 if x <= 0.75 else peak+(end-peak)*(x-0.75)/0.25)
            for x in (i/(n-1) for i in range(n))]


CONTOUR = sample(12, 72, 57, 60)
MOTIF = sample(4, 60, 64, 60)


def programs(source):
    series, examples = [], []
    for (name, digest), lines in zip(SOURCES.items(), (series, examples), strict=True):
        data = (source/name).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError('expected Strasheela 852598b '+name)
        lines.extend(data.decode('latin1').splitlines())
    header = 'functor\nimport FD FS Space System Application\n'
    yield header+'define\n'+'\n'.join(series[21:53])+'''
proc {Script Xs} {AllIntervalSeries 24 _ Xs} end
fun {Pitches Xs} Xs end
'''
    header += '''Score at 'x-ozlib://anders/strasheela/source/ScoreCore.ozf'
GUtils at 'x-ozlib://anders/strasheela/source/GeneralUtils.ozf'
LUtils at 'x-ozlib://anders/strasheela/source/ListUtils.ozf'
Pattern at 'x-ozlib://anders/strasheela/Pattern/Pattern.ozf'
SDistro at 'x-ozlib://anders/strasheela/source/ScoreDistribution.ozf'
H at 'x-ozlib://anders/strasheela/Heuristics/Heuristics.ozf'
Fenv at 'x-ozlib://anders/strasheela/Fenv/Fenv.ozf'
define
fun {Pitches S} {S map($ getPitch test:isNote)} end
'''+'\n'.join(examples[37:43])+'\n'
    for i, (a,b) in enumerate(((57,82), (97,128), (140,164), (177,199), (214,243)), 1):
        body = '\n'.join(examples[a-1:b]).replace('{SDistro.exploreOne', 'Script = {SDistro.makeSearchScript')
        if i in (3, 5):
            samples = CONTOUR if i == 3 else MOTIF
            curve = body[body.index('{Fenv.linearFenv'):].split('}')[0]+'}'
            body += '\n{Map {'+curve+' toList($ '+str(len(samples))+')} FloatToInt} = '+str(samples).replace(',', '')
        yield header+body+'\n'


DRIVER = '''
Count = {NewCell 0}
fun {Visit S Root}
   if @Count >= Limit then cutoff
   else
      Count := @Count+1
      case {Space.ask S} of failed then empty
      [] succeeded then Row = {Pitches {Space.merge S}} in
         if Collect then
            {System.show @Count}
            {ForAll Row System.show}
            empty
         else Row end
      [] alternatives(2) then
         if Root andthen Partition \\= 0 then
            {Space.commit S Partition}
            {Visit S false}
         else C = {Space.clone S} in
            {Space.commit S 1}
            case {Visit S false} of empty then
               {Space.commit C 2}
               {Visit C false}
            [] Result then Result end
         end
      end
   end
end
Answer = {Visit {Space.new Script} true}
{System.show @Count}
case Answer of cutoff then {System.show 0}
[] empty then {System.show 1}
else {System.show 2} {ForAll Answer System.show} end
{Application.exit 0}
end
'''


def seed_logger(engine, directory):
    wrapper = Path(directory)/'engine.sh'
    wrapper.write_text('''#!/bin/bash
set -o pipefail
''' + quote(str(engine)) + r''' "$@" 2>&1 | while IFS= read -r line; do
    case "$line" in
        'Initialise random seed: '|'> od -An -N2 -i /dev/random') continue ;;
        *) printf '%s\n' "$line" ;;
    esac
done
''', encoding='utf-8')
    wrapper.chmod(0o700)
    return wrapper


def execute(program, paths, branch, budget, collect):
    build, engine, modules = paths
    program += f'Limit = {budget}\nPartition = {branch}\nCollect = {str(collect).lower()}\n'+DRIVER
    with TemporaryDirectory() as directory:
        if 'setRandomGeneratorSeed' in program:
            engine = seed_logger(engine, directory)
        return run_oz(program, build, engine, 180, modules)


def native(program, paths, branch, budget):
    (nodes, code, *row), seconds = execute(program, paths, branch, budget, False)
    if not 0 <= nodes <= budget or (code == 2) != bool(row) or code not in (0,1,2):
        raise ValueError('invalid Mozart report')
    return dict(branch=branch, budget=budget, nodes=nodes, seconds=seconds, witness=row or None,
                status=('max_nodes', 'infeasible', 'feasible')[code])


def candidates(case, prefix):
    pitches = range(36, 85)
    if case == 1 and prefix:
        return [x for x in pitches if abs(x-prefix[-1]) <= 2]
    if case == 2:
        return [x for x in pitches if x not in prefix]
    return pitches


def preference(case, prefix, x):
    i = len(prefix)
    penalty = 0
    if case == 1 and i:
        penalty = int(x >= prefix[-1])
    if case in (2, 3):
        penalty = min(abs(x-y) for y in SCALE) if case == 2 else 2*abs(x-CONTOUR[i])
        if i >= 4:
            penalty += abs(x-prefix[-4])
    if case == 4 and i:
        penalty = int(x == prefix[-1])
    if case == 5 and i % 4:
        penalty = abs(x-prefix[-1]-(MOTIF[i%4]-MOTIF[i%4-1]))
    return -penalty, -abs(x-60)


def check(case, row):
    if case == 0:
        if (sorted(row) != list(range(24)) or row[0] != 0 or row[-1] != 12 or
                sorted((b-a) % 24 for a,b in zip(row,row[1:])) != list(range(1,24))):
            raise ValueError('invalid all-interval series')
        return None
    if len(row) != (7 if case == 1 else 12) or not all(36 <= p <= 84 for p in row):
        raise ValueError('invalid pitch or length')
    intervals = [b-a for a,b in zip(row,row[1:])]
    if case == 1:
        if max(map(abs, intervals)) > 2:
            raise ValueError('invalid melodic distance')
        return 100*sum(d < 0 for d in intervals)
    if case == 4:
        return 100*sum(d != 0 for d in intervals)
    if case == 5:
        return sum(100-2*abs(d-(MOTIF[i%4+1]-MOTIF[i%4])) for i,d in enumerate(intervals) if i%4 != 3)
    periodic = sum(100-2*abs(x-y) for x,y in zip(row,row[4:]))
    if case == 2:
        if len(set(row)) != 12:
            raise ValueError('repeated pitch')
        return periodic + sum(max(100-2*abs(x-y) for y in SCALE) for x in row)
    return periodic + 2*sum(100-2*abs(x-y) for x,y in zip(row,CONTOUR,strict=True))


def _guided_order(case, seed):
    if seed is None:
        return partial(preference, case)
    if type(seed) is not int or seed < 1:
        raise ValueError('expected a positive Musiclib seed')
    key = str(seed).encode('ascii')
    if len(key) > 64:
        key = hashlib.sha256(key).digest()

    def order(prefix, x):
        score, _ = preference(case, prefix, x)
        tie = 0
        if case == 2:
            # Leave room for three distinct pitches per position in the four-note cycle.
            tie = -abs(x-prefix[-4]) if len(prefix) >= 4 else min([3, *(abs(x-y) for y in prefix)])
        if case == 1:
            tie = min(0, x-36-(6-len(prefix)))
        if case == 5:
            start = len(prefix) % 4
            remaining = [x+y-MOTIF[start] for y in MOTIF[start:]]
            tie = min(0, min(remaining)-36, 84-max(remaining))
        rank = hashlib.blake2b(bytes((*prefix, x)), key=key, digest_size=8).digest()
        return score, tie, rank

    return order


def melody(case, budget, guided, *, seed=None):
    return search_sequence(7 if case == 1 else 12, partial(candidates, case), max_nodes=budget,
                           preference=_guided_order(case, seed) if guided else None)


SCORE_CEILING = {1: 600, 2: 2000, 3: 3200, 4: 1100, 5: 900}


def ranked(case, budget, nodes, complete, rows):
    if not 0 <= nodes <= budget or (not complete and nodes != budget):
        raise ValueError('invalid node count')
    improvements = []
    seen = set()
    previous = 0
    for node, row in rows:
        if not previous < node <= nodes or tuple(row) in seen:
            raise ValueError('duplicate solution or invalid discovery node')
        previous = node
        seen.add(tuple(row))
        score = check(case, row)
        cost = SCORE_CEILING[case]-score
        if not improvements or improvements[-1]['cost'] > cost:
            improvements.append(dict(node=node, witness=row, score=score, cost=cost))
    return dict(status='feasible' if seen else 'infeasible' if complete else 'max_nodes',
                nodes=nodes, max_nodes=budget, stop='exhausted' if complete else 'max_nodes',
                solutions=len(seen), improvements=improvements,
                first=improvements[0] if seen else None, best=improvements[-1] if seen else None)


def optimize_musiclib(case, budget, *, seed=None):
    length = 7 if case == 1 else 12
    def order(prefix, x):
        score, tie = preference(case, prefix, x)
        if case == 2 and prefix:
            return score, min(abs(x-y) for y in prefix), tie
        return score, 0, tie

    initial = _guided_order(case, seed)
    result = optimize_sequence(length, partial(candidates, case), max_nodes=budget,
                               cost=lambda row: SCORE_CEILING[case]-check(case, row),
                               preference=initial, continuation_preference=order if seed is None else initial)
    if seed is not None:
        result['seed'] = seed
    for step in result['improvements']:
        step['score'] = SCORE_CEILING[case]-step['cost']
    return result


def optimize_native(case, program, paths, budget):
    data, seconds = execute(program, paths, 0, budget, True)
    width = 8 if case == 1 else 13
    if len(data) < 2 or (len(data)-2) % width or data[-1] not in (0, 1):
        raise ValueError('invalid Mozart traversal')
    rows = ((data[i], data[i+1:i+width]) for i in range(0, len(data)-2, width))
    result = ranked(case, budget, data[-2], bool(data[-1]), rows)
    return dict(result, oz_process_seconds=seconds)


def measure(search):
    from resource import RUSAGE_CHILDREN, RUSAGE_SELF, getrusage

    started = perf_counter()
    try:
        result = search()
    except (TimeoutExpired, RuntimeError, OSError, ValueError) as error:
        status = 'timeout' if isinstance(error, TimeoutExpired) else 'invalid' if isinstance(error, ValueError) else 'failed'
        result = dict(status=status, error=str(error)[-800:])
    seconds = perf_counter()-started
    own = getrusage(RUSAGE_SELF).ru_maxrss
    children = getrusage(RUSAGE_CHILDREN).ru_maxrss
    return dict(result, wall_seconds=seconds, peak_rss_kib=max(own, children),
                worker_peak_rss_kib=own, child_peak_rss_kib=children)


def isolated(search):
    # Linux reports a lifetime high-water mark, so each side gets a fresh worker.
    with ProcessPoolExecutor(max_workers=1) as pool:
        return pool.submit(measure, search).result()


def replay(case, program, paths, witness):
    values = str(witness).replace(',', '')
    if case:
        point = program.index('unit}', program.index('MyScore = {Score.make'))+5
        program = program[:point]+'\n{Pitches MyScore} = '+values+'\n'+program[point:]
    else:
        program = program.replace('{AllIntervalSeries 24', 'Xs = '+values+' {AllIntervalSeries 24')
    result = native(program, paths, 0, 1)
    if result['witness'] != witness:
        raise ValueError('Mozart rejected witness')
    return result['seconds']


def compare(case, program, paths, budget, workers, *, musiclib_seed=None):
    searches = dict(strasheela=partial(run_partitioned, partial(native, program, paths),
                                       max_nodes=budget, workers=workers))
    if case:
        searches.update(musiclib=partial(melody, case, budget, True, seed=musiclib_seed),
                        ascending=partial(melody, case, budget, False))
    else:
        searches['musiclib'] = partial(interval_series, 24, max_nodes=budget, workers=workers)
        if workers == 2:
            searches['musiclib_dynamic'] = partial(interval_series, 24, max_nodes=budget, workers=workers,
                                                    scheduling='dynamic')
    results = {name: isolated(search) for name, search in searches.items()}
    for name, result in results.items():
        try:
            for part in result.get('partitions', []):
                if part['witness'] is None:
                    continue
                part['score'] = check(case, part['witness'])
                if case:
                    part['cost'] = SCORE_CEILING[case]-part['score']
                if name != 'strasheela':
                    part['oz_replay_seconds'] = replay(case, program, paths, part['witness'])
        except (TimeoutExpired, RuntimeError, OSError, ValueError) as error:
            result.update(status='invalid', error=str(error)[-800:])
    print(case, budget, workers, {k:(r['status'],r.get('nodes'),round(r['wall_seconds'],5))
                                  for k,r in results.items()}, flush=True)
    return dict(case=case, workers=workers, budget=budget, **results)


def seeded(program, seed):
    marker = '{GUtils.setRandomGeneratorSeed 0}'
    if seed < 1 or program.count(marker) != 1:
        raise ValueError('expected one Strasheela seed and a positive replacement')
    return program.replace(marker, '{GUtils.setRandomGeneratorSeed '+str(seed)+'}')


def pair(case, program, paths, budget, seed, *, seed_musiclib=False):
    source = seeded(program, seed)
    jobs = [('musiclib', partial(optimize_musiclib, case, budget, seed=seed if seed_musiclib else None)),
            ('strasheela', partial(optimize_native, case, source, paths, budget))]
    if seed % 2 == 0:
        jobs.reverse()
    results = {name: isolated(search) for name, search in jobs}
    musiclib, native_result = results['musiclib'], results['strasheela']
    if musiclib['status'] == 'feasible':
        try:
            musiclib['oz_replay_seconds'] = replay(case, source, paths, musiclib['best']['witness'])
        except (TimeoutExpired, RuntimeError, OSError, ValueError) as error:
            musiclib.update(status='invalid', error=str(error)[-800:])
    paired = all(r['status'] == 'feasible' for r in results.values())
    delta = {key: musiclib[key]['cost']-native_result[key]['cost'] if paired else None for key in ('first', 'best')}
    print('optimization', case, seed, budget, delta, flush=True)
    return dict(case=case, seed=seed, workers=1, budget=budget, cost_delta=delta, **results)


def summary(pairs):
    result = dict(attempts=len(pairs))
    for name in ('musiclib', 'strasheela'):
        runs = [p[name] for p in pairs]
        valid = [r for r in runs if r['status'] == 'feasible']
        times = sorted(r['wall_seconds'] for r in valid)
        result[name] = dict(feasible=len(valid), unique_best=len({tuple(r['best']['witness']) for r in valid}),
                            median_seconds=median(times) if times else None,
                            p95_seconds=times[ceil(.95*len(times))-1] if times else None,
                            peak_rss_kib=max(r['peak_rss_kib'] for r in runs))
    for key in ('first', 'best'):
        deltas = [p['cost_delta'][key] for p in pairs if p['cost_delta'][key] is not None]
        result[key] = dict(paired=len(deltas), lower=sum(d < 0 for d in deltas), equal=deltas.count(0),
                           higher=sum(d > 0 for d in deltas), range=[min(deltas), max(deltas)] if deltas else None)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    for name in ('build', 'engine', 'modules'):
        parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--optimization-nodes', type=int, default=4096)
    parser.add_argument('--seeds', type=int, nargs='+', default=list(range(1, 11)))
    parser.add_argument('--seed-musiclib', action='store_true',
                        help='Use each paired seed to break equal-cost Musiclib pitch choices.')
    args = parser.parse_args()
    if args.optimization_nodes < 0 or min(args.seeds) < 1 or len(set(args.seeds)) != len(args.seeds):
        parser.error('expected nonnegative node budget and distinct positive seeds')
    paths = args.build.resolve(), args.engine.resolve(), args.modules.resolve()
    cases, pairs = [], []
    for case, program in enumerate(programs(args.source)):
        if case:
            baseline = compare(case, seeded(program, args.seeds[0]), paths, 32, 1,
                               musiclib_seed=args.seeds[0] if args.seed_musiclib else None)
            cases.append(dict(baseline, seed=args.seeds[0]))
            pairs.extend(pair(case, program, paths, args.optimization_nodes, seed,
                              seed_musiclib=args.seed_musiclib) for seed in args.seeds)
        else:
            for budget in (16, 100000, 200000):
                for workers in (1, 2):
                    cases.append(compare(case, program, paths, budget, workers))
    report = dict(source_sha256=SOURCES, contour=CONTOUR, motif=MOTIF, cases=cases,
                  score_ceiling=SCORE_CEILING, cost_delta='musiclib - strasheela',
                  optimization=pairs, summary=summary(pairs),
                  by_case={c: summary([p for p in pairs if p['case'] == c]) for c in SCORE_CEILING})
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(report, out, separators=(',', ':'))


if __name__ == '__main__':
    main()
