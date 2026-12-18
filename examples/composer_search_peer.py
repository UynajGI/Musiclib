import argparse
from functools import partial
import hashlib
import json
from pathlib import Path
from shlex import quote
from tempfile import TemporaryDirectory

from examples.composer_series_peer import run_oz
from Services.Composer.budget_search import interval_series, run_partitioned, search_sequence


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
      [] succeeded then {Pitches {Space.merge S}}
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


def native(program, paths, branch, budget):
    build, engine, modules = paths
    program += f'Limit = {budget}\nPartition = {branch}\n'+DRIVER
    with TemporaryDirectory() as directory:
        if 'setRandomGeneratorSeed' in program:
            engine = seed_logger(engine, directory)
        (nodes, code, *row), seconds = run_oz(program, build, engine, 180, modules)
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


def melody(case, budget, guided):
    return search_sequence(7 if case == 1 else 12, partial(candidates, case), max_nodes=budget,
                           preference=partial(preference, case) if guided else None)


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


def compare(case, program, paths, budget, workers):
    results = dict(strasheela=run_partitioned(partial(native, program, paths), max_nodes=budget, workers=workers))
    if case:
        results.update(musiclib=melody(case, budget, True), ascending=melody(case, budget, False))
    else:
        results['musiclib'] = interval_series(24, max_nodes=budget, workers=workers)
        if workers == 2:
            results['musiclib_dynamic'] = interval_series(24, max_nodes=budget, workers=workers,
                                                          scheduling='dynamic')
    for name, result in results.items():
        for part in result['partitions']:
            if part['witness'] is not None:
                part['score'] = check(case, part['witness'])
                if name != 'strasheela':
                    part['oz_replay_seconds'] = replay(case, program, paths, part['witness'])
    print(case, budget, workers, {k:(r['status'],r['nodes'], round(r['wall_seconds'],5),
                                     r['partitions'][0].get('score')) for k,r in results.items()}, flush=True)
    return dict(case=case, workers=workers, budget=budget, **results)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    for name in ('build', 'engine', 'modules'):
        parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    paths = args.build.resolve(), args.engine.resolve(), args.modules.resolve()
    cases = []
    for case, program in enumerate(programs(args.source)):
        if case:
            cases.append(compare(case, program, paths, 32, 1))
        else:
            for budget in (16, 100000, 200000):
                for workers in (1, 2):
                    cases.append(compare(case, program, paths, budget, workers))
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(dict(source_sha256=SOURCES, contour=CONTOUR, motif=MOTIF, cases=cases), out, separators=(',', ':'))


if __name__ == '__main__':
    main()
