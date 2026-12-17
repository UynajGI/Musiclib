import argparse
import hashlib
import json
from pathlib import Path
import re

from examples.composer_series_peer import run_oz
from Services.Composer.rhythm_optimization import optimize_rhythm


SOURCE = '596c0cc3c220f3ca4a14bd2f4677a25a77d1615a41ee3f4f98c21f95c28bd40f'


def problems(source):
    if hashlib.sha256(source).hexdigest() != SOURCE:
        raise ValueError('expected the Strasheela 852598b rhythmic patterns example')
    text = source.decode('latin1')
    body = text[text.index('fun {RhythmicalPatterns Os Ps}'):text.index('{Explorer.object')]
    cases = re.findall(r'\{RhythmicalPatterns \[([\d ]+)\] \[([\d ]+)\]\}', text)
    if len(cases) != 3:
        raise ValueError('missing upstream problem')
    for lengths, repetitions in cases:
        yield body, list(map(int, lengths.split())), list(map(int, repetitions.split()))


def oz_prefix(body, lengths, repetitions):
    inputs = f'{lengths} {repetitions}'.replace(',', '')
    return '''functor
import FD FS Search System Application Property
Score at 'x-ozlib://anders/strasheela/source/ScoreCore.ozf'
LUtils at 'x-ozlib://anders/strasheela/source/ListUtils.ozf'
Pattern at 'x-ozlib://anders/strasheela/Pattern/Pattern.ozf'
SDistro at 'x-ozlib://anders/strasheela/source/ScoreDistribution.ozf'
define
''' + body + '''
Problem = {RhythmicalPatterns ''' + inputs + '''}
'''


def oz_recheck(prefix, witness, build, engine, modules):
    voices = str(witness['voices']).replace(',', '')
    program = prefix + '''
proc {Check N}
   S = {Problem}
in
   {Map {S getItems($)} fun {$ V} {Map {V collect($ test:isNote)} GetDuration} end} = ''' + voices + '''
   {HowManyDistinctStartTimes S N}
end
{ForAll {Search.base.one Check} System.show}
{Application.exit 0}
end
'''
    values, elapsed = run_oz(program, build, engine, 30, modules)
    if values != [sum(map(len, witness['voices'])) - witness['cost']]:
        raise ValueError('native constraints rejected the Musiclib witness')
    return dict(distinct=values[0], process_seconds=elapsed)


def oz_search(prefix, lengths, repetitions, build, engine, modules, budget_ms):
    program = prefix + '''
Script = {SDistro.makeSearchScript Problem unit(order:size value:min)}
Budget = ''' + str(budget_ms) + '''
Started = {Property.get 'time.total'}
fun {Elapsed} {Property.get 'time.total'} - Started end
Engine = {New Search.object script(Script CompareSolutions rcd:5)}
proc {SearchNext}
   case {Engine next($)} of [S] then
      {System.show 1}
      {System.show {Elapsed}}
      {System.show {HowManyDistinctStartTimes S}}
      {ForAll {S getItems($)} proc {$ V}
         {ForAll {V collect($ test:isNote)} proc {$ N}
            {System.show {N getStartTime($)}}
            {System.show {N getDuration($)}}
         end}
      end}
      if {Elapsed} >= Budget then {System.show 0} else {SearchNext} end
   [] nil then {System.show 2}
   [] stopped then {System.show 0}
   end
end
thread {Time.delay Budget} {Engine stop} end
{SearchNext}
{System.show {Elapsed}}
{Application.exit 0}
end
'''
    data, elapsed = run_oz(program, build, engine, 30 + budget_ms / 1000, modules)
    if len(data) < 2 or data[-2] not in (0, 2):
        raise ValueError('missing native search termination')
    total = sum(n * r for n, r in zip(lengths, repetitions, strict=True))
    size = 3 + total * 2
    steps = []
    for offset in range(0, len(data)-2, size):
        row = data[offset:offset+size]
        if len(row) != size or row[0] != 1 or offset+size > len(data)-2:
            raise ValueError('invalid native solution record')
        voices, starts = [], []
        i = 3
        for n, r in zip(lengths, repetitions):
            end = i + 2 * n * r
            starts.append(row[i:end:2])
            voices.append(row[i+1:end:2])
            i = end
        if row[1] <= budget_ms:
            steps.append(dict(seconds=row[1]/1000, cost=total-row[2], starts=starts, voices=voices))
    complete = data[-2] == 2
    return dict(complete=complete, stop='exhausted' if complete else 'timeout',
                seconds=data[-1]/1000, process_seconds=elapsed, improvements=steps)


def checked(lengths, repetitions, step):
    starts, ends, onsets = [], [], set()
    count = 0
    for n, r, voice in zip(lengths, repetitions, step['voices'], strict=True):
        pattern = voice[:n]
        if (len(pattern) != n or len(set(pattern)) != n or pattern * r != voice
                or any(type(d) is not int or not 1 <= d <= 11 for d in voice)):
            raise ValueError('invalid pattern or repetition')
        time = 0
        starts.append([])
        for d in voice:
            starts[-1].append(time)
            onsets.add(time)
            count += 1
            time += d
        ends.append(time)
    if max(ends)-min(ends) > 8 or step.get('starts', starts) != starts:
        raise ValueError('invalid note timing')
    if type(step['cost']) is not int or step['cost'] != count-len(onsets):
        raise ValueError('invalid onset collision cost')
    return dict(ends=ends, distinct=len(onsets), cost=count-len(onsets))


def summarize(lengths, repetitions, result):
    best = first = None
    for step in result['improvements']:
        witness = checked(lengths, repetitions, step)
        if best and witness['cost'] >= best['cost']:
            raise ValueError('non-improving solution')
        if first is None:
            first = step['seconds']
        best = witness
    return dict(first_seconds=first, best=best, seconds=result['seconds'], stop=result['stop'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    for name in ('build', 'engine', 'modules'):
        parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--budget-ms', type=int, default=5000)
    args = parser.parse_args()
    if args.budget_ms <= 0:
        parser.error('positive budget required')
    paths = args.build.resolve(), args.engine.resolve(), args.modules.resolve()
    cases = []
    for body, lengths, repetitions in problems(args.source.read_bytes()):
        prefix = oz_prefix(body, lengths, repetitions)
        native = oz_search(prefix, lengths, repetitions, *paths, args.budget_ms)
        local = optimize_rhythm(lengths, repetitions, timeout_ms=args.budget_ms)
        oz = summarize(lengths, repetitions, native)
        musiclib = summarize(lengths, repetitions, local)
        if local['improvements']:
            musiclib['oz_recheck'] = oz_recheck(prefix, local['improvements'][-1], *paths)
        lower = len(lengths)-1
        optimum = lower if any(x['best'] and x['best']['cost'] == lower for x in (oz, musiclib)) else None
        summary = dict(lengths=lengths, repetitions=repetitions, lower_bound=lower, proven_optimum=optimum,
                       strasheela=oz, musiclib=musiclib, musiclib_nodes=local['nodes'])
        cases.append(dict(summary=summary, strasheela=native, musiclib=local))
        print(json.dumps(summary), flush=True)
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(dict(source_sha256=SOURCE, budget_ms=args.budget_ms, cases=cases), out, separators=(',', ':'))


if __name__ == '__main__':
    main()
