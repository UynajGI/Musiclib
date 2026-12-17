import argparse
import hashlib
import json
from pathlib import Path

from examples.composer_series_peer import run_oz

SOURCE = '7fbeb49088997f03260be13d9875cc678c17339f9f12350ff741fb825a3bb380'
AUX = '09e6ac736009e8aa926c83ef9eead978e5d0c5688319b66a15807d5c338f8bd5'


def prefix(path):
    source = path.read_bytes()
    aux = (path.parent/'AuxDefs'/'AuxDefs.oz').read_bytes()
    if hashlib.sha256(source).hexdigest() != SOURCE or hashlib.sha256(aux).hexdigest() != AUX:
        raise ValueError('expected Strasheela 852598b S7 and its AuxDefs')
    lines = source.decode('latin1').splitlines()
    helper = aux.decode('latin1')
    definitions = helper[helper.index('fun {MakeNote NoteRecord}'):helper.index('% MyDistribution = unit(value:mid')]
    sections = [(85, 278), (303, 364), (389, 426), (463, 508), (576, 652)]
    return '''functor
import FD FS Search System Application
Score at 'x-ozlib://anders/strasheela/source/ScoreCore.ozf'
LUtils at 'x-ozlib://anders/strasheela/source/ListUtils.ozf'
Pattern at 'x-ozlib://anders/strasheela/Pattern/Pattern.ozf'
SDistro at 'x-ozlib://anders/strasheela/source/ScoreDistribution.ozf'
HS at 'x-ozlib://anders/strasheela/HarmonisedScore/HarmonisedScore.ozf'
define
Aux
local
''' + definitions + '''
in Aux = unit(myCreators:MyCreators myDistribution:MyDistribution) end
''' + '\n'.join('\n'.join(lines[a-1:b]) for a, b in sections) + '''
Creators = unit(arpeggio:MakeArpeggio chordRepetition:MakeChordRepetition run:MakeRun)
proc {ShowScore S}
   Parts = {S getItems($)}
   Chords = {Parts.2.1 getItems($)}
   Notes = {Parts.1 collect($ test:isNote)}
in
   {System.show {Length Chords}}
   for C in Chords do
      {System.show {C getIndex($)}}
      {System.show {C getTransposition($)}}
      {System.show {C getRoot($)}}
      {System.show {C getStartTime($)}}
      {System.show {C getDuration($)}}
   end
   {System.show {Length Notes}}
   for N in Notes do
      {System.show {N getPitch($)}}
      {System.show {N getStartTime($)}}
      {System.show {N getDuration($)}}
   end
end
'''


def call(program, paths, timeout):
    build, engine, modules = paths
    return run_oz(program + '\n{Application.exit 0}\nend\n', build, engine, timeout, modules)


def generations(program, paths):
    data, elapsed = call(program + '''
for I in 0..4 do
   Xs = {MyLSystemMotifs unit(n:I)}
in
   {System.show {Length Xs}}
   for X in Xs do
      case X of arpeggio(...) then
         {System.show if X.direction=='>:' then 2 else 3 end}
         {System.show X.n}
      [] chordRepetition then {System.show 1} {System.show 3}
      [] run then {System.show 0} {System.show 5}
      end
      {System.show if {HasFeature X isStartingWithChord} then 1 else 0 end}
   end
end
''', paths, 30)
    iterator = iter(data)
    result = [[[next(iterator) for _ in range(3)] for _ in range(next(iterator))] for _ in range(5)]
    if list(iterator):
        raise ValueError('trailing generation data')
    return result, elapsed


def native(program, paths, generation, reverse, timeout):
    symbols = '{MyLSystemMotifs unit(n:' + str(generation) + ')}'
    if reverse:
        symbols = '{Reverse ' + symbols + '}'
    data, elapsed = call(program + '''
Problem = {HarmoniseScore seq(items:''' + symbols + ''') Creators}
for S in {SDistro.searchOne Problem Aux.myDistribution} do {ShowScore S} end
''', paths, timeout)
    iterator = iter(data)
    chords = [[next(iterator) for _ in range(5)] for _ in range(next(iterator))]
    notes = [[next(iterator) for _ in range(3)] for _ in range(next(iterator))]
    if list(iterator):
        raise ValueError('trailing native witness data')
    return dict(chords=chords, notes=notes, seconds=elapsed)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    for name in ('build', 'engine', 'modules'):
        parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    paths = args.build.resolve(), args.engine.resolve(), args.modules.resolve()
    program = prefix(args.source)
    rows, seconds = generations(program, paths)
    print(list(map(len, rows)), seconds, flush=True)
    score = native(program, paths, 2, False, 60)
    print(score['chords'], len(score['notes']), score['seconds'], flush=True)
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(dict(rows=rows, score=score), out)


if __name__ == '__main__':
    main()
