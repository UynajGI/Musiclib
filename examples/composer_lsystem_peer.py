import argparse
import hashlib
import json
from pathlib import Path
from subprocess import TimeoutExpired
from time import perf_counter

from examples.composer_series_peer import run_oz
from Services.Composer.lsystem import Motif, harmonize_motifs, parallel_rewrite, SEVENTHS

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


def oz_program(program, generation, reverse, witness=None):
    symbols = '{MyLSystemMotifs unit(n:' + str(generation) + ')}'
    if reverse:
        symbols = '{Reverse ' + symbols + '}'
    script = program + '\nProblem = {HarmoniseScore seq(items:' + symbols + ') Creators}\n'
    if witness is not None:
        script += '''
proc {Constrained S}
   Parts
in
   {Problem S}
   Parts = {S getItems($)}
   {Map {Parts.2.1 getItems($)} fun {$ C}
       [{C getIndex($)} {C getTransposition($)} {C getRoot($)} {C getStartTime($)} {C getDuration($)}]
   end} = ''' + str(witness['chords']).replace(',', '') + '''
   {Map {Parts.1 collect($ test:isNote)} fun {$ N}
       [{N getPitch($)} {N getStartTime($)} {N getDuration($)}]
   end} = ''' + str(witness['notes']).replace(',', '') + '''
end
'''
    target = 'Constrained' if witness is not None else 'Problem'
    return script + '''
case {SDistro.searchOne ''' + target + ''' Aux.myDistribution}
of [S] then {ShowScore S}
[] nil then {System.show 0}
end
{Application.exit 0}
end
'''


def native(program, paths, generation, reverse, timeout, witness=None):
    build, engine, modules = paths
    data, elapsed = run_oz(oz_program(program, generation, reverse, witness), build, engine, timeout, modules)
    return dict(unpack(data), seconds=elapsed)


def unpack(data):
    if data == [0]:
        return dict(status='infeasible')
    iterator = iter(data)
    chords = [[next(iterator) for _ in range(5)] for _ in range(next(iterator))]
    notes = [[next(iterator) for _ in range(3)] for _ in range(next(iterator))]
    if list(iterator):
        raise ValueError('trailing native witness data')
    return dict(status='feasible', chords=chords, notes=notes)


def rewrite(m):
    if m.kind == 'repeat':
        return (Motif('run', 5, False), Motif('down', 2, True))
    if m.kind == 'run':
        return (Motif('up', 2, False),)
    return (Motif(m.kind, m.length+1, True), Motif(m.kind, max(2, m.length-1), False),
            Motif('repeat', 3, False))


def compare_generations(rows):
    kinds = ('run', 'repeat', 'down', 'up')
    axiom = (Motif('down', 2, True), Motif('repeat', 3, False))
    generations = parallel_rewrite(axiom, rewrite, 4)
    spans = []
    for i, (row, motifs) in enumerate(zip(rows, generations, strict=True)):
        if [[kinds.index(m.kind), m.length, int(m.start_chord)] for m in motifs] != row:
            raise ValueError(('different rewriting result', i))
        if i:
            offset = 0
            children = []
            for parent in generations[i-1]:
                end = offset + len(rewrite(parent))
                children.append([offset, end])
                offset = end
            spans.append(children)
    return generations, spans


def check(motifs, score):
    chords, notes = score['chords'], score['notes']
    t = pos = change = 0
    previous = previous_first = None
    for m in motifs:
        if m.start_chord:
            index, shift, root, start, duration = chords[change]
            if not 1 <= index <= len(SEVENTHS) or not 0 <= shift < 12 or start != t:
                raise ValueError('invalid chord or onset')
            pcs = {(shift+k) % 12 for k in SEVENTHS[index-1]}
            if root not in ([shift, (shift+3) % 12] if index == 3 else [shift]) or pcs - {0,2,4,5,7,9,11}:
                raise ValueError('invalid C major chord')
            if previous and (not pcs & previous or (len(chords) > 2 and root == chords[change-1][2])):
                raise ValueError('invalid harmonic progression')
            change += 1
            previous = pcs
        if not previous:
            raise ValueError('missing opening chord')
        width = 4 if m.kind == 'repeat' else 1
        step = {'repeat':12, 'run':4, 'down':8, 'up':8}[m.kind]
        events = notes[pos:pos+width*m.length]
        if len(events) != width*m.length or any(start != t+(i//width)*step or dur != step or not 48 <= pitch <= 72
                                               for i, (pitch,start,dur) in enumerate(events)):
            raise ValueError('invalid motif timing or pitch')
        pitches = [p for p, _, _ in events]
        if m.kind != 'run' and any(p % 12 not in previous for p in pitches):
            raise ValueError('non-chord pitch')
        first = None
        if m.kind == 'repeat':
            a,b,c,d = pitches[:4]
            if (pitches != pitches[:4]*m.length or len({x % 12 for x in pitches}) != 4 or
                    not 12 <= d-a <= 24 or not b-a > c-b > d-c > 0):
                raise ValueError('invalid repeated chord')
        else:
            if abs(pitches[-1]-pitches[0]) > 4*m.length or any((p >= q if m.kind != 'down' else p <= q)
                                                              for p, q in zip(pitches, pitches[1:])):
                raise ValueError('invalid melodic contour')
            if m.kind == 'run':
                for i,p in enumerate(pitches):
                    if p % 12 in previous:
                        continue
                    if i in (0, len(pitches)-1) or any(q % 12 not in previous or abs(q-p) > 2
                                                       for q in (pitches[i-1],pitches[i+1])):
                        raise ValueError('invalid passing note')
            else:
                first = pitches[0]
                if previous_first is not None and not 0 < first-previous_first < 4:
                    raise ValueError('invalid adjacent arpeggios')
        previous_first = first
        pos += len(events)
        t += step*m.length
    if (pos != len(notes) or change != len(chords) or chords[0][2] != 0 or chords[-1][2] != 0
            or chords[-1][0] != 1 or any(c[3]+c[4] != end for c, end in zip(chords,[x[3] for x in chords[1:]]+[t]))):
        raise ValueError('invalid ending or event count')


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
    material, spans = compare_generations(rows)
    cases = []
    for n, reverse in ((2, False), (3, False), (4, True), (4, False)):
        motifs = material[n][::-1] if reverse else material[n]
        started = perf_counter()
        local = harmonize_motifs(motifs)
        elapsed = perf_counter()-started
        confirmed = None
        if local is not None:
            check(motifs, local)
            result = native(program, paths, n, reverse, 120, local)
            if any(result.get(k) != local[k] for k in ('chords', 'notes')):
                raise ValueError(('Mozart refused witness', n, reverse))
            confirmed = result['seconds']
        try:
            original = native(program, paths, n, reverse, 120)
        except TimeoutExpired:
            original = dict(status='timeout', seconds=120)
        if original['status'] == 'feasible':
            check(motifs, original)
        if original['status'] != 'timeout' and (original['status'] == 'feasible') != bool(local):
            raise ValueError(('different feasibility', n, reverse))
        summary = dict(round=n, reverse=reverse, local_seconds=elapsed, oz_seconds=original['seconds'],
                       oz_status=original['status'], oz_check_seconds=confirmed,
                       musiclib_status='feasible' if local else 'infeasible',
                       chords=len(local['chords']) if local else 0, notes=len(local['notes']) if local else 0)
        print(json.dumps(summary), flush=True)
        cases.append(dict(summary=summary, musiclib=local, strasheela=original))
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(dict(source_sha256=SOURCE, aux_sha256=AUX, rows=rows, parent_spans=spans,
                       oz_generation_seconds=seconds, cases=cases), out, separators=(',', ':'))


if __name__ == '__main__':
    main()
