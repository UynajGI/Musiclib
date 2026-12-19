import argparse
from hashlib import sha256
import json
import math
from pathlib import Path
import re
from time import perf_counter

from examples.composer_series_peer import run_oz
from Services.Composer.microtonal import partch_progression


SOURCE = '3a4f0ca13fcfdbe037407afb2e90daed681ec046bb0be4cf9beac67d501da7c8'
PARTCH = '4adebd7304bbca0d013fab503600ee6c242ab2fdd3edbb6abb68abf2079cd978'


def read_source(path, digest):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f'expected Strasheela 852598b source at {path}')
    return raw.decode('latin1')


def database(text):
    data = re.findall(r'interval\(interval:(\d+)#(\d+)\s+dissonanceDegree:(\d+)[^\n]*\s+limit:(\d+)', text)
    section = text.split('DiamondChords_7Limit = chords(')[1].split('DiamondChords_5Limit =')[0]
    sets = re.findall(r'pitchClasses:\[([^\]]+)\]', section)
    if len(data) != 43 or len(sets) != 2:
        raise ValueError('invalid Partch database')
    return [[int(n), int(d), int(degree), int(limit)] for n, d, degree, limit in data], sets


def verify(rows, intervals):
    def step(n, d):
        return round(72 * math.log2(n / d))
    roots = {step(n, d) for n, d, _, limit in intervals if limit <= 5}
    moves = {step(n, d) for n, d, degree, _ in intervals if degree <= 3}
    shapes = {1: ([1, 5/4, 3/2, 7/4], 1), 2: ([1, 8/5, 4/3, 8/7], 4/3)}
    if len(rows) != 10 or rows[0]['root'] != 0 or rows[-1]['root'] != 0 or rows[0]['index'] != rows[-1]['index']:
        raise ValueError('invalid chord endpoints')
    if len({(row['root'], row['index']) for row in rows[1:]}) != 9:
        raise ValueError('repeated internal chord')
    steps = [0, 0, 0]
    positions = 0
    max_error = 0
    for i, row in enumerate(rows):
        root, index, pitches = row['root'], row['index'], row['pitches']
        if type(root) is not int or root not in roots or type(index) is not int or index not in shapes:
            raise ValueError('invalid Partch chord')
        ratios, base = shapes[index]
        pcs = {(root + step(r, 1) - step(base, 1)) % 72 for r in ratios}
        if len(pitches) != 4 or not all(type(p) is int for p in pitches) or {p % 72 for p in pitches} != pcs:
            raise ValueError('incorrect pitch classes')
        if not pitches[0] > pitches[1] > pitches[2] > pitches[3]:
            raise ValueError('voice crossing')
        for p, hz, lo in zip(pitches, row['hz'], (59, 57, 55, 48), strict=True):
            if not 6 * lo <= p <= 6 * lo + 72 or type(hz) not in (int, float) or not math.isfinite(hz) or hz <= 0:
                raise ValueError('invalid sounding pitch')
            max_error = max(max_error, abs(1200 * math.log2(hz / 440) - 100 * (p / 6 - 69)))
        grounded = pitches[-1] % 72 == root
        positions += grounded
        if i in (0, 9) and not grounded:
            raise ValueError('inverted endpoint')
        if i == 0:
            continue
        prev = rows[i-1]
        if (root - prev['root']) % 72 not in moves:
            raise ValueError('excessive root dissonance')
        motion = [abs(a - b) for a, b in zip(prev['pitches'], pitches, strict=True)]
        if max(motion) > step(3, 2) or (motion[-1] > 12 and not grounded):
            raise ValueError('invalid leap')
        for j in range(3):
            steps[j] += motion[j] <= step(9, 8)
    if positions < 6 or min(steps) < 2 or max_error > 0.001:
        raise ValueError('invalid root count, step count or tuning')
    return dict(root_positions=positions, upper_steps=steps, upper_skips=[9 - n for n in steps],
                max_error_cents=max_error, non_semitones=sum(p % 6 != 0 for row in rows for p in row['pitches']))


def native_program(text, aux):
    source = re.sub(r'/\*.*?\*/|%[^\n]*', '', text, flags=re.S)
    body = source[source.index('PitchesPer100Cent ='):source.index('fun {PC2RatioVS PC}')]
    creators = aux[aux.index('fun {MakeNote NoteRecord}'):aux.index('seq:Score.sequential)', aux.index('MyCreators =')) + len('seq:Score.sequential)')]
    return '''functor
import FD FS Search System Application
Score at 'x-ozlib://anders/strasheela/source/ScoreCore.ozf'
LUtils at 'x-ozlib://anders/strasheela/source/ListUtils.ozf'
MUtils at 'x-ozlib://anders/strasheela/source/MusicUtils.ozf'
Pattern at 'x-ozlib://anders/strasheela/Pattern/Pattern.ozf'
HS at 'x-ozlib://anders/strasheela/HarmonisedScore/HarmonisedScore.ozf'
Select at 'x-ozlib://duchier/cp/Select.ozf'
define
''' + creators + '''
Aux = unit(myCreators:MyCreators)
''' + body + '''
proc {Solve Rows}
   S Voices Chords
in
   {{MakeScript unit} S}
   Voices = {LUtils.butLast {S getItems($)}}
   Chords = {{List.last {S getItems($)}} getItems($)}
   Rows = {List.mapInd Chords fun {$ I C}
      {C getRoot($)}|{C getIndex($)}|{Map Voices fun {$ V} {{Nth {V getItems($)} I} getPitch($)} end}
   end}
   {FD.distribute naive {Flatten {Map Rows fun {$ Row} [Row.1 Row.2.1] end}}}
   {FD.distribute ff {Flatten Rows}}
end
for Rows in {Search.base.one Solve} do
   for Row in Rows do
      {ForAll Row System.show}
      for P in Row.2.2 do
         {System.show {FloatToInt 1000000.0*{MUtils.keynumToFreq {IntToFloat P} 72.0}}}
      end
   end
end
{Application.exit 0}
end
'''


def unpack(data):
    if len(data) != 100:
        raise ValueError(f'expected 10 chords, received {len(data)} fields')
    return [dict(root=data[i], index=data[i+1], pitches=data[i+2:i+6], hz=[n / 1e6 for n in data[i+6:i+10]])
            for i in range(0, 100, 10)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    for flag in ('build', 'engine', 'modules'):
        parser.add_argument('--' + flag, type=Path, required=True)
    args = parser.parse_args()
    text = read_source(args.source, SOURCE)
    db = args.source.parents[1] / 'contributions/anders/HarmonisedScore/source/databases/Partch.oz'
    intervals, _ = database(read_source(db, PARTCH))
    aux = read_source(args.source.parent / 'AuxDefs/AuxDefs.oz',
                      '09e6ac736009e8aa926c83ef9eead978e5d0c5688319b66a15807d5c338f8bd5')
    base = native_program(text, aux)
    cases = {}
    for name, minimum in [('default', 2), ('max_two_skips', 7)]:
        start = perf_counter()
        musiclib = partch_progression(min_steps=minimum)
        elapsed = perf_counter() - start
        program = base if minimum == 2 else base.replace('{MakeScript unit}', '{MakeScript unit(maxMelodicSkipsPerVoice:7)}')
        with args.output.with_suffix(f'.{name}.oz').open('x', encoding='utf-8') as output:
            output.write(program)
        data, seconds = run_oz(program, args.build, args.engine, 90, args.modules)
        native = unpack(data)
        summary = dict(musiclib=verify(musiclib, intervals), oz=verify(native, intervals))
        if any(min(row['upper_steps']) < minimum for row in summary.values()):
            raise ValueError('insufficient steps for the selected variant')
        cases[name] = dict(min_steps=minimum, musiclib=musiclib, oz=native, summary=summary,
                           musiclib_seconds=elapsed, oz_seconds=seconds)
        print(name, json.dumps(summary))
    with args.output.open('x', encoding='utf-8') as output:
        json.dump(dict(source=SOURCE, partch=PARTCH, edo=72, duration_beats=4, cases=cases), output, indent=2)


if __name__ == '__main__':
    main()
