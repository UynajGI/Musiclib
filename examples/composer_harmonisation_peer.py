import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from time import perf_counter

from examples.composer_series_peer import run_oz
from Services.Composer import Note, Plan
from Services.Composer.melody_harmony import harmonise


SOURCE = '423babf3a6a1bc7ad5c9ba0bd7f5f01cf783d4a749acd7ade557a8b23a49f90c'
AUX = '09e6ac736009e8aa926c83ef9eead978e5d0c5688319b66a15807d5c338f8bd5'
SYMBOLS = {(1, 0): 'I', (3, 2): 'ii', (3, 4): 'iii', (1, 5): 'IV',
           (1, 7): 'V', (2, 7): 'V7', (3, 9): 'vi'}


def original(path, digest):
    source = path.read_bytes()
    if sha256(source).hexdigest() != digest:
        raise ValueError(f'unexpected Strasheela source: {path}')
    return source.decode('latin1').splitlines()


def examples(path):
    source = original(path, SOURCE)
    aux = original(path.parent / 'AuxDefs/AuxDefs.oz', AUX)
    prefix = '''functor
import FD FS Search System Application
Score at 'x-ozlib://anders/strasheela/source/ScoreCore.ozf'
LUtils at 'x-ozlib://anders/strasheela/source/ListUtils.ozf'
Pattern at 'x-ozlib://anders/strasheela/Pattern/Pattern.ozf'
HS at 'x-ozlib://anders/strasheela/HarmonisedScore/HarmonisedScore.ozf'
define
''' + '\n'.join(aux[283:325] + ['Aux = unit(myCreators:MyCreators)']
                 + source[283:325] + source[169:252] + source[261:275])
    calls = re.sub(r'%[^\n]*', '', '\n'.join(source[440:]))
    for notes, width in re.findall(r'\{AutomaticHarmonisation\s*\[([^\]]+)\]\s*(\d+)\}', calls):
        melody = [tuple(map(int, item.split('#'))) for item in notes.split()]
        yield prefix, melody, int(width)


def strasheela(prefix, melody, width, search, args):
    notes = ' '.join(f'{d}#{p}' for d, p in melody)
    program = prefix + '''
proc {Rows Xs}
   S Chords
in
   {{AutomaticHarmonisation [''' + notes + '] ' + str(width) + '''} S}
   Chords = {{S getItems($)}.2.1 getItems($)}
   Xs = {List.flatten {Map Chords fun {$ C} [{C getIndex($)} {C getRoot($)}] end}}
   {FD.distribute ff Xs}
end
for Row in {Search.base.''' + search + ''' Rows} do
   {System.show {FoldL Row fun {$ X Y} X*12+Y end 1}}
end
{Application.exit 0}
end
'''
    packed, elapsed = run_oz(program, args.build.resolve(), args.engine.resolve(), args.timeout, args.modules.resolve())
    count = sum(d for d, _ in melody) // width
    rows = []
    for number in packed:
        row = []
        for _ in range(count):
            number, root = divmod(number, 12)
            number, quality = divmod(number, 12)
            row.append(SYMBOLS[quality, root])
        if number != 1:
            raise ValueError('unexpected chord count')
        rows.append(tuple(reversed(row)))
    return rows, elapsed


def check_solutions(melody, width, rows):
    tones = {'I': {0, 4, 7}, 'ii': {2, 5, 9}, 'iii': {4, 7, 11}, 'IV': {5, 9, 0},
             'V': {7, 11, 2}, 'V7': {7, 11, 2, 5}, 'vi': {9, 0, 4}}
    offsets, pitches = [], []
    time = 0
    for duration, pitch in melody:
        if duration <= 0 or time // width != (time + duration - 1) // width:
            raise ValueError('expected note-aligned chords')
        offsets.append(time // width)
        pitches.append(pitch)
        time += duration
    ornaments = set()
    for i in range(1, len(pitches) - 1):
        a, b, c = pitches[i-1:i+2]
        if 0 < abs(a-b) <= 2 and 0 < abs(c-b) <= 2 and (a == c or min(a, c) < b < max(a, c)):
            ornaments.add(i)
    for row in rows:
        if len(row) * width != time or row[0].rstrip('7') != row[-1].rstrip('7'):
            raise ValueError(('wrong length or outer roots', row))
        for left, right in zip(row, row[1:]):
            if not tones[left] & tones[right] or left == 'V7' and right not in ('V7', 'I'):
                raise ValueError(('invalid transition', left, right))
        outside = {i for i, bar in enumerate(offsets) if pitches[i] % 12 not in tones[row[bar]]}
        if not outside <= ornaments or any(i+1 in outside for i in outside):
            raise ValueError(('invalid nonchord notes', row, outside))


def compare(prefix, melody, width, args):
    bars = sum(d for d, _ in melody) // width
    search = 'one' if args.first_long and bars > 4 else 'all'
    native, seconds = strasheela(prefix, melody, width, search, args)
    plan = Plan(key='C major', meter=(width, 4), sections=[('A', bars)], parts={'melody': (0, 127)})
    plan = plan.line('melody', [Note(p, d) for d, p in melody])
    plan = plan.progression([(width, list(SYMBOLS.values()))] * bars, functional=False)
    started = perf_counter()
    rows = sorted(harmonise(plan))
    elapsed = perf_counter() - started
    check_solutions(melody, width, rows)
    if not native or len(set(rows)) != len(rows) or len(set(native)) != len(native):
        raise ValueError('empty native result or duplicate solutions')
    if (search == 'all' and sorted(native) != rows) or (search == 'one' and native[0] not in rows):
        raise ValueError(('different harmonisations', bars, len(native), len(rows), native[0]))
    return dict(bars=bars, melody=melody, width=width, strasheela_search=search, strasheela_count=len(native),
                musiclib_count=len(rows), strasheela_seconds=seconds, musiclib_seconds=elapsed,
                musiclib_sha256=sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest(),
                strasheela=native, musiclib=rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    for option in ('build', 'engine', 'modules'):
        parser.add_argument('--' + option, type=Path, required=True)
    parser.add_argument('--timeout', type=int, default=1800)
    parser.add_argument('--first-long', action='store_true')
    args = parser.parse_args()
    cases = []
    for prefix, melody, width in examples(args.source):
        result = compare(prefix, melody, width, args)
        cases.append(result)
        print(json.dumps({k: v for k, v in result.items() if k not in ('musiclib', 'strasheela', 'melody')}), flush=True)
    if len(cases) != 3:
        raise ValueError('expected three harmonisation examples')
    with args.output.open('x', encoding='utf-8') as output:
        json.dump(dict(source=SOURCE, aux=AUX, cases=cases), output, separators=(',', ':'))


if __name__ == '__main__':
    main()
