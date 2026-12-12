"""从固定 wheel 重建四处片段、BWV 436 乐句边界及全曲的三层时间与事件索引。"""

import argparse
import hashlib
import json
import subprocess
from bisect import bisect_right
from math import lcm
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from import_chorales import SHA256, catalog, fermata_starts, project_score, read_source


ROMAN = {
    ('g#', 'iv'): '⟨keyGs,.natural 3 .triad,.root⟩',
    ('g#', 'V'): '⟨keyGs,.primary .V,.root⟩',
    ('g#', 'IV6'): '⟨keyGs,.borrowed 3 .triad,.first⟩',
    ('g#', 'i'): '⟨keyGs,.natural 0 .triad,.root⟩',
    ('E', 'IV6'): '⟨keyE,.natural 3 .triad,.first⟩',
    ('E', 'I'): '⟨keyE,.natural 0 .triad,.root⟩',
    ('E', 'V6/5/V'): '⟨keyE,.applied 4 .V7,.first⟩',
    ('E', 'V'): '⟨keyE,.natural 4 .triad,.root⟩',
    ('E', 'V7'): '⟨keyE,.primary .V7,.root⟩',
}


def analysis(directory, mapping):
    def read(name, digest):
        raw = (directory / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f'wrong When in Rome {name}')
        return raw.decode('utf-8-sig')
    info = json.loads(read('remote.json', '54c796e7c0fbf74f07d72750432709d006c502aaa53906e6098daee18474b47a'))
    text = read('analysis.txt', 'b23610ce8d5a8f8faff5a582c0d287472c74601129a30134472ba770c801eda4')
    rows = text.splitlines()
    if (info['BWV'], info['Riemenschneider'], info['music21'], info['remote_score_music21']) != (
            '436', 278, ['bwv436.mxl'], 'bach/bwv436.mxl') or 'Dmitri Tymoczko' not in rows[3]:
        raise ValueError('score or analyst mismatch')
    key, landmarks = None, {}
    for line, number in [(25, '12'), (28, '13'), (29, '14')]:
        bar, *tokens = rows[line - 1].strip().split()
        if bar != 'm' + number:
            raise ValueError(f'unexpected measure at line {line}')
        start, = [Fraction(*m['start']) for m in mapping['measures'] if m['number'] == number]
        t = start
        for symbol in tokens:
            if symbol == '||':
                continue
            if symbol.startswith('b'):
                t = start + Fraction(symbol[1:]) - 1
            elif symbol.endswith(':'):
                key = symbol[:-1]
            elif t >= 47:
                if t in landmarks:
                    raise ValueError(f'same-beat reinterpretation at {t}')
                landmarks[t] = ROMAN[key, symbol]
    if list(landmarks) != [47, 48, 49, 50, 51, 52, 53, 54, Fraction(109, 2), 55]:
        raise ValueError(f'phrase map {list(landmarks)}')
    grid = sorted({Fraction(*e['start']) for v in mapping['voices'] for e in v['events']
                   if Fraction(*e['start']) >= 47} | {Fraction(56)})
    entries = []
    for t, u in zip(grid, grid[1:]):
        label = landmarks[max(k for k in landmarks if k <= t)]
        entries.append(f'(NNRat.divNat {(u-t).numerator} {(u-t).denominator},{label})')
    plan = ',\n  '.join(entries)
    return ('open Musiclib.Syntax.Harmony.Bach Musiclib.Syntax.Harmony.Bach.FinalPhrase in\n'
            f'example : FinalPhrase.plan (opening true) false =\n  [{plan}] := by decide +kernel\n')


def lean_voice(events):
    notes = []
    for event in events:
        pitch = event['pitch']
        n, d = event['duration']
        constructor = ('.rest' if pitch is None else
                       f".note ⟨.{pitch['letter']},{pitch['alter']},{pitch['octave']}⟩")
        notes.append(f'{constructor} (NNRat.divNat {n} {d})')
    return '⟨[' + ',\n'.join(notes) + ']⟩'


def excerpt(wheel, row, start, stop, name):
    root, _ = read_source(wheel, row)
    score, mapping = project_score(root)
    voices, indices = [], []
    for events, refs in zip(score['voices'], mapping['voices'], strict=True):
        onset = [Fraction(*ref['start']) for ref in refs['events']]
        onset.append(onset[-1] + Fraction(*events[-1]['duration']))
        i, j = onset.index(start), onset.index(stop)
        indices.append(str(i))
        voices.append(lean_voice(events[i:j]))
    lines = ',\n'.join(voices)
    return (f'example : {name}.score =\n  ⟨[{lines}]⟩ := by decide +kernel\n'
            f"example : List.ofFn {name}.origin =\n  [{','.join(indices)}] := by decide +kernel\n")


def height(pitch):
    step = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)[pitch['letter']]
    return 12 * pitch['octave'] + step + pitch['alter']


def whole(wheel, row):
    root, _ = read_source(wheel, row)
    score, mapping = project_score(root)
    voices = score['voices']
    scale = lcm(*(e['duration'][1] for line in voices for e in line))
    starts = [[int(scale * Fraction(*e['start'])) for e in line['events']]
              for line in mapping['voices']]
    ticks = sum(int(scale * Fraction(*e['duration'])) for e in voices[0])
    lines = []
    for voice in voices:
        events = []
        for event in voice:
            p = event['pitch']
            tone = 'none' if p is None else f"some ⟨.{p['letter']},{p['alter']},{p['octave']}⟩"
            length = int(scale * Fraction(*event['duration']))
            events.append(f'⟨{tone},{length}⟩')
        lines.append('[' + ',\n'.join(events) + ']')
    front, middle, stable = [], [], []
    for tick in sorted(set().union(*starts)):
        indices = [bisect_right(line, tick) - 1 for line in starts]
        point = str((tick, *indices))
        front.append(point)
        upper, bass = (voices[i][indices[i]]['pitch'] if tick in starts[i] else None
                       for i in (0, 3))
        if upper is not None or bass is not None:
            middle.append(point)
        if upper is not None and bass is not None:
            interval = height(upper) - height(bass)
            if interval >= 0 and interval % 12 in (0, 3, 4, 7, 8, 9):
                stable.append(point)
    certificate = ',\n'.join('[' + ',\n'.join(xs) + ']' for xs in (front, middle, stable))
    print(f"BWV 436 grid {scale}/quarter, {ticks} ticks, layers "
          f"{len(front)}/{len(middle)}/{len(stable)}", flush=True)
    parts = '\n  '.join(lines)
    return ('open Musiclib.Syntax.Analysis.FullScore\n'
            'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 18000000 in\n'
            f'example : Musiclib.Syntax.Analysis.FullScore.check\n  {parts}\n'
            f'  {ticks} ({certificate}) = true := by decide +kernel\n'
            'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 18000000 in\n'
            'example : Musiclib.Syntax.Analysis.FullScore.R278.agrees\n'
            f'  (grid\n  {parts}) {scale}\n'
            '  Musiclib.Syntax.Analysis.FullScore.R278.first\n'
            '  Musiclib.Syntax.Analysis.FullScore.R278.second = true := by decide +kernel\n'
            'open Musiclib.Core Musiclib.Syntax.Analysis\n'
            f'private def completeSoprano : Voice := {lean_voice(voices[0])}\n'
            'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 18000000 in\n'
            'example (b : Voice) (l : Hierarchy.Line) :\n'
            '    ¬ Nonempty (Hierarchy.Fundamental ⟨⟨.E,0,3⟩,.major⟩ l b completeSoprano) :=\n'
            '  FullScore.R278.first_pitch_obstruction l (by decide +kernel)\n')


def final_phrase(wheel, row, directory):
    root, _ = read_source(wheel, row)
    score, mapping = project_score(root)
    marks = fermata_starts(root, mapping, 0)
    if marks != [7, 15, 23, 27, 31, 45, 55]:
        raise ValueError(f'R278 fermatas {marks}')
    for voice, refs in zip(score['voices'], mapping['voices'], strict=True):
        onsets = [Fraction(*event['start']) for event in refs['events']]
        i = onsets.index(marks[-2])
        if Fraction(*voice[i]['duration']) != 2 or onsets[i + 1] != 47:
            raise ValueError('R278 boundary after previous fermata')
    text = excerpt(wheel, row, 47, 56, 'Musiclib.Syntax.Harmony.Bach.FinalPhrase')
    if directory:
        text += analysis(directory, mapping)
    return text


def check(path, directory):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA256:
        raise ValueError('wrong music21 wheel')
    with ZipFile(path) as wheel:
        rows = catalog(wheel)
        text = 'import Syntax.Harmony.Bach\nopen Musiclib.Syntax.Schenker.SATB\n'
        text += excerpt(wheel, rows[10], 57, 60, 'R011')
        text += excerpt(wheel, rows[277], 20, 24, 'R278')
        text += excerpt(wheel, rows[277], 52, 56, 'Musiclib.Syntax.Harmony.Bach.Closing')
        text += final_phrase(wheel, rows[277], directory)
        text += whole(wheel, rows[277])
    subprocess.run(['lean', '--error=hasSorry', '-DautoImplicit=false', '--stdin'],
                   input=text.encode(), check=True)
    print('R011 and R278 excerpts, origins and R278 complete score layers checked')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('wheel', type=Path)
    parser.add_argument('--analysis', type=Path)
    args = parser.parse_args()
    check(args.wheel, args.analysis)
