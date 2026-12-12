"""从固定 wheel 重建三处片段和 BWV 436 全曲的三层时间与事件索引。"""

import argparse
import hashlib
import subprocess
from bisect import bisect_right
from math import lcm
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from import_chorales import SHA256, catalog, project_score, read_source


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


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA256:
        raise ValueError('wrong music21 wheel')
    with ZipFile(path) as wheel:
        rows = catalog(wheel)
        text = 'import Syntax.Harmony.Bach\nopen Musiclib.Syntax.Schenker.SATB\n'
        text += excerpt(wheel, rows[10], 57, 60, 'R011')
        text += excerpt(wheel, rows[277], 20, 24, 'R278')
        text += excerpt(wheel, rows[277], 52, 56, 'Musiclib.Syntax.Harmony.Bach.Closing')
        text += whole(wheel, rows[277])
    subprocess.run(['lean', '--error=hasSorry', '-DautoImplicit=false', '--stdin'],
                   input=text.encode(), check=True)
    print('R011 and R278 excerpts, origins and R278 complete score layers checked')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('wheel', type=Path)
    check(parser.parse_args().wheel)
