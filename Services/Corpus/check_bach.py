"""从固定 wheel 提取局部乐谱，生成与已证明对象相等的内核检查。"""

import argparse
import hashlib
import subprocess
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from import_chorales import SHA256, catalog, project_score, read_source


def excerpt(wheel, row, start, stop):
    root, _ = read_source(wheel, row)
    score, mapping = project_score(root)
    voices, indices = [], []
    for events, refs in zip(score['voices'], mapping['voices'], strict=True):
        onset = [Fraction(*ref['start']) for ref in refs['events']]
        i, j = onset.index(start), onset.index(stop)
        indices.append(str(i))
        notes = []
        for event in events[i:j]:
            pitch = event['pitch']
            n, d = event['duration']
            notes.append(f".note ⟨.{pitch['letter']},{pitch['alter']},{pitch['octave']}⟩ "
                         f"(NNRat.divNat {n} {d})")
        voices.append('⟨[' + ','.join(notes) + ']⟩')
    name = f"R{row['number']:03}"
    return (f"example : {name}.score = ⟨[{','.join(voices)}]⟩ := by decide +kernel\n"
            f"example : List.ofFn {name}.origin = [{','.join(indices)}] := by decide +kernel\n")


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA256:
        raise ValueError('wrong music21 wheel')
    with ZipFile(path) as wheel:
        rows = catalog(wheel)
        text = 'import Syntax.BachSATB\nopen Musiclib.Syntax.Schenker.SATB\n'
        text += excerpt(wheel, rows[10], 57, 60)
        text += excerpt(wheel, rows[277], 20, 24)
    subprocess.run(['lean', '--error=hasSorry', '-DautoImplicit=false', '--stdin'],
                   input=text.encode(), check=True)
    print('R011 and R278 scores and origins checked')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('wheel', type=Path)
    check(parser.parse_args().wheel)
