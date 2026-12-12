"""从固定 music21 源码读取调性评分，用大调选参，留出小调。"""

import argparse
import ast
import hashlib
import subprocess
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from import_chorales import SHA256


MODULE = 'music21/analysis/discrete.py'
MAJOR = [5, 1, 2, 1, 3, 2, 1, 4, 1, 2, 1, 2]
MINOR = [5, 1, 2, 3, 1, 2, 1, 4, 2, 1, 2, 1]
GRID = [(100, 100), (140, 100), (140, 80), (180, 80), (200, 60)]


def profiles(wheel):
    module = ast.parse(wheel.read(MODULE), filename=MODULE)
    cls, = (c for c in module.body if isinstance(c, ast.ClassDef)
            and c.name == 'KrumhanslSchmuckler')
    method, = (m for m in cls.body if isinstance(m, ast.FunctionDef) and m.name == 'getWeights')
    tables = {}
    for branch in ast.walk(method):
        if not isinstance(branch, ast.If):
            continue
        names = {n.value for n in ast.walk(branch.test) if isinstance(n, ast.Constant)}
        for mode in names & {'major', 'minor'}:
            literals = [n for stmt in branch.body for n in ast.walk(stmt)
                        if isinstance(n, (ast.List, ast.Tuple)) and len(n.elts) == 12]
            if not literals:
                continue
            table, = literals
            ratings = [100 * Fraction(str(x)) for x in ast.literal_eval(table)]
            if any(x.denominator != 1 or x < 0 for x in ratings) or mode in tables:
                raise ValueError(f'unexpected {mode} table at {MODULE}:{table.lineno}')
            tables[mode] = [int(x) for x in ratings]
            print(f'{MODULE}:{table.lineno} {mode} × 100 = {tables[mode]}', flush=True)
    return tables['major'], tables['minor']


def loss(levels, observations, params):
    intercept, slope = params
    return sum((intercept + slope * x - y) ** 2
               for x, y in zip(levels, observations, strict=True))


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA256:
        raise ValueError('wrong music21 wheel')
    with ZipFile(path) as wheel:
        train, test = profiles(wheel)
    p = min(GRID, key=lambda q: loss(MAJOR, train, q))
    training = loss(MAJOR, train, p)
    held_out = loss(MINOR, test, p)
    baseline = loss(MINOR, test, ((sum(train) + 6) // 12, 0))
    print(f'parameters {p}, squared errors {training}/{held_out}/{baseline}', flush=True)
    inputs = (f'audit\n  {train}\n  {test}\n  ⟨{p[0]},{p[1]}⟩ {training}')
    text = ('import Math.Expectation.Probes\nopen Musiclib.Expectation.Probes\n'
            f'example : KK.majorScores =\n  {train} := by decide +kernel\n'
            f'example : KK.minorScores =\n  {test} := by decide +kernel\n'
            f'example : {inputs} {held_out} {baseline} = true := by decide +kernel\n'
            f'example : {inputs} {held_out + 1} {baseline} = false := by decide +kernel\n')
    subprocess.run(['lean', '--error=hasSorry', '-DautoImplicit=false', '--stdin'],
                   input=text.encode(), check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('wheel', type=Path)
    check(parser.parse_args().wheel)
