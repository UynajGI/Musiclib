"""Z3 求解三类模板。只导出经 Lean 从整谱证书重新编码的 ScoreData。"""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import sys

import z3

from synthesize import check_lean


@dataclass
class Proposal:
    style: str
    parameter: int
    material: list
    voices: list
    gap: int = 0


def solve(solver):
    solver.set(timeout=10000)
    result = solver.check()
    if result == z3.unsat:
        return None
    if result != z3.sat:
        raise RuntimeError(solver.reason_unknown())
    model = solver.model()
    return lambda expr: model.eval(expr).as_long()


def notes(keys):
    return [(k, 1) for k in keys]


def fugue(tonal=True, low=48, high=72):
    solver = z3.Solver()
    subject = [60,64,67]
    answer = z3.Ints('a0 a1 a2')
    counter = z3.Ints('c0 c1 c2')
    for k, a, c in zip(subject, answer, counter):
        solver.add(a == k + (5 if tonal and k % 12 == 7 else 7),
                   c >= max(48,low), c <= min(high,72), c < a,
                   z3.Or([(a-c) % 12 == d for d in (0,3,4,7,8,9)]))
    solver.add(z3.Distinct(counter))
    value = solve(solver)
    if value is None:
        return None
    cs = list(map(value,counter))
    return Proposal('fugue', int(tonal), cs,
                    [notes(subject + cs), [(None,3)] + notes(map(value,answer))])


def jazz(tonic=0, low=48, high=76):
    solver = z3.Solver()
    rows = []
    for i, (root, third, seventh) in enumerate([(tonic+2,3,10), (tonic+7,4,10), (tonic,4,11)]):
        a, b = z3.Ints(f'low{i} high{i}')
        solver.add(a >= max(48,low), a < b, b <= min(76,high), b-a <= 16)
        for degree in (third, seventh):
            solver.add(z3.Or((a-root)%12 == degree, (b-root)%12 == degree))
        if rows:
            for old, new in zip(rows[-1], (a,b)):
                solver.add(old-new <= 2, new-old <= 2)
        rows.append((a,b))
    value = solve(solver)
    if value is None:
        return None
    chords = [(value(a),value(b)) for a,b in rows]
    return Proposal('jazz', tonic, chords, [notes(line) for line in zip(*chords)])


def tihai(period=16, gap=1):
    solver = z3.Solver()
    length = z3.Int('length')
    solver.add(length > 0, 3*length + 2*gap == period + 1)
    value = solve(solver)
    if value is None:
        return None
    size = value(length)
    pitches = [[z3.Int(f'k_{i}_{j}') for j in range(size)] for i in range(3)]
    for j,k in enumerate(pitches[0]):
        solver.add(z3.Or([k == p for p in (60,62,64,67)]), pitches[1][j] == k, pitches[2][j] == k)
        if j:
            solver.add(k != pitches[0][j-1])
    value = solve(solver)
    if value is None:
        return None
    phrase, second, third = [list(map(value, row)) for row in pitches]
    rests = [(None,gap)] if gap else []
    return Proposal('tihai', period, phrase,
                    [notes(phrase) + rests + notes(second) + rests + notes(third)], gap)


def nat(n):
    if type(n) is not int or not 0 <= n <= 127:
        raise ValueError('expected an integer in 0..127')
    return str(n)


def voice(events):
    def event(k, duration):
        d = nat(duration)
        return f'.rest {d}' if k is None else f'.note (pitch {nat(k)}) {d}'
    return '⟨[' + ','.join(event(k,d) for k,d in events) + ']⟩'


def claim(proposal):
    n = nat(proposal.parameter)
    if proposal.style == 'jazz':
        rows = ','.join(f'({nat(a)},{nat(b)})' for a,b in proposal.material)
        rule = f'jazz {n} [{rows}]'
    else:
        material = ','.join(map(nat,proposal.material))
        if proposal.style == 'fugue' and n in ('0','1'):
            rule = f"fugue {'.tonal' if n == '1' else '.real'} [{material}]"
        elif proposal.style == 'tihai':
            rule = f'tihai {n} {nat(proposal.gap)} [{material}]'
        else:
            raise ValueError('unknown template or answer')
    score = '⟨[' + ','.join(map(voice,proposal.voices)) + ']⟩'
    return rule, score


HEADER = '''import Services.Synthesis.Templates
namespace Musiclib.Synthesis
open Musiclib.Core Musiclib.ScoreIO Musiclib.Synthesis.Templates
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
'''


def certificate(proposal):
    rule, score = claim(proposal)
    return HEADER + f'''
def submitted : Score := {score}
def certified : Templates.CertifiedScore ({rule}) where
  score := submitted
  valid := by decide +kernel

def scoreData : ScoreData := ScoreData.encode certified.score
theorem recoverScore : scoreData.decode = .ok submitted := ScoreData.decode_encode submitted
end Musiclib.Synthesis
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('style', choices=('fugue','jazz','tihai'))
    parser.add_argument('--real', action='store_true', help='赋格采用守音答题')
    parser.add_argument('--tonic', type=int, default=0, help='爵士主音 0–11')
    parser.add_argument('--period', type=int, default=16)
    parser.add_argument('--gap', type=int, default=1)
    parser.add_argument('--certificate', type=Path)
    args = parser.parse_args()
    if not 0 <= args.tonic < 12 or not 1 <= args.period <= 96 or not 0 <= args.gap <= 96:
        parser.error('tonic 0–11, period 1–96, gap 0–96')
    proposal = {'fugue':lambda: fugue(not args.real), 'jazz':lambda: jazz(args.tonic),
                'tihai':lambda: tihai(args.period,args.gap)}[args.style]()
    if proposal is None:
        print('unsat',file=sys.stderr)
        return 1
    source = certificate(proposal)
    data = check_lean(source)
    if args.certificate:
        args.certificate.write_text(source,encoding='utf-8')
    print(json.dumps(data))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
