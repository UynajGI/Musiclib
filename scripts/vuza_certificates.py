"""Choose a factor and a missing translation for each small-order Lean certificate.

The choices affect search speed. Lean independently proves that every enumerated
case passes its checker and that every cyclic tiling appears among those cases.
"""
from pathlib import Path
from math import gcd, isqrt


def rotate(mask, k, n):
    return ((mask << k) | (mask >> (n-k))) & ((1 << n)-1)


def coloring(vertices, graph):
    count = 0
    while vertices:
        count += 1
        choices = vertices
        while choices:
            i = choices.bit_length()-1
            bit = 1 << i
            vertices ^= bit
            choices &= ~(bit | graph[i])
    return count


def prime_shifts(n):
    return [n//p for p in range(2,n+1) if n % p == 0
            and all(p % q for q in range(2,isqrt(p)+1))]


def check(vertices, graph, size, chosen, n, shifts, budget):
    budget[0] -= 1
    if budget[0] < 0:
        return False
    if size == 0:
        return any(rotate(chosen,t,n) == chosen for t in shifts)
    if coloring(vertices, graph) < size:
        return True
    i = vertices.bit_length()-1
    bit = 1 << i
    rest = vertices ^ bit
    return (check(rest & graph[i],graph,size-1,chosen | bit,n,shifts,budget)
            and check(rest,graph,size,chosen,n,shifts,budget))


def choose(n, masks, sizes, shifts):
    choices = []
    for side,(mask,size) in enumerate(zip(masks,sizes)):
        graph = [rotate(mask,i,n) for i in range(n)]
        for t in shifts:
            vertices = mask & ~(1<<t)
            choices.append((coloring(vertices,graph)-(size-1),size,side,t,vertices,graph))
    choices.sort()
    for limit in (1,15,127,1023,8191,65535,524287):
        for _,size,side,t,vertices,graph in choices:
            budget = [limit]
            if check(vertices,graph,size-1,1,n,shifts,budget):
                return 2*t+side, limit-budget[0]
    raise ArithmeticError((n,masks,sizes))


def choices_for(n):
    ds = [d for d in range(1,n) if n % d == 0]
    sizes = [a for a in range(2,n) if n % a == 0 and 1 < n//a]
    classes = [sum(1<<x for x in range(1,n) if gcd(n,x)==d) for d in ds]
    masks = [0]
    for cls in reversed(classes):
        masks += [m | cls for m in masks]
    full = (1 << n)-2
    shifts = prime_shifts(n)
    choices = []
    cost = 0
    for mask in masks:
        for a in sizes:
            code,nodes = choose(n,(mask,full^mask),(a,n//a),shifts)
            choices.append(code)
            cost += nodes
    return masks,sizes,choices,cost


def generate():
    lines = [
        'import Math.Rhythm.Palettes', '',
        '/-! # Kernel-checked exclusions of all positive orders below 72', '',
        'The packed bytes select a factor and a candidate missing translation.',
        'Regenerate the hints with `python scripts/vuza_certificates.py`. -/', '',
        'namespace Musiclib.Math.Rhythm.Vuza', 'open Search', '',
        'set_option maxRecDepth 50000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
    ]
    for n in range(1,72):
        masks, sizes, choices, cost = choices_for(n)
        names = []
        for offset in range(0, len(masks), 8):
            group = masks[offset:offset+8]
            group_codes = choices[offset*len(sizes):(offset+len(group))*len(sizes)]
            hints = hex(int.from_bytes(bytes(group_codes),'little'))
            name = f'b{n}_{offset//8}'
            names.append(name)
            literals = ', '.join(hex(m) for m in group)
            lines += [f'private def {name} : Batch {n} :=',
                      f'  batch {n} [{literals}]', f'    {hints} (by decide +kernel)', '']
        batches = '[\n    ' + ',\n    '.join(', '.join(names[i:i+8]) for i in range(0,len(names),8)) + ']'
        lines += [f'private theorem order{n} (A B : Finset (ZMod {n})) : ¬ IsVuza A B :=',
                  f'  exclusion_of_batches {batches} (by decide +kernel) A B', '']
        print(n, 'cases',len(choices),'nodes',cost,flush=True)
    lines += ['/-- Every positive cyclic order strictly below 72 has a periodic factor in every nontrivial tiling. -/',
              'theorem no_vuza_below_72 {n : ℕ} (hn : 0 < n) (hlt : n < 72) (A B : Finset (ZMod n)) : ¬ IsVuza A B := by',
              '  interval_cases n <;> first', *[f'    | exact order{n} A B' for n in range(1,72)], '',
              '/-- The least positive order admitting a nontrivial aperiodic canon is exactly 72. -/',
              'theorem least_vuza_order : IsLeast {n : ℕ | 0 < n ∧ ∃ A B : Finset (ZMod n), IsVuza A B} 72 := by',
              '  refine ⟨⟨by decide, entry72, voice72, canon72⟩, ?_⟩',
              '  rintro n ⟨hn, A, B, h⟩',
              '  exact le_of_not_gt (fun hlt => no_vuza_below_72 hn hlt A B h)', '',
              'end Musiclib.Math.Rhythm.Vuza', '']
    target = Path(__file__).resolve().parents[1] / 'Math' / 'Rhythm' / 'Minimum.lean'
    target.write_text('\n'.join(lines), encoding='utf-8')


if __name__ == '__main__':
    generate()
