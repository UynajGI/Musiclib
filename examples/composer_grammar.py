import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path


KEYS = 'C Db D Eb E F F# G Ab A Bb B'.split()
SYMBOLS = ('I','IV','V')


def check(score,events,key,chord,beats):
    root,mode = key.split()
    degree = (0,5,7)[SYMBOLS.index(chord)]
    third = 3 if mode=='minor' and chord!='V' else 4
    pcs = {(KEYS.index(root)+degree+step)%12 for step in (0,third,7)}
    line, = score['voices']
    if sum(Fraction(*e['duration']) for e in line)!=beats:
        raise ValueError('wrong phrase length')
    target = None
    for event,(role,duration) in zip(reversed(line),reversed(events),strict=True):
        pitch = event['pitch']
        if event['duration']!=duration or (pitch is None)!=(role=='R'):
            raise ValueError('wrong duration or rest')
        if pitch is None:
            continue
        midi = 12*(pitch['octave']+1)+dict(C=0,D=2,E=4,F=5,G=7,A=9,B=11)[pitch['letter']]+pitch['alter']
        if not 48<=midi<=84 or role not in ('A','C'):
            raise ValueError('unexpected pitch or role')
        if role=='C' and midi%12 not in pcs:
            raise ValueError('not a chord tone')
        if role=='A' and (target is None or target-midi not in (1,2)):
            raise ValueError('unresolved approach')
        target = midi


def trials(source,version,beats,count):
    from Services.Composer import Grammar, Plan, solve, verify_plan
    grammar = Grammar.from_improvisor(source,start=f'Seg{beats}',length=beats,version=version)
    for seed in range(count):
        key = KEYS[seed%12]+(' minor' if seed//12%2 else ' major')
        symbol = SYMBOLS[seed%3]
        pattern,record = grammar.sample(seed=seed)
        plan = Plan(key=key,meter=(beats,4),sections=[('A',1)],parts={'x':(48,84)})
        plan = plan.harmony([symbol]).propose('x',pattern,hard=True)
        result = solve(plan,seed=seed,max_solutions=1,timeout_ms=3000)
        score = None
        if result.feasible:
            candidate = result.candidates[0]
            score = candidate.score
            if candidate.harmony!=[symbol] or verify_plan(plan,score,candidate.harmony)['status']!='passed':
                raise ValueError('inconsistent harmonic realization')
            check(score,record['events'],key,symbol,beats)
        yield dict(plan=plan.data,sample=record,seed=seed,score=score,status=result.record['status'],
                   stop=result.record['stop'],symbol=symbol)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('grammar',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--count',type=int,default=240)
    parser.add_argument('--reference',type=Path)
    args = parser.parse_args()
    if args.count<1:
        parser.error('expected positive sample count')
    raw = args.grammar.read_bytes()
    version = hashlib.sha256(raw).hexdigest()
    args.output.mkdir()
    failed = 0
    for beats in (2,4):
        name = f'results{beats}.jsonl'
        counts = Counter()
        reference = None
        if args.reference:
            reference = [json.loads(s) for s in (args.reference/name).read_bytes().splitlines()]
            if len(reference)!=args.count:
                raise ValueError('wrong reference size')
        with (args.output/name).open('x',encoding='utf-8') as f:
            for row in trials(raw.decode(),version,beats,args.count):
                if reference is not None:
                    original = reference[row['seed']]
                    if (row['score']!=original['score'] or row['sample']['events']!=original['sample']['events']
                            or original['seed']!=row['seed']):
                        raise ValueError('changed grammar witness')
                counts[row['stop']] += 1
                failed += int(row['score'] is None)
                print(json.dumps(row,separators=(',',':')),file=f)
        print(beats,dict(counts))
    print('missing',failed)
    return int(failed>0)


if __name__=='__main__':
    raise SystemExit(main())
