import argparse
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from pathlib import Path


def digest(value):
    return hashlib.sha256(json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def pitch(p):
    if p is None:
        return None
    return 12*(p['octave']+1)+(0,2,4,5,7,9,11)['CDEFGAB'.index(p['letter'])]+p['alter']


def signature(witness):
    lines = tuple(tuple((pitch(e['pitch']),F(*e['duration'])) for e in v) for v in witness['score']['voices'])
    return lines, tuple(witness['harmony']), F(*witness['cost'])


def expected(group, index):
    data = group['generate']
    a,b = data['rules'][0]['allowed']
    x,y = [F(*item['duration']) for item in data['rhythms']['x'][0]]
    line = ((a,x),(b,y))
    i = ('I',)
    yield 'generate', {((((u,x),(v,y)),),i,F(int(v-u != b-a),3)) for u,v in product((a,b),repeat=2)}
    yield 'joint', {((row,),(symbol,),0) for u,symbol in [(a,'I'),(a+2,'V')]
                    for row in [((u,2),), ((u,x),(a,y)), ((u,x),(b,y))]}
    yield 'harmonize', {((line,((k,2),)),i,0) for k in (a-12,a-5)}
    yield 'counterpoint', {((line,((u,x),(v,y))),i,0) for u,v in product((a-12,a-5),(b-12,a-5))
                           if a-u in (7,12) and b-v in (7,12)}
    yield 'continue', {((line+((k,2),)+line,),i*3,0) for k in (a,b)}
    yield 'rewrite', {((line+((b,2),)+line,),i*3,0)}
    yield 'transform', {((((a,y),(b,x)),),i,0)}
    yield 'orchestrate', {((line,((a-12,x),(b-12,y))),i,0)}
    pitches = a-12, a-12+(4 if index<12 else 3), a-5
    bass = tuple((pitches[e['relative']['value']-1],F(2,3)) for e in group['accompany']['lines']['y'])
    yield 'accompany', {((line,bass),i,0)}
    width = 4*F(*group['meter']['meters'][1])
    yield 'meter', {((((a,x+1),(None,width-1)),),i*2,0)}
    mode = index%7
    steps = (2,2,1,2,2,2,1)*2
    durations = (x,y,1,1,1,1,1) if x.denominator==8 else (1,)*7
    yield 'mode', {((tuple((a+sum(steps[mode:mode+j]),d) for j,d in enumerate(durations)),),i,0)}
    yield 'exchange', {((line,((None,x),(b-12,y))),i,0)}


def check(bundle, report):
    tasks = bundle['problems']
    if digest(tasks) != bundle['sha256'] or bundle['sha256'] != report['input_sha256']:
        raise ValueError('task collection digest mismatch')
    indices = bundle.get('indices', list(range(24)))
    if (not isinstance(indices, list) or len(indices) != 24
            or any(type(i) is not int or not 0 <= i < 240 for i in indices) or len(set(indices)) != 24):
        raise ValueError('invalid holdout group indices')
    varied = 'rhythm_profile' in bundle
    if varied and (bundle['rhythm_profile']!='paired-eighths-v1' or set(indices)!=set(range(24))):
        raise ValueError('invalid holdout rhythm profile or key coverage')
    groups: dict[int, dict[str, dict]] = {i: {} for i in indices}
    seen = set()
    tonics = 'C Db D Eb E F F# G Ab A Bb B'.split()
    for task in tasks:
        plan = task['plan']
        if digest(plan) != task['plan_sha256']:
            raise ValueError('plan digest mismatch')
        family = task['family']
        index = int(task['id'].rsplit('-', 1)[-1])
        if index not in groups or task['id'] != f'held-{family}-{index}' or family in groups[index]:
            raise ValueError('invalid holdout task group')
        if task['plan_sha256'] in seen:
            raise ValueError('duplicate holdout plan')
        seen.add(task['plan_sha256'])
        key = tonics[index % 12] + (' major' if index < 12 else ' minor')
        root = 60 + index % 12
        if (plan['key'] != key or plan['parts']['x'][0] != root
                or (family == 'generate' and plan['rules'][0]['allowed'][0] != root)):
            raise ValueError('holdout group tonality mismatch')
        groups[index][family] = plan
    families = {'generate', 'joint', 'harmonize', 'counterpoint', 'continue', 'rewrite',
                'transform', 'orchestrate', 'accompany', 'meter', 'mode', 'exchange'}
    if any(group.keys() != families for group in groups.values()):
        raise ValueError('incomplete task collection')
    for group in groups.values():
        x,y = (F(*item['duration']) for item in group['generate']['rhythms']['x'][0])
        if x+y!=2 or min(x,y)<=0 or (x.denominator==8)!=varied:
            raise ValueError('holdout rhythm profile mismatch')
        durations = tuple(F(*e['duration']) for e in group['mode']['lines']['x'])
        if durations!=((x,y,1,1,1,1,1) if varied else (1,)*7):
            raise ValueError('holdout modal rhythm mismatch')
    targets = {f'held-{family}-{i}':values for i,g in groups.items() for family,values in expected(g,i)}
    if len(tasks)!=len(targets) or {p['id'] for p in tasks} != set(targets):
        raise ValueError('incomplete task collection')
    count = total = 0
    for task,problem in zip(tasks,report['problems'],strict=True):
        if any(task[k]!=problem[k] for k in ('id','family','plan_sha256')):
            raise ValueError('mismatched task')
        target = targets[task['id']]
        if len(set(task['seeds']))!=10 or len(task['seeds'])!=10:
            raise ValueError('expected ten distinct seeds')
        for seed,row in zip(task['seeds'],problem['runs'],strict=True):
            if row['seed']!=seed or row['status']!='optimal_in_domain' or row['stop']!='exhausted':
                raise ValueError((task['id'],seed,'incomplete search'))
            actual = [signature(w) for w in row['witnesses']]
            if set(actual)!=target or len(target)!=len(actual) or row['solutions']!=len(actual):
                raise ValueError((task['id'],seed,'incorrect solution set',actual,target))
            if row['first']!=row['witnesses'][0] or row['best'] not in row['witnesses'] or (
                    F(*row['best']['cost'])!=min(t[2] for t in target)):
                raise ValueError((task['id'],seed,'incorrect first or best'))
            count += 1
            total += len(actual)
    return dict(problems=len(tasks),runs=count,witnesses=total)


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('collection',type=Path)
    parser.add_argument('report',type=Path)
    args = parser.parse_args()
    print(check(json.loads(args.collection.read_bytes()),json.loads(args.report.read_bytes())))
