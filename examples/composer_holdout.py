import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from random import Random
from secrets import randbits

from Services.Composer import (Note, Plan, Rest, build_score, chord_tone_on_downbeat,
                               music_rule, solve, transform)


def digest(value):
    data = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()
    return hashlib.sha256(data).hexdigest()


def cases(rng, index, *, varied=False):
    k = index % 12
    root = 60 + k
    tonic = 'C Db D Eb E F F# G Ab A Bb B'.split()[k]
    key = tonic + (' major' if index < 12 else ' minor')
    third = 4 if index < 12 else 3
    distance = rng.choice([2, third, 5, 7])
    other = root + distance
    if varied:
        short = Fraction(rng.randrange(1,16,2),8)
    else:
        short = rng.choice([Fraction(1,2), Fraction(3,2), Fraction(2,3)])
    long = 2-short
    common = dict(key=key, meter=(2,4), sections=[('A',1)])
    solo = Plan(**common, parts={'x':(root,root+7)})
    duet = Plan(**common, parts={'x':(root,root+7),'y':(root-12,root-5)})
    options = [root,other]
    melody = [Note(root,short), Note(other,long)]
    yield 'generate', solo.rhythm('x',[[short,long]]).require(
        music_rule('register','pitch','x',allowed=options)).prefer(
        music_rule('direction','melodic','x',allowed=[distance]),Fraction(1,3))
    yield 'joint', solo.harmony(['I','V']).rhythm('x',[
        [Note([root,root+2],2)], [Note([root,root+2],short),Note(options,long)]
    ]).require(chord_tone_on_downbeat('x'))
    yield 'harmonize', duet.line('x',melody).harmony(['I','V']).line('y',[
        Note([root-12,root-5],2)]).require(chord_tone_on_downbeat('x')).require(chord_tone_on_downbeat('y'))
    yield 'counterpoint', duet.line('x',melody).line('y',[
        Note([root-12,root-5],short),Note([other-12,root-5],long)
    ]).require(music_rule('octaves','vertical','x','y',allowed=[7,12]))
    song = Plan(key=key,meter=(2,4),sections=[('A',1),('B',1),('C',1)],parts={'x':(root,root+7)})
    song = song.line('x',melody + [Note(options,2)] + melody).share('x',source='A',target='C',fields=['theme'])
    yield 'continue', song
    result = solve(song, max_solutions=None)
    parent = result.select(next(c for c in result.candidates if c.assignment['p:g:x:1:0']==root))
    edit = parent.reopen(part='x',beats=(2,4),fields=['pitch'])
    yield 'rewrite', edit.require(music_rule('new','pitch','x',allowed=[other]),section='B')
    yield 'transform', solo.line('x',transform(melody,axis=root,transpose=distance,reverse=True))
    yield 'orchestrate', duet.line('x',melody).double('x','y',octaves=-1).ensemble(
        {'x':rng.choice(['clarinet_bb','violin','trumpet_bb']),'y':'cello'})
    yield 'accompany', duet.line('x',melody).accompany('y','broken',pattern=rng.sample([1,2,3],3))
    width = rng.choice([3,5,7])
    mixed = Plan(key=key,meter=(4,4),pickup=short,sections=[('A',2)],meter_changes={1:(width,8)},
                 parts={'x':(root,root+7)})
    yield 'meter', mixed.line('x',[Note(root,short+1),Rest(Fraction(width,2)-1)])
    semitones = (0,2,4,5,7,9,11)
    mode = index%7
    steps = [(semitones[(mode+i)%7]-semitones[mode])%12 for i in range(7)]
    degrees = {str(i):(root+s)%12 for i,s in enumerate(steps)}
    notes = [dict(id=f'step-{i}',pitch=root+s,source=dict(degree=str(i))) for i,s in enumerate(steps)]
    if varied:
        for note,duration in zip(notes[:2],(short,long),strict=True):
            note['duration'] = [duration.numerator,duration.denominator]
    material = build_score([list(notes)])
    modal = Plan(key=key,meter=(7,4),sections=[('A',1)],parts={'x':(root,root+11)})
    yield 'mode', modal.bind('x',score=material).mode('x',degrees=degrees,ascending=list(degrees),
                                                     descending=list(reversed(degrees)),cycle=7,landing='0')
    yield 'exchange', duet.line('x',melody).line('y',[Rest(short),Note(other-12,long)]).ensemble(
        {'x':'clarinet_bb','y':'bass'})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--seed',type=int)
    parser.add_argument('--varied',action='store_true',help='vary paired durations in all twelve families across 24 keys')
    args = parser.parse_args()
    seed = args.seed if args.seed is not None else randbits(64)
    rng = Random(seed)
    problems = []
    for index in rng.sample(range(24),24):
        for family,plan in cases(rng,index,varied=args.varied):
            problems.append(dict(id=f'held-{family}-{index}',family=family,plan=plan.data,
                                 plan_sha256=digest(plan.data),seeds=rng.sample(range(1000,10000000),10)))
    bundle = dict(schema='composer-tasks-v1',source='composer_holdout',generator_seed=seed,
                  problems=problems,sha256=digest(problems))
    if args.varied:
        bundle['rhythm_profile'] = 'paired-eighths-v1'
    with args.output.open('x',encoding='utf-8') as output:
        json.dump(bundle,output,ensure_ascii=False)
    print(seed,len(problems),bundle['sha256'])


if __name__ == '__main__':
    main()
