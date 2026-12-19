import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter

from examples.composer_series_peer import run_oz
from Services.Composer import Note, Plan, first_species_rows, music_rule, solve
from Services.Composer.generator_check import midi


CANTUS = [62,65,64,62,67,65,69,67,65,64,62]
SOURCE = '47450de067f62206a10f9ba3a1a7ad680604757418c538f390d590b180c2cfec'


def oz_rows(source,build,engine,modules,cantus=CANTUS):
    if hashlib.sha256(source).hexdigest()!=SOURCE:
        raise ValueError('expected the Strasheela 852598b first species example')
    text = source.decode('latin1')
    body = text[text.index('proc {Fux_FirstSpecies MyScore}'):text.index('{Init.setTempo')]
    original = ' '.join(map(str, CANTUS))
    if body.count(original) != 1 or len(cantus) != 11 or any(type(k) is not int or not 60 <= k <= 76 for k in cantus):
        raise ValueError('expected eleven fixed cantus pitches in the shared range')
    body = body.replace(original, ' '.join(map(str, cantus)))
    program = '''functor
import FD FS Search System Application
Score at 'x-ozlib://anders/strasheela/source/ScoreCore.ozf'
LUtils at 'x-ozlib://anders/strasheela/source/ListUtils.ozf'
Pattern at 'x-ozlib://anders/strasheela/Pattern/Pattern.ozf'
define
'''+body+'''
proc {Rows Xs}
   S Notes
in
   {Fux_FirstSpecies S}
   Notes = {{S getItems($)}.1 getItems($)}
   Xs = {Map Notes fun {$ N} {N getPitch($)} end}
   {FD.distribute ff Xs}
end
for Row in {Search.base.all Rows} do
   {ForAll Row System.show}
end
{Application.exit 0}
end
'''
    keys,seconds = run_oz(program,build,engine,180,modules)
    return [keys[i:i+11] for i in range(0,len(keys),11)],seconds


SCALE = (0,2,4,5,7,9,11)
SECTIONS = [('body',8,SCALE),('preparation',1,SCALE[1:]),('leading',1,(1,)),('final',1,SCALE)]


def pitch_rows(cantus):
    domains = [[k for k in range(60,77) if k % 12 in pcs] for _,n,pcs in SECTIONS for _ in range(n)]
    return first_species_rows(cantus,domains,motion=(15,30),max_perfect=4,max_nodes=2000000,max_solutions=None)


def plan(cantus=CANTUS):
    sections = [(name,n) for name,n,_ in SECTIONS]
    rules = [music_rule('scale_'+name,'pitch','cp',modulo_octave=True,section=name,allowed=pcs)
             for name,_,pcs in SECTIONS]
    p = Plan(key='C major',meter=(4,4),sections=sections,parts={'cp':(60,76),'cf':(60,76)},rules=rules)
    p = p.line('cf',[Note(k,4) for k in cantus]).line('cp',[Note(None,4) for _ in cantus])
    return p.first_species('cp',cantus='cf',motion=(15,30),max_perfect=4)


def checked(rows, cantus=CANTUS):
    if not rows or len(set(map(tuple,rows)))!=len(rows):
        raise ValueError('empty or duplicate first species rows')
    for row in rows:
        if len(row)!=11 or not all(type(k)==int and 60<=k<=76 for k in row):
            raise ValueError('invalid pitch domain')
        moves = [b-a for a,b in zip(row,row[1:])]
        gaps = [p-q for p,q in zip(row,cantus,strict=True)]
        perfect = [i for i,g in enumerate(gaps) if abs(g) in (0,7,12)]
        if (any(x%12 not in (0,2,4,5,7,9,11) for x in row[:9]+row[10:])
                or row[9]%12!=1 or row[8]%12==0
                or any(abs(m) not in (1,2,3,4,5,7,12) for m in moves)
                or not 15<=sum(map(abs,moves))<=30
                or any(abs(g) not in (3,4,7,8,9,12,15,16) for g in gaps)
                or any(g not in (-12,0,7,12) for g in (gaps[0],gaps[-1]))
                or len(perfect)>=len(row)//2
                or any(moves[i-1]*(cantus[i]-cantus[i-1])>0 for i in perfect if i)):
            raise ValueError(('invalid first species witness',row))
    return sorted(rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source',type=Path)
    parser.add_argument('output',type=Path)
    for name in ('build','engine','modules'):
        parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--cantus',type=int,nargs=11,default=CANTUS)
    args = parser.parse_args()
    cantus = args.cantus
    native,elapsed = oz_rows(args.source.read_bytes(),args.build.resolve(),args.engine.resolve(),args.modules.resolve(),cantus)
    expected = checked(native,cantus)
    start = perf_counter()
    pitches = pitch_rows(cantus)
    pitch_seconds = perf_counter()-start
    if not pitches['complete'] or checked(pitches['rows'],cantus)!=expected:
        raise ValueError(('different pitch sets',pitches['stop'],len(pitches['rows']),len(native)))
    start = perf_counter()
    result = solve(plan(cantus),max_nodes=2000000,max_solutions=None)
    duration = perf_counter()-start
    rows = []
    for item in result.candidates:
        cp,cf = item.score['voices']
        if list(map(midi,cf))!=cantus or any(e['duration']!=[4,1] for e in cp+cf):
            raise ValueError('changed cantus or event duration')
        rows.append(list(map(midi,cp)))
    if result.record['stop']!='exhausted' or checked(rows,cantus)!=expected:
        raise ValueError(('different solution sets',result.record['stop'],len(rows),len(native)))
    summary = dict(source_sha256=SOURCE,count=len(rows),nodes=result.record['nodes'],musiclib_seconds=duration,
                   pitch_seconds=pitch_seconds,pitch_nodes=pitches['nodes'],
                   oz_process_seconds=elapsed,solutions_sha256=hashlib.sha256(
                       json.dumps(expected,separators=(',',':')).encode()).hexdigest())
    with args.output.open('x',encoding='utf-8') as out:
        json.dump(dict(summary,cantus=cantus,musiclib=rows,pitches=pitches['rows'],strasheela=native),out,separators=(',',':'))
    print(json.dumps(summary))


if __name__=='__main__':
    main()
