import argparse
from fractions import Fraction
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import platform
import random
import statistics
import sys
from time import perf_counter_ns


KEYS = 'C Db D Eb E F F# G Ab A Bb B'.split()
ROMAN = 'I II III IV V VI VII'.split()
ENGINES = {'transform':('musiclib','music21'),'pattern':('musiclib','musiclang'),
           'nested':('musiclib','music21'),'multitrack':('musiclib','musiclang'),
           'measures':('musiclib','music21'),'segments':('musiclib','musiclang'),
           'inversion':('musiclib','music21'),'swap':('musiclib','musiclang'),
           'swap_material':('musiclib','musiclang')}


def digest(data):
    return hashlib.sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def inputs(task,seed):
    rng = random.Random(seed)
    if task in ('nested','multitrack','measures','segments','swap','swap_material'):
        shapes = [['1/3','2/3','1','2'],['3/2','1/2','2'],['1','3'],['4']]
        bars = []
        for i in range(8):
            voices = [[[rng.choice([0,1,2,None]),d] for d in shapes[(i+j)%4]] for j in range(3)]
            bars.append(dict(shift=(seed+5*i)%12,voices=voices))
        if task in ('swap','swap_material'):
            return dict(seed=seed,bars=bars,swap=[[0,1],[0,2],[1,2]][seed%3])
        return dict(seed=seed,bars=bars)
    if task in ('transform','inversion'):
        durations = ['1/3','2/3','1/2','3/2','1','2']
        events = [[None if rng.randrange(6)==0 else rng.randrange(48,81),rng.choice(durations)] for _ in range(32)]
        if task=='inversion':
            return dict(seed=seed,axis=54+seed%24,events=events)
        return dict(seed=seed,shift=seed%25-12,stretch=['1/2','2','3/2'][seed%3],events=events)
    regions = []
    for i,degree in enumerate((0,3,4,1)):
        regions.append(dict(root=(seed+5*i)%12,minor=(seed//12+i)%2,degree=degree,
                            voices=[[rng.randrange(3) for _ in range(4)] for _ in range(3)]))
    return dict(seed=seed,regions=regions,durations=['1/3','2/3','1','2'])


def expected(task,case):
    if task=='swap_material':
        return expected('swap',case)
    if task in ('measures','segments'):
        result = []
        for index,bar in enumerate(case['bars']):
            voices = []
            for line in bar['voices']:
                t = Fraction(0)
                events = []
                for degree,duration in line:
                    key = None if degree is None else 60+bar['shift']+(0,4,7)[degree]
                    events.append([str(t),duration,key])
                    t += Fraction(duration)
                voices.append(events)
            result.append(dict(start=str(4*index),duration='4',voices=voices))
        return result
    if task in ('nested','multitrack','swap'):
        result = [[] for _ in range(3)]
        for index,bar in enumerate(case['bars']):
            for voice,line in enumerate(bar['voices']):
                t = Fraction(4*index)
                for degree,duration in line:
                    key = None if degree is None else 60+bar['shift']+(0,4,7)[degree]
                    end = t+Fraction(duration)
                    result[voice].append([str(t),str(end),key])
                    t = end
        if task=='swap':
            a,b = case['swap']
            result[a],result[b] = result[b],result[a]
        return result
    if task=='inversion':
        return [[None if key is None else 2*case['axis']-key,d] for key,d in case['events']]
    if task=='transform':
        return [[None if key is None else key+case['shift'],str(Fraction(d)*Fraction(case['stretch']))]
                for key,d in case['events']]
    result = []
    for region in case['regions']:
        root = 60+region['root']
        steps = (0,2,3,5,7,8,11,12,14) if region['minor'] else (0,2,4,5,7,9,11,12,14)
        for voice in region['voices']:
            result.append([[root+steps[region['degree']+2*p],d] for p,d in zip(voice,case['durations'],strict=True)])
    return result


def midi(p):
    return 12*(p['octave']+1)+dict(C=0,D=2,E=4,F=5,G=7,A=9,B=11)[p['letter']]+p['alter']


def multitrack_renderer(engine, *, structured=False, swap=False):
    if engine=='music21':
        from music21 import note, stream
        def nested(case):
            score = stream.Score()
            for i in range(3):
                part = stream.Part()
                for bar in case['bars']:
                    measure = stream.Measure()
                    for degree,duration in bar['voices'][i]:
                        event = note.Rest() if degree is None else note.Note((60,64,67)[degree])
                        event.duration.quarterLength = Fraction(duration)
                        measure.append(event)
                    measure.transpose(bar['shift'],inPlace=True)
                    part.append(measure)
                score.insert(0,part)
            if structured:
                result = []
                measures = [part.getElementsByClass(stream.Measure) for part in score.parts]
                for group in zip(*measures,strict=True):
                    (start,duration), = {(Fraction(m.offset),Fraction(m.quarterLength)) for m in group}
                    voices = [[[str(Fraction(e.offset)),str(Fraction(e.quarterLength)),
                                None if e.isRest else e.pitch.midi] for e in m.notesAndRests] for m in group]
                    result.append(dict(start=str(start),duration=str(duration),voices=voices))
                return result
            return [[[str(Fraction(e.offset)),str(Fraction(e.offset)+Fraction(e.quarterLength)),
                      None if e.isRest else e.pitch.midi] for e in part.flatten().notesAndRests] for part in score.parts]
        return nested
    if engine=='musiclang':
        from musiclang import Tonality
        from musiclang.library import I, b0, b1, b2, r
        def multitrack(case):
            score = None
            for bar in case['bars']:
                chord = I % Tonality(bar['shift'],'M')
                voices = {}
                for i,line in enumerate(bar['voices']):
                    events = [(r if k is None else (b0,b1,b2)[k]).set_duration(Fraction(d)) for k,d in line]
                    melody = events[0]
                    for e in events[1:]:
                        melody += e
                    voices[f'piano__{i}'] = melody
                segment = chord(**voices)
                score = segment if score is None else score+segment
            if swap:
                left,right = (f'piano__{i}' for i in case['swap'])
                score = score.replace_instruments(**{left:right,right:left})
            if structured:
                result = []
                start = Fraction(0)
                for chord in score.chords:
                    tracks = {f'piano__{i}': [] for i in range(3)}
                    for a,b,pitch,_,part,_ in chord.to_sequence():
                        tracks[part].append([str(a),str(b-a),None if pitch is None else 60+int(pitch)])
                    result.append(dict(start=str(start),duration=str(chord.duration),voices=list(tracks.values())))
                    start += chord.duration
                return result
            result = [[] for _ in range(3)]
            for e in score.to_sequence().itertuples():
                voice = int(e.instrument.split('__')[1])
                result[voice].append([str(e.start),str(e.end),None if e.silence else 60+int(e.pitch)])
            return result
        return multitrack
    from Services.Composer import Note, Rest, seq, sim, transform
    if swap:
        from Services.Composer import Plan, solve
        def exchanged(case):
            names = ('x','y','z')
            bars = case['bars']
            plan = Plan(key='C major',meter=(4,4),sections=[('A',len(bars))],parts={n:(48,84) for n in names})
            for i,name in enumerate(names):
                line = [Rest(Fraction(d)) if k is None else Note((60,64,67)[k]+bar['shift'],Fraction(d))
                        for bar in bars for k,d in bar['voices'][i]]
                plan = plan.line(name,line)
            original = solve(plan,max_solutions=1)
            selected = original.select(original.candidates[0])
            a,b = case['swap']
            child = selected.swap_parts(names[a],names[b],beats=(0,4*len(bars)))
            score = solve(child,max_solutions=1).candidates[0].score
            result = []
            for voice in score['voices']:
                t = Fraction(0)
                row = []
                for event in voice:
                    end = t+Fraction(*event['duration'])
                    pitch = event['pitch']
                    row.append([str(t),str(end),None if pitch is None else midi(pitch)])
                    t = end
                result.append(row)
            return result
        return exchanged
    def combined(case):
        bars = []
        for bar in case['bars']:
            voices = []
            for line in bar['voices']:
                material = [Rest(Fraction(d)) if k is None else Note((60,64,67)[k],Fraction(d)) for k,d in line]
                voices.append(transform(material,transpose=bar['shift']))
            bars.append(sim(*voices))
        if structured:
            result = []
            start = Fraction(0)
            for bar in bars:
                voices = []
                for line in bar:
                    t = Fraction(0)
                    events = []
                    for event in line:
                        events.append([str(t),str(event.duration),None if isinstance(event,Rest) else event.pitch])
                        t += event.duration
                    voices.append(events)
                result.append(dict(start=str(start),duration=str(t),voices=voices))
                start += t
            return result
        score = sim(*(seq(*line) for line in zip(*bars,strict=True)))
        if 'swap' in case:
            a,b = case['swap']
            parts = list(score)
            parts[a],parts[b] = parts[b],parts[a]
            score = sim(*parts)
        result = []
        for voice in score:
            t = Fraction(0)
            row = []
            for e in voice:
                row.append([str(t),str(t+e.duration),None if isinstance(e,Rest) else e.pitch])
                t += e.duration
            result.append(row)
        return result
    return combined


def renderer(engine,task):
    if task=='swap_material':
        return multitrack_renderer(engine,swap=engine=='musiclang')
    if task in ('nested','multitrack','measures','segments','swap'):
        return multitrack_renderer(engine,structured=task in ('measures','segments'),swap=task=='swap')
    if engine=='music21':
        from music21 import interval, note, pitch, stream
        def transpose(case):
            line = stream.Stream()
            for key,d in case['events']:
                item = note.Rest() if key is None else note.Note(key)
                item.duration.quarterLength = Fraction(d)
                line.append(item)
            if task=='inversion':
                axis = pitch.Pitch(case['axis'])
                for event in line.notes:
                    distance = interval.notesToChromatic(axis,event.pitch)
                    event.pitch = distance.reverse().transposePitch(axis)
            else:
                line.transpose(case['shift'],inPlace=True)
                line.augmentOrDiminish(Fraction(case['stretch']),inPlace=True)
            return [[None if n.isRest else n.pitch.midi,str(Fraction(n.quarterLength))] for n in line.notesAndRests]
        return transpose
    if engine=='musiclang':
        from musiclang import Tonality
        from musiclang.library import I, II, III, IV, V, VI, VII, b0, b1, b2
        def patterns(case):
            result = []
            for region in case['regions']:
                key = Tonality(region['root'],'m' if region['minor'] else 'M')
                chord = (I,II,III,IV,V,VI,VII)[region['degree']] % key
                for voice in region['voices']:
                    notes = [(b0,b1,b2)[p].set_duration(Fraction(d)) for p,d in zip(voice,case['durations'],strict=True)]
                    line = notes[0]
                    for n in notes[1:]:
                        line += n
                    result.append([[60+int(p),str(end-start)] for start,end,p,*_ in chord(line).to_sequence()])
            return result
        return patterns
    from Services.Composer import Note, Rest, Relative, resolve_pattern, transform
    if task in ('transform','inversion'):
        def shifted(case):
            line = [Rest(Fraction(d)) if k is None else Note(k,Fraction(d)) for k,d in case['events']]
            if task=='inversion':
                events = transform(line,axis=case['axis'])
            else:
                events = transform(line,transpose=case['shift'],stretch=Fraction(case['stretch']))
            return [[None if isinstance(n,Rest) else n.pitch,str(n.duration)] for n in events]
        return shifted
    def resolved(case):
        result = []
        for region in case['regions']:
            key = KEYS[region['root']]+(' minor' if region['minor'] else ' major')
            chord = ROMAN[region['degree']]
            low = 60+region['root']+(0,2,4,5,7,9,11)[region['degree']]
            for voice in region['voices']:
                line = [Note(Relative('chord',p+1),Fraction(d)) for p,d in zip(voice,case['durations'],strict=True)]
                notes = resolve_pattern(line,key=key,harmony=[chord],width=4,low=low)
                result.append([[midi(n.pitch),str(n.duration)] for n in notes])
        return result
    return resolved


def run(engine,task,start,count):
    import resource
    render = renderer(engine,task)
    rows = []
    for seed in range(start,start+count):
        case = inputs(task,seed)
        want = expected(task,case)
        t = perf_counter_ns()
        try:
            output = render(case)
            elapsed = perf_counter_ns()-t
            row = dict(elapsed_ns=elapsed,output=output,passed=output==want)
        except Exception as error:
            row = dict(elapsed_ns=perf_counter_ns()-t,error=repr(error),passed=False)
        rows.append(dict(case=case,**row))
    name = 'musiclib-composer' if engine=='musiclib' else engine
    return dict(task=task,engine=engine,version=version(name),python=platform.python_version(),start=start,count=count,
                platform=sys.platform,peak_rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,rows=rows)


def summarize(report):
    rows = report['rows']
    ns = sorted(r['elapsed_ns'] for r in rows)
    return dict(engine=report['engine'],passed=sum(r['passed'] for r in rows),count=len(rows),
                median_ns=statistics.median(ns),p95_ns=ns[(95*len(ns)+99)//100-1],peak_rss=report['peak_rss'])


def compare(task,reports,start,count):
    for engine,report in zip(ENGINES[task],reports,strict=True):
        if (report['engine'],report['task'],report['start'],report['count'])!=(engine,task,start,count):
            raise ValueError('mismatched peer run')
        for seed,row in zip(range(start,start+count),report['rows'],strict=True):
            case = inputs(task,seed)
            if (case!=row['case'] or row['passed']!=(row.get('output')==expected(task,case))
                    or type(row['elapsed_ns']) is not int or row['elapsed_ns']<0):
                raise ValueError(f'invalid peer witness at {seed}')
    pairs = [dict(seed=a['case']['seed'],passed=a['passed'] and b['passed'],delta_ns=a['elapsed_ns']-b['elapsed_ns'])
             for a,b in zip(reports[0]['rows'],reports[1]['rows'],strict=True)]
    return dict(task=task,hashes=list(map(digest,reports)),summary=list(map(summarize,reports)),pairs=pairs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('task',choices=ENGINES)
    parser.add_argument('engine',choices=('musiclib','musiclang','music21','compare'))
    parser.add_argument('output',type=Path)
    parser.add_argument('--reports',type=Path,nargs=2)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--count',type=int,default=240)
    args = parser.parse_args()
    if args.count<1 or (args.engine=='compare')!=bool(args.reports):
        parser.error('positive count and exactly two reports for comparison required')
    if args.engine=='compare':
        result = compare(args.task,[json.loads(p.read_bytes()) for p in args.reports],args.start,args.count)
        summary = result['summary']
    else:
        if args.engine not in ENGINES[args.task]:
            parser.error('no adapter for this task')
        result = run(args.engine,args.task,args.start,args.count)
        summary = [summarize(result)]
    with args.output.open('x',encoding='utf-8') as f:
        json.dump(result,f,separators=(',',':'))
    print(json.dumps(summary))
    return int(any(s['passed']!=s['count'] for s in summary))


if __name__=='__main__':
    raise SystemExit(main())
