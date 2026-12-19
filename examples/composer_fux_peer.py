import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import select
import signal
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from time import perf_counter

from examples.composer_series_peer import run_oz
from Services.Composer import Note, Plan, first_species_rows, music_rule, solve
from Services.Composer.generator_check import midi


CANTUS = [62,65,64,62,67,65,69,67,65,64,62]
SOURCE = '47450de067f62206a10f9ba3a1a7ad680604757418c538f390d590b180c2cfec'


def oz_program(source, cantus):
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
    return program


def oz_rows(source,build,engine,modules,cantus=CANTUS):
    keys,seconds = run_oz(oz_program(source, cantus),build,engine,180,modules)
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


def score_rows(cantus):
    start = perf_counter()
    result = solve(plan(cantus),max_nodes=2000000,max_solutions=None)
    duration = perf_counter()-start
    if result.record['stop'] != 'exhausted':
        raise ValueError(('incomplete score enumeration', result.record['stop']))
    rows = []
    for item in result.candidates:
        cp,cf = item.score['voices']
        if list(map(midi,cf))!=cantus or any(e['duration']!=[4,1] for e in cp+cf):
            raise ValueError('changed cantus or event duration')
        rows.append(list(map(midi,cp)))
    return rows, result.record['nodes'], duration


def emit():
    kind, *keys = sys.argv[1:]
    cantus = list(map(int, keys))
    if kind == 'score':
        rows, _, _ = score_rows(cantus)
    elif kind == 'pitch':
        result = pitch_rows(cantus)
        if not result['complete']:
            raise ValueError(('incomplete pitch enumeration', result['stop']))
        rows = result['rows']
    else:
        raise ValueError(kind)
    for row in rows:
        for key in row:
            print(key)


def python_command(kind, cantus):
    return [sys.executable, '-c', 'from examples.composer_fux_peer import emit; emit()',
            kind, *map(str, cantus)]


def oz_environment(build, engine, modules):
    lib = build/'share/lib'
    links = [('system',lib),('system',build/'share/tools'),('boot',build/'platform/emulator'),
             ('system',build/'platform/tools/gump'),('system',build/'platform/tools/bison')]
    load = ':'.join(f'prefix=x-oz://{name}/={path}/' for name,path in links)
    env = dict(os.environ, BUILDTOP=str(build), SRCDIR=str(engine.parent), OZPLATFORM='unknown-unknown',
               OZPATH='.:'+str(lib), OZINIT=str(lib/'Init.ozf'),
               OZ_LOAD=f'prefix=x-ozlib://anders/strasheela/={modules}/:root=.:prefix=/=/:prefix=./=./:{load}:=')
    env.setdefault('OZEMULATOR', str(build/'platform/emulator/emulator.exe'))
    return env


def wait_child(child, deadline):
    # wait4 reports the individual child peak, independent of earlier runs.
    fd = os.pidfd_open(child.pid)
    try:
        poller = select.poll()
        poller.register(fd, select.POLLIN)
        timed_out = not poller.poll(max(0, math.ceil((deadline - perf_counter()) * 1000)))
        if timed_out:
            os.killpg(child.pid, signal.SIGKILL)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        return timed_out, usage.ru_maxrss
    finally:
        os.close(fd)


def measure_process(command, cwd, env, timeout, parse):
    rows = None
    error = None
    with TemporaryFile() as stdout, TemporaryFile() as stderr:
        start = perf_counter()
        try:
            child = subprocess.Popen(command, cwd=cwd, env=env, stdout=stdout, stderr=stderr,
                                     start_new_session=True)
        except OSError as exc:
            return dict(status='start_error', error=str(exc), seconds=perf_counter()-start,
                        peak_rss_kib=None), None
        with child:
            timed_out, peak = wait_child(child, start + timeout)
        stdout.seek(0)
        stderr.seek(0)
        output = stdout.read() + stderr.read()
        if parse is not None and not child.returncode and not timed_out:
            try:
                rows = parse(output.removeprefix(b'> od -An -N2 -i /dev/random\n'))
            except (ValueError, KeyError, TypeError, IndexError, StopIteration) as exc:
                error = repr(exc)
        seconds = perf_counter() - start
    record = dict(seconds=seconds, peak_rss_kib=peak, returncode=child.returncode,
                  output_bytes=len(output), status='ok')
    if timed_out or seconds > timeout:
        record.update(status='timeout')
    elif child.returncode:
        record.update(status='failed', error=output[-800:].decode(errors='replace'))
    elif error:
        record.update(status='invalid', error=error)
    return record, rows if record['status'] == 'ok' else None


def measure(command, cwd, env, timeout, cantus):
    def parse(output):
        keys = list(map(int, output.split()))
        return [keys[i:i+11] for i in range(0, len(keys), 11)]
    record, rows = measure_process(command, cwd, env, timeout, parse if cantus is not None else None)
    if rows is not None:
        try:
            rows = checked(rows, cantus)
        except ValueError as exc:
            record.update(status='invalid', error=str(exc))
        else:
            record.update(count=len(rows), solutions_sha256=solutions_digest(rows))
            return record, rows
    return record, None


def solutions_digest(rows):
    return hashlib.sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest()


def statistics(rounds, name):
    times = sorted(pair[name]['seconds'] for pair in rounds if pair['matched'])
    peaks = [pair[name]['peak_rss_kib'] for pair in rounds if pair[name].get('peak_rss_kib') is not None]
    return dict(attempts=len(rounds), matched=len(times),
                timeouts=sum(pair[name]['status'] == 'timeout' for pair in rounds),
                median_seconds=median(times) if times else None,
                p95_seconds=times[(95*len(times)+99)//100-1] if times else None,
                peak_rss_kib=max(peaks, default=None))


def process_report(source, build, engine, modules, cantus, runs, timeout):
    root = Path(__file__).resolve().parents[1]
    env = oz_environment(build, engine, modules)
    rounds = []
    with TemporaryDirectory() as folder:
        src = Path(folder)/'fux.oz'
        binary = src.with_suffix('.ozf')
        src.write_text(oz_program(source, cantus), encoding='utf-8')
        compile_cmd = [engine, build/'share/lib/ozc', '-c', src, '-o', binary]
        compilation, _ = measure(compile_cmd, folder, env, timeout, None)
        score, expected = measure(python_command('score', cantus), root, None, timeout, cantus)
        commands = {'pitch': (python_command('pitch', cantus), root, None),
                    'oz': ([engine, binary], folder, env)}
        for i in range(runs):
            order = ['oz', 'pitch'] if i % 2 else ['pitch', 'oz']
            pair = dict(round=i+1, order=order)
            outputs = {}
            for name in order:
                if name == 'oz' and compilation['status'] != 'ok':
                    pair[name], outputs[name] = dict(status='compile_failed'), None
                    continue
                pair[name], outputs[name] = measure(*commands[name], timeout, cantus)
            pair['matched'] = outputs['pitch'] is not None and outputs['pitch'] == outputs['oz']
            pair['matches_score'] = pair['matched'] and outputs['pitch'] == expected
            rounds.append(pair)
    summary = {name: statistics(rounds, name) for name in commands}
    return dict(source_sha256=SOURCE, cantus=cantus, timeout_seconds=timeout,
                timing='process_start_through_exit_read_and_parse',
                python=sys.version, platform=sys.platform, compile=compilation, score=score,
                rounds=rounds, summary=summary, solutions=expected,
                passed=all(pair['matches_score'] for pair in rounds))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source',type=Path)
    parser.add_argument('output',type=Path)
    for name in ('build','engine','modules'):
        parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--cantus',type=int,nargs=11,default=CANTUS)
    parser.add_argument('--process-runs', type=int, help='paired subprocess rounds per cantus (Linux)')
    parser.add_argument('--timeout', type=float, help='seconds per process with --process-runs (default: 180)')
    args = parser.parse_args()
    cantus = args.cantus
    paths = (args.source.read_bytes(), args.build.resolve(), args.engine.resolve(), args.modules.resolve())
    if args.process_runs is not None:
        if not hasattr(os, 'pidfd_open') or not sys.platform.startswith('linux'):
            parser.error('--process-runs requires Linux with pidfd_open')
        timeout = 180 if args.timeout is None else args.timeout
        if args.process_runs <= 0 or not 0 < timeout <= 2147483:
            parser.error('expected positive rounds and a timeout in (0, 2147483] seconds')
        report = process_report(*paths, cantus, args.process_runs, timeout)
        with args.output.open('x', encoding='utf-8') as out:
            json.dump(report, out, separators=(',', ':'))
        print(json.dumps({k: v for k, v in report.items() if k not in ('rounds', 'solutions')}))
        if not report['passed']:
            raise SystemExit(1)
        return
    if args.timeout is not None:
        parser.error('--timeout requires --process-runs')
    native,elapsed = oz_rows(*paths,cantus)
    expected = checked(native,cantus)
    start = perf_counter()
    pitches = pitch_rows(cantus)
    pitch_seconds = perf_counter()-start
    if not pitches['complete'] or checked(pitches['rows'],cantus)!=expected:
        raise ValueError(('different pitch sets',pitches['stop'],len(pitches['rows']),len(native)))
    rows,nodes,duration = score_rows(cantus)
    if checked(rows,cantus)!=expected:
        raise ValueError(('different solution sets',len(rows),len(native)))
    summary = dict(source_sha256=SOURCE,count=len(rows),nodes=nodes,musiclib_seconds=duration,
                   pitch_seconds=pitch_seconds,pitch_nodes=pitches['nodes'],
                   oz_process_seconds=elapsed,solutions_sha256=solutions_digest(expected))
    with args.output.open('x',encoding='utf-8') as out:
        json.dump(dict(summary,cantus=cantus,musiclib=rows,pitches=pitches['rows'],strasheela=native),out,separators=(',',':'))
    print(json.dumps(summary))


if __name__=='__main__':
    main()
