import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from Services.Composer import all_interval_rows


def run_oz(program,build,engine,timeout,modules=None):
    lib = build/'share/lib'
    links = [('system',lib),('system',build/'share/tools'),('boot',build/'platform/emulator'),
             ('system',build/'platform/tools/gump'),('system',build/'platform/tools/bison')]
    load = ':'.join(f'prefix=x-oz://{name}/={path}/' for name,path in links)
    env = dict(os.environ,BUILDTOP=str(build),SRCDIR=str(engine.parent),OZPLATFORM='unknown-unknown',
               OZPATH='.:'+str(lib),OZINIT=str(lib/'Init.ozf'),OZ_LOAD='root=.:prefix=/=/:prefix=./=./:'+load+':=')
    env.setdefault('OZEMULATOR',str(build/'platform/emulator/emulator.exe'))
    if modules:
        env['OZ_LOAD'] = f'prefix=x-ozlib://anders/strasheela/={modules}/:'+env['OZ_LOAD']
    with TemporaryDirectory() as folder:
        src = Path(folder)/'series.oz'
        binary = src.with_suffix('.ozf')
        src.write_text(program,encoding='utf-8')
        def invoke(*args):
            out = subprocess.run([engine,*args],cwd=folder,env=env,capture_output=True,text=True,timeout=timeout)
            if out.returncode:
                raise RuntimeError((out.stdout+out.stderr)[-800:])
            return out.stdout+out.stderr
        invoke(lib/'ozc','-c',src,'-o',binary)
        started = perf_counter()
        output = invoke(binary)
        elapsed = perf_counter()-started
    if modules:
        output = output.removeprefix('> od -An -N2 -i /dev/random\n')
    return [int(x) for x in output.split()],elapsed


def oz_series(source,build,engine,timeout):
    begin = source.index('proc {InversionalEquivalentInterval')
    end = source.index('\nend',source.index('{FD.distribute ff Xs}',begin))+4
    entry = source.index('proc {MakeSeries ?PitchClasses}',end)
    body = source[begin:end]+'\n'+source[entry:source.index('\nend',entry)+4]
    program = '''functor
import FD Search System Application
define
'''+body+'''
for Row in {Search.base.all MakeSeries} do
   {ForAll Row System.show}
end
{Application.exit 0}
end
'''
    keys,elapsed = run_oz(program,build,engine,timeout)
    return [keys[i:i+12] for i in range(0,len(keys),12)],elapsed


def checked(rows):
    for row in rows:
        if (sorted(row)!=list(range(12)) or row[0]!=0 or row[-1]!=6
                or sorted((b-a)%12 for a,b in zip(row,row[1:]))!=list(range(1,12))):
            raise ValueError('invalid all-interval witness')
    if not rows or len(set(map(tuple,rows)))!=len(rows):
        raise ValueError('missing or duplicate rows')
    return sorted(rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--build',type=Path,required=True)
    parser.add_argument('--engine',type=Path,required=True)
    args = parser.parse_args()
    source = args.source.read_bytes()
    native,elapsed = oz_series(source.decode(),args.build.resolve(),args.engine.resolve(),180)
    started = perf_counter()
    result = all_interval_rows(max_nodes=2000000,max_solutions=None)
    duration = perf_counter()-started
    if not result['complete'] or checked(result['rows'])!=checked(native):
        raise ValueError('incomplete or different all-interval solution set')
    summary = dict(source_sha256=hashlib.sha256(source).hexdigest(),count=len(native),nodes=result['nodes'],
                   musiclib_seconds=duration,oz_process_seconds=elapsed,
                   solutions_sha256=hashlib.sha256(json.dumps(sorted(native),separators=(',',':')).encode()).hexdigest())
    with args.output.open('x',encoding='utf-8') as f:
        json.dump(dict(summary,musiclib=result['rows'],strasheela=native),f,separators=(',',':'))
    print(json.dumps(summary))


if __name__=='__main__':
    main()
