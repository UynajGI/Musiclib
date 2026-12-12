"""从固定 Git 对象读取爵士、印度和中国曲牌资料。只把投影与汇总写到指定目录。"""

import argparse
import csv
import hashlib
import io
import json
import re
import sqlite3
import subprocess
from collections import Counter
from contextlib import closing
from pathlib import Path


SOURCES = {
    'weimar': ('ldriever/ML_Jazz', '9b725e6d936c49c19034a5afa900d250b76a8956',
               'code/datasets/wjazzd.db', 'af6a0d9debf042c3581565bd75baad591d32e166cd2ec7298519883de614bf12'),
    'saraga': ('MTG/saraga', 'bd103295689ad11a5ed19038b7469e91b5c3c124',
               'dataset', 'd07dbc3eab36226383145e2d10df146740367160937aef573b755f2fcc303d08'),
    'qupu': ('dooshu/shu', '27c53a52e3fff7b1c9dfcef5bd8b7629b358494d',
             'cn/1205.txt', 'a90b29e256a7912f31f89968cc4ee029318d3716bac2c3e92d957b39d2816c44'),
}
RANGES = [(2052,2142),(2722,2792),(3164,3190),(3284,3354),(3832,3972),
          (4572,4636),(4906,4946),(5304,5360),(5694,5826),(6486,6518)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def acquire(root):
    """只创建缺失的裸库，不切换工作树或覆盖现有引用。"""
    for name, (repo, commit, _, _) in SOURCES.items():
        path = root / (name + '.git')
        if not path.exists():
            subprocess.run(['git','init','--bare',path],check=True)
        git = ['git','--git-dir=' + str(path)]
        if subprocess.run([*git,'cat-file','-e',commit+'^{commit}'],stderr=subprocess.DEVNULL).returncode:
            subprocess.run([*git,'fetch','--depth=1','--no-tags',f'https://github.com/{repo}.git',commit],
                           check=True)


def checked_blob(git, object_name, name, digest):
    blob = subprocess.check_output([*git, 'cat-file', 'blob', object_name])
    require(hashlib.sha256(blob).hexdigest() == digest, f'{name} digest mismatch')
    return blob


def source(root, name):
    _, commit, path, digest = SOURCES[name]
    git = ['git', '--git-dir=' + str(root / (name + '.git'))]
    if name != 'saraga':
        return checked_blob(git, f'{commit}:{path}', name, digest)
    names = subprocess.check_output([*git,'ls-tree','-rz','--name-only',commit,path]).decode().split('\0')
    names = sorted(n for n in names if n.endswith('.json'))
    ids = ''.join(f'{commit}:{n}\n' for n in names).encode()
    stream = io.BytesIO(subprocess.check_output([*git,'cat-file','--batch'],input=ids))
    sha = hashlib.sha256()
    documents = {}
    for n in names:
        _, kind, size = stream.readline().split()
        raw = stream.read(int(size))
        require(kind == b'blob' and stream.read(1) == b'\n', 'invalid git blob')
        sha.update(n.encode()+b'\0'+hashlib.sha256(raw).digest())
        documents[n] = raw
    require(sha.hexdigest() == digest, 'saraga digest mismatch')
    return documents


def connect(raw):
    db = sqlite3.connect(':memory:')
    db.deserialize(raw)
    db.execute('PRAGMA trusted_schema=OFF')
    db.execute('PRAGMA query_only=ON')
    return db


def csv_file(path, columns, rows):
    with path.open('w', encoding='utf-8', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(columns)
        writer.writerows(rows)


def json_file(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2)+'\n',
                    encoding='utf-8', newline='\n')


def weimar(db, out):
    queries = {
        'solo': 'SELECT melid,title,performer,instrument FROM solo_info ORDER BY melid',
        'melody': 'SELECT melid,eventid,onset,duration,pitch,bar,beat FROM melody ORDER BY melid,eventid',
        'beats': 'SELECT melid,beatid,onset,bar,beat,chord FROM beats ORDER BY melid,beatid',
        'sections': "SELECT melid,start,end,value FROM sections WHERE type='CHORD' ORDER BY melid,start,end,value",
    }
    stats = {}
    for key, sql in queries.items():
        result = db.execute(sql)
        csv_file(out / f'wjd-{key}.csv', [x[0] for x in result.description], result)
        total, solos = db.execute(f'SELECT count(*),count(DISTINCT melid) FROM ({sql})').fetchone()
        stats[key] = dict(rows=total,solos=solos)
    stats['nonempty'] = db.execute("SELECT count(*) FROM beats WHERE trim(chord) <> ''").fetchone()[0]
    stats['nc'] = db.execute("SELECT count(*) FROM beats WHERE trim(chord)='NC'").fetchone()[0]
    rows = db.execute("SELECT bar,beat,chord FROM beats WHERE melid=222 AND bar BETWEEN 8 AND 13 "
                      "AND trim(chord)<>'' ORDER BY onset,beatid").fetchall()
    stats['giantSteps'] = rows
    require([x[-1] for x in rows] == ['F-7','Bb7','Ebj7','A-7','D7','Gj7','Db-7','Gb7','Cbj7'],
            f'unexpected chord labels: {rows!r}')
    require(stats['sections']['solos'] == 456 and stats['nonempty'] == 30548 and
            [stats[k]['rows'] for k in queries] == [456,200809,132329,27102], 'WJD counts differ')
    return stats


def saraga(documents):
    seen, rows = set(), []
    for path, raw in sorted(documents.items()):
        d = json.loads(raw)
        tradition = path.split('/')[1]
        r, t = {'carnatic':('raaga','taala'), 'hindustani':('raags','taals')}[tradition]
        require(d['mbid'] and d['mbid'] not in seen, 'duplicate or missing mbid')
        seen.add(d['mbid'])
        require(isinstance(d[r],list) and isinstance(d[t],list), 'expected tag lists')
        rows.append(dict(path=path,mbid=d['mbid'],tradition=tradition,ragas=d[r],talas=d[t]))
    return rows


def tag_counts(rows):
    stats = {}
    for tradition in ('carnatic','hindustani'):
        group = [r for r in rows if r['tradition'] == tradition]
        result = dict(recordings=len(group))
        for k in ('ragas','talas'):
            counts = Counter(len(r[k]) for r in group)
            result[k] = dict(empty=counts[0],single=counts[1],multiple=len(group)-counts[0]-counts[1])
        stats[tradition] = result
    return stats


def qupu(lines, ranges=RANGES):
    rows = []
    for a,b in ranges:
        last = None
        for j in range(a+1,b):
            text = lines[j-1]
            m = re.fullmatch(r'(?:【[^】]*】)?([^【】]{1,6})(?:【[^】]*】)?',text)
            if not m or '【韵' in text or '【句' in text:
                continue
            token = m[1]
            variant = token if token in ('又','又一体') else ''
            if not variant:
                last = token
            require(last is not None, 'variant without preceding title in its section')
            rows.append((a,lines[a-1],j,last,variant))
    return rows


def audit(root, out, report):
    out.mkdir(parents=True,exist_ok=True)
    report.mkdir(parents=True,exist_ok=True)
    with closing(connect(source(root,'weimar'))) as db:
        jazz = weimar(db,out)
    songs = saraga(source(root,'saraga'))
    tags = tag_counts(songs)
    require([(s['recordings'],s['ragas']['empty']) for s in tags.values()] == [(251,67),(108,15)],
            'Saraga counts differ')
    json_file(out/'saraga.json',songs)
    entries = qupu(source(root,'qupu').decode().splitlines())
    csv_file(out/'qupu.csv',('headingLine','heading','line','title','variant'),entries)
    counts = Counter(e[0] for e in entries)
    marks = Counter(e[0] for e in entries if e[-1])
    require([counts[a] for a,b in RANGES] == [16,12,5,12,25,11,7,10,24,8] and
            marks.total() == 6,'Qupu section or variant counts differ')
    csv_file(report/'qupu-sections.csv',('firstExcluded','lastExcluded','entries','variants'),
             ((a,b,counts[a],marks[a]) for a,b in RANGES))
    json_file(report/'summary.json',dict(weimar=jazz,saraga=tags,
              qupu=dict(entries=len(entries),variants=marks.total()),
              sources={k:dict(repository=r,commit=c,path=p,sha256=h) for k,(r,c,p,h) in SOURCES.items()}))
    print('WJD solos',jazz['solo']['rows'],'Saraga recordings',len(songs),'Qupu entries',len(entries))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path,help='含 weimar.git、saraga.git、qupu.git 的目录')
    parser.add_argument('--output',type=Path,default=Path(__file__).parent/'data'/'world')
    parser.add_argument('--report',type=Path,default=Path(__file__).parent/'audit'/'world')
    parser.add_argument('--fetch',action='store_true',help='取回缺失的固定 Git 快照')
    args = parser.parse_args()
    if args.fetch:
        acquire(args.root)
    audit(args.root,args.output,args.report)
