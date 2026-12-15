import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import secrets
import shutil
import subprocess
import tempfile
import wave

if __package__:
    from . import composer as c
else:
    import composer as c


QUESTIONS = {
    'quartet-32': ['哪一版中段的动机更易辨认？','哪一版的模仿与再现衔接更自然？'],
    'long-form': ['哪一版更易跨乐章辨认主题？','哪一版的发展与再现差别更清楚？','哪一版的独奏与伴奏更均衡？'],
    'song': ['哪一版主副歌对比更鲜明？','哪一版的旋律更清楚？','哪一版的律动更稳定？','哪一版桥段回副歌更连贯？'],
    'mode': ['哪一版的旋法特征更鲜明？','哪一版的收束更自然？'],
    'serial': ['哪一版更易辨认音列？','哪一版的音色交替更清楚？'],
    'film': ['哪一版主题出现的时间更贴合指定画面？','哪一版的转场更连贯？'],
    'game': ['哪一版重复播放时更少引起疲劳？','哪一版的段落切换更连续？']}


def _read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def _write(path, data):
    with path.open('x',encoding='utf-8') as output:
        json.dump(data,output,ensure_ascii=False,indent=2,allow_nan=False)


def _hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _ffmpeg(path, *args):
    return subprocess.run(['ffmpeg','-nostdin','-hide_banner','-nostats','-i',str(path),'-map','0:a:0',*args],
                          capture_output=True,check=True,text=True).stderr


def _measure(path):
    log = _ffmpeg(path,'-af','loudnorm=print_format=json','-f','null','-')
    stats = json.loads(log[log.rindex('{'):log.rindex('}')+1])
    loudness, peak = float(stats['input_i']),float(stats['input_tp'])
    if not math.isfinite(loudness) or not math.isfinite(peak):
        raise ValueError('silent or unmeasurable audio')
    with wave.open(str(path),'rb') as audio:
        return dict(lufs=loudness,dbtp=peak,rate=audio.getframerate(),channels=audio.getnchannels(),
                    seconds=audio.getnframes()/audio.getframerate(),sha256=_hash(path))


def _match(sources, folder):
    stats = {k:_measure(path) for k,path in sources.items()}
    if len({(s['rate'],s['channels']) for s in stats.values()}) != 1:
        raise ValueError('inconsistent playback formats')
    target = min(-23,*(s['lufs']-s['dbtp']-2 for s in stats.values()))
    for role, before in stats.items():
        out = folder / (role+'.wav')
        gain = target-before['lufs']
        _ffmpeg(sources[role],'-map_metadata','-1','-map_chapters','-1','-af',f'volume={gain}dB',
                '-c:a','pcm_s16le',str(out))
        after = _measure(out)
        if abs(after['lufs']-target)>0.10 or after['dbtp'] > -1 or after['seconds'] != before['seconds']:
            raise ValueError('loudness, peak or duration outside tolerance')
        before.update(gain_db=gain,matched=after)
    if stats['reference']['matched']['sha256'] == stats['revision']['matched']['sha256']:
        raise ValueError('identical stimuli')
    return stats


def _game_track(folder, render, version, target, destination):
    rule = next(r for r in version['spec']['rules'] if r['id']=='transition-edges')
    paths = render['paths']
    if [p['edge'] for p in paths] != rule['edges']:
        raise ValueError('rendered paths do not match score')
    route = [('calm','calm'), ('transition',target)]
    with wave.open(str(destination),'wb') as out:
        for index,(a,b) in enumerate(route):
            matches = [(i,p) for i,p in enumerate(paths) if (p['edge']['from'],p['edge']['to'])==(a,b)]
            if len(matches)!=1:
                raise ValueError('missing or ambiguous listening path')
            i, path = matches[0]
            source = folder/f'transition-{i+1}.wav'
            if path['path']!=source.name or path['sha256']!=_hash(source):
                raise ValueError('transition audio mismatch')
            with wave.open(str(source),'rb') as part:
                if not index:
                    out.setparams(part.getparams())
                if part.getparams()[:3]!=out.getparams()[:3] or part.getnframes()!=path['frames']:
                    raise ValueError('inconsistent listening path format')
                out.writeframes(part.readframes(part.getnframes()))
    return route


def _track(version, folder):
    render = _read(folder/'render-report.json')
    check = c.verify(version['score'],version['spec'])
    native = version['spec']['family']=='mode'
    mix = render['native' if native else 'full_score']
    wav = folder / ('native-mix.wav' if native else 'full-score.wav')
    if (check['status']!='passed' or render['version_id']!=version['version_id']
            or render['score_sha256']!=version['score_sha256'] or render['tempo_bpm']!=c.tempo(version)
            or mix['sha256']!=_hash(wav)):
        raise ValueError('score or render mismatch')
    pitches = [c._midi_pitch(e['pitch']) for line in version['score']['voices'] for e in line if e['pitch']]
    return wav,dict(version=version['version_id'],score_sha256=version['score_sha256'],
                    spec_sha256=version['spec_sha256'],soundfont=render['soundfont_sha256'],
                    verification=check['status'],notes=len(pitches),pitch_range=[min(pitches),max(pitches)])


def register(project, reference, revision, output, listeners, required, conditions):
    if not 1 <= required <= listeners or not conditions.strip():
        raise ValueError('specify playback conditions, panel size and required revision votes per question')
    latest = c.current(project)
    if not latest['parent'] or not latest['operation'].get('writable'):
        raise ValueError('a local revision and its parent are required')
    parent = c.current(project,latest['parent'])
    family = latest['spec']['family']
    if parent['spec']['family']!=family or c.tempo(latest)!=c.tempo(parent):
        raise ValueError('inconsistent family or tempo')
    sources, versions = {},{}
    sources['reference'],versions['reference'] = _track(parent,reference)
    sources['revision'],versions['revision'] = _track(latest,revision)
    if versions['reference']['soundfont']!=versions['revision']['soundfont']:
        raise ValueError('inconsistent soundfonts')
    output.mkdir(parents=True,exist_ok=False)
    (output/'responses').mkdir()
    with tempfile.TemporaryDirectory(dir=output) as temporary:
        if family=='game':
            for role, version, folder, target in [('reference',parent,reference,'tension'),
                                                  ('revision',latest,revision,'return')]:
                sources[role] = Path(temporary)/f'{role}-paths.wav'
                versions[role]['paths'] = _game_track(folder,_read(folder/'render-report.json'),
                                                       version,target,sources[role])
        audio = _match(sources,Path(temporary))
        assignments = {secrets.token_hex(12):secrets.choice(['A','B']) for _ in range(listeners)}
        protocol = dict(registered=datetime.now(timezone.utc).isoformat(),project=project['project_id'],
                        family=family,operation=latest['operation']['kind'],versions=versions,audio=audio,
                        questions=QUESTIONS[family],conditions=conditions,required=required,
                        listeners=listeners,revision_label=assignments)
        _write(output/'protocol.json',protocol)
        for token, label in assignments.items():
            packet = output/'packets'/token
            packet.mkdir(parents=True)
            for key in ('A','B'):
                role = 'revision' if key == label else 'reference'
                shutil.copyfile(Path(temporary)/(role+'.wav'),packet/(key+'.wav'))
            _write(packet/'feedback.json',dict(token=token,protocol=c.digest(protocol),conditions=conditions,
                confirmed_human=False,answers=[dict(question=q,preference='',reason='',seconds=None)
                                              for q in protocol['questions']]))
    return report(output)


def _validate(protocol, feedback):
    token = feedback['token']
    if (token not in protocol['revision_label'] or feedback['protocol']!=c.digest(protocol)
            or feedback['conditions']!=protocol['conditions'] or feedback['confirmed_human'] is not True):
        raise ValueError('unconfirmed listener or mismatched protocol')
    if [a['question'] for a in feedback['answers']] != protocol['questions']:
        raise ValueError('answer every registered question in order')
    end = min(s['matched']['seconds'] for s in protocol['audio'].values())
    for a in feedback['answers']:
        if (a['preference'] not in ('A','B','tie') or not isinstance(a['reason'],str) or not a['reason'].strip()
                or type(a['seconds']) not in (int,float) or not 0 <= a['seconds'] < end):
            raise ValueError('expected A, B or tie, reason and in-range time in seconds')


def collect(folder, feedback):
    protocol = _read(folder/'protocol.json')
    _validate(protocol,feedback)
    token = feedback['token']
    for label in ('A','B'):
        role = 'revision' if label == protocol['revision_label'][token] else 'reference'
        if _hash(folder/'packets'/token/(label+'.wav')) != protocol['audio'][role]['matched']['sha256']:
            raise ValueError('listening packet has changed')
    if (folder/'responses'/(token+'.json')).exists():
        raise ValueError('duplicate feedback')
    _write(folder/'responses'/(token+'.json'),feedback)
    return report(folder)


def report(folder):
    protocol = _read(folder/'protocol.json')
    records = []
    for path in sorted((folder/'responses').glob('*.json')):
        record = _read(path)
        _validate(protocol,record)
        if record['token']!=path.stem:
            raise ValueError('response token mismatch')
        records.append(record)
    status, results = _tally(protocol,records)
    return dict(status=status,received=len(records),technical=protocol['versions'],audio=protocol['audio'],
                protocol=c.digest(protocol),required=protocol['required'],listeners=protocol['listeners'],
                results=results,responses=records)


def _tally(protocol, records):
    results = []
    for i,q in enumerate(protocol['questions']):
        votes = Counter()
        for r in records:
            choice = r['answers'][i]['preference']
            role = 'revision' if choice == protocol['revision_label'][r['token']] else 'reference'
            votes['tie' if choice=='tie' else role] += 1
        results.append(dict(question=q,votes=dict(votes),disagreement=len(votes)>1))
    status = 'unreviewed' if not records else 'incomplete'
    if len(records)==protocol['listeners']:
        passed = all(r['votes'].get('revision',0)>=protocol['required'] for r in results)
        status = 'passed' if passed else 'failed'
    return status, results


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest='action',required=True)
    p = commands.add_parser('register')
    for name in ('project','reference','revision','folder'):
        p.add_argument(name,type=Path)
    p.add_argument('--listeners',type=int,required=True)
    p.add_argument('--required',type=int,required=True)
    p.add_argument('--conditions',required=True)
    p = commands.add_parser('import')
    p.add_argument('folder',type=Path)
    p.add_argument('feedback',type=Path)
    commands.add_parser('report').add_argument('folder',type=Path)
    args = parser.parse_args()
    try:
        if args.action=='register':
            result = register(c.read_project(args.project),args.reference,args.revision,args.folder,
                              args.listeners,args.required,args.conditions)
        elif args.action=='import':
            result = collect(args.folder,_read(args.feedback))
        else:
            result = report(args.folder)
        print(json.dumps(result,ensure_ascii=False,indent=2))
    except (ValueError,KeyError,TypeError,OSError,subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__=='__main__':
    main()
