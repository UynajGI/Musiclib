"""解码原件，提取九音主题，复核 Firefox 实播日志及独立标注。"""
import argparse
import hashlib
from itertools import combinations, groupby
import json
from math import floor, isfinite, log2
from pathlib import Path
import re
from statistics import fmean
import subprocess

import numpy as np


SOURCE = '90a5a8c7b310d99f92be1707a9d995988d73f73674aba094932c65e76e017920'
PCM = '5788b90a2f58674a80bac5de9715962c9d3889bc5a4d055c1f0acfa9f39e58e6'
THEME = [76, 75, 76, 75, 76, 71, 74, 72, 69]
CENTERS = [19, 41, 65, 85, 111, 124, 147, 167, 189, 504, 522, 540, 561, 579, 597, 616, 636, 657,
           972, 989, 1013, 1029, 1050, 1066, 1088, 1104, 1125, 1429, 1448, 1467, 1486, 1511, 1520, 1541, 1560, 1581]
AXES = ('event', 'referent', 'rule')


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def decode(source):
    check(sha(source.read_bytes()) == SOURCE, 'source digest')
    base = ['gst-launch-1.0', '-q', 'filesrc', f'location={source}', '!', 'decodebin', '!']
    end = ['!', 'fdsink', 'fd=1']
    picture = ['videoconvert', '!', 'video/x-raw,format=I420,width=320,height=180,framerate=24000/1001']
    video = subprocess.check_output(base + picture + end, timeout=60)
    check(len(video) == 499 * 320 * 180 * 3 // 2, 'video frame count')
    audio = ['audioconvert', '!', 'audioresample', '!', 'audio/x-raw,format=S16LE,channels=1,rate=48000']
    raw = subprocess.check_output(base + audio + end, timeout=60)
    check(len(raw) == 1994752 and sha(raw) == PCM, 'PCM digest')
    return np.frombuffer(raw, dtype='<i2').astype(float)


def extract(samples):
    taper, windows = np.hanning(4800), []
    for start in range(0, len(samples)-4800, 480):
        amplitude = np.abs(np.fft.rfft(samples[start:start+4800]*taper, 24000))[90:1300]
        peak = int(np.argmax(amplitude))
        hz = 2*(90+peak)
        windows.append(dict(sample=start, centerCs=start//480+5, hz=hz, magnitude=float(amplitude[peak]),
                            midi=int(np.rint(69 + 12*np.log2(hz/440)))))
    segments = []
    for pitch, group in groupby(windows, key=lambda row: row['midi']):
        run = list(group)
        if len(run) >= 7 and run[0]['magnitude'] > 50000:
            segments.append(dict(**run[0], windows=len(run)))
    starts = [i for i in range(len(segments)) if [s['midi'] for s in segments[i:i+len(THEME)]] == THEME]
    events = []
    for number, start in enumerate(starts, 1):
        for j in range(len(THEME)):
            segment = segments[start+j]
            target = (segment['centerCs']*240+1000)//1001
            events.append(dict(id=len(events), occurrence=number, segment=start+j, target=target, **segment))
    check(len(segments) == 77 and [e['centerCs'] for e in events] == CENTERS, 'theme windows')
    return dict(sourceSha256=SOURCE, pcmSha256=PCM, frames=499, width=320, height=180, fps=[24000, 1001],
                sampleRate=48000, theme=THEME, segments=segments, events=events)


def validate(log):
    check(log['digest'] == SOURCE and re.fullmatch('[a-f0-9]{64}', log['webm']), 'playback source')
    check(log['browser'] and log['fps'] == [24000, 1001] and log['rate'] == 48000 and
          abs(log['duration']-20.81246) < .1 and log['dropped'] >= 0, 'playback format')
    active, transitions, numbers = False, [], []
    frames = log['frames']
    for index, row in enumerate(frames):
        check(all(isfinite(row[name]) for name in ('pts', 'time', 'now', 'display', 'rms')), f'times {index}')
        check(0 <= row['pts'] <= log['duration'] and 0 <= row['brightness'] <= 32*18*255, f'image {index}')
        if index:
            previous = frames[index-1]
            check(row['now'] >= previous['now'] and row['pts'] > previous['pts'] and
                  row['presented'] > previous['presented'], f'frame order {index}')
        numbers.append(floor(row['pts']*24000/1001 + .5))
        check(row['rms'] >= 0 and row['level'] == min(100, floor(2000*row['rms']+.5)), f'level {index}')
        check(type(row['peak']) is int and 16 <= row['peak'] < 222, f'bin {index}')
        amplitude = row['peakDb']
        check(amplitude is None or isfinite(amplitude), f'amplitude {index}')
        hz = row['peak']*48000/4096 if amplitude is not None and amplitude > -80 else None
        check(hz == row['hz'], f'spectrum {index}')
        next_state = row['level'] >= 70 or (active and row['level'] > 40)
        check(row['active'] is next_state, f'hysteresis {index}')
        if next_state != active:
            transitions.append(dict(callback=index, frame=numbers[-1], level=row['level'], active=next_state))
        active = next_state
    check(len({r['brightness'] for r in frames}) > 20, 'video samples')
    check({r['active'] for r in transitions} == {False, True}, 'threshold transitions')
    return numbers, transitions


def playback(origin, log):
    numbers, changes = validate(log)
    events, frames = [], log['frames']
    for event in origin['events']:
        target = event['target']
        first = next((i for i, n in enumerate(numbers) if n >= target), None)
        check(first is not None, f'missing callback {target}')
        start = event['centerCs']/100
        window = [i for i, row in enumerate(frames) if start <= row['pts'] < start+.13]
        matches = [i for i in window if frames[i]['hz'] and
                   floor(69+12*log2(frames[i]['hz']/440)+.5) == event['midi']]
        events.append(dict(**event, callback=first, frame=numbers[first], presented=frames[first]['presented'],
                           delta=numbers[first]-target, window=window, pitchMatches=matches))
    deltas = [r['delta'] for r in events]
    summary = dict(callbacks=len(frames), dropped=log['dropped'], transitions=len(changes),
                   pitchMatches=sum(bool(r['pitchMatches']) for r in events), targets=len(events),
                   occurrenceFrames=[e['target'] for e in events[::len(THEME)]], deltas=deltas,
                   meanAbsoluteFrames=fmean(map(abs, deltas)), maxFrames=max(deltas), withinTwo=max(deltas) <= 2)
    return dict(summary=summary, events=events, changes=changes)


def template(origin):
    return dict(sourceSha256=SOURCE, pcmSha256=PCM, annotator=None, independent=None, source=None, locator=None,
                events=[dict(id=e['id'], centerCs=e['centerCs'], midi=e['midi'], target=e['target'],
                             event=None, referent=None, rule=None) for e in origin['events']])


def text(value):
    return isinstance(value, str) and value.strip() == value and bool(value)


def compare(blank, documents):
    people = {}
    for doc in documents:
        person = doc['annotator']
        check(set(doc) == set(blank) and doc['sourceSha256'] == SOURCE and doc['pcmSha256'] == PCM, 'annotation source')
        check(doc['independent'] is True and all(text(doc[k]) for k in ('annotator', 'source', 'locator')),
              'annotation provenance')
        check(person not in people, 'duplicate annotator')
        for expected, answer in zip(blank['events'], doc['events'], strict=True):
            check(set(answer) == set(expected) and all(answer[k] == v for k, v in expected.items() if k not in AXES),
                  'annotation location')
            check(all(answer[k] is None or text(answer[k]) for k in AXES), 'annotation fields')
        people[person] = doc
    comparisons = []
    for a, b in combinations(people, 2):
        for left, right in zip(people[a]['events'], people[b]['events'], strict=True):
            for field in AXES:
                values = [left[field], right[field]]
                status = 'undecided' if None in values else ('agree' if values[0] == values[1] else 'disagree')
                comparisons.append(dict(annotators=[a, b], id=left['id'], field=field, values=values, status=status))
    pending = all(pair['status'] == 'undecided' for pair in comparisons)
    return dict(annotations=documents, comparisons=comparisons, pending=pending,
                undecided=[dict(annotator=name, id=r['id'], field=k) for name, doc in people.items()
                           for r in doc['events'] for k in AXES if r[k] is None])


def replay(origin, raw, expected):
    check(sha(raw) == expected, 'log digest')
    return playback(origin, json.loads(raw))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('source', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--log', type=Path)
    cli.add_argument('--sha256')
    cli.add_argument('--annotations', type=Path, nargs='+', default=[])
    args = cli.parse_args()
    check(bool(args.log) == bool(args.sha256), 'supply log and digest together')
    original = extract(decode(args.source))
    blank = template(original)
    documents = [json.loads(p.read_bytes()) for p in args.annotations]
    opinions = compare(blank, documents)
    args.output.mkdir()
    if args.log:
        raw_log = args.log.read_bytes()
        checksum = args.sha256
    else:
        script = Path(__file__).with_name('play.cjs')
        result = subprocess.check_output(['node', str(script), str(args.source), str(args.output / 'playback.json')],
                                         timeout=150)
        checksum = json.loads(result)['sha256']
        raw_log = (args.output / 'playback.json').read_bytes()
    run = replay(original, raw_log, checksum)
    for name, data in [('source', original), ('report', dict(logSha256=checksum, **run)),
                       ('template', blank), ('comparison', opinions)]:
        with (args.output / (name+'.json')).open('x', encoding='utf-8') as target:
            json.dump(data, target, indent=2, ensure_ascii=False, allow_nan=False)
    print(checksum, run['summary'])
