"""M2 真谱抽取与 M4 交换。每个引擎和操作独立进程，双方读取相同的导出字节。"""

import argparse
from base64 import b64decode, b64encode
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from importlib import import_module
from itertools import islice
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

from examples import composer_excerpt_peer as bach
from examples import composer_midi_peer as midi
from examples import composer_tie_peer as xml


ENGINES = ('musiclib', 'music21')


def encode(obj):
    return json.dumps(obj, default=lambda d: int(d) if d.denominator == 1 else str(d), separators=(',', ':'))


def materials(task, count):
    if task != 'excerpt':
        cases = xml.cases() if task == 'musicxml' else midi.midi_cases()
        return [dict(rows=rows) for rows in islice(cases, count)]
    return [dict(score=path.name, xml_sha256=digest, rows=rows, lengths=lengths, start=start, stop=stop)
            for path, digest, _, rows, lengths, start, stop, _, _ in islice(bach.excerpts(), count)]


def arguments(operation, case):
    if operation == 'excerpt':
        rows = [[[(k, Fraction(d)) for k, d in bar] for bar in line] for line in case['rows']]
        return rows, list(map(Fraction, case['lengths'])), case['start'], case['stop']
    if operation == 'write':
        return (case['rows'],)
    return (b64decode(case['data']),)


def renderer(task, operation, engine):
    local = engine == 'musiclib'
    import_module('Services.Composer.composer' if local else 'music21')
    if task == 'midi-prebuilt':
        if local:
            from Services.Composer import export_score
            return lambda score, parts: export_score(score, 'midi', 120, parts=parts)
        from music21.midi.translate import streamToMidiFile
        delay = engine == 'music21_delay'
        return lambda score: streamToMidiFile(score, addEndDelay=delay).writestr()
    if task == 'excerpt':
        return bach.composer if local else bach.music21_events
    if task == 'midi':
        if operation == 'read':
            return midi.composer_read if local else midi.music21_read
        return midi.composer if local else lambda rows: (midi.music21(rows, engine == 'music21_delay'), {})
    if operation == 'write':
        return xml.composer_xml if local else lambda rows: (xml.music21_xml(rows), {})
    if local:
        return xml.composer_rows
    import music21 as m21

    def read(data):
        score = m21.converter.parseData(data, format='musicxml')
        parts = score.voicesToParts() if score.recurse().getElementsByClass(m21.stream.Voice) else score
        return [[(k, a, b) for k, a, b, _ in row] for row in xml.music21_rows(parts.stripTies())]
    return read


def worker(task, operation, engine):
    render = renderer(task, operation, engine)
    for line in sys.stdin:
        case = json.loads(line)
        if case is None:
            print(encode(dict(error='upstream')), flush=True)
            continue
        args = arguments(operation, case)
        timing = {}
        if task == 'midi-prebuilt':
            begin = perf_counter_ns()
            try:
                args = midi.composer_score(*args) if engine == 'musiclib' else (midi.music21_score(*args),)
            except Exception as exc:
                print(encode(dict(error='prepare', detail=repr(exc))), flush=True)
                continue
            timing['prepare_ns'] = perf_counter_ns() - begin
        start = perf_counter_ns()
        try:
            output = render(*args)
            elapsed = perf_counter_ns() - start
            if operation == 'write':
                data, report = (output, None) if task == 'midi-prebuilt' else output
                output = dict(data=b64encode(data).decode(), sha256=sha256(data).hexdigest())
                if report is not None:
                    output['losses'] = report.get('losses', [])
            row = dict(elapsed_ns=elapsed, output=output, **timing)
        except Exception as exc:
            row = dict(elapsed_ns=perf_counter_ns() - start, error='exception', detail=repr(exc))
        print(encode(row), flush=True)
    # Linux VmHWM 只统计本次 exec 后的内存，排除父进程预读语料的峰值。
    peak = next(s for s in Path('/proc/self/status').read_text().splitlines() if s.startswith('VmHWM:'))
    print(encode(dict(peak_kib=int(peak.split()[1]))))


def measure(task, operation, engine, cases, timeout):
    command = [sys.executable, '-m', 'examples.composer_interchange_peer', '--worker', task, operation, engine]
    payload = ''.join(encode(case) + '\n' for case in cases).encode()
    result = dict(input_sha256=sha256(payload).hexdigest(), peak_kib=None)
    try:
        proc = subprocess.run(command, input=payload, capture_output=True, timeout=timeout)
        output = proc.stdout
        if proc.returncode:
            result.update(error='process', returncode=proc.returncode, detail=proc.stderr.decode(errors='replace')[-1000:])
    except subprocess.TimeoutExpired as exc:
        output = exc.stdout or b''
        result.update(error='timeout')
    except OSError as exc:
        output = b''
        result.update(error='startup', detail=repr(exc))
    rows = [json.loads(line) for line in output.split(b'\n')[:-1]]
    if rows and 'peak_kib' in rows[-1]:
        result.update(rows.pop())
    if len(rows) != len(cases) or result['peak_kib'] is None:
        result.setdefault('error', 'incomplete')
    if 'error' in result:
        rows.extend(dict(error=result['error']) for _ in range(len(cases) - len(rows)))
    return dict(result, rows=rows)


def validate(row, expected):
    if 'error' not in row and row['output'] != expected:
        row['error'] = 'validation'


def summary(report):
    rows = report['rows']
    times = sorted(row['elapsed_ns'] for row in rows if 'elapsed_ns' in row)
    failures = Counter(row['error'] for row in rows if 'error' in row)
    return dict(total=len(rows), passed=len(rows) - sum(failures.values()), failures=failures,
                timed=len(times), median_ns=median(times) if times else None,
                p95_ns=times[(95 * len(times) - 1) // 100] if times else None, peak_kib=report['peak_kib'])


def excerpts(cases, timeout):
    reports = {engine: measure('excerpt', 'excerpt', engine, cases, timeout) for engine in ENGINES}
    events = rests = 0
    for index, case in enumerate(cases):
        a, b = case['start'], case['stop']
        expected = bach.reference(case['rows'], a, b, sum(case['lengths'][a:b]))
        events += sum(map(len, expected[0]))
        rests += sum(k is None for row in expected[0] for _, _, k in row)
        for report in reports.values():
            validate(report['rows'][index], json.loads(encode(expected)))
    return reports, dict(events=events, rests=rests)


def check_xml(rows, writer, source):
    import music21 as m21

    expected = xml.segments(rows)
    merged = [[(k, a, b) for k, a, b, _ in row if k is None] + [e for e in line if e[0] is not None]
              for line, row in zip(rows, expected, strict=True)]
    score = m21.converter.parseData(b64decode(source['data']), format='musicxml')
    if xml.music21_rows(score) != expected:
        raise ValueError('tie segments')
    if writer == 'musiclib' and (merged != rows) != ('rest_segmentation' in source['losses']):
        raise ValueError('rest segmentation')
    return merged


def check_midi(rows, writer, source):
    _, tracks = midi.wire(b64decode(source['data']))
    expected = [[event for event in row if event[0] is not None] for row in rows]
    if [track['notes'] for track in tracks] != expected:
        raise ValueError('MIDI notes')
    ends = [track['end'] for track in tracks]
    source['ends'] = ends
    source['end_matches'] = ends == [row[-1][2] for row in rows]
    if writer == 'musiclib' and not source['end_matches']:
        raise ValueError('MIDI track ends')
    return expected


def prebuilt(cases, timeout):
    reports = {}
    stats = {}
    for writer in (*ENGINES, 'music21_delay'):
        report = measure('midi-prebuilt', 'write', writer, cases, timeout)
        reports[writer] = report
        matches = 0
        for case, row in zip(cases, report['rows'], strict=True):
            if 'error' in row:
                continue
            try:
                check_midi(case['rows'], writer, row['output'])
                matches += row['output']['end_matches']
            except Exception as exc:
                row.update(error='validation', detail=repr(exc))
        stats[writer] = dict(end_matches=matches)
    return reports, stats


def exchange(task, cases, timeout):
    writers = ENGINES + (('music21_delay',) if task == 'midi' else ())
    reports = {}
    stats = dict(voices=sum(len(c['rows']) for c in cases),
                 notes=sum(k is not None for c in cases for row in c['rows'] for k, _, _ in row))
    for writer in writers:
        exported = measure(task, 'write', writer, cases, timeout)
        reports[f'write/{writer}'] = exported
        sources = [row.get('output') for row in exported['rows']]
        readers = {engine: measure(task, 'read', engine, sources, timeout) for engine in ENGINES}
        for engine, report in readers.items():
            reports[f'read/{writer}/{engine}'] = report
        for index, source in enumerate(sources):
            if source is None:
                continue
            try:
                rows = cases[index]['rows']
                expected = (check_midi if task == 'midi' else check_xml)(rows, writer, source)
                if task == 'midi' and writer == 'musiclib' and 'rest_segmentation' not in source['losses']:
                    raise ValueError('MIDI losses')
            except Exception as exc:
                exported['rows'][index].update(error='validation', detail=repr(exc))
                for report in readers.values():
                    report['rows'][index].setdefault('error', 'invalid_source')
                continue
            for engine, report in readers.items():
                row = report['rows'][index]
                if task == 'musicxml':
                    validate(row, json.loads(encode(expected)))
                elif 'output' in row:
                    notes, ends, *_ = row['output']
                    row['wire_end_matches'] = ends == source['ends']
                    if notes != json.loads(encode(expected)) or engine == 'musiclib' and not row['wire_end_matches']:
                        row['error'] = 'validation'
        if task == 'midi':
            stats[writer] = dict(end_matches=sum(bool(s and s.get('end_matches')) for s in sources),
                                 wire_end_matches={name: sum(r.get('wire_end_matches', False) for r in report['rows'])
                                                   for name, report in readers.items()})
        elif writer == 'musiclib':
            stats['reported_rest_splits'] = sum(bool(s and 'rest_segmentation' in s['losses']) for s in sources)
    return reports, stats


def run(task, count, timeout):
    try:
        cases = materials(task, count)
        if len(cases) != count:
            raise ValueError('incomplete corpus')
    except Exception as exc:
        return dict(task=task, count=count, passed=0, error='materials', detail=repr(exc))
    if task == 'excerpt':
        reports, stats = excerpts(cases, timeout)
    elif task == 'midi-prebuilt':
        reports, stats = prebuilt(cases, timeout)
    else:
        reports, stats = exchange(task, cases, timeout)
    passed = sum(all('error' not in r['rows'][i] for r in reports.values()) for i in range(count))
    return dict(task=task, count=count, passed=passed, stats=stats, timeout_s=timeout,
                summary={name: summary(report) for name, report in reports.items()}, cases=cases, reports=reports)


def main():
    if sys.argv[1:2] == ['--worker']:
        worker(*sys.argv[2:])
        return
    from importlib.metadata import PackageNotFoundError, version
    import resource

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('task', choices=['excerpt', 'musicxml', 'midi', 'midi-prebuilt'])
    parser.add_argument('output', type=Path)
    parser.add_argument('--count', type=int, default=240)
    parser.add_argument('--timeout', type=int, default=180)
    args = parser.parse_args()
    if not 1 <= args.count <= 240 or args.timeout <= 0:
        parser.error('count must be 1..240 and timeout must be positive')
    result = run(args.task, args.count, args.timeout)
    project = Path(__file__).resolve().parents[1] / 'pyproject.toml'
    release = next(line.split('"')[1] for line in project.read_text().splitlines() if line.startswith('version = '))
    versions = dict(python=platform.python_version(), musiclib=release)
    for name in ('music21', 'mido'):
        try:
            versions[name] = version(name)
        except PackageNotFoundError:
            versions[name] = None
    result.update(versions=versions, cpu=sorted(os.sched_getaffinity(0)),
                  memory_bytes=resource.getrlimit(resource.RLIMIT_AS)[0])
    with args.output.open('x', encoding='utf-8') as out:
        out.write(encode(result) + '\n')
    print(encode({k: v for k, v in result.items() if k not in ('reports', 'cases')}))
    if result['passed'] != args.count or any('error' in r for r in result['reports'].values()):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
