import argparse
from dataclasses import asdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from subprocess import TimeoutExpired
from time import perf_counter

from Services.Composer.canon import Canon, solve
from Services.Composer.generator_check import midi


SOURCE = 'dba7e9b873910ac5d8d0979fdef10bb9f6a71607dfd622f18463fc7dea244cab'
CASES = {
    'default': Canon(),
    'ranges': Canon(ranges=((55, 72), (48, 65))),
    'fifth': Canon(transpose=7),
    'long': Canon(counts=(23, 21)),
    'long_fifth': Canon(counts=(23, 21), transpose=7),
}


def extract(score):
    lines = []
    for voice in score['voices']:
        line, start = [], 0
        for event in voice:
            duration = 4 * Fraction(*event['duration'])
            if duration.denominator != 1:
                raise ValueError('off grid')
            end = start + int(duration)
            line.append((start, end, midi(event)))
            start = end
        lines.append(line)
    if len(lines) != 2 or len(lines[1]) < 2 or lines[1][0] != (0, lines[1][1][0], None):
        raise ValueError('missing initial rest')
    return lines[0], lines[1][1:]


def _passing(line, index, held):
    before, current, after = (line[k][2] for k in (index - 1, index, index + 1))
    steps = (current - before, after - current)
    return (all(1 <= d <= 2 for d in steps) or all(-2 <= d <= -1 for d in steps)) and (
        abs(before - held) in (0, 3, 4, 7, 8, 9, 12, 15, 16))


def _windows(a, b):
    windows = []
    for i, (t, end, x) in enumerate(a):
        for j, (u, stop, y) in enumerate(b):
            start, finish = max(t, u), min(end, stop)
            if start >= finish:
                continue
            interval = abs(x - y)
            passing = interval not in (0, 3, 4, 7, 8, 9, 12, 15, 16)
            if passing:
                interior = 0 < i < len(a) - 1 and 0 < j < len(b) - 1
                if not interior or not (t > u and _passing(a, i, y) or u > t and _passing(b, j, x)):
                    raise ValueError(f'untreated dissonance at {start}')
            if (t == u and i and j and interval in (0, 7, 12)
                    and interval == abs(a[i - 1][2] - b[j - 1][2])):
                raise ValueError(f'parallel at {start}')
            windows.append((start, finish, i, j, interval, passing))
    return windows


def check(spec, lines):
    a, b = lines
    for line, count, (low, high), delay in zip(lines, spec.counts, spec.ranges, (0, spec.delay), strict=True):
        if len(line) != count or line[0][0] != delay:
            raise ValueError('note count or entry')
        if any(type(v) != int for event in line for v in event):
            raise ValueError('expected integer note events')
        keys = [k for _, _, k in line]
        lengths = [stop - t for t, stop, _ in line]
        if any(x[1] != y[0] for x, y in zip(line, line[1:])):
            raise ValueError('gap or overlap')
        if (lengths[0] != 8 or lengths[-1] != 8 or line[-1][0] % 8 or set(lengths) - {2, 4, 8}
                or any(max(x, y) > 2 * min(x, y) for x, y in zip(lengths, lengths[1:]))):
            raise ValueError('rhythm')
        if any(not low <= k <= high or k % 12 in (1, 3, 6, 8, 10) for k in keys):
            raise ValueError('pitch domain')
        if any(abs(x - y) not in (1, 2, 3) for x, y in zip(keys, keys[1:])):
            raise ValueError('melodic interval')
        if keys.count(max(keys)) != 1 or max(keys) in (keys[0], keys[-1]):
            raise ValueError('peak')
    if a[-1][1] != b[-1][1] or a[0][2] % 12 not in (0, 4, 7):
        raise ValueError('end alignment or tonic')
    for i in range(spec.imitate):
        t, end, key = a[i]
        if b[i] != (t + spec.delay, end + spec.delay, key + spec.transpose):
            raise ValueError('imitation')
    x, y = a[-1][2], b[-1][2]
    if min(x, y) % 12 or abs(x - y) not in (0, 7, 12) or (x - a[-2][2]) * (y - b[-2][2]) >= 0:
        raise ValueError('cadence')
    windows = _windows(a, b)
    return dict(rest=[0, b[0][0]], end=a[-1][1], windows=windows, passing=sum(w[-1] for w in windows))


def _program(model, spec, pinned):
    if spec.imitate != 10:
        raise ValueError('original model imitates ten notes')
    n, m = spec.counts
    (a, b), (c, d) = spec.ranges
    args = (f'unit(voice1NoteNo:{n} voice2NoteNo:{m} voice2OffsetTime:{spec.delay} '
            f'transpositionInterval:{spec.transpose} voice1PitchDomain:{a}#{b} voice2PitchDomain:{c}#{d})')
    bindings = ''
    if pinned:
        for v, line in enumerate(pinned, 1):
            for i, (t, end, key) in enumerate(line, 1):
                bindings += f'''local N = {{Nth {{{{Nth {{S getItems($)}} {v}}} getItems($)}} {i}}} in
   {{N getStartTime($)}} = {t} {{N getDuration($)}} = {end - t} {{N getPitch($)}} = {key}
end
'''
    return '''functor
import FD FS System Application
 Score at 'x-ozlib://anders/strasheela/source/ScoreCore.ozf'
 LUtils at 'x-ozlib://anders/strasheela/source/ListUtils.ozf'
 Pattern at 'x-ozlib://anders/strasheela/Pattern/Pattern.ozf'
 SDistro at 'x-ozlib://anders/strasheela/source/ScoreDistribution.ozf'
 GUtils at 'x-ozlib://anders/strasheela/source/GeneralUtils.ozf'
define
''' + model + '''
proc {Problem S}
   {Canon ''' + args + ''' S}
''' + bindings + '''
end
for ScoreResult in {SDistro.searchOne Problem unit(order:startTime value:mid)} do
 for V in {ScoreResult getItems($)} do
  for N in {V getItems($)} do
   {System.show {N getStartTime($)}} {System.show {N getDuration($)}} {System.show {N getPitch($)}}
  end
 end
end
{Application.exit 0}
end
'''


def native(model, spec, pinned, args):
    from examples.composer_series_peer import run_oz
    result, elapsed = run_oz(_program(model, spec, pinned), args.build.resolve(), args.engine.resolve(),
                             args.timeout, args.modules.resolve())
    return unpack(result, spec), elapsed


def unpack(result, spec):
    if len(result) != 3 * sum(spec.counts):
        raise ValueError('missing original score')
    notes = [(t, t + d, k) for t, d, k in zip(*[iter(result)] * 3, strict=True)]
    return notes[:spec.counts[0]], notes[spec.counts[0]:]


def compare(model, spec, args):
    started = perf_counter()
    result = solve(spec, max_nodes=args.nodes)
    elapsed = perf_counter() - started
    if result.status != 'solved':
        raise RuntimeError(result.status)
    lines = extract(result.score)
    report = dict(parameters=asdict(spec), musiclib=dict(notes=lines, check=check(spec, lines), seconds=elapsed,
                  verify_plan=result.evidence['status'], nodes=result.nodes, rhythms=result.rhythms))
    replay, duration = native(model, spec, lines, args)
    if replay != lines:
        raise ValueError('original constraints rejected Musiclib score')
    report['oz_replay'] = dict(identical=True, process_seconds=duration)
    try:
        oz, duration = native(model, spec, None, args)
        report['strasheela'] = dict(status='solved', notes=oz, check=check(spec, oz), process_seconds=duration)
    except TimeoutExpired:
        report['strasheela'] = dict(status='timeout')
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    for name in ('build', 'engine', 'modules'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--timeout', type=int, default=60)
    parser.add_argument('--nodes', type=int, default=1000000)
    parser.add_argument('--cases', choices=CASES, nargs='+', default=list(CASES))
    args = parser.parse_args()
    raw = args.source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE:
        raise ValueError('unrecognized canon source')
    text = raw.decode('latin1')
    model = text[text.index('proc {Canon Args MyScore}'):text.index('%% Call solver')]
    reports = {}
    for name in args.cases:
        item = compare(model, CASES[name], args)
        reports[name] = item
        print(name, item['musiclib']['nodes'], item['musiclib']['seconds'], item['strasheela']['status'],
              item['strasheela'].get('process_seconds'), flush=True)
    with args.output.open('x', encoding='utf-8') as f:
        json.dump(dict(source_sha256=SOURCE, ticks_per_quarter=4, note_fields=['start', 'end', 'midi'],
                       window_fields=['start', 'end', 'lead', 'answer', 'interval', 'passing'],
                       oz_order='startTime', oz_value='mid', oz_timeout_seconds=args.timeout,
                       musiclib_max_nodes=args.nodes, cases=reports), f, separators=(',', ':'))


if __name__ == '__main__':
    main()
