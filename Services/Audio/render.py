"""把 Render.lean 导出的有理参数转为单声道 16 位 PCM。"""

import argparse
import json
import math
import struct
import sys
import wave
from array import array
from pathlib import Path


def fields(obj, *keys):
    if not isinstance(obj, dict) or obj.keys() != set(keys):
        raise ValueError(f'expected fields {keys}')


def number(pair):
    if (not isinstance(pair, list) or len(pair) != 2 or
            any(type(x) is not int for x in pair) or pair[1] <= 0):
        raise ValueError('expected [integer, positive denominator]')
    try:
        x = pair[0] / pair[1]
    except OverflowError as error:
        raise ValueError('parameter out of float range') from error
    if not math.isfinite(x) or (pair[0] and not x):
        raise ValueError('parameter out of float range')
    return x


def spectrum(obj, rate):
    if isinstance(obj, dict) and 'partials' in obj:
        fields(obj, 'partials')
        data = obj['partials']
        if not isinstance(data, list) or not all(isinstance(p, list) and len(p) == 2 for p in data):
            raise ValueError('invalid partials')
        parts = [(number(f), number(a)) for f, a in data]
    else:
        fields(obj, 'base', 'gamma', 'amps')
        f, g = number(obj['base']), number(obj['gamma'])
        if not isinstance(obj['amps'], list):
            raise ValueError('invalid amps')
        try:
            parts = [(k**g * f, number(a)) for k, a in enumerate(obj['amps'], 1)]
        except OverflowError as error:
            raise ValueError('unrepresentable overtone') from error
    if not parts or not all(0 < f < rate/2 and a > 0 for f, a in parts):
        raise ValueError('empty spectrum, invalid amplitude or frequency outside (0, Nyquist)')
    return sorted(set(parts))  # Spectrum.partials 是有限集，同频同振幅只计一次。


def warp(t, ratio, rubato):
    beat = math.floor(t)
    x = t - beat
    b = ratio / (1 + ratio)
    y = beat + (2*b*x if x <= .5 else 1 - 2*(1-b)*(1-x))
    return y + math.sin(math.tau*y)/(2*math.tau) if rubato else y


def schedule(data):
    fields(data, 'rate', 'secondsPerBeat', 'ratio', 'rubato', 'notes')
    rate, rubato = data['rate'], data['rubato']
    if type(rate) is not int or not 8000 <= rate <= 192000 or type(rubato) is not bool:
        raise ValueError('expected rate in [8000,192000] and a boolean rubato')
    beat, r = number(data['secondsPerBeat']), number(data['ratio'])
    if beat <= 0 or not 1 <= r <= 3 or not isinstance(data['notes'], list) or not data['notes']:
        raise ValueError('expected positive beat duration, swing in [1,3] and nonempty notes')
    scheduled = []
    for n in data['notes']:
        fields(n, 'start', 'stop', 'tone')
        start, stop = number(n['start']), number(n['stop'])
        if not 0 <= start < stop <= 2**40:
            raise ValueError('invalid beat range')
        times = [warp(t, r, rubato) * beat * rate for t in (start, stop)]
        if not 0 <= times[0] < times[1] <= 12_000_000:
            raise ValueError('invalid duration or more than 12 million samples')
        i, j = map(round, times)
        if i >= j:
            raise ValueError('note shorter than timing resolution')
        scheduled.append((i, j, spectrum(n['tone'], rate)))
    return rate, scheduled


def render(data, path, *, gain=1.0, paths=((0, 1.0),)):
    if type(gain) not in (float, int) or not 0 <= gain <= 1:
        raise ValueError('gain outside [0,1]')
    if not paths or any(type(d) is not int or not 0 <= d <= 192000 or
                        type(a) not in (float, int) or not math.isfinite(a) for d, a in paths):
        raise ValueError('invalid room response')
    if sum(abs(a) for _, a in paths) > 1:
        raise ValueError('room response may clip')
    rate, notes = schedule(data)
    buf = array('d', [0.]) * max(j for _, j, _ in notes)
    scale = max(a for _, _, parts in notes for _, a in parts)
    for start, stop, parts in notes:
        for f, a in parts:
            step = math.tau*f/rate
            amplitude = a/scale
            for i in range(start, stop):
                buf[i] += amplitude * math.sin(step*(i-start))
    multiplier = gain * 30000 / max(1., max(map(abs, buf)))
    if paths != ((0, 1.0),):
        received = array('d', [0.]) * (len(buf) + max(d for d, _ in paths))
        for delay, pressure in paths:
            for i, x in enumerate(buf):
                received[delay + i] += pressure * x
        buf = received
    with wave.open(str(path), 'wb') as out:
        out.setparams((1, 2, rate, len(buf), 'NONE', 'not compressed'))
        for i in range(0, len(buf), 4096):
            chunk = buf[i:i+4096]
            out.writeframesraw(struct.pack(f'<{len(chunk)}h', *(round(v*multiplier) for v in chunk)))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('wav', type=Path)
    cli.add_argument('--input', type=argparse.FileType('r', encoding='utf-8'), default=sys.stdin)
    options = cli.parse_args()
    render(json.load(options.input), options.wav)
