from array import array
from fractions import Fraction
import hashlib
import math
import sys
import wave

if __package__:
    from .composer import _midi_pitch, _time_voice
else:
    from composer import _midi_pitch, _time_voice


RATE = 44100


def write_pcm(path, samples):
    with wave.open(str(path),'wb') as wav:
        wav.setparams((1,2,RATE,0,'NONE','not compressed'))
        data = array('h',samples)
        if sys.byteorder != 'little':
            data.byteswap()
        wav.writeframes(data.tobytes())


def measure(path, start, end):
    with wave.open(str(path),'rb') as wav:
        wav.setpos(start)
        samples = array('h', wav.readframes(end - start))
    if sys.byteorder != 'little':
        samples.byteswap()
    crossings = [i + (-a)/(b-a) for i,(a,b) in enumerate(zip(samples,samples[1:])) if a <= 0 < b]
    if len(crossings) < 4:
        raise ValueError('isolated note too short for frequency measurement')
    return RATE * (len(crossings)-1)/(crossings[-1]-crossings[0])


def native_mode(version, output, bpm, rule):
    f0 = 440 * 2 ** ((rule['tonic'] - 69) / 12)
    ratios = {pc:Fraction(*ratio) for pc,ratio in zip(rule['degree_set'],rule['ratios'])}
    frame = lambda beat: round(beat*60*RATE/bpm)
    tracks, measurements = [], []
    for vi, line in enumerate(version['score']['voices']):
        path = output / f'native-{vi+1}.wav'
        samples = array('h')
        targets = []
        for a,b,e in _time_voice(line):
            midi = _midi_pitch(e['pitch'])
            octave, pc = divmod(midi-rule['tonic'],12)
            hz = f0 * 2**octave * ratios[pc]
            start,end = frame(a),frame(b)
            targets.append(dict(event_id=e['id'],start=start,end=end,target_hz=hz,
                                exchange_error_cents=100*(midi-rule['tonic'])-1200*math.log2(hz/f0)))
            n = end-start
            samples.extend(round(9000*math.sin(2*math.pi*hz*i/RATE)*min(1,i/128,(n-1-i)/128)) for i in range(n))
        write_pcm(path, samples)
        for item in targets:
            hz = measure(path,item['start']+128,item['end']-128)
            error = 1200*math.log2(hz/item['target_hz'])
            if abs(error)>1:
                raise ValueError('native pitch error exceeds one cent')
            measurements.append(dict(item, measured_hz=hz, error_cents=error))
        tracks.append(samples)
    write_pcm(output / 'native-mix.wav', map(sum,zip(*tracks)))
    return dict(mix='native-mix.wav', sample_rate=RATE, pitches=measurements)


def game_paths(source, output, bpm, rule):
    with wave.open(str(source),'rb') as wav:
        params = wav.getparams()
        if params.sampwidth != 2:
            raise ValueError("game paths require 16-bit PCM")
        width = 2 * params.nchannels
        fade = max(1, round(params.framerate * 0.005))
        chunks = {}
        for region in rule['sections']:
            a,b = [round(Fraction(*region[k])*60*wav.getframerate()/bpm) for k in ('start','end')]
            if a < 0 or b > params.nframes or b-a < 2*fade:
                raise ValueError("missing or short audio region")
            wav.setpos(a)
            samples = array("h", wav.readframes(b-a))
            if sys.byteorder != "little":
                samples.byteswap()
            for i in range(fade * params.nchannels):
                gain = (i // params.nchannels) / fade
                samples[i] = round(samples[i] * gain)
                samples[-1-i] = round(samples[-1-i] * gain)
            if sys.byteorder != "little":
                samples.byteswap()
            chunks[region["id"]] = samples.tobytes()
    report = []
    for i, edge in enumerate(rule['edges']):
        a,b = chunks[edge['from']], chunks[edge['to']]
        path = output / f'transition-{i+1}.wav'
        gap = Fraction(*edge.get("gap", [0,1]))
        frames = round(gap * 60 * params.framerate / bpm)
        if not 0 <= gap <= Fraction(*edge["max_gap"]) or gap % 4 or frames > params.nframes:
            raise ValueError("invalid or unsupported transition gap")
        pcm = a + bytes(frames * width) + b
        with wave.open(str(path),"wb") as wav:
            wav.setparams(params)
            wav.writeframes(pcm)
        with wave.open(str(path),"rb") as wav:
            actual = wav.readframes(wav.getnframes())
            if wav.getparams()[:3] != params[:3] or actual != pcm:
                raise ValueError("transition PCM mismatch")
        if any(actual[len(a)-width:len(a)+(frames+1)*width]):
            raise ValueError("nonzero transition boundary or gap")
        report.append(dict(edge=edge,path=path.name,join_frame=len(a)//width,gap_frames=frames,
                           fade_frames=fade,peak_step_pcm=0,frames=len(actual)//width,
                           sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    return report
