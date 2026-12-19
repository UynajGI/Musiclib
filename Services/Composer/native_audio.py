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


def native_tuning(rule):
    tonic = rule['tonic']
    f0 = 440 * 2 ** ((tonic - 69) / 12)
    ratios = {pc: Fraction(*ratio) for pc, ratio in zip(rule['degree_set'], rule['ratios'])}

    def tune(pitch):
        distance = _midi_pitch(pitch) - tonic
        octave, pc = divmod(distance, 12)
        hz = f0 * 2**octave * ratios[pc]
        return hz, 1200 * math.log2(hz / f0) - 100 * distance

    return tune


def native_mode(version, output, bpm, rule):
    tune = native_tuning(rule)
    frame = lambda beat: round(beat*60*RATE/bpm)
    tracks, measurements = [], []
    for vi, line in enumerate(version['score']['voices']):
        path = output / f'native-{vi+1}.wav'
        samples = array('h')
        targets = []
        for a,b,e in _time_voice(line):
            hz, cents = tune(e['pitch'])
            start,end = frame(a),frame(b)
            targets.append(dict(event_id=e['id'],start=start,end=end,target_hz=hz,
                                exchange_error_cents=-cents))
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


def validate_transition_boundaries(samples, channels, join_frame, gap_frames):
    boundaries = (join_frame - 1, join_frame, join_frame + gap_frames - 1, join_frame + gap_frames)
    if any(samples[frame * channels + channel]
           for frame in boundaries for channel in range(channels)):
        raise ValueError("nonzero transition boundary or gap")


def transition_peak_step(samples, channels, join_frame, gap_frames, fade_frames):
    boundary_frames = set(range(join_frame - fade_frames + 1, join_frame + fade_frames))
    second_join = join_frame + gap_frames
    boundary_frames.update(range(second_join - fade_frames + 1, second_join + fade_frames))
    return max(
        abs(samples[frame * channels + channel] - samples[(frame - 1) * channels + channel])
        for frame in boundary_frames
        for channel in range(channels)
    )


def game_paths(source, output, bpm, rule):
    with wave.open(str(source),'rb') as wav:
        params = wav.getparams()
        if params.sampwidth != 2:
            raise ValueError("game paths require 16-bit PCM")
        width = 2 * params.nchannels
        fade = max(2, round(params.framerate * 0.005))
        chunks = {}
        for region in rule['sections']:
            a,b = [round(Fraction(*region[k])*60*wav.getframerate()/bpm) for k in ('start','end')]
            if a < 0 or b > params.nframes or b-a < 2*fade:
                raise ValueError("missing or short audio region")
            wav.setpos(a)
            samples = array("h", wav.readframes(b-a))
            if sys.byteorder != "little":
                samples.byteswap()
            for frame in range(fade):
                gain = frame / (fade - 1)
                left, right = frame * params.nchannels, (len(samples) // params.nchannels - fade + frame) * params.nchannels
                for channel in range(params.nchannels):
                    samples[left + channel] = round(samples[left + channel] * gain)
                    samples[right + channel] = round(samples[right + channel] * (1 - gain))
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
            join_frame = len(a) // width
            samples = array("h", actual)
            if sys.byteorder != "little":
                samples.byteswap()
            peak_step = transition_peak_step(samples, params.nchannels, join_frame, frames, fade)
            validate_transition_boundaries(samples, params.nchannels, join_frame, frames)
        report.append(dict(edge=edge,path=path.name,join_frame=join_frame,gap_frames=frames,
                           fade_frames=fade,peak_step_pcm=peak_step,frames=len(actual)//width,
                           sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    return report
