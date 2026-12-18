import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import struct
import subprocess
import wave

from Services.Composer import current, performance_midi, read_project
from Services.Composer.native_audio import transition_peak_step
from Services.Composer.render import wave_metrics


def measure(wav_path, path):
    end = Fraction(*path[-1]['start']) + Fraction(*path[-1]['duration'])
    seams = []
    with wave.open(str(wav_path), 'rb') as wav:
        rate, channels, frames = wav.getframerate(), wav.getnchannels(), wav.getnframes()
        end_frame = round(end * rate)
        if frames < end_frame:
            raise ValueError('WAV shorter than media path')
        wav.setpos(frames - 1)
        if len(wav.readframes(1)) != wav.getsampwidth() * channels:
            raise ValueError('truncated WAV')
        stats = wave_metrics(wav_path)
        for left, right in zip(path, path[1:]):
            seconds = Fraction(*right['start'])
            frame = round(seconds * rate)
            width = min(round(rate * 0.005), frame, frames - frame)
            if width < 1:
                raise ValueError('unresolved transition at WAV sample rate')
            wav.setpos(frame - width)
            half = width * channels
            samples = struct.unpack(f'<{2 * half}h', wav.readframes(2 * width))
            seams.append(dict(source=left['section'], target=right['section'], seconds=float(seconds),
                              frame=frame, window_frames=width, left_peak_pcm=max(map(abs, samples[:half])),
                              right_peak_pcm=max(map(abs, samples[half:])),
                              step_pcm=transition_peak_step(samples, channels, width, 0, 1),
                              peak_step_pcm=transition_peak_step(samples, channels, width, 0, width)))
    tail = max(0, stats['last_active_frame'] + 1 - end_frame)
    return dict(**stats, sample_rate=rate, channels=channels, frames=frames, seconds=frames / rate,
                path_end_frame=end_frame, path_end_seconds=float(end), tail_frames=frames - end_frame,
                tail_seconds=(frames - end_frame) / rate, tail_active_frames=tail,
                tail_active_seconds=tail / rate, seams=seams)


def render(version, output, soundfont):
    payload, clock = performance_midi(version, follow_path=True)
    if not Path(soundfont).is_file():
        raise FileNotFoundError(soundfont)
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    midi, wav = output / 'game.mid', output / 'game.wav'
    midi.write_bytes(payload)
    subprocess.run(['fluidsynth', '-ni', '-F', wav, '-T', 'wav', '-O', 's16', '-r', '44100', soundfont, midi],
                   check=True, stdout=subprocess.DEVNULL)
    return dict(midi=midi.name, wav=wav.name, clock=clock, audio=measure(wav, clock['path']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('project')
    parser.add_argument('output')
    parser.add_argument('--soundfont', default=os.getenv('COMPOSER_SOUNDFONT'))
    args = parser.parse_args()
    if not args.soundfont:
        parser.error('set COMPOSER_SOUNDFONT or pass --soundfont')
    print(json.dumps(render(current(read_project(args.project)), args.output, args.soundfont)))
