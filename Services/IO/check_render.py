"""Engrave the Lean example and BWV 269 pickup, then synthesize their MIDI."""

import argparse
import struct
import subprocess
import sys
import wave
from pathlib import Path


HERE = Path(__file__).resolve().parent
CLI = [sys.executable, str(HERE / 'score_io.py')]


def render(base, soundfont, beats):
    score = base.with_suffix('.json')
    for fmt, suffix in [('lilypond', '.ly'), ('midi', '.mid')]:
        subprocess.run([*CLI, 'export', fmt, score, base.with_suffix(suffix)], check=True)

    subprocess.run(['lilypond', '-dno-point-and-click', '-o', base, base.with_suffix('.ly')], check=True)
    pdf = base.with_suffix('.pdf').read_bytes()
    if not pdf.startswith(b'%PDF-') or b'%%EOF' not in pdf[-1024:]:
        raise ValueError(f'{base.name}: LilyPond did not produce a complete PDF')

    wav = base.with_suffix('.wav')
    subprocess.run(['fluidsynth', '-ni', '-F', wav, '-T', 'wav', '-O', 's16', '-r', '44100',
                    soundfont, base.with_suffix('.mid')], check=True)
    # These SMFs have no tempo events, so each quarter note is 0.5 seconds.
    frames_per_beat = 22050
    with wave.open(str(wav), 'rb') as audio:
        if (audio.getsampwidth() != 2 or audio.getframerate() != 44100
                or audio.getnframes() < beats * frames_per_beat):
            raise ValueError(f'{base.name}: expected {beats} beats of 44.1 kHz signed 16-bit PCM')
        print(f'{base.name}: {len(pdf)} PDF bytes; {audio.getnframes()} WAV frames at 44100 Hz')
        for beat in range(1, beats + 1):
            pcm = audio.readframes(frames_per_beat)
            if len(pcm) != frames_per_beat * audio.getnchannels() * audio.getsampwidth():
                raise ValueError(f'{base.name}: truncated WAV at beat {beat}')
            peak = max(abs(sample) for (sample,) in struct.iter_unpack('<h', pcm))
            if peak < 32:
                raise ValueError(f'{base.name}: beat {beat} is silent or at the noise floor (PCM peak {peak})')
            print(f'{base.name}: beat {beat} PCM peak {peak}/32768')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='directory for JSON, LY, MIDI, PDF and WAV')
    parser.add_argument('--soundfont', type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)

    example = output / 'lean-example'
    subprocess.run([*CLI, 'example', example.with_suffix('.json')], check=True)
    render(example, args.soundfont, beats=2)

    pickup = output / 'bwv269-pickup'
    subprocess.run([*CLI, 'import', 'musicxml', HERE / 'fixtures/bwv269-pickup.musicxml',
                    pickup.with_suffix('.json')], check=True)
    render(pickup, args.soundfont, beats=1)


if __name__ == '__main__':
    main()
