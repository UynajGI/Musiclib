"""Engrave and synthesize the imported BWV 269 pickup with external programs."""

import argparse
import struct
import subprocess
import sys
import wave
from pathlib import Path


HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='directory for JSON, LY, MIDI, PDF and WAV')
    parser.add_argument('--soundfont', type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    base = args.output.resolve() / 'bwv269-pickup'
    cli = [sys.executable, str(HERE / 'score_io.py')]
    score = base.with_suffix('.json')
    subprocess.run([*cli, 'import', 'musicxml', HERE / 'fixtures/bwv269-pickup.musicxml', score], check=True)
    for fmt, suffix in [('lilypond', '.ly'), ('midi', '.mid')]:
        subprocess.run([*cli, 'export', fmt, score, base.with_suffix(suffix)], check=True)

    subprocess.run(['lilypond', '-dno-point-and-click', '-o', base, base.with_suffix('.ly')], check=True)
    pdf = base.with_suffix('.pdf').read_bytes()
    if not pdf.startswith(b'%PDF-') or b'%%EOF' not in pdf[-1024:]:
        raise ValueError('LilyPond did not produce a complete PDF')
    wav = base.with_suffix('.wav')
    subprocess.run(['fluidsynth', '-ni', '-F', wav, '-T', 'wav', '-O', 's16', '-r', '44100',
                    args.soundfont, base.with_suffix('.mid')], check=True)
    with wave.open(str(wav), 'rb') as audio:
        if audio.getsampwidth() != 2 or audio.getframerate() != 44100 or audio.getnframes() < 22050:
            raise ValueError('expected at least one quarter note of 44.1 kHz signed 16-bit PCM')
        pcm = audio.readframes(22050)
    peak = max(abs(sample) for (sample,) in struct.iter_unpack('<h', pcm))
    if peak < 32:
        raise ValueError(f'first beat is silent or at the noise floor (PCM peak {peak})')
    print(f'{base.name}: {len(pdf)} PDF bytes; first-beat PCM peak {peak}/32768, 44100 Hz')


if __name__ == '__main__':
    main()
