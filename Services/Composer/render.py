"""Render Composer score exports with installed LilyPond and FluidSynth, then decode WAVs."""

from __future__ import annotations

import json
import shutil
import struct
import subprocess
import wave
from pathlib import Path

from composer import current, export_score, instruments


def wave_metrics(path: Path) -> dict:
    peak = 0
    clipped = 0
    with wave.open(str(path), "rb") as wav:
        if wav.getsampwidth() != 2: raise ValueError(f"expected signed 16-bit PCM: {path}")
        channels = wav.getnchannels()
        while raw := wav.readframes(8192):
            for (sample,) in struct.iter_unpack("<h", raw):
                magnitude = abs(sample)
                peak = max(peak, magnitude)
                clipped += magnitude == 32767
    return {"peak_pcm": peak, "clipped_samples": clipped}


def render(project: dict, output: str | Path, soundfont: str | Path, bpm: int = 96) -> dict:
    if bpm <= 0: raise ValueError("tempo must be positive quarter notes per minute")
    if shutil.which("fluidsynth") is None: raise RuntimeError("fluidsynth executable is unavailable")
    if shutil.which("lilypond") is None: raise RuntimeError("lilypond executable is unavailable")
    soundfont = Path(soundfont).resolve()
    if not soundfont.is_file(): raise FileNotFoundError(soundfont)
    out = Path(output); out.mkdir(parents=True, exist_ok=True)
    version = current(project)
    score = version["score"]
    tempo = round(60_000_000 / bpm)
    all_notes = 0
    outputs = []
    for index, voice in enumerate(score["voices"], start=1):
        one = {"version": 1, "voices": [voice]}
        midi_path = out / f"voice-{index:02d}.mid"
        midi_path.write_bytes(export_score(one, 'midi', bpm=bpm, parts=[instruments(version)[index - 1]]))
        wav_path = out / f"voice-{index:02d}.wav"
        subprocess.run(["fluidsynth", "-ni", "-F", str(wav_path), "-T", "wav", "-O", "s16", "-r", "44100",
                        str(soundfont), str(midi_path)], check=True, capture_output=True, text=True)
        with wave.open(str(wav_path), "rb") as wav:
            if wav.getnchannels() not in (1, 2) or wav.getsampwidth() != 2 or wav.getframerate() != 44100:
                raise ValueError(f"unexpected WAV encoding: {wav_path}")
            frames, channels = wav.getnframes(), wav.getnchannels()
        outputs.append({"voice": index, "midi": midi_path.name, "wav": wav_path.name, "frames": frames,
                        "channels": channels, "sample_rate": 44100, "pcm_bits": 16, **wave_metrics(wav_path)})
        all_notes += sum(event.get("pitch") is not None for event in voice)
    midi_path = out / "full-score.mid"
    midi_path.write_bytes(export_score(score, 'midi', bpm=bpm, parts=instruments(version)))
    wav_path = out / "full-score.wav"
    subprocess.run(["fluidsynth", "-ni", "-F", str(wav_path), "-T", "wav", "-O", "s16", "-r", "44100",
                    str(soundfont), str(midi_path)], check=True)
    with wave.open(str(wav_path), "rb") as wav:
        total_beats = max(sum((event["duration"][0] / event["duration"][1]) for event in voice) for voice in score["voices"])
        minimum_frames = round(total_beats * 60 / bpm * wav.getframerate())
        if wav.getnframes() < minimum_frames:
            raise ValueError(f"render shorter than notated duration: {wav.getnframes()} < {minimum_frames} frames")
        full = {"wav": wav_path.name, "frames": wav.getnframes(), "channels": wav.getnchannels(),
                "sample_rate": wav.getframerate(), "pcm_bits": wav.getsampwidth() * 8,
                "notated_beats": total_beats, "minimum_notated_frames": minimum_frames, **wave_metrics(wav_path)}
    lilypond = out / "full-score.ly"
    lilypond.write_bytes(export_score(score, "lilypond"))
    subprocess.run(["lilypond", "-dno-point-and-click", "-o", str(out / "full-score"), str(lilypond)], check=True)
    pdf = out / "full-score.pdf"
    if not pdf.is_file() or not pdf.read_bytes().startswith(b"%PDF-"):
        raise ValueError("LilyPond did not produce a valid PDF")
    report = {"version_id": version["version_id"], "score_sha256": version["score_sha256"], "tempo_bpm": bpm,
              "tempo_microseconds_per_quarter": tempo, "voices": outputs, "full_score": full,
              "pdf_bytes": pdf.stat().st_size, "note_count": all_notes, "audio_decoded_by": "Python wave module"}
    (out / "render-report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report
