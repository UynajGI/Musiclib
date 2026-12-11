"""Search for and kernel-check bounded first-species counterpoint."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
LETTERS = "CDEFGAB"
SEMITONES = (0, 2, 4, 5, 7, 9, 11)
MAX_BARS = 8
OCTAVE, FIFTH, IMPERFECT = range(3)
INTERVALS = {(0, 0): OCTAVE, (4, 7): FIFTH, (2, 3): IMPERFECT,
             (2, 4): IMPERFECT, (5, 8): IMPERFECT, (5, 9): IMPERFECT}


@dataclass(frozen=True)
class Pitch:
    letter: int
    alter: int
    octave: int

    @property
    def key(self):
        return 12 * (self.octave + 1) + SEMITONES[self.letter] + self.alter

    @property
    def degree(self):
        return 7 * self.octave + self.letter


def read_pitch(token):
    if token == "rest":
        return None
    match = re.fullmatch(r"([A-G])([#b]?)(-1|[0-9])", token)
    if match:
        letter, accidental, octave = match.groups()
        pitch = Pitch(LETTERS.index(letter), {"b": -1, "": 0, "#": 1}[accidental], int(octave))
        if 0 <= pitch.key <= 127:
            return pitch
    raise argparse.ArgumentTypeError(f"expected a spelled pitch in MIDI 0–127 or rest, got {token!r}")


def spellings(low, high):
    for octave in range(-1, 10):
        for letter in range(7):
            for alter in (0, -1, 1):
                pitch = Pitch(letter, alter, octave)
                if low <= pitch.key <= high:
                    yield pitch


def choices(cantus_note, palette, first, last):
    # Only chromatic motion and the perfect interval class affect adjacent bars.
    options = {}
    if cantus_note is None:
        return options
    for pitch in palette:
        direction = 1 if pitch.key >= cantus_note.key else -1
        interval = (direction * (pitch.degree - cantus_note.degree) % 7,
                    abs(pitch.key - cantus_note.key) % 12)
        kind = INTERVALS.get(interval)
        if kind is None or (first and kind == IMPERFECT) or (last and kind != OCTAVE):
            continue
        options[(pitch.key, kind)] = pitch
    return options


def search(cantus, low, high):
    import z3  # Independent checking also works in an environment without Z3.

    solver = z3.Solver()
    solver.set(timeout=10_000)
    palette = list(spellings(low, high))
    tables = [choices(cf, palette, i == 0, i + 1 == len(cantus)) for i, cf in enumerate(cantus)]
    keys = [z3.Int(f"key_{i}") for i in range(len(cantus))]
    kinds = [z3.Int(f"kind_{i}") for i in range(len(cantus))]
    for i, table in enumerate(tables):
        solver.add(z3.Or([z3.And(keys[i] == key, kinds[i] == kind) for key, kind in table]))
        if i == 0 or cantus[i - 1] is None or cantus[i] is None:
            continue
        motion = cantus[i].key - cantus[i - 1].key
        if motion:
            same_direction = keys[i] > keys[i - 1] if motion > 0 else keys[i] < keys[i - 1]
            solver.add(z3.Not(z3.And(kinds[i] == kinds[i - 1], kinds[i] != IMPERFECT, same_direction)))
    status = solver.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise RuntimeError(f"Z3 returned {status}: {solver.reason_unknown()}")
    model = solver.model()
    return [table[(model.eval(key).as_long(), model.eval(kind).as_long())]
            for table, key, kind in zip(tables, keys, kinds)]


def lean_voice(voice):
    events = [".rest 1" if p is None else f".note ⟨.{LETTERS[p.letter]}, {p.alter:d}, {p.octave:d}⟩ 1"
              for p in voice]
    return "⟨[" + ", ".join(events) + "]⟩"


def certificate(cantus, counterpoint, low, high):
    return f"""import Syntax.Species
import Services.IO.ScoreData

namespace Musiclib.Synthesis
open Musiclib.Core Musiclib.Syntax Musiclib.Syntax.Counterpoint Musiclib.ScoreIO

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def cantus : Voice := {lean_voice(cantus)}
def counterpoint : Voice := {lean_voice(counterpoint)}

def certified : CertifiedScore (speciesRules .first) where
  cantus := cantus
  counterpoint := counterpoint
  valid := by decide +kernel

theorem withinRange : certified.counterpoint.events.all (fun e => match e with
    | .note p _ => decide ({low:d} ≤ p.chromatic ∧ p.chromatic ≤ {high:d})
    | .rest _ => false) = true := by decide +kernel

def score : Score := certified.toScore
def scoreData : ScoreData := ScoreData.encode score
theorem recoverScore : scoreData.decode = .ok score := ScoreData.decode_encode score

end Musiclib.Synthesis
"""


def check_lean(source):
    marker = "SYNTHESIS_SCORE "
    export = f'\n#eval IO.println ("{marker}" ++ (Lean.toJson Musiclib.Synthesis.scoreData).compress)\n'
    run = subprocess.run(["lean", "-j1", "--stdin", "--json", "--error=hasSorry", "-DautoImplicit=false"],
                         cwd=ROOT, input=source + export, encoding="utf-8", capture_output=True, timeout=120)
    errors, exports = [], []
    for line in run.stdout.splitlines():
        msg = json.loads(line)
        text = msg.get("data", "")
        if msg.get("severity") == "error":
            errors.append(text)
        elif msg.get("severity") == "information" and text.startswith(marker):
            exports.append(text.removeprefix(marker))
    if run.returncode or errors:
        detail = "\n".join(errors + [run.stderr.strip()]).strip()
        raise RuntimeError(f"Lean verification failed:\n{detail}")
    if len(exports) != 1:
        raise RuntimeError("expected one ScoreData export from Lean")
    return json.loads(exports[0])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cantus", nargs="+", type=read_pitch, help="1–8 equal quarter notes, e.g. C4 D4 C4")
    parser.add_argument("--low", type=int, default=60, help="lowest permitted counterpoint MIDI key (inclusive)")
    parser.add_argument("--high", type=int, default=84, help="highest permitted counterpoint MIDI key (inclusive)")
    parser.add_argument("--candidate", nargs="+", type=read_pitch, help="verify this voice independently of Z3")
    parser.add_argument("--certificate", type=Path, help="write a standalone Lean certificate after verification")
    args = parser.parse_args(argv)
    if not 0 <= args.low <= args.high <= 127:
        parser.error("range must satisfy 0 <= low <= high <= 127")
    if len(args.cantus) > MAX_BARS or (args.candidate and len(args.candidate) > MAX_BARS):
        parser.error(f"each voice must contain 1–{MAX_BARS} events")
    try:
        candidate = args.candidate if args.candidate is not None else search(args.cantus, args.low, args.high)
        if candidate is None:
            print("Z3: unsat in the requested range and spelling domain", file=sys.stderr)
            return 1
        source = certificate(args.cantus, candidate, args.low, args.high)
        data = check_lean(source)
        if args.certificate:
            args.certificate.write_text(source, encoding="utf-8")
        print(json.dumps(data, ensure_ascii=True))
        return 0
    except (ImportError, OSError, RuntimeError, subprocess.TimeoutExpired, ValueError) as exc:
        print(exc, file=sys.stderr)
        return 3


if __name__ == "__main__":
    raise SystemExit(main())
