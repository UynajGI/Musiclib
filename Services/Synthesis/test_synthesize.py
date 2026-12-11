"""Run inside the project's Lake environment with Z3 installed."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import synthesize as synth


def cli(args):
    out, err = StringIO(), StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        try:
            code = synth.main(args)
        except SystemExit as exc:
            code = exc.code
    return code, out.getvalue(), err.getvalue()


class FirstSpeciesTests(unittest.TestCase):
    def test_search_variable_cantus_and_replay_standalone(self):
        # The first case exercises the upper length bound; the second has a lower counterpoint.
        for notes, low, high in [(["C4", "D4", "E4", "F4", "G4", "F4", "D4", "C4"], 60, 72),
                                 (["Db4", "Eb4", "Db4"], 46, 56)]:
            with self.subTest(cantus=notes), TemporaryDirectory() as tmp:
                target = Path(tmp) / "Result.lean"
                code, out, err = cli([*notes, "--low", str(low), "--high", str(high),
                                      "--certificate", str(target)])
                self.assertEqual(code, 0, err)
                data = json.loads(out)
                self.assertEqual(data["version"], 1)
                cantus, counterpoint = data["voices"]
                self.assertEqual(len(counterpoint), len(notes))
                self.assertEqual([e["pitch"] for e in cantus], [
                    {"letter": synth.LETTERS[p.letter], "alter": p.alter, "octave": p.octave}
                    for p in map(synth.read_pitch, notes)])
                self.assertTrue(all(e["duration"] == [1, 1] for v in data["voices"] for e in v))
                for event in counterpoint:
                    pitch = event["pitch"]
                    key = synth.Pitch(synth.LETTERS.index(pitch["letter"]), pitch["alter"], pitch["octave"]).key
                    self.assertTrue(low <= key <= high)
                replay = subprocess.run(["lean", "-j1", "--error=hasSorry", str(target)], cwd=synth.ROOT,
                                        capture_output=True, encoding="utf-8", timeout=120)
                self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)

    def test_solver_exhausts_bounded_domain(self):
        for args in [["C4", "D4", "--low", "72", "--high", "74"],  # forced parallel octaves
                     ["Db4", "--low", "60", "--high", "60"],
                     ["C4", "rest", "C4"]]:
            with self.subTest(args=args):
                code, out, err = cli(args)
                self.assertEqual((code, out), (1, ""))
                self.assertIn("Z3: unsat", err)

    def test_kernel_rejects_encodable_candidates(self):
        for cf, cp, extra in [(["C4", "D4", "C4"], ["G4", "A4", "C5"], []),  # parallel fifths
                              (["C4", "C4", "C4"], ["G4", "F#4", "C5"], []),  # dissonance
                              (["C4"], ["G4"], []),  # closing fifth
                              (["C4", "rest", "C4"], ["C4", "C4", "C4"], []),
                              (["C4", "C4", "C4"], ["C4", "rest", "C4"], []),
                              (["C4", "D4"], ["C4"], []),  # unequal duration
                              (["C4"], ["C5"], ["--high", "60"])]:  # valid species, outside range
            with self.subTest(cantus=cf, candidate=cp, extra=extra), TemporaryDirectory() as tmp:
                target = Path(tmp) / "Rejected.lean"
                code, out, err = cli([*cf, "--candidate", *cp, *extra, "--certificate", str(target)])
                self.assertEqual((code, out), (3, ""))
                self.assertFalse(target.exists())
                self.assertIn("Tactic `decide`", err)
                self.assertIn("certified.counterpoint.events.all" if extra else "ValidCounterpoint", err)

    def test_input_and_spelling_boundaries(self):
        for args in [["C4\n-- comment"], ["H4"], ["C##4"], ["Cb-1"], ["G#9"], [],
                     ["C4"] * 9, ["C4", "--low", "72", "--high", "60"], ["C4", "--high", "128"]]:
            with self.subTest(args=args):
                self.assertEqual(cli(args)[:2], (2, ""))
        for token, bound in [("C-1", "0"), ("G9", "127")]:
            with self.subTest(token=token):
                code, _, err = cli([token, token, "--low", bound, "--high", bound])
                self.assertEqual(code, 0, err)  # repeated (stationary) octaves/unisons are permitted

    def test_soft_leap_does_not_block_certification(self):
        code, _, err = cli(["C4", "D4", "C4", "--candidate", "G4", "Bb5", "C6"])
        self.assertEqual(code, 0, err)


if __name__ == "__main__":
    unittest.main()
