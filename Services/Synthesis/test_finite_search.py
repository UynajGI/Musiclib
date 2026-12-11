from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import finite_search as fs


class FiniteCompositionTests(unittest.TestCase):
    def test_three_families_and_exact_nonzero_optimum(self):
        with TemporaryDirectory() as tmp:
            output = Path(tmp) / "phrase.smt2"
            result = fs.search(smt_path=output)
            self.assertIn("(minimize penalty)", output.read_text(encoding="utf-8"))
        self.assertEqual((result["status"], result["family"], result["phrases"], result["cost"]),
                         ("optimal", "two phrases", [1, 2], [1, 2]))
        self.assertEqual(result["score"]["version"], 1)
        self.assertEqual(len(result["score"]["voices"]), 2)
        rows = fs.evaluated_rows(fs.EXAMPLE_MODULE, fs.EXAMPLE_PROBLEM)
        self.assertEqual(len(rows), 5)
        self.assertEqual(len({r["family"] for r in rows}), 3)
        self.assertFalse(rows[3]["range"])
        self.assertTrue(all(any(r["name"] == "opening and continuation" for r in row["rules"]) for row in rows))
        self.assertTrue(any(r.get("hard") is False for r in rows[0]["rules"]))

    def test_independent_checker_rejects_tampering(self):
        for i, cost in [(0, Fraction(1, 2)), (1, Fraction(0)), (2, Fraction(2)), (3, Fraction(1, 2))]:
            with self.subTest(i=i, cost=cost), self.assertRaises(RuntimeError):
                fs.query(fs.EXAMPLE_MODULE, fs.EXAMPLE_PROBLEM, fs.certificate(i, cost))

    def test_incompatible_phrase_rules_are_unsatisfiable(self):
        self.assertEqual(fs.search(problem="Musiclib.Synthesis.FiniteExample.impossible"), {"status": "unsat"})


if __name__ == "__main__":
    unittest.main()
