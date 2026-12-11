"""Optimize a Lean-defined finite composition domain and kernel-check its result."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE_MODULE = "Services.Synthesis.FiniteExample"
EXAMPLE_PROBLEM = "Musiclib.Synthesis.FiniteExample.problem"
MARKER = "MUSICLIB_FINITE "


def identifier(value):
    if not all(part.rstrip("'").isidentifier() for part in value.split(".")):
        raise argparse.ArgumentTypeError(f"invalid Lean qualified name {value!r}")
    return value


def query(module, problem, code):
    source = f"""import Services.Synthesis.FiniteTable
import {identifier(module)}
open Musiclib.Syntax.FiniteSynthesis Musiclib.Synthesis.FiniteTable
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
private def taskProblem : Problem := {identifier(problem)}
{code}
"""
    result = subprocess.run(["lean", "-j1", "--stdin", "--error=hasSorry"], input=source,
                            cwd=ROOT, encoding="utf-8", capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return [line.removeprefix(MARKER) for line in result.stdout.splitlines() if line.startswith(MARKER)]


def evaluated_rows(module, problem):
    [serialized] = query(module, problem, f'#eval IO.println ("{MARKER}" ++ (table taskProblem).compress)')
    return json.loads(serialized)


def smtlib(rows):
    """Each branch is a complete trace of one candidate's range, hard checks, and weighted counts."""
    lines = ["(set-logic QF_LIRA)", "(declare-const candidate Int)", "(declare-const penalty Real)"]
    branches = []
    for index, row in enumerate(rows):
        checks = [f"(= candidate {index})", str(row["range"]).lower()]
        terms = []
        for rule in row["rules"]:
            if "hard" in rule:
                checks.append(str(rule["hard"]).lower())
            else:
                n, d = rule["weight"]
                terms.append(f"(* (/ {n} {d}) {rule['count']})")
        total = "(+ 0 " + " ".join(terms) + ")" if terms else "0"
        checks.append(f"(= penalty {total})")
        branches.append("(and " + " ".join(checks) + ")")
    constraint = "(or\n" + "\n".join(branches) + ")" if branches else "false"
    lines.extend([f"(assert {constraint})", "(minimize penalty)"])
    return "\n".join(lines) + "\n"


def optimize(program):
    import z3

    solver = z3.Optimize()
    solver.from_string(program)
    status = solver.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise RuntimeError(f"Z3 returned {status}: {solver.reason_unknown()}")
    model = solver.model()
    return model.eval(z3.Int("candidate")).as_long(), model.eval(z3.Real("penalty")).as_fraction()


def certificate(index, objective):
    if type(index) is not int or index < 0 or not isinstance(objective, Fraction) or objective < 0:
        raise ValueError("a row and an exact nonnegative penalty are required")
    weight = f"(NNRat.divNat {objective.numerator} {objective.denominator})"
    return f"""example : ∃ c, taskProblem.domain[{index}]? = some c ∧ taskProblem.Optimal c ∧
    taskProblem.cost c = {weight} := Problem.verify_sound (by decide +kernel)
#eval IO.println ("{MARKER}" ++ (Lean.toJson (scoreAt taskProblem {index})).compress)"""


def search(module=EXAMPLE_MODULE, problem=EXAMPLE_PROBLEM, smt_path=None):
    rows = evaluated_rows(module, problem)
    program = smtlib(rows)
    if smt_path is not None:
        smt_path.write_text(program + "(check-sat)\n", encoding="utf-8")
    model = optimize(program)
    if model is None:
        query(module, problem, "example : ∀ c ∈ taskProblem.domain, ¬ taskProblem.Feasible c := by decide +kernel")
        return {"status": "unsat"}
    index, objective = model
    [score] = query(module, problem, certificate(index, objective))
    row = rows[index]
    return {"status": "optimal", "index": index, **row, "score": json.loads(score)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", type=identifier, default=EXAMPLE_MODULE)
    parser.add_argument("--problem", type=identifier, default=EXAMPLE_PROBLEM)
    parser.add_argument("--smt", type=Path, help="also write the SMT-LIB2 program")
    args = parser.parse_args()
    print(json.dumps(search(args.module, args.problem, args.smt), ensure_ascii=False))


if __name__ == "__main__":
    main()
