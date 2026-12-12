"""重放论文候选，分别报告内核判定和人工审阅状态。"""

import argparse
from pathlib import Path
import subprocess
import sys

import workflow

CASES = ("tetrachords", "sethares", "gis", "higgs", "comma", "swing", "shannon")


def replay(name):
    folder = Path(__file__).resolve().parent / "examples" / name
    case = workflow.read_case(folder)
    candidate, steps = workflow.read_candidate(folder / "candidate.json", case)
    review = workflow.review_status(folder / "review.json", workflow.review_template(case, candidate))
    result = workflow.check_lean(case, steps)
    print(name, "kernel", result["status"], "semantic_review", review["status"],
          "axioms", result.get("axioms"), flush=True)
    if result["status"] == "verified":
        return 0
    for diagnostic in result["diagnostics"]:
        print(name, diagnostic, file=sys.stderr)
    if result.get("forbidden"):
        print(name, "forbidden", result["forbidden"], file=sys.stderr)
    return 1


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("cases", nargs="*", help=", ".join(CASES))
    names = cli.parse_args().cases or CASES
    if not set(names) <= set(CASES):
        cli.error("unknown case")
    status = 0
    for name in names:
        try:
            status = max(status, replay(name))
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            print(name, exc, file=sys.stderr)
            status = 2
    return status


if __name__ == "__main__":
    sys.exit(main())
