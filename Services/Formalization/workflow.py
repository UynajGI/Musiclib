"""File exchange for paper claims. Only a locally curated Target.lean is executable input."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import date


ROOT = Path(__file__).resolve().parents[2]
SOURCE_FIELDS = {"citation", "url", "source_copy", "locator", "excerpt", "claim", "environment"}
RESPONSE_FIELDS = {"case_sha256", "model", "quantifiers", "translation_notes", "proof_sketch", "proof"}
TACTICS = ("rfl", "assumption", "constructor", "decide +kernel")
NAMED_TACTICS = ("intro", "exact", "apply")
IDENT = r"[A-Za-z_][A-Za-z_0-9']*"
AUDIT_MARKER = "MUSICLIB_AXIOMS "
AUDIT = '''
run_cmd do
  let deps ← Lean.collectAxioms ``MusiclibPaperCertificate
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := deps.filter fun n => !allowed.contains n
  let report := Lean.Json.mkObj [("axioms", Lean.toJson (deps.map toString)),
    ("forbidden", Lean.toJson (forbidden.map toString))]
  Lean.logInfo ("MUSICLIB_AXIOMS " ++ report.compress)
'''


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key: {key}")
        obj[key] = value
    return obj


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=unique_object)


def fields(obj, keys, label):
    if not isinstance(obj, dict) or set(obj) != keys:
        raise ValueError(f"{label} must have exactly these fields: {', '.join(sorted(keys))}")


def text(value, name, limit):
    if not isinstance(value, str) or not value.strip() or len(value) > limit:
        raise ValueError(f"{name} requires 1–{limit} characters of text")


def digest(obj):
    data = json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def read_case(directory):
    source = load_json(directory / "source.json")
    fields(source, SOURCE_FIELDS, "source")
    for key in SOURCE_FIELDS:
        text(source[key], key, 320 if key == "excerpt" else 1200)
    if source["environment"] not in ("toolchain", "lake"):
        raise ValueError("environment must be toolchain or lake")
    case = {
        "source": source,
        "target": (directory / "Target.lean").read_text(encoding="utf-8-sig"),
        "toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
    }
    if source["environment"] == "lake":
        case["lake_config_sha256"] = digest([(ROOT / f).read_text(encoding="utf-8")
                                               for f in ("lakefile.toml", "lake-manifest.json")])
    return case


def packet(case):
    return {
        **case,
        "instructions": (
            "Compare the cited passage to the fixed Lean target. Extract the model and ordered "
            "quantifiers, note discrepancies or limits, and propose a proof sketch and proof steps. "
            "Return only a JSON object of the given shape. Do not assert a human review."
        ),
        "proof_language": {"standalone": TACTICS, "one_name_argument": NAMED_TACTICS,
                           "names": "ASCII identifiers, optionally qualified for exact/apply"},
        "response_shape": {"case_sha256": digest(case), "model": "...", "quantifiers": "...",
                           "translation_notes": "...", "proof_sketch": "...", "proof": ["..."]},
    }


def render_step(step):
    if isinstance(step, str) and step in TACTICS:
        return step
    if isinstance(step, str):
        match = re.fullmatch(rf"(intro|exact|apply) ({IDENT}(?:\.{IDENT})*)", step)
        if match:
            tactic, name = match.groups()
            if tactic != "intro" or "." not in name:
                # Render identifiers as identifiers, even when a component is a Lean keyword.
                return tactic + " " + ".".join(f"«{part}»" for part in name.split("."))
    raise ValueError(f"unsupported proof step: {step!r}")


def read_candidate(path, case):
    candidate = load_json(path)
    fields(candidate, RESPONSE_FIELDS, "candidate")
    if candidate["case_sha256"] != digest(case):
        raise ValueError("candidate belongs to a different source, target or toolchain")
    for name in ("model", "quantifiers", "translation_notes", "proof_sketch"):
        text(candidate[name], name, 4000)
    steps = candidate["proof"]
    if not isinstance(steps, list) or not 1 <= len(steps) <= 100:
        raise ValueError("proof requires between 1 and 100 steps")
    return candidate, [render_step(step) for step in steps]


def check_lean(case, steps):
    module = case["target"] + "\n\ntheorem MusiclibPaperCertificate : PaperClaim := by\n"
    module += "\n".join("  " + step for step in steps) + "\n" + AUDIT
    command = ["elan", "run", case["toolchain"]]
    if case["source"]["environment"] == "lake":
        command.extend(["lake", "env"])
    command.extend(["lean", "--stdin", "--json", "--error=hasSorry", "-DautoImplicit=false"])
    env = os.environ.copy()
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN", "LAKE", "LAKE_HOME"):
        env.pop(var, None)
    run = subprocess.run(command, cwd=ROOT, env=env, input=module, encoding="utf-8",
                         capture_output=True, timeout=120)
    diagnostics, audits = [], []
    for line in run.stdout.splitlines():
        try:
            message = json.loads(line)
        except json.JSONDecodeError:
            diagnostics.append(line)
            continue
        data = message.get("data", "")
        if message.get("severity") == "information" and data.startswith(AUDIT_MARKER):
            audits.append(json.loads(data[len(AUDIT_MARKER):]))
        else:
            diagnostics.append(data)
    if run.stderr.strip():
        diagnostics.append(run.stderr.strip())
    result = {"status": "rejected", "diagnostics": diagnostics}
    if len(audits) == 1:
        result.update(audits[0])
        if run.returncode == 0 and not audits[0]["forbidden"]:
            result["status"] = "verified"
    elif run.returncode == 0:
        diagnostics.append("missing or ambiguous Lean axiom audit")
    return result


def review_template(case, candidate):
    return {"subject_sha256": digest({"case": case, "candidate": candidate}),
            "status": "pending", "reviewer": "", "date": "", "rationale": ""}


def review_status(path, template):
    if path is None:
        return template
    record = load_json(path)
    fields(record, set(template), "human review")
    if record["subject_sha256"] != template["subject_sha256"]:
        raise ValueError("human review is stale or refers to another candidate")
    if record == template:
        return record
    if record["status"] not in ("accepted", "rejected"):
        raise ValueError("a completed review requires status accepted or rejected")
    for key in ("reviewer", "rationale", "date"):
        text(record[key], key, 4000)
    date.fromisoformat(record["date"])
    return record


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    subcommands = parser.add_subparsers(dest="action", required=True)
    for action in ("prepare", "check", "review-template"):
        sub = subcommands.add_parser(action)
        sub.add_argument("case", type=Path)
        if action != "prepare":
            sub.add_argument("candidate", type=Path)
        if action == "check":
            sub.add_argument("--review", type=Path, help="separate, human-authored JSON")
        sub.add_argument("-o", "--output", type=Path, help="write UTF-8 JSON (default: stdout)")
    args = parser.parse_args(argv)
    code = 0
    try:
        case = read_case(args.case)
        if args.action == "prepare":
            result = packet(case)
        else:
            candidate, steps = read_candidate(args.candidate, case)
            result = review_template(case, candidate)
            if args.action == "check":
                kernel = check_lean(case, steps)
                code = 0 if kernel["status"] == "verified" else 1
                try:
                    review = review_status(args.review, result)
                except (ValueError, OSError) as exc:
                    review = {"status": "invalid", "diagnostic": str(exc)}
                    code = 2
                result = {"case_sha256": digest(case), "toolchain": case["toolchain"],
                          "kernel": kernel, "semantic_review": review}
        output = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
        if args.output is None:
            sys.stdout.buffer.write(output.encode("utf-8"))
        else:
            args.output.write_text(output, encoding="utf-8")
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.stderr.buffer.write((str(exc) + "\n").encode("utf-8", errors="backslashreplace"))
        return 2
    return code


if __name__ == "__main__":
    sys.exit(main())
