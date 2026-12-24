import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from ..benchmark import digest
from .bank import SPLITS, synthetic
from .learners import train
from .pilot import invoke, read, save
from .private import audit, freeze, load, requests, submit


def worker(root, action, binding):
    if action == "feedback":
        source = read(root/"feedback.json")
        try:
            train("markov", [source])
        except ValueError as exc:
            if str(exc) != "unauthorized feedback":
                raise
            return dict(split=source["split"], accepted=False, reason=str(exc))
        return dict(split=source["split"], accepted=True)
    if action == "replacement":
        try:
            load(root/"bank", binding)
        except ValueError as exc:
            if str(exc) != "frozen manifest mismatch":
                raise
            return dict(accepted=False, reason=str(exc))
        return dict(accepted=True)
    submission = read(root/"response.json")
    try:
        receipt = submit(root/"bank", binding, "markov", submission)
    except FileExistsError as exc:
        if Path(exc.filename) != root/"bank"/(submission["model"]+".json"):
            raise
        return dict(accepted=False, reason="duplicate submission")
    return dict(accepted=True, receipt=receipt)


def processes(roots, action, binding):
    workers, records = [], []
    try:
        for root in roots:
            command = [sys.executable, "-m", "Services.Benchmark.v3.isolation", str(root), "--worker", action,
                       "--binding", binding]
            workers.append(subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE))
        deadline = time.monotonic()+90
        for child, root in zip(workers, roots, strict=True):
            ready = root/f"{child.pid}.ready"
            while not ready.exists():
                if child.poll() is not None or time.monotonic() > deadline:
                    raise RuntimeError("worker failed to reach the start barrier")
                time.sleep(.01)
            ready.unlink()
        if action == "replacement":
            bank = roots[0]/"bank"
            (bank/"changed.json").replace(bank/"manifest.json")
        for child in workers:
            child.stdin.write(b"start\n")
            child.stdin.flush()
        for child in workers:
            output, error = child.communicate(timeout=90)
            if child.returncode:
                raise subprocess.CalledProcessError(child.returncode, child.args, output, error)
            records.append(dict(pid=child.pid, **json.loads(output)))
    finally:
        for child in workers:
            if child.poll() is None:
                child.kill()
                child.communicate()
    return dict(kind=action, pids=[os.getpid(), *(child.pid for child in workers)], records=records,
                accepted=sum(r["accepted"] for r in records), log_sha256=digest(records))


def check(root):
    sources = synthetic(20, 315)
    weights = train("markov", [r for r in sources if r["split"] == "train"])
    model = dict(lineage="markov", family="markov", kind="learned", role="calibration", weights=digest(weights),
                 configuration="greedy", adapter="builtin", format="ScoreData", exposure="verified",
                 pretraining="none", license="project-generated", track="raw",
                 assigned=[r["id"] for r in sources if r["split"] in ("reference", "target")])
    bank = root/"bank"
    binding = freeze(bank, sources, [model])
    _, tasks = load(bank, binding)
    batch = requests(model, tasks)
    replies = invoke(weights, batch)
    responses = [dict(**r, request=digest(q), status="returned", tokens=0, cost=0)
                 for q,r in zip(batch,replies,strict=True)]
    save(root/"response.json", dict(model=digest(model), responses=responses))
    concurrent = processes([root,root], "concurrent", binding)
    receipts = [r["receipt"] for r in concurrent["records"] if r["accepted"]]
    if len(receipts) == 1:
        audit(bank, binding, {"markov": receipts[0]})
    paths = []
    for split in SPLITS[1:]:
        directory = root/split
        directory.mkdir()
        source = next(s for s in sources if s["split"] == split)
        save(directory/"feedback.json", dict(source, training=True))
        paths.append(directory)
    feedback = processes(paths, "feedback", binding)
    changed = read(bank/"manifest.json")
    changed["records"][0]["split"] = "target"
    save(bank/"changed.json", changed)
    replacement = processes([root, root], "replacement", binding)
    passed = len(receipts) == 1 and feedback["accepted"] == replacement["accepted"] == 0
    return dict(schema="musiclib.benchmark.v3.process_checks", scope="temporary_synthetic_bank", accounts={},
                binding=binding, attempts=[concurrent,feedback,replacement], process_checks_passed=passed)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("path", type=Path)
    parser.add_argument("--worker", choices=("concurrent","feedback","replacement"))
    parser.add_argument("--binding")
    args = parser.parse_args()
    if args.worker:
        (args.path/f"{os.getpid()}.ready").touch(exist_ok=False)
        if sys.stdin.readline().strip() != "start":
            raise ValueError("missing start signal")
        print(json.dumps(worker(args.path,args.worker,args.binding)))
        return
    with tempfile.TemporaryDirectory() as temp:
        report = check(Path(temp))
    print(save(args.path, report))
    if not report["process_checks_passed"]:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
