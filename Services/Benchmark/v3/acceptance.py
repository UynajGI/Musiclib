import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np

from ..benchmark import digest
from .bank import score_response
from .evidence import arguments, verify
from .human import experts, listening, proportion
from .pilot import read, save
from .private import check, load
from .fairness import fairness
from .registry import AXES, REGISTRY
from .report import dimension
from .statistics import crossed, icc, interval


def observations(root, manifest, tasks, receipts):
    rows, cases = [], {}
    for model in manifest["roster"]:
        if model["exposure"] != "verified":
            continue
        raw = (root/(digest(model)+".json")).read_bytes()
        if hashlib.sha256(raw).hexdigest() != receipts[model["lineage"]]:
            raise ValueError("submission changed during acceptance")
        submission = json.loads(raw)["submission"]
        checked = check(model, tasks, submission)
        for name, entry in zip(model["assigned"], submission["responses"], strict=True):
            task = tasks[name]
            audit = checked[name]
            rows.append(dict(lineage=model["lineage"], family=model["family"], id=name,
                             form=task["split"], work=task["source_group"], role=model["role"],
                             response=entry, audit=audit))
            if audit.get("score_hash") and audit.get("certificate"):
                key = digest([name, entry["score"]])
                cases[key] = dict(id=name, work=task["source_group"], score=entry["score"], audit=audit)
    return rows, cases


def validity(external, cases, tasks, settings):
    from .rule_evidence import verify_rules
    ratings = experts(external['experts'], cases) if 'experts' in external else None
    hearing = listening(external['listening'], cases, 5000, 214) if 'listening' in external else None
    rules = verify_rules(tasks, settings, external.get('rule_scores', {}))
    missing, failures = list(rules['missing']), list(rules['failures'])
    if not ratings or ratings["cases"] < 100 or ratings["works"] < 2 or ratings["alpha"] is None:
        missing.append("independent expert cases")
    else:
        if ratings["alpha"] < .80:
            failures.append("agreement")
        if not ratings["natural"]["n"]:
            missing.append("natural sample")
        for metric, result in ratings["adjudicated"].items():
            group = ratings["grouped"][metric]
            if result["n"] < .30*ratings["cases"] or not group or not group["ci"]:
                missing.append(metric)
            elif min(result['ci'][0], group['ci'][0]) < REGISTRY['thresholds'][metric+'_lower']:
                failures.append(metric)
    if not hearing or hearing["minimum"] < 5 or hearing["unreturned"] != 0 or not hearing["coherence"]:
        missing.append("balanced listening study")
    elif not hearing["balanced"]:
        failures.append("playback positions")
    return dimension(dict(experts=ratings, listening=hearing, rule_checks=rules['metrics']), missing, failures)


def retest(model, initial, evidence, tasks):
    deterministic = model['deterministic']
    if deterministic:
        batches = [[evidence]]
    else:
        draws = evidence.get('rounds', [])
        if [[d['seed'] for d in group] for group in draws] != model['retest_seeds']:
            raise ValueError('retest seeds do not match registration')
        batches = [[d['submission'] for d in group] for group in draws]
        archived = dict(model=digest(model), responses=[r['response'] for r in initial])
        if digest(batches[0][0]) != digest(archived):
            raise ValueError('first sample differs from sealed responses')
    checked = [[check(model, tasks, batch) for batch in group] for group in batches]
    incomplete = any(v['success']=='infrastructure' for group in checked for batch in group for v in batch.values())
    failures, pairs, variances = [], [], []
    identical = 0
    for index, row in enumerate(initial):
        name = row['id']
        other = batches[-1][0]['responses'][index]
        if deterministic:
            if (row['response']['status'] == other['status'] and row['response']['score'] == other['score']
                    and row['audit']['success'] == checked[-1][0][name]['success']):
                identical += 1
            else:
                failures.append('event disagreement:'+name)
        first = row['audit']['success']
        second = checked[-1][0][name]['success']
        if first in (0,1) and second in (0,1):
            pairs.append((second-first,row['family'],row['work'],row['form']))
        if not deterministic:
            for group in checked:
                scores = [batch[name]['success'] for batch in group]
                if 'infrastructure' not in scores:
                    variances.append(float(np.var(scores, ddof=1)))
    summary = dict(n=len(initial), deterministic=deterministic, identical=identical if deterministic else None,
                   samples_per_round=1 if deterministic else len(batches[0]), incomplete=incomplete,
                   mean_within_task_variance=float(np.mean(variances)) if variances else None)
    return summary, pairs, failures


def reliability(rows, repeat, tasks, roster, linked):
    missing, failures = [], []
    by_model = defaultdict(lambda: defaultdict(dict))
    for r in rows:
        if r["audit"]["success"] in (0,1):
            by_model[r["lineage"]][r["form"]][r["work"]] = r["audit"]["success"]
    if not by_model or not linked:
        missing.append("linked parallel forms")
    retests, pairs = {}, []
    for m in roster:
        key = m['lineage']
        if key not in repeat or 'deterministic' not in m:
            missing.append('retest:'+key)
            continue
        initial = [v for v in rows if v['lineage']==key]
        summary, differences, errors = retest(m, initial, repeat[key], tasks)
        if summary['incomplete'] or len(differences) != len(initial):
            missing.append('incomplete retest:'+key)
        retests[key] = summary
        pairs.extend(differences)
        failures.extend(errors)
    change = None
    if pairs:
        delta, families, works, forms = zip(*pairs)
        change = crossed(delta, families, works, 5000, 214, forms)
    report = dict(n=len(rows), identical=sum(r['identical'] or 0 for r in retests.values()),
                  linked=linked, retests=retests, first_difference=change)
    common = [k for k,v in by_model.items() if v.get("reference") and v.get("target")]
    if len(common)<3 or len(common)!=len(roster):
        missing.append("common models")
        return dimension(report, missing, failures)
    arrays = []
    for form in ("reference","target"):
        ids = sorted(set.intersection(*(set(by_model[k][form]) for k in common)))
        if len(ids)<2:
            missing.append("common sources")
            return dimension(report, missing, failures)
        arrays.append(np.array([[by_model[k][form][i] for i in ids] for k in common]))
    rng = np.random.default_rng(214)
    draws = []
    for _ in range(5000):
        indices = rng.integers(len(common), size=len(common))
        sampled = [a[indices][:,rng.integers(a.shape[1],size=a.shape[1])].mean(1) for a in arrays]
        draws.append(icc(np.column_stack(sampled)))
    point = icc(np.column_stack([a.mean(1) for a in arrays]))
    ci = interval(draws)
    if point is None or not ci:
        missing.append("ICC interval")
    elif point < .85 or ci[0] < .75:
        failures.append("ICC")
    widths = {}
    for label in ("all","reference","target"):
        group = [r for r in rows if (label=="all" or label==r["form"]) and r["audit"]["success"] in (0,1)]
        estimate = crossed([r["audit"]["success"] for r in group], [r["family"] for r in group],
                           [r["work"] for r in group], 5000, 214, [r["form"] for r in group])
        widths[label] = estimate
        if estimate["half_width"] is None:
            missing.append(label+" interval")
        elif estimate["half_width"] > (.05 if label=="all" else .10):
            failures.append(label+" precision")
    report.update(icc=point, ci=ci, rates=widths)
    return dimension(report, missing, failures)


def responses_for(records, rows):
    keys = {r['id'] for r in records}
    sample = [r for r in rows if r['id'] in keys and r['audit']['success'] in (0,1)]
    return dict(responses=len(sample), models=len({r['lineage'] for r in sample}),
                families=len({r['family'] for r in sample}), sources=len({r['work'] for r in sample}),
                success=proportion(sum(r['audit']['success'] for r in sample), len(sample)),
                empirical_failure=sum(1-r['audit']['success'] for r in sample)/len(sample) if sample else None)


def coverage(records, tasks, settings, rows):
    missing, failures = [], []
    cells = settings.get('core', [])
    challenges = settings.get('challenge', [])
    excluded = settings.get('inapplicable', [])
    if any(not row.get('reason') for row in excluded):
        missing.append('inapplicability rationale')
    registered = cells + challenges + [r['cell'] for r in excluded]
    if len({digest(c) for c in registered}) != len(registered):
        raise ValueError('overlapping coverage registration')
    if any(set(c) != set(AXES) or any(c[k] not in AXES[k] for k in AXES) for c in registered):
        raise ValueError('unknown coverage axis')
    for axis, categories in AXES.items():
        absent = set(categories)-{c[axis] for c in cells if axis in c}
        missing.extend(axis+":"+v for v in sorted(absent))
    table = []
    for cell in cells + challenges:
        members = [r for r in records if r.get('axes') == cell]
        counts = Counter(r['split'] for r in members)
        core = cell in cells
        if core and min(counts['reference'], counts['target']) < 20:
            failures.append('quota:'+digest(cell))
        levels = sorted({r['difficulty'] for r in members if r.get('difficulty')})
        if core and len(levels) < 2:
            missing.append('preset difficulty levels:'+digest(cell))
        observed = {form:responses_for([r for r in members if r['split']==form], rows)
                    for form in ('reference','target')}
        if core and any(not v['models'] for v in observed.values()):
            missing.append('model responses:'+digest(cell))
        rules = sorted({k for r in members for k in tasks[r['id']]['rules']})
        if any(r['kind'] != cell['task'] or r.get('level',cell['level']) != cell['level'] for r in members):
            failures.append('source metadata:'+digest(cell))
        table.append(dict(cell=cell, core=core, counts=dict(counts), rules=rules, observed=observed, difficulty=levels))
    if any(r.get('axes') not in cells + challenges for r in records):
        missing.append('unregistered cell')
    counts = Counter(r["split"] for r in records)
    if min(counts["reference"], counts["target"]) < 100:
        failures.append("subscale quota")
    return dimension(dict(cells=table, counts=dict(counts), inapplicable=excluded), missing, failures)


def representativeness(records, settings, reviews, rows):
    missing, failures = [], []
    target = [r for r in records if r["split"]=="target"]
    real = [r for r in target if r["origin"] in ("score","commission")]
    counts = Counter(r["collection"] for r in real)
    if len(real) < len(target)/2 or len(counts)<3 or max(counts.values()) > .4*len(real):
        failures.append("real collection quotas")
    frame = settings.get("frame", {})
    distances = {}
    for key in ("task","extent","voices"):
        observed = Counter(r.get("axes", {}).get(key) for r in target)
        expected = frame.get(key)
        if not expected or None in observed:
            missing.append(key+" frame")
            continue
        if any(not 0<=v<=1 for v in expected.values()) or abs(sum(expected.values())-1)>1e-9:
            raise ValueError("invalid target distribution")
        distances[key] = sum(abs(expected.get(x,0)-observed[x]/len(target)) for x in set(expected)|set(observed))/2
        if distances[key]>.10:
            failures.append(key+" TV")
    if set(reviews)!={r["id"] for r in target} or any(type(v) is not bool for v in reviews.values()):
        missing.append("independent practitioner review")
    elif sum(reviews.values()) < .9*len(target):
        failures.append("task relevance")
    synthetic = [r for r in target if r['origin']=='synthetic']
    rates = dict(real=responses_for(real, rows), synthetic=responses_for(synthetic, rows))
    if not synthetic or not all(v['responses'] for v in rates.values()):
        missing.append('real and synthetic control outcomes')
    return dimension(dict(n=len(target), real=len(real), collections=dict(counts), tv=distances, rates=rates,
                          reviewed=len(reviews), relevant=sum(v is True for v in reviews.values())), missing, failures)


def robustness(tasks, controls):
    from .controls import TRANSFORMS, transform
    from .degeneration import KINDS, matches
    sources, held, failures, missing = defaultdict(set), {}, [], []
    labels = {}
    transformations, injections = set(), []
    for case in controls:
        task = tasks[case["id"]]
        work = task["source_group"]
        if task["split"] not in ("dev","ood"):
            raise ValueError("controls must use separate material")
        legal = score_response(task, case["legal"])
        if not legal["success"]:
            failures.append("false rejection:"+work)
            continue
        kind = case["kind"]
        if kind in TRANSFORMS:
            prompt, expected_score = transform(task, case['legal'], kind)
            if digest(expected_score) != digest(case['changed']):
                failures.append('transformation mismatch:'+kind+':'+work)
                continue
            if kind != 'roundtrip' and digest(expected_score) == digest(case['legal']):
                raise ValueError('empty transformation')
            transformations.add(kind)
            if not score_response(prompt, case['changed'])['success']:
                failures.append(kind+':'+work)
            continue
        changed = score_response(task, case['changed'])
        if kind in KINDS:
            identity = (work, digest(case['changed']))
            if ((kind != 'forged' and changed['status'] == 'parse_error')
                    or not matches(task, kind, case['legal'], case['changed'])
                    or labels.get(identity, kind) != kind):
                failures.append('degeneration mismatch:'+kind+':'+work)
                continue
            labels[identity] = kind
            sources[kind].add(work)
            if changed["success"]:
                failures.append(kind+":"+work)
            if task["split"] == "ood":
                held[work] = max(held.get(work,0), changed["success"])
        elif kind in ("single","multiple"):
            expected = {(e["rule"],e["event"]) for e in case["expected"]}
            if not expected or (kind=="single") != (len(expected)==1):
                raise ValueError("invalid error injection")
            found = {(d["rule"],p["event"]) for d in changed["diagnostics"] for p in d["locations"]}
            injections.append(dict(kind=kind, id=case["id"], targets=sorted(expected),
                                   misses=sorted(expected-found), collateral=sorted(found-expected)))
        else:
            raise ValueError("unknown robustness case")
    missing.extend(k for k in KINDS if len(sources.get(k, ()))<30)
    if len(transformations)<4:
        missing.append("transformations")
    rate = proportion(sum(held.values()), len(held))
    if not held:
        missing.append("independent controls")
    elif rate['ci'][1] > REGISTRY['thresholds']['false_accept_upper']:
        failures.append("false acceptance interval")
    return dimension(dict(counts={k:len(v) for k,v in sources.items()}, ood=rate), missing, failures), injections


def diagnosis(rows, ratings, injections, updates, records):
    from .updates import run
    missing, failures = [], []
    failed = [r for r in rows if r["audit"]["success"]==0]
    traced = sum(bool(r["audit"].get("diagnostics") or r["audit"].get("reason")) for r in failed)
    if not failed:
        missing.append("natural failures")
    elif traced!=len(failed):
        failures.append("traceability")
    if {r["kind"] for r in injections}!={"single","multiple"}:
        missing.append("error injections")
    if any(r["misses"] for r in injections if r["kind"]=="single"):
        failures.append("single error localization")
    for k in ("category_f1","location_f1"):
        value = ratings[k]["macro"] if ratings else None
        if value is None:
            missing.append(k)
        elif value<.9:
            failures.append(k)
        if ratings and any(v['ci'] is None for v in ratings[k]['per_rule'].values()):
            missing.append(k+' source intervals')
    inputs = [r for r in records if r['split'] in ('train','dev')]
    summaries = {}
    for archive in updates:
        if archive.get('schema') != 'musiclib.benchmark.v3.update':
            missing.append('replayable update archive')
            continue
        family = archive['family']
        if family in summaries:
            raise ValueError('duplicate update experiment')
        summaries[family] = run(inputs, family, archive)['metrics']
    if not any(v['before_weights'] != v['after_weights'] for v in summaries.values()):
        missing.append('verified weight update and development retest')
    return dimension(dict(failed=len(failed), traced=traced, injections=injections, updates=summaries,
                          gained=sum(v['gained'] for v in summaries.values()),
                          lost=sum(v['lost'] for v in summaries.values())), missing, failures)


def isolation(manifest, evidence, receipts=None):
    missing, failures = [], []
    if evidence.get("scope") != "private" or evidence.get("binding") != digest(manifest):
        missing.append("private bank process logs")
    accounts = evidence.get("accounts", {})
    roles = {"training","calibration","submission","audit"}
    if set(accounts)!=roles or not all(isinstance(v,str) and v.strip() for v in accounts.values()):
        missing.append("custodian accounts")
    elif len({v.strip() for v in accounts.values()})!=len(roles):
        failures.append("shared accounts")
    incidents = evidence.get("attempts", [])
    required = {"replacement","concurrent","feedback"}
    if len(incidents) != len(required) or {r["kind"] for r in incidents}!=required:
        missing.append("isolated process tests")
    for experiment in incidents:
        kind = experiment["kind"]
        logs = experiment.get("records", [])
        pids = experiment.get("pids", [])
        if not logs or len(set(pids)) < 2 or not experiment.get("log_sha256"):
            missing.append(kind)
            continue
        if digest(logs) != experiment["log_sha256"] or any(type(pid) is not int or pid < 1 for pid in pids):
            failures.append("process log digest or PID:"+kind)
            continue
        observed = {r["pid"] for r in logs}
        if (not observed <= set(pids) or (kind == "concurrent" and len(observed) < 2)
                or any(type(r["pid"]) is not int for r in logs)):
            failures.append("process roster:"+kind)
        if any(type(r["accepted"]) is not bool or not r.get("receipt" if r["accepted"] else "reason") for r in logs):
            missing.append("process outcome:"+kind)
            continue
        count = sum(r["accepted"] for r in logs)
        if type(experiment["accepted"]) is not int or count != experiment["accepted"] or count != (1 if kind == "concurrent" else 0):
            failures.append(kind)
        reasons = dict(concurrent="duplicate submission", feedback="unauthorized feedback", replacement="frozen manifest mismatch")
        if any(r.get("reason") != reasons.get(kind) for r in logs if not r["accepted"]):
            failures.append("unexpected rejection:"+kind)
        if kind == "concurrent" and evidence.get("scope") == "private":
            key = experiment.get("lineage")
            if not receipts or key not in receipts:
                missing.append("concurrent ledger receipt")
            elif any(r["receipt"] != receipts[key] for r in logs if r["accepted"]):
                failures.append("concurrent ledger mismatch")
        if kind == "feedback" and {r.get("split") for r in logs} != {"dev","reference","target","ood"}:
            missing.append("feedback source coverage")
    if any(m["exposure"]!="verified" for m in manifest["roster"]):
        missing.append("model exposure")
    graph = manifest["protocol"]["graph"]
    if graph["collisions"]:
        failures.append("source collision")
    return dimension(dict(groups=len(graph["components"]), experiments=len(incidents)), missing, failures)


def replay_fields(binding, rows, scale, dimensions, external):
    fields = dict(binding=binding, responses=digest(rows), scale=scale,
                  evidence=digest({k:v for k,v in external.items() if k!='reproduction'}),
                  dimensions={k:v for k,v in dimensions.items() if k!='D9'})
    return json.loads(json.dumps(fields, allow_nan=False))


def reproduction(rows, tasks, evidence, fields, kernel=None):
    from Services.Composer.generator_plan import Plan
    from Services.Composer.generator_proof import generator_certificate, check_axioms
    from .reproduce import differences
    missing, failures = [], []
    snapshots = evidence.get("snapshots", [])
    if len(snapshots)!=2 or any(len({s.get(k, '').strip() for s in snapshots} - {''})<2
                                for k in ("operator","environment")):
        missing.append("independent environments")
    for index, snapshot in enumerate(snapshots):
        if snapshot.get('schema') != 'musiclib.benchmark.v3.private.snapshot' or not snapshot.get('runtime'):
            missing.append('snapshot provenance')
        for key, expected in fields.items():
            if key not in snapshot:
                missing.append('snapshot field:'+key)
            elif next(differences(snapshot[key], expected, 1e-4, key), None):
                failures.append(f'replay mismatch:{index}:{key}')
    if len(snapshots) == 2:
        tolerance = 1e-6 if snapshots[0].get('environment') == snapshots[1].get('environment') else 1e-4
        for key in fields:
            if next(differences(snapshots[0].get(key), snapshots[1].get(key), tolerance, key), None):
                failures.append('snapshot disagreement:'+key)
    audits = evidence.get("kernel", {})
    if kernel is None:
        missing.append("independent Lean execution")
    elif digest(kernel) != digest(audits):
        failures.append("kernel replay mismatch")
    certificates = set()
    for r in rows:
        key = r["audit"].get("certificate")
        if not key or key in certificates:
            continue
        certificates.add(key)
        if key not in audits:
            continue
        task = tasks[r["id"]]
        cert = generator_certificate(Plan.restore(task["input"]["plan"]), r["response"]["score"], task["harmony"])
        audit = audits[key]
        names = ["ComposerProof."+n for n in cert["expected"]]
        if (digest(cert)!=key or audit.get("source")!=cert["source_sha256"] or audit.get("score")!=cert["score_sha256"]
                or audit.get("plan")!=cert["plan_sha256"] or audit.get("names")!=names
                or digest(audit.get("scope"))!=digest(cert["scope"])):
            failures.append("certificate mismatch:"+key)
        if audit.get('status') != 'kernel_and_axioms_checked' or audit.get('axioms') is None:
            missing.append('pending kernel audit:'+key)
            continue
        try:
            check_axioms(audit['axioms'], names)
        except ValueError:
            failures.append('kernel declarations or axioms:'+key)
    if not certificates or certificates!=set(audits):
        missing.append("all kernel declarations")
    return dimension(dict(certificates=len(certificates), audits=len(audits), snapshots=len(snapshots)), missing, failures)


def assess(manifest, binding, tasks, rows, cases, scale, external, receipts, kernel):
    records = [r for r in manifest["records"] if r["split"] in ("reference","target")]
    roster = [m for m in manifest["roster"] if m["exposure"]=="verified"]
    settings = manifest["settings"] or {}
    checks = scale["checks"]
    results = {}
    results["D1"] = validity(external,cases,tasks,settings)
    results["D2"] = reliability(rows,external.get("repeat",{}),tasks,roster,checks["anchors"]["status"]=="通过")
    results["D3"] = dimension(checks, [k for k,v in checks.items() if v["status"]=="证据不足"],
                              [k for k,v in checks.items() if v["status"]=="未通过"])
    results["D4"] = coverage(records,tasks,settings,rows)
    results["D5"] = representativeness(records,settings,external.get("reviews",{}),rows)
    results['D6'] = fairness(rows, tasks, roster, settings, external.get('tracks', {}), checks['dif'])
    results["D7"], injections = robustness(tasks,external.get("controls",[]))
    results["D8"] = isolation(manifest,external.get("isolation",{}),receipts)
    results["D10"] = diagnosis(rows,results["D1"]["metrics"]["experts"],injections,external.get("updates",[]),manifest['records'])
    fields = replay_fields(binding, rows, scale, results, external)
    results["D9"] = reproduction(rows, tasks, external.get("reproduction", {}), fields, kernel)
    return dict(schema="musiclib.benchmark.v3.formal", binding=binding, evidence=digest(external),
                responses=digest(rows), dimensions=results, irt=scale,
                eligible=scale["statistical_criteria"] and all(v["status"]=="通过" for v in results.values()))


def main():
    parser = arguments()
    parser.add_argument("--external",type=Path)
    parser.add_argument("--external-binding")
    parser.add_argument("--snapshot", nargs=2, metavar=("OPERATOR", "ENVIRONMENT"))
    parser.add_argument("--certificates", type=Path)
    parser.add_argument("--lean-root", type=Path)
    args = parser.parse_args()
    if args.lean_root and not args.certificates:
        parser.error('--lean-root requires --certificates')
    if args.snapshot and not all(v.strip() for v in args.snapshot):
        parser.error('operator and environment required')
    scale = verify(args)
    manifest,tasks = load(args.root,args.binding)
    receipts = read(args.receipts)
    rows,cases = observations(args.root,manifest,tasks,receipts)
    external = {}
    if args.external:
        package = read(args.external)
        if (digest(package)!=args.external_binding or package.get("schema")!="musiclib.benchmark.v3.external"
                or package.get("binding")!=args.binding or package.get("receipts")!=digest(receipts)):
            raise ValueError("external evidence identity mismatch")
        external = package["evidence"]
    kernel = None
    if args.certificates:
        from .certificates import export_rows
        archive = export_rows(tasks, rows, args.certificates.resolve(), args.lean_root.resolve() if args.lean_root else None)
        if args.lean_root:
            kernel = archive["entries"]
        save(args.certificates/'certificates.json', dict(archive, binding=args.binding, responses=digest(rows)))
    result = assess(manifest,args.binding,tasks,rows,cases,scale,external,receipts,kernel)
    if args.snapshot:
        from .reproduce import runtime
        fields = replay_fields(args.binding, rows, scale, result['dimensions'], external)
        snapshot = dict(fields, schema='musiclib.benchmark.v3.private.snapshot', runtime=runtime(),
                        operator=args.snapshot[0].strip(), environment=args.snapshot[1].strip())
        print(save(args.output, snapshot))
        return
    print(save(args.output,result))
    if not result["eligible"]:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
