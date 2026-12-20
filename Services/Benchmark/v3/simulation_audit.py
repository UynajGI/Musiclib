import argparse
import hashlib
import json
import math
from collections import defaultdict
from pathlib import Path

import numpy as np

from .human import proportion
from .pilot import save
from .simulate import SCENARIOS, summarize

PAIR = ("max_q3", "root")
KEYS = (*PAIR, "max_infit_error")
FAMILIES = {"joint": PAIR, "joint_infit": KEYS}
QUANTILES = {"individual": .95, **{label: 1-.05/len(keys) for label, keys in FAMILIES.items()}}
EXPLORATORY = range(5000, 5500)


def collect(paths, control):
    groups, files = defaultdict(dict), []
    for path in paths:
        raw = path.read_bytes()
        data = json.loads(raw)
        d = data["design"]
        model, n, p, nodes, scenario = (d[k] for k in ("model", "models", "items", "nodes", "scenario"))
        if data["kind"]!="simulation" or model not in ("rasch","2pl") or scenario not in SCENARIOS:
            raise ValueError("invalid simulation design: "+str(path))
        if control and scenario not in ('normal', 'missing'):
            raise ValueError('independent controls require normal or missing null designs')
        rows = data["trials"]
        seeds = [r["seed"] for r in rows]
        group = groups[model,n,p,nodes,scenario]
        if not seeds or seeds!=list(range(d["seed"],d["seed"]+d["runs"])) or set(seeds)&group.keys():
            raise ValueError("duplicate or absent seed: "+str(path))
        if scenario == "normal" and any(seed in EXPLORATORY for seed in seeds):
            raise ValueError("exploratory normal seeds 5000-5499 cannot set or validate thresholds")
        for r in rows:
            if type(r["converged"]) is not bool or type(r["stable"]) is not bool or not 0<=r["excluded"]<=p:
                raise ValueError("invalid trial flags")
            if r["stable"] and not r["converged"]:
                raise ValueError("nonconverged trial labeled stable")
            if r["stable"] or "theta" in r or any(k in r for k in KEYS):
                if not all(k in r and math.isfinite(r[k]) for k in KEYS):
                    raise ValueError("missing residual statistic")
            if r["stable"] or "theta" in r:
                for k in (("theta","b","loga") if model=="2pl" else ("theta","b")):
                    x = r[k]
                    if (x["n"]!=(n if k=="theta" else p-r["excluded"]) or not 0<=x["covered"]<=x["n"]
                            or not 0<=x["sse"]<math.inf):
                        raise ValueError("invalid recovery denominator")
        if summarize(rows,model,scenario)!=data["summary"]:
            raise ValueError("summary differs from trials: "+str(path))
        group.update(zip(seeds,rows,strict=True))
        files.append(dict(file=path.name, sha256=hashlib.sha256(raw).hexdigest(), design=d, control=control))
    return groups, files


def block_designs(files):
    plans = {}
    for file in files:
        d = file['design']
        key = tuple(d[k] for k in ('model','models','items','nodes'))
        block = d.get('blocks')
        if plans.setdefault(key, block) != block:
            raise ValueError('mixed simulation assignment designs')
    return plans


def cutoffs(rows):
    valid = [r for r in rows if all(k in r for k in KEYS)]
    if not valid:
        return None
    return {label: {k: float(np.quantile([r[k] for r in valid], q)) for k in FAMILIES.get(label, KEYS)}
            for label, q in QUANTILES.items()}


def diagnostics(rows, limits):
    usable = [r for r in rows if all(k in r for k in KEYS)]
    out = dict(total=len(rows), with_statistics=len(usable), unavailable=len(rows)-len(usable),
               excluded_items=sum(r["excluded"] for r in rows), unstable=sum(not r["stable"] for r in rows))
    for k in KEYS:
        out[k] = proportion(sum(r[k]>limits["individual"][k] for r in usable),len(usable))
    for label, keys in FAMILIES.items():
        hits = sum(any(r[k] > limits[label][k] for k in keys) for r in usable)
        out[label] = proportion(hits, len(usable))
    return out


def audit(paths, independent, available):
    if available<0:
        raise ValueError("negative available model count")
    groups, files = collect(paths, False)
    controls, other = collect(independent, True)
    if set(controls)-set(groups):
        raise ValueError("independent control without matching normal design")
    plans = block_designs(files+other)
    reports, minima = [], {}
    for design in sorted({key[:4] for key in groups}):
        model,n,p,nodes = design
        reference = groups.get((*design,"normal"), {})
        control = controls.get((*design,"normal"), {})
        if set(control)&reference.keys():
            raise ValueError("normal threshold and independent control seeds overlap")
        thresholds = cutoffs(list(reference.values()))
        result = dict(model=model, models=n, items=p, nodes=nodes, available=available,
                      deficit=max(0,n-available), thresholds=thresholds,
                      threshold_runs=len(reference), independent_runs=len(control),
                      independent_false_positive=diagnostics(list(control.values()),thresholds) if control and thresholds else None,
                      scenarios={}, missing_scenarios=[])
        if plans[design]:
            result['blocks'] = plans[design]
            thresholds = cutoffs(list(groups.get((*design,'missing'), {}).values()))
        for scenario in SCENARIOS:
            group = groups.get((*design,scenario), {})
            if not group:
                result["missing_scenarios"].append(scenario)
                continue
            trials = [group[k] for k in sorted(group)]
            stats = summarize(trials,model,scenario)
            stats.update(complete_500=len(group)>=500, first_seed=min(group), last_seed=max(group),
                         seeds_shared_with_normal=len(set(group)&reference.keys()) if scenario!="normal" else 0)
            if scenario in ('normal','missing'):
                matched = controls.get((*design, scenario), {})
                if set(group) & matched.keys():
                    raise ValueError(scenario+' threshold and independent control seeds overlap')
                limits = cutoffs(trials)
                rate = diagnostics(list(matched.values()), limits) if matched and limits else None
                stats.update(thresholds=limits, threshold_runs=len(group), independent_runs=len(matched),
                             independent_false_positive=rate, independent_complete_500=len(matched)>=500)
                if scenario == 'missing' and result['thresholds'] and matched:
                    stats['normal_limits_comparison'] = diagnostics(list(matched.values()), result['thresholds'])
            elif thresholds:
                stats["identification"] = diagnostics(trials,thresholds)
                stats["extreme_item_detection"] = proportion(sum(r["excluded"]>0 for r in trials),len(trials))
            result["scenarios"][scenario] = stats
            if scenario in ("normal","missing"):
                key = (model,p,nodes,scenario)
                minima.setdefault(key,[])
                if stats["recovery"] and stats["complete_500"]:
                    minima[key].append(n)
        result['complete_500'] = (not result['missing_scenarios'] and all(
            r['complete_500'] and r.get('independent_complete_500', True) for r in result['scenarios'].values()))
        reports.append(result)
    gaps = [dict(model=m,items=p,nodes=q,scenario=s,minimum_tested=min(ns) if ns else None,
                 available=available,deficit=max(0,min(ns)-available) if ns else None)
            for (m,p,q,s),ns in sorted(minima.items())]
    return dict(schema="musiclib.benchmark.v3.simulation_audit", files=files+other,
                groups=len(groups), independent_groups=len(controls), designs=reports, gaps=gaps,
                total_trials=sum(map(len,groups.values())), independent_trials=sum(map(len,controls.values())),
                supplied_groups_complete_500=all(len(rows)>=500 for rows in [*groups.values(),*controls.values()]),
                estimator="259ee7b", quantiles=QUANTILES, correction="bonferroni")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--simulation", type=Path, nargs="+", required=True)
    parser.add_argument("--controls", type=Path, nargs="+", default=[])
    parser.add_argument("--available",type=int,required=True)
    args = parser.parse_args()
    print(save(args.output,audit(args.simulation,args.controls,args.available)))


if __name__=="__main__":
    main()
