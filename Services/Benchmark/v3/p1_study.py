import argparse
import json
from collections import Counter
from pathlib import Path

import numpy as np

from ..benchmark import digest
from .bank_plan import registration
from .p1_design import grid
from .p1_prediction import run as predict
from .p1_stability import split_calibration
from .pilot import save
from .rebuild import checked
from .registry import REGISTRY
from .statistics import crossed, icc, power


INPUTS_SHA = 'dde038a5e736c927529c9e08bb4dd8632ec930aa92a5d7375acd30c062d078a4'


def cohort(root, inputs):
    ledger = json.loads(checked(inputs, INPUTS_SHA))

    def load(name):
        return json.loads(checked(root/'private'/name, ledger['private/'+name]))

    manifest = load('manifest.json')
    binding = digest(manifest)
    roster, items = manifest['roster'], manifest['records']
    ids = [item['id'] for item in items]
    if len(set(ids)) != len(items) or len({m['lineage'] for m in roster}) != len(roster):
        raise ValueError('duplicate historical item or lineage')
    for field in ('work', 'parent'):
        if len({item[field] for item in items}) != len(items):
            raise ValueError('dependent sources')
    y = []
    for model in roster:
        row = load(digest(model)+'.json')
        audit = row['audit']
        if row['binding'] != binding or set(audit) != set(ids) or model['assigned'] != ids:
            raise ValueError('historical receipt does not match assignment')
        if any(audit[t['id']]['split'] != t['split'] for t in items):
            raise ValueError('form mismatch')
        y.append([audit[i]['success'] for i in ids])
    if not np.isin(y, [0, 1]).all():
        raise ValueError('incomplete historical observations')
    return np.asarray(y, dtype=np.int8), roster, items


def historical(y, families, sources, forms, draws):
    scores = np.column_stack([y[:, np.asarray(forms) == form].mean(1) for form in ('reference', 'target')])
    return dict(observed=int(y.size), successes=int(y.sum()), family_sizes=dict(Counter(families)),
                raw_icc=icc(scores), rates=crossed(y.ravel(), np.repeat(families, len(sources)),
                np.tile(sources, len(families)), draws, 214, np.tile(forms, len(families))))


def study(root, inputs, seed):
    y, roster, items = cohort(root, inputs)
    families = [m['family'] for m in roster]
    held = sorted({m['family'] for m in roster if m['role'] == 'validation'})
    sources = [r['work'] for r in items]
    forms = [r['split'] for r in items]
    strata = [r['kind']+':'+r['level'] for r in items]
    if not held or any((m['family'] in held) != (m['role'] == 'validation') for m in roster):
        raise ValueError('invalid historical family partition')
    cal = np.array([m['role'] == 'calibration' for m in roster])
    minimum = registration()['minimum']
    sizes = [60, 120, minimum['per_form'], minimum['per_form_all_scales'], 1500]
    draws = REGISTRY['resamples']
    observed = historical(y, families, sources, forms, draws)
    plans = {}
    for i, (name, mask) in enumerate((('calibration', cal), ('historical_all', np.ones(len(y), bool)))):
        plans[name] = grid(y[mask], np.asarray(families)[mask], sources, forms, strata, sizes=sizes,
                           family_counts=[3, 7, 12, 24, 36, 48, 64], lineage_counts=[1, 10, 30],
                           draws=draws, seed=seed+1000*i)
    risks = [power(n, m, comparisons, draws, seed+2000+i, discordance)
             for i, (n, m, comparisons, discordance) in enumerate(
                 (n, m, c, d) for n in sizes for m in (60, 300, 600, 2400) for c in (1, 3) for d in (.15, .30))]
    return dict(schema='musiclib.benchmark.p1.planning.1', formal=False, inputs_sha256=INPUTS_SHA,
                history=observed, heldout=held, matrix_digest=digest(y.tolist()), seed=seed,
                prediction=predict(y, families, sources, forms, held, draws, seed+3000),
                stability=split_calibration(y[cal], np.asarray(families)[cal], forms, count=10, seed=seed+4000),
                estimand='equal families and strata, lineage within family; raw rates, no anchor link',
                strata=sorted(set(strata)), designs=plans, approximate_unmatched_dif_and_paired_power=risks)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('cohort', type=Path)
    parser.add_argument('inputs', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--seed', type=int, default=63000000)
    args = parser.parse_args()
    result = study(args.cohort, args.inputs, args.seed)
    print(save(args.output, result))


if __name__ == '__main__':
    main()
