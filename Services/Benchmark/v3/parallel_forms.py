import numpy as np

from .irt import fit, posterior, quadrature
from .statistics import icc, interval, link


def parallel_forms(rows, roster, settings, retained, runs, seed):
    if not settings or not retained:
        return None
    anchors = settings['anchors']
    model = settings['model']
    calibration = [m['lineage'] for m in roster if m['role']=='calibration']
    held = [m for m in roster if m['role']=='validation']
    families = np.array([m['family'] for m in held])
    groups = [np.flatnonzero(families==f) for f in sorted(set(families))]
    if len(groups)<3 or len(calibration)<3 or len(set(anchors))<3:
        return None
    items = {r['id']:(r['form'],r['work']) for r in rows if r['id'] in retained}
    if (len(items)!=len(retained) or len({v[1] for v in items.values()})!=len(items)
            or any(k not in items or items[k][0]!='reference' for k in anchors)):
        return None
    values = {(r['lineage'],r['id']):r['audit']['success'] for r in rows if r['audit']['success'] in (0,1)}
    estimates, forms = [], []
    for form in ('reference','target'):
        keys = [k for k in retained if items[k][0]==form and k not in anchors]
        if len(keys)<2:
            return None
        matrix = np.array([[values.get((m,k),np.nan) for k in anchors+keys] for m in calibration])
        answers = np.array([[values.get((m['lineage'],k),np.nan) for k in keys] for m in held])
        if (not np.isfinite(answers).all() or not np.isfinite(matrix[:,:len(anchors)]).all()
                or not (matrix==0).any(0).all() or not (matrix==1).any(0).all()):
            return None
        estimates.append(fit(matrix,model,settings['nodes']))
        forms.append(answers)
    if any(not f.converged or f.boundary.any() or f.covariance is None for f in estimates):
        return None
    ref, target = estimates
    k = len(anchors)
    try:
        alignment = link(ref.b[:k],target.b[:k],anchors,model)
    except ValueError:
        return None
    scale, shift = alignment['scale'], alignment['shift']
    parameters = [(ref.b[k:],ref.a[k:]), (target.b[k:]*scale+shift,target.a[k:]/scale)]
    z, lw = quadrature(settings['nodes'])

    def abilities(columns):
        estimates = []
        for answers, (b,a), indices in zip(forms,parameters,columns,strict=True):
            observed = answers[:,indices]
            mass = posterior(observed,np.ones_like(observed),z,lw,b[indices],a[indices])[1]
            estimates.append(mass @ z)
        return np.column_stack(estimates)

    sizes = [form.shape[1] for form in forms]
    point = abilities([np.arange(n) for n in sizes])
    rng = np.random.default_rng(seed)
    draws, differences = [], []
    for _ in range(runs):
        sample = np.concatenate([groups[i] for i in rng.integers(len(groups),size=len(groups))])
        theta = abilities([rng.integers(n,size=n) for n in sizes])[sample]
        draws.append(icc(theta))
        differences.append(float((theta[:,1]-theta[:,0]).mean()))
    return dict(model=model, link=alignment, scored_items=sizes, calibration=len(calibration),
                validation=len(held), families=len(groups), runs=runs, icc=icc(point), ci=interval(draws),
                difference=float((point[:,1]-point[:,0]).mean()), difference_ci=interval(differences))
