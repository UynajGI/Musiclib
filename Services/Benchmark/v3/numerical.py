import argparse
from pathlib import Path

import numpy as np

from ..benchmark import digest
from .irt import binary, fit, objective, quadrature
from .pilot import save
from .simulate import generate

TOLERANCE = dict(mean_nll=1e-6, mean_gradient=1e-6, covariance=1e-4, eap=1e-4,
                 posterior_sd=1e-4, propagated_se=1e-4)
STEP = .001
GRID = np.linspace(-10, 10, 801)


def integrate(patterns, counts, params):
    p = patterns.shape[1]
    slopes = np.exp(params[p:]) if len(params) > p else np.ones(p)
    probabilities = 1/(1+np.exp((params[:p]-GRID[:, None])*slopes))
    density = np.exp(-GRID**2/2)/np.sqrt(2*np.pi)
    weights = np.broadcast_to(density, (len(patterns),len(GRID))).copy()
    for j, prob in enumerate(probabilities.T):
        weights[patterns[:, j] == 1] *= prob
        weights[patterns[:, j] == 0] *= 1-prob
    masses = weights.sum(1)
    mean_nll = -np.average(np.log(masses*(GRID[1]-GRID[0])), weights=counts)
    means = weights @ GRID / masses
    sd = np.sqrt(weights @ (GRID**2) / masses - means**2)
    return mean_nll, means, sd


def reference(patterns, counts, params):
    def integral(u):
        return integrate(patterns, counts, u)
    value, theta, fixed = integral(params)
    directions = STEP*np.eye(len(params))
    information = np.empty_like(directions)
    gradient = np.empty_like(params)
    jacobian = np.empty((len(theta),len(params)))
    for j, d in enumerate(directions):
        plus, high, _ = integral(params+d)
        minus, low, _ = integral(params-d)
        gradient[j] = (plus-minus)/(2*STEP)
        jacobian[:,j] = (high-low)/(2*STEP)
        information[j,j] = (plus+minus-2*value)/STEP**2
        for k, e in enumerate(directions[:j]):
            diff = integral(params+d+e)[0]-integral(params+d-e)[0]-integral(params-d+e)[0]+integral(params-d-e)[0]
            information[j,k] = information[k,j] = diff/(4*STEP**2)
    covariance = np.linalg.solve(information*counts.sum(), np.eye(len(params)))
    se = np.sqrt(fixed**2 + ((jacobian @ covariance)*jacobian).sum(1))
    return dict(mean_nll=value, mean_gradient=gradient, covariance=covariance,
                eap=theta, posterior_sd=fixed, propagated_se=se)


def compare(model, scenario):
    y, _, _, _ = generate(91, 2500, 5, model, scenario)
    patterns, counts = np.unique(np.where(np.isnan(y), -1, y), axis=0, return_counts=True)
    mask = (patterns != -1).any(1)
    y = y[np.isfinite(y).any(1)]
    patterns, counts = patterns[mask], counts[mask]
    est = fit(y, model, 61)
    result = dict(model=model, scenario=scenario, rows=len(y), distinct=len(patterns),
                  matrix=digest(np.where(np.isnan(y), -1, y).tolist()), converged=est.converged,
                  boundary=est.boundary.tolist(), passed=False)
    if not est.converged or est.covariance is None or est.boundary.any():
        result["reason"] = "unstable fit"
        return result
    params = np.r_[est.b, np.log(est.a)] if model == "2pl" else est.b
    try:
        with np.errstate(invalid="raise", divide="raise", over="raise"):
            expected = reference(patterns, counts, params)
    except (np.linalg.LinAlgError, FloatingPointError) as error:
        result["reason"] = "reference calculation failed: " + str(error)
        return result
    value, gradient = objective(params, *binary(y), *quadrature(est.nodes), est.penalty)
    theta, fixed, total = est.ability(np.where(patterns == -1, np.nan, patterns))
    actual = dict(mean_nll=value/len(y), mean_gradient=gradient/len(y), covariance=est.covariance,
                  eap=theta, posterior_sd=fixed, propagated_se=total)
    errors = {key: float(np.max(np.abs(actual[key]-expected[key]))) for key in TOLERANCE}
    if not np.isfinite(list(errors.values())).all():
        result["reason"] = "nonfinite comparison"
        return result
    result.update(parameters=params.tolist(), max_abs_error=errors,
                  passed=all(errors[k] <= limit for k,limit in TOLERANCE.items()))
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    cases = [compare(m,s) for m in ("rasch", "2pl") for s in ("normal", "missing")]
    report = dict(schema="musiclib.benchmark.v3.numerical", seed=91, models=2500, items=5, nodes=61,
                  integration=[-10,10,len(GRID)], difference_step=STEP, tolerance=TOLERANCE,
                  cases=cases, passed=all(c["passed"] for c in cases))
    print(save(args.output, report))
    if not report["passed"]:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
