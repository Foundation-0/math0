"""Benchmark 1: panel selection from 500 assays, 6 discovery hospitals, 4 unseen hospitals."""

import common  # sets thread limits and the import path before numpy

import numpy as np

import cohorts
from clinischur import AssayProblem, design_budget, design_panel, greedy, information
from clinischur import baselines as B
from clinischur.decoding import (MixtureLDA, RidgeLogistic, brier, roc_auc, sensitivity_at_specificity,
                                 threshold_at_specificity)
from clinischur.nuisance import estimate_nuisance, estimate_signal, select_nuisance_estimator

SIZES = (4, 8, 12, 16)
BASELINES = ("univariate_auc", "mrmr_quotient", "mrmr_difference", "l1_logistic", "sparse_lda",
             "d_optimal_unwhitened", "stepwise_lda")
METRICS = ("sens95", "sens98", "auc", "brier", "sens95_site", "locked_spec", "locked_sens", "cost",
           "true_info", "zero_signal", "working_reference", "sentinel", "information_from_references")
SCENARIOS = {
    "no_shift": dict(external_shift=(1.0, 1.0, 1.0, 1.0)),
    "batch_effects_normalised": dict(batch_scale=0.1),
    "no_shared_nuisance": dict(correlated=False),
    "clean_signal_no_sentinels": dict(contaminated_share=0.0, sentinel_communality=0.33),
    "sparse_nuisance": dict(null_nuisance=False),
    "confounded_discovery": dict(case_inflammation=0.5),
    "loading_drift_10pct": dict(loading_drift=0.1),
    "loading_drift_30pct": dict(loading_drift=0.3),
    "loading_drift_70pct": dict(loading_drift=0.7),
    "no_calibration_samples": dict(calibration_per_hospital=0),
    "tiny_study": dict(calibration_per_hospital=0, cases_per_hospital=15, controls_per_hospital=15),
}


def evaluate(panel, train, ext, decoder=MixtureLDA):
    """Fit on discovery data, score the unseen hospitals."""
    A = list(panel)
    model = decoder().fit(train["X"][:, A], train["subtype"])
    lock = threshold_at_specificity(model.score(train["X"][train["subtype"] == 0][:, A]), 0.95)
    s = [model.score(e["X"][:, A]) for e in ext]
    y = [e["subtype"] > 0 for e in ext]
    S, Y = np.concatenate(s), np.concatenate(y)
    return {
        "sens95": sensitivity_at_specificity(S, Y, 0.95),
        "sens98": sensitivity_at_specificity(S, Y, 0.98),
        "auc": roc_auc(S, Y),
        "brier": brier(S, Y, Y.mean()),
        "sens95_site": float(np.mean([sensitivity_at_specificity(a, b, 0.95) for a, b in zip(s, y)])),
        "locked_spec": float(np.mean(S[~Y] <= lock)),
        "locked_sens": float(np.mean(S[Y] > lock)),
    }


def references(panel, truth, world):
    """Selected assays with zero true signal, split by whether they really cancel nuisance.

    A zero-signal assay counts as a working reference when removing it costs at least 1% of the
    panel's true information under the known covariance.
    """
    panel = list(panel)
    full = information(truth, panel)
    zero = [i for i in panel if world["kind"][i] != 1]
    work = [i for i in zero if information(truth, [j for j in panel if j != i]) < 0.99 * full]
    return {"zero_signal": len(zero), "working_reference": len(work),
            "sentinel": int(sum(world["kind"][i] == 2 for i in panel)),
            "information_from_references": 1 - information(truth, [j for j in panel if j not in work]) / full}


def reference_pairs(panel, truth, world, univariate_order):
    """For each working reference: the panel assay it cleans most, and by how much.

    The factor is Var(y_j) / Var(y_j | y_reference), the gain in single-assay signal precision.
    """
    full, S = information(truth, panel), truth.Sigma_N
    rank = {a: r + 1 for r, a in enumerate(univariate_order)}
    out = []
    for i in panel:
        rest = [j for j in panel if j != i]
        if world["kind"][i] == 1 or information(truth, rest) >= 0.99 * full:
            continue
        partners = [j for j in rest if world["kind"][j] == 1]
        gain = [1 / (1 - S[i, j] ** 2 / (S[i, i] * S[j, j])) for j in partners]
        best = int(np.argmax(gain))
        out.append({"reference": i, "signal": partners[best], "precision_gain": float(gain[best]),
                    "univariate_rank": rank[i], "sentinel": bool(world["kind"][i] == 2)})
    return out


def replicate(job):
    seed, changes, sizes, extras = job
    cfg = cohorts.variant(**changes)
    rng = np.random.default_rng([20261225, seed])
    world = cohorts.make_world(rng, cfg)
    train = cohorts.discovery(rng, world, cfg)
    ext = cohorts.external(rng, world, cfg)
    X, sub, y = train["X"], train["subtype"], train["subtype"] > 0
    healthy, study = ~y, ~train["calibration"]
    cost, kmax = world["cost"], max(sizes)

    # Everything a developer could know: healthy samples for the nuisance, plate contrasts for the signal.
    method, _ = select_nuisance_estimator(X[healthy], train["hospital"][healthy])
    Sigma, _ = estimate_nuisance(X[healthy], method)
    H, raw, _ = estimate_signal(X[study], sub[study], train["plate"][study])
    prior = np.diag([np.mean(sub[y] == t) for t in (1, 2, 3)])
    problem = AssayProblem(H, Sigma, prior, cost)
    # Simulation truth: used for the known-covariance bound and for labelling references afterwards.
    truth = AssayProblem(world["H"], cohorts.true_nuisance(world, cfg), world["sigma_S"], cost)

    order = B.univariate_auc(X, y, cfg.p)
    l1, lda = B.l1_path(X, y, sizes, "logistic"), B.l1_path(X, y, sizes, "squared")
    mq, md = B.mrmr(X, y, kmax), B.mrmr(X, y, kmax, "difference")
    dopt, step = B.d_optimal_unwhitened(H, Sigma, prior, kmax), B.stepwise_lda(X, y, kmax)
    out = {"seed": seed, "estimator": method, "sizes": {}}
    for k in sizes:
        panels = {"clinischur": design_panel(problem, k).panel, "univariate_auc": order[:k],
                  "mrmr_quotient": mq[:k], "mrmr_difference": md[:k], "l1_logistic": l1[k],
                  "sparse_lda": lda[k], "d_optimal_unwhitened": dopt[:k], "stepwise_lda": step[:k],
                  "known_covariance_bound": design_panel(truth, k).panel}
        if extras:
            panels["ablation_one_step_greedy"] = greedy(problem, k, pairs=False).panel
            sample_cov, _ = estimate_nuisance(X[healthy], "sample")
            sample_cov += 1e-6 * np.diag(np.diag(sample_cov))
            panels["ablation_unshrunk"] = design_panel(AssayProblem(raw, sample_cov, prior), k).panel
        row = {}
        for name, panel in panels.items():
            row[name] = dict(evaluate(panel, train, ext), cost=float(cost[panel].sum()),
                             true_info=information(truth, panel), **references(panel, truth, world))
            if extras:
                row[name]["sens95_logistic"] = evaluate(panel, train, ext, RidgeLogistic)["sens95"]
        out["sizes"][k] = row
        if k == kmax:
            out["pairs"] = reference_pairs(panels["clinischur"], truth, world, order)
    if extras:
        # Equal money: everyone may spend what the L1 panel of 8 assays costs, on at most 16 assays.
        money = float(cost[l1[8]].sum())
        d = np.abs(X[y].mean(axis=0) - X[~y].mean(axis=0)) / X.std(axis=0)
        spend, left = [], money
        for i in np.argsort(-d / cost, kind="stable"):
            if cost[i] <= left and len(spend) < kmax:
                spend.append(int(i))
                left -= cost[i]
        E = X - np.where(y[:, None], X[y].mean(axis=0), X[~y].mean(axis=0))
        pooled = AssayProblem(X[y].mean(axis=0) - X[~y].mean(axis=0), E.T @ E / (len(y) - 2), None, cost)
        arms = {"clinischur_budget": design_budget(problem, money, k_max=kmax).panel,
                "univariate_per_dollar": spend,
                "stepwise_lda_per_dollar": greedy(pooled, kmax, money, per_cost=True, pairs=False).panel,
                "l1_logistic_8": l1[8]}
        out["budget"] = {n: dict(evaluate(a, train, ext), cost=float(cost[a].sum()), size=len(a))
                         for n, a in arms.items()}
    return out


def summarise(rows, sizes):
    out = {}
    for k in sizes:
        cell = {}
        for name in rows[0]["sizes"][k]:
            keys = rows[0]["sizes"][k][name]
            cell[name] = {q: common.mean_se([r["sizes"][k][name][q] for r in rows]) for q in keys}
        for name in BASELINES:
            cell[name]["clinischur_minus_this"] = {
                q: common.paired([r["sizes"][k]["clinischur"][q] for r in rows],
                                 [r["sizes"][k][name][q] for r in rows]) for q in ("sens95", "sens98", "auc")}
        out[k] = cell
    return out


def run(workers, replicates=40, scenario_replicates=12):
    rows = common.pmap(replicate, [(s, {}, SIZES, True) for s in range(replicates)], workers)
    pairs = [q for r in rows for q in r["pairs"]]
    out = {
        "replicates": replicates,
        "primary": summarise(rows, SIZES),
        "budget": {n: {q: common.mean_se([r["budget"][n][q] for r in rows]) for q in rows[0]["budget"][n]}
                   for n in rows[0]["budget"]},
        "estimator_chosen": {m: sum(r["estimator"] == m for r in rows)
                             for m in ("lw_identity", "lw_diagonal", "factor")},
        "reference_pairs_k16": {
            "panels_with_a_working_reference": sum(bool(r["pairs"]) for r in rows),
            "count": len(pairs),
            "median_univariate_rank_of_500": float(np.median([q["univariate_rank"] for q in pairs])),
            "best_univariate_rank": min(q["univariate_rank"] for q in pairs),
            "median_precision_gain": float(np.median([q["precision_gain"] for q in pairs])),
            "max_precision_gain": max(q["precision_gain"] for q in pairs),
            "example_seed_0": rows[0]["pairs"]},
    }
    sizes = (8, 16)
    jobs = [(s, SCENARIOS[n], sizes, False) for n in SCENARIOS for s in range(scenario_replicates)]
    res = common.pmap(replicate, jobs, workers)
    out["scenario_replicates"] = scenario_replicates
    out["scenarios"] = {}
    for i, name in enumerate(SCENARIOS):
        part = res[i * scenario_replicates:(i + 1) * scenario_replicates]
        out["scenarios"][name] = summarise(part, sizes)
        out["scenarios"][name]["estimator_chosen"] = {
            m: sum(r["estimator"] == m for r in part) for m in ("lw_identity", "lw_diagonal", "factor")}
    return out
