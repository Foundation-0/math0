"""Benchmark 2: choosing the next sepsis test one at a time, against static alternatives.

Thirty assays, four patient states and three shared nuisance factors. Costs, turnaround times and
effect sizes are illustrative assumptions, not reference values.
"""

import common  # sets thread limits and the import path before numpy

import time

import numpy as np

from clinischur import AssayProblem, TriageEngine, TriageModel, greedy, rollout
from clinischur.nuisance import ledoit_wolf
from clinischur.triage import stop

STATES = ("no_inflammation", "sterile_inflammation", "bacterial_sepsis", "viral_sepsis")
PRIOR = np.array([0.35, 0.25, 0.25, 0.15])
TARGET = np.array([False, False, True, True])
# name, dollars, minutes, state means (4), loadings on inflammation / perfusion / handling, noise SD
ASSAYS = [
    ("white_cells", 5, 5, 0, .8, 1.1, .2, .8, .1, .1, .6),
    ("lactate", 5, 2, 0, .5, .9, .4, .3, .8, .1, .5),
    ("temperature", 5, 2, 0, .5, .9, .9, .7, 0, 0, .6),
    ("creatinine", 6, 10, 0, .3, .5, .2, .1, .8, 0, .5),
    ("band_neutrophils", 8, 12, 0, .6, 1.1, -.1, .7, .1, .1, .6),
    ("lymphocyte_ratio", 8, 12, 0, .4, .7, 1.0, .6, .1, .1, .6),
    ("c_reactive_protein", 12, 15, 0, .9, 1.0, .9, .95, .1, .05, .25),
    ("sedimentation_rate", 10, 45, 0, .6, .6, .5, .7, .1, 0, .6),
    ("ferritin", 20, 40, 0, .7, .8, 1.0, .8, .1, .1, .4),
    ("fibrinogen", 18, 30, 0, .6, .6, .4, .7, 0, .2, .5),
    ("d_dimer", 25, 30, 0, .6, .8, .7, .6, .3, .1, .6),
    ("platelets", 5, 5, 0, -.2, -.6, -.5, -.2, -.3, .2, .8),
    ("bilirubin", 8, 15, 0, .2, .4, .1, .1, .5, .2, .8),
    ("albumin", 7, 15, 0, -.5, -.6, -.4, -.6, -.2, 0, .6),
    ("bicarbonate", 6, 5, 0, -.3, -.6, -.3, -.1, -.8, 0, .5),
    ("base_excess", 6, 4, 0, -.3, -.5, -.3, -.1, -.85, 0, .4),
    ("prothrombin_ratio", 10, 15, 0, .2, .5, .2, .2, .4, .1, .8),
    ("haemolysis_index", 5, 3, 0, 0, 0, 0, 0, 0, .95, .3),
    ("potassium", 5, 3, 0, .1, .1, 0, 0, .3, .8, .5),
    ("troponin", 30, 20, 0, .4, .3, .3, .2, .6, .1, .7),
    ("natriuretic_peptide", 45, 25, 0, .4, .4, .3, .1, .6, 0, .7),
    ("gram_stain", 60, 90, 0, 0, 1.2, 0, 0, 0, .1, .95),
    ("interleukin_6", 90, 35, 0, 1.0, 1.6, 1.1, .9, .1, .1, .4),
    ("mxa_protein", 95, 15, 0, .1, .1, 2.0, .2, 0, 0, .7),
    ("cd64_index", 110, 40, 0, .3, 1.6, .8, .4, 0, 0, .6),
    ("presepsin", 150, 20, 0, .4, 1.6, .5, .5, .3, 0, .6),
    ("viral_pcr", 160, 45, 0, 0, 0, 2.8, 0, 0, .1, .9),
    ("procalcitonin", 180, 25, 0, .5, 2.0, .4, .5, .2, 0, .5),
    ("host_response_rna", 300, 60, 0, .4, 2.3, 2.2, .4, .1, .1, .6),
    ("bacterial_pcr", 350, 75, 0, 0, 2.8, 0, 0, 0, .1, .9),
]
NAMES = [a[0] for a in ASSAYS]
COST = np.array([a[1] for a in ASSAYS], dtype=float)
MINUTES = np.array([a[2] for a in ASSAYS], dtype=float)
BASELINE = [0, 1, 2, 3]
MINUTE_VALUE = 2.0
MISS_TARGET, FALSE_ALARM_TARGET = 0.02, 0.05
TIERS = (12.0, 60.0, np.inf)            # dollar limits of the escalation tiers
POLICIES = ("static_full_panel", "static_schur_bundle", "cheap_first_one_by_one",
            "cheap_first_tiers", "unwhitened_greedy", "unwhitened_choice_only",
            "fixed_schur_order", "clinischur_adaptive", "clinischur_dollars_only",
            "clinischur_minutes_only", "known_parameters_bound")


def make_world(rng):
    table = np.array([a[3:] for a in ASSAYS], dtype=float)
    means = table[:, :4].T * rng.normal(1.0, 0.15, size=(4, len(ASSAYS)))
    load = table[:, 4:7] * rng.normal(1.0, 0.15, size=(len(ASSAYS), 3))
    return {"means": means, "load": load, "noise": table[:, 7]}


def sample(rng, world, n, inflammation=1.0):
    state = rng.choice(4, size=n, p=PRIOR)
    f = rng.standard_normal((n, 3)) * np.sqrt([inflammation, 1.0, 1.0])
    X = world["means"][state] + f @ world["load"].T + rng.standard_normal((n, len(ASSAYS))) * world["noise"]
    return X, state


def fit(X, state):
    """Triage model from a historical cohort with adjudicated states."""
    means = np.array([X[state == s].mean(axis=0) for s in range(4)])
    E = X - means[state]
    sd = np.sqrt((E * E).sum(axis=0) / (len(X) - 4))
    S, _ = ledoit_wolf(E / sd)
    return TriageModel(np.bincount(state, minlength=4) / len(state), means, S * np.outer(sd, sd),
                       TARGET, COST, MINUTES)


def fixed_order(model):
    """One order for everybody: greedy confounder-whitened gain per price from the baseline panel."""
    centred = (model.means - model.prior @ model.means).T
    contrast = TARGET / model.prior[TARGET].sum() - ~TARGET / model.prior[~TARGET].sum()
    H = centred @ (model.prior * contrast)
    problem = AssayProblem(H, model.Sigma, [[0.24]], COST + MINUTE_VALUE * MINUTES)
    order = greedy(problem, len(COST), per_cost=True, pairs=False, start=BASELINE).panel
    return order + [i for i in range(len(COST)) if i not in order]


def paths(policy, model, truth, X):
    if policy == "static_full_panel":
        full = rollout(model, X, range(len(COST)))
        full["minutes"][:] = MINUTES.max()
        full["extra_assays"] = np.array([len(COST) - len(BASELINE)])
        return full
    cheap = [int(i) for i in np.argsort(COST, kind="stable") if i not in BASELINE]
    if policy == "cheap_first_one_by_one":
        return rollout(model, X, BASELINE, order=cheap)
    if policy == "cheap_first_tiers":
        # Each tier is ordered at once, so it takes as long as its slowest assay.
        full, cols, clock = rollout(model, X, BASELINE, order=cheap, settle=(0.0, 1.0)), [0], [MINUTES[BASELINE].max()]
        for low, high in zip((0.0,) + TIERS, TIERS):
            tier = [i for i in cheap if low < COST[i] <= high]
            cols.append(cols[-1] + len(tier))
            clock.append(clock[-1] + MINUTES[tier].max())
        return {"prob": full["prob"][:, cols], "dollars": full["dollars"][:, cols],
                "minutes": np.tile(clock, (len(X), 1)), "settle": full["settle"],
                "extra_assays": np.array(cols)}
    if policy == "static_schur_bundle":
        # Column k: baseline plus the first k assays of the fixed order, all drawn together.
        order = fixed_order(model)
        full = rollout(model, X, BASELINE, order=order, settle=(0.0, 1.0))
        full["minutes"][:] = np.maximum.accumulate(MINUTES[order])[len(BASELINE) - 1:]
        return full
    if policy == "fixed_schur_order":
        return rollout(model, X, BASELINE, order=fixed_order(model))
    if policy == "unwhitened_greedy":
        return rollout(model.unwhitened(), X, BASELINE, minute_value=MINUTE_VALUE)
    if policy == "unwhitened_choice_only":
        return rollout(model, X, BASELINE, select=model.unwhitened(), minute_value=MINUTE_VALUE)
    if policy == "clinischur_dollars_only":
        return rollout(model, X, BASELINE, minute_value=0.0)
    if policy == "clinischur_minutes_only":
        return rollout(model, X, BASELINE, minute_value=1.0, dollar_value=0.0)
    return rollout(truth if policy == "known_parameters_bound" else model, X, BASELINE,
                   minute_value=MINUTE_VALUE)


def judge(path, state, rule_in, rule_out):
    s, sick = stop(path, rule_in, rule_out), TARGET[state]
    counts = path.get("extra_assays", np.arange(path["prob"].shape[1]))
    return {"dollars_mean": float(s["dollars"].mean()), "minutes_median": float(np.median(s["minutes"])),
            "minutes_mean": float(s["minutes"].mean()), "minutes_p90": float(np.quantile(s["minutes"], 0.9)),
            "accuracy": float(np.mean(s["decision"] == np.where(sick, 1, -1))),
            "miss_rate": float(np.mean(s["decision"][sick] == -1)),
            "false_rule_in": float(np.mean(s["decision"][~sick] == 1)),
            "unresolved": float(np.mean(s["decision"] == 0)), "extra_assays": float(counts[s["steps"]].mean())}


def tune(path, state):
    """Cheapest thresholds that keep misses and false rule-ins within target on validation patients."""
    sick, best = TARGET[state], None
    for hi in 1 - np.geomspace(0.001, 0.3, 20):
        for lo in np.geomspace(0.0005, 0.2, 20):
            s = stop(path, hi, lo)
            if (np.mean(s["decision"][sick] == -1) <= MISS_TARGET
                    and np.mean(s["decision"][~sick] == 1) <= FALSE_ALARM_TARGET):
                price = s["dollars"].mean() + MINUTE_VALUE * s["minutes"].mean()
                key = (price, float(np.mean(s["decision"] == 0)))
                if best is None or key < best[0]:
                    best = (key, float(hi), float(lo))
    return best[1:] if best else (0.999, 0.0005)


def bundle_size(path, state):
    """Smallest static bundle that meets both error targets with at most 2% of patients unresolved."""
    for k in range(path["prob"].shape[1]):
        one = at_column(path, k)
        hi, lo = tune(one, state)
        j = judge(one, state, hi, lo)
        if j["miss_rate"] <= MISS_TARGET and j["false_rule_in"] <= FALSE_ALARM_TARGET and j["unresolved"] <= 0.02:
            break
    return k


def at_column(path, k):
    counts = path.get("extra_assays", np.arange(path["prob"].shape[1]))
    return {q: path[q][:, [k]] for q in ("prob", "dollars", "minutes")} | {
        "settle": path["settle"], "extra_assays": counts[[k]]}


def replicate(seed):
    rng = np.random.default_rng([20261226, seed])
    world = make_world(rng)
    model = fit(*sample(rng, world, 600))
    truth = TriageModel(PRIOR, world["means"], world["load"] @ world["load"].T + np.diag(world["noise"] ** 2),
                        TARGET, COST, MINUTES)
    Xv, sv = sample(rng, world, 800)
    Xt, st = sample(rng, world, 1000)
    Xs, ss = sample(rng, world, 500, inflammation=2.5)
    out = {}
    for policy in POLICIES:
        valid, test, moved = (paths(policy, model, truth, x) for x in (Xv, Xt, Xs))
        if policy == "static_schur_bundle":
            k = bundle_size(valid, sv)
            valid, test, moved = (at_column(q, k) for q in (valid, test, moved))
            out["bundle_size"] = k
        hi, lo = tune(valid, sv)
        out[policy] = {"same_threshold": judge(test, st, 0.95, 0.01), "matched": judge(test, st, hi, lo),
                       "matched_shifted_site": judge(moved, ss, hi, lo),
                       "thresholds": {"rule_in": hi, "rule_out": lo}}
        if policy == "clinischur_adaptive":
            chosen = test["path"][:, 0]
            first = np.bincount(chosen[chosen >= 0], minlength=len(COST)) / len(st)
            out["first_choice"] = {NAMES[i]: float(first[i]) for i in np.flatnonzero(first)}
            out["distinct_orders_first_3"] = len({tuple(r) for r in test["path"][:, :3]})
    return out


def run(workers, replicates=10):
    rows = common.pmap(replicate, range(replicates), workers)
    out = {"replicates": replicates, "miss_target": MISS_TARGET, "false_rule_in_target": FALSE_ALARM_TARGET,
           "policies": {}, "savings_matched": {}}
    for p in POLICIES:
        out["policies"][p] = {view: {q: common.mean_se([r[p][view][q] for r in rows]) for q in rows[0][p][view]}
                              for view in rows[0][p]}
    ours = [r["clinischur_adaptive"]["matched"] for r in rows]
    for p in POLICIES:
        if p != "clinischur_adaptive":
            theirs = [r[p]["matched"] for r in rows]
            out["savings_matched"][p] = {
                q: common.paired([t[q] for t in theirs], [o[q] for o in ours])
                for q in ("dollars_mean", "minutes_median", "minutes_mean")}
    choices = {}
    for r in rows:
        for name, share in r["first_choice"].items():
            choices[name] = choices.get(name, 0.0) + share / replicates
    out["bundle_size"] = common.mean_se([r["bundle_size"] for r in rows])
    out["first_choice_share"] = choices
    out["distinct_orders_first_3"] = common.mean_se([r["distinct_orders_first_3"] for r in rows])
    return out


def latency(repeats=400):
    """Median and 99th-percentile milliseconds for one update plus one recommendation."""
    rng = np.random.default_rng([20261226, 999])
    world = make_world(rng)
    model = fit(*sample(rng, world, 600))
    X, _ = sample(rng, world, repeats)
    ms = []
    for x in X:
        engine = TriageEngine(model, MINUTE_VALUE)
        for i in BASELINE[:-1]:
            engine.observe(i, x[i])
        t = time.perf_counter()
        engine.observe(BASELINE[-1], x[BASELINE[-1]])
        engine.recommend()
        ms.append(1e3 * (time.perf_counter() - t))
    return {"median_ms": float(np.median(ms)), "p99_ms": float(np.quantile(ms, 0.99))}
