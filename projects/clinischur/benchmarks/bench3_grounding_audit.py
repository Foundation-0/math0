"""Benchmark 3: what re-scoring the same data can and cannot do.

All tables are rational, so every identity and every Bayes error below is exact.
"""

import common  # sets thread limits and the import path before numpy

from fractions import Fraction as F
from math import log

import numpy as np

import bench1_liquid_biopsy as b1
import cohorts
from clinischur import audit, rank_followups
from clinischur.grounding_audit import (as_table, bayes_risk, marginal, mutual_information, permutation_test,
                                        prefix_audit)

# Three disease states, a hidden nuisance level N, and a six-level intake score Y that both shift.
PREVALENCE = {"healthy": F(70, 100), "indolent": F(18, 100), "aggressive": F(12, 100)}
NUISANCE = {0: F(1, 2), 1: F(1, 2)}
INTAKE = {                                       # p(Y = 0..5 | X, N) in fiftieths
    ("healthy", 0): (24, 14, 7, 3, 1, 1), ("healthy", 1): (4, 9, 15, 12, 7, 3),
    ("indolent", 0): (8, 12, 14, 9, 5, 2), ("indolent", 1): (2, 4, 8, 13, 13, 10),
    ("aggressive", 0): (3, 6, 11, 14, 10, 6), ("aggressive", 1): (1, 2, 4, 8, 14, 21),
}
FOLLOWUP = {"healthy": (16, 3, 1), "indolent": (5, 12, 3), "aggressive": (1, 4, 15)}      # twentieths
COST = {"repeat_of_intake": 15, "nuisance_reference": 12, "correlated_marker": 40, "orthogonal_assay": 120}


def intake():
    """p(x, n, y)."""
    return {(x, n, y): px * pn * F(c, 50) for x, px in PREVALENCE.items() for n, pn in NUISANCE.items()
            for y, c in enumerate(INTAKE[x, n])}


def followup_tables():
    """Joint tables over (X, Y, E) for four candidate follow-up assays."""
    out = {name: {} for name in COST}

    def put(name, key, q):
        out[name][key] = out[name].get(key, F(0)) + q
    for (x, n, y), q in intake().items():
        for e in range(3):
            # Another reading of the intake score itself: depends on Y only.
            put("repeat_of_intake", (x, y, e), q * F((6, 2, 2)[(e - y // 2) % 3], 10))
            put("orthogonal_assay", (x, y, e), q * F(FOLLOWUP[x][e], 20))
        for e in range(2):
            # Reads the nuisance, never the disease.
            put("nuisance_reference", (x, y, e), q * (F(9, 10) if e == n else F(1, 10)))
            # Weakly disease related and raised by the same nuisance.
            up = F(1, 5) + F(3, 10) * n + (F(1, 5) if x != "healthy" else 0)
            put("correlated_marker", (x, y, e), q * (up if e else 1 - up))
    return out


def with_score(xye, kernel):
    """Append a score with p(z | y, e) = kernel(y, e)[z]."""
    out = {}
    for (x, y, e), q in xye.items():
        for z, r in kernel(y, e).items():
            if r:
                out[x, y, e, z] = out.get((x, y, e, z), F(0)) + q * r
    return out


def partitions(n):
    """Every way to merge levels 0..n-1, as tuples of labels."""
    def grow(prefix, used):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for lab in range(used + 1):
            yield from grow(prefix + [lab], max(used, lab + 1))
    return list(grow([], 0))


def float_residual(table):
    """The identity recomputed in ordinary double precision straight from the joint table."""
    axes = [sorted({k[a] for k in table}) for a in range(4)]
    p = np.zeros([len(a) for a in axes])
    for key, q in table.items():
        p[tuple(axes[a].index(key[a]) for a in range(4))] = float(q)

    def h(*keep):
        m = p.sum(axis=tuple(a for a in range(4) if a not in keep)).ravel()
        m = m[m > 0]
        return -float(np.sum(m * np.log(m)))

    def mi(a, b, c=()):
        return h(*a, *c) + h(*b, *c) - h(*a, *b, *c) - (h(*c) if c else 0.0)
    gain = mi((0,), (3,)) - mi((0,), (1,))
    return gain - (mi((0,), (2,), (1,)) - mi((0,), (1, 2), (3,)))


def refineries(rng, xy):
    """Scores built from Y alone, with E absent (a constant)."""
    for lab in partitions(6):
        yield "deterministic", with_score(xy, lambda y, e, lab=lab: {lab[y]: F(1)})
    for depth in (1, 1, 1, 1, 2, 3, 4, 5):
        for _ in range(25):
            K = None
            for _ in range(depth):
                c = rng.integers(0, 9, size=(6, 6)) + np.eye(6, dtype=int)
                step = [[F(int(v), int(row.sum())) for v in row] for row in c]
                K = step if K is None else [[sum(K[i][m] * step[m][j] for m in range(6)) for j in range(6)]
                                            for i in range(6)]
            yield f"random_chain_{depth}", with_score(xy, lambda y, e, K=K: dict(enumerate(K[y])))


def overfitted_recalibration(rng, trials=300, n=250, levels=60):
    """A flexible recalibration judged on its own training patients appears to beat the Bayes floor."""
    centre = np.arange(levels) / (levels - 1)
    dens = np.array([np.exp(-0.5 * ((centre - m) / 0.22) ** 2) for m in (0.35, 0.62)])
    counts = np.round(4000 * dens / dens.sum(axis=1, keepdims=True)).astype(int) + 1
    joint = {(x, y): F(int(counts[x, y]), int(counts[x].sum())) * (F(3, 4), F(1, 4))[x]
             for x in (0, 1) for y in range(levels)}
    floor = bayes_risk(joint, 0, (1,))
    p = np.array([[float(joint[x, y]) for y in range(levels)] for x in (0, 1)])
    apparent, actual = [], []
    for _ in range(trials):
        c = rng.multinomial(n, p.ravel() / p.sum()).reshape(2, levels)
        call = c[1] > c[0]
        apparent.append(1 - c[call.astype(int), np.arange(levels)].sum() / n)
        actual.append(1 - p[call.astype(int), np.arange(levels)].sum())
    return {"bayes_floor": str(floor), "bayes_floor_float": float(floor), "patients": n, "levels": levels,
            "apparent_error_in_sample": common.mean_se(apparent), "true_error": common.mean_se(actual),
            "share_of_trials_apparently_below_floor": float(np.mean(np.array(apparent) < float(floor))),
            "share_of_trials_truly_below_floor": float(np.mean(np.array(actual) < float(floor) - 1e-12))}


def cohort_table(seed=0):
    """A contaminated signal assay (Y), its reference assay (E) and disease, at the unseen hospitals."""
    cfg = cohorts.Config()
    rng = np.random.default_rng([20261225, seed])
    world = cohorts.make_world(rng, cfg)
    train = cohorts.discovery(rng, world, cfg)
    ext = cohorts.external(rng, world, cfg)
    row = b1.replicate((seed, {}, (16,), False))
    pair = max(row["pairs"], key=lambda q: q["precision_gain"])
    r, s = pair["reference"], pair["signal"]
    X, y = np.vstack([e["X"] for e in ext]), np.concatenate([e["subtype"] > 0 for e in ext]).astype(int)
    ys = np.digitize(X[:, s], np.quantile(train["X"][:, s], np.arange(1, 6) / 6))
    es = np.digitize(X[:, r], np.quantile(train["X"][:, r], np.arange(1, 4) / 4))
    counts = np.zeros((2, 6, 4), dtype=int)
    np.add.at(counts, (y, ys, es), 1)
    return counts, pair


def run(workers=1):
    rng = np.random.default_rng(20261227)
    tables = followup_tables()
    ranking = rank_followups(tables, COST)
    for row in ranking:
        row["bayes_error_float"] = float(row["bayes_error"])
        row["bayes_error"] = str(row["bayes_error"])
    xye = tables["orthogonal_assay"]
    xy = {(x, y, 0): q for (x, y), q in marginal(xye, (0, 1)).items()}

    # 1. Refineries: Y only.
    worst, worst_gain, best_error, exact, n, kinds = 0.0, -np.inf, F(1), 0, 0, {}
    ceiling = None
    for kind, t in refineries(rng, xy):
        rep = audit(t)
        ceiling = rep
        ok = rep.identity_exact and rep.markov and rep.gain.sign() <= 0 and rep.bayes_error["Z"] >= rep.bayes_error["Y"]
        exact += ok
        n += 1
        worst = max(worst, abs(float_residual(t)))
        worst_gain = max(worst_gain, float(rep.gain))
        best_error = min(best_error, rep.bayes_error["Z"])
        kinds[kind] = kinds.get(kind, 0) + 1
    refinery = {"scores_tested": n, "by_kind": kinds, "passing_every_exact_check": exact,
                "largest_information_gain": worst_gain, "best_bayes_error": str(best_error),
                "bayes_error_of_Y": str(ceiling.bayes_error["Y"]),
                "bayes_error_of_Y_float": float(ceiling.bayes_error["Y"]),
                "I(X;Y)": float(ceiling.baseline_information)}

    # 2. One grounded follow-up, read out by scores of different quality, and one leaking score.
    post = {}
    for (x, y, e), q in xye.items():
        post.setdefault((y, e), {})[x] = q
    call = {ye: max(sorted(d), key=lambda x: d[x]) for ye, d in post.items()}

    def sick(ye):
        d = post[ye]
        return 1 - d["healthy"] / sum(d.values())
    scores = {
        "full_posterior": lambda y, e: {(y, e): F(1)},
        "four_level_risk": lambda y, e: {sum(sick((y, e)) > c for c in (F(1, 10), F(3, 10), F(7, 10))): F(1)},
        "best_single_call": lambda y, e: {call[y, e]: F(1)},
        "ignores_follow_up": lambda y, e: {y: F(1)},
    }
    grounded = {}
    for name, kernel in scores.items():
        t = with_score(xye, kernel)
        grounded[name] = audit(t).summary()
        worst = max(worst, abs(float_residual(t)))
    leak = {}
    for (x, y, e), q in xye.items():
        for z, r in (("flag", F(1, 5) if x != "healthy" else F(0)), (call[y, e], F(4, 5) if x != "healthy" else F(1))):
            if q * r:
                leak[x, y, e, z] = leak.get((x, y, e, z), F(0)) + q * r

    # 3. An earlier stage left out of the record: S, then X xor S, then S again.
    q = F(1, 4)
    prefix = prefix_audit({(x, s, x ^ s, s): q for x in (0, 1) for s in (0, 1)})
    omitted = audit({(x, x ^ s, 0, x): q for x in (0, 1) for s in (0, 1)})

    # 4. New information need not lower the error.
    same = {(x, 0, e): F(c, 100) for (x, e), c in {(0, 0): 60, (0, 1): 20, (1, 0): 5, (1, 1): 15}.items()}
    same_report = audit(with_score(same, lambda y, e: {e: F(1)}))

    # 5. Counts from the simulated unseen hospitals.
    counts, pair = cohort_table()
    alone = permutation_test(counts.sum(axis=1)[:, None, :], np.random.default_rng(1), 499)
    cond = permutation_test(counts, np.random.default_rng(2), 499)
    t = as_table(counts, 3)
    emp = audit(with_score(t, lambda y, e: {(y, e): F(1)}))
    return {
        "max_float_residual": f"{worst:.2e}",
        "follow_up_ranking": ranking,
        "refinery": refinery,
        "grounded": grounded,
        "leaking_score": audit(leak).summary(),
        "omitted_stage": {"apparent": float(prefix["apparent"]), "actual": float(prefix["actual"]),
                          "leak": prefix["leak"], "log2": log(2), "score_flags": omitted.flags},
        "informative_same_error": same_report.summary(),
        "overfitted_recalibration": overfitted_recalibration(np.random.default_rng(20261228)),
        "cohort": {"patients": int(counts.sum()), "pair": pair,
                   "reference_alone": {"plug_in": alone[0], "null_mean": alone[1], "p": alone[2]},
                   "reference_given_signal_assay": {"plug_in": cond[0], "null_mean": cond[1], "p": cond[2]},
                   "I(X;Y)": float(mutual_information(t, (0,), (1,))), "audit": emp.summary()},
    }
