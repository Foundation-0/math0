"""Independent verification.

    python -I -B tests/verify_all.py [--sums] [section ...]

Reference values are computed here from definitions: exact linear algebra and entropies over the
rationals (``fractions``), brute-force enumeration, and plain loops. No reference calculation calls the
library. Every check raises an ordinary exception on failure, so ``python -O`` runs the same checks.
"""

import ast
import hashlib
import itertools
import math
import os
import random
import sys
from collections import defaultdict
from fractions import Fraction as F

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [ROOT, os.path.join(ROOT, "benchmarks")]
import common  # noqa: E402

import numpy as np  # noqa: E402

import clinischur as cs  # noqa: E402
from clinischur import baselines, decoding, grounding_audit, nuisance, triage  # noqa: E402

COUNTS = defaultdict(int)


class Failed(Exception):
    pass


def check(section, name, ok, detail=""):
    if not bool(ok):
        raise Failed(f"[{section}] {name} {detail}")
    COUNTS[section] += 1


def close(section, name, a, b, tol):
    gap = float(np.max(np.abs(np.asarray(a, dtype=float) - np.asarray(b, dtype=float)))) if np.size(a) else 0.0
    check(section, name, gap <= tol, f"differs by {gap:.3g}")


# ---------------------------------------------------------------- exact linear algebra

def inv(A):
    n = len(A)
    M = [list(map(F, row)) + [F(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c])
        M[c], M[piv] = M[piv], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                M[r] = [a - M[r][c] * b for a, b in zip(M[r], M[c])]
    return [row[n:] for row in M]


def det(A):
    M, d = [list(map(F, row)) for row in A], F(1)
    for c in range(len(M)):
        piv = next((r for r in range(c, len(M)) if M[r][c]), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv], d = M[piv], M[c], -d
        d *= M[c][c]
        for r in range(c + 1, len(M)):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def mul(A, B):
    return [[sum((a * b for a, b in zip(row, col)), F(0)) for col in zip(*B)] for row in A]


def tr(A):
    return [list(col) for col in zip(*A)]


def sub(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def random_problem(rng, p, r, factors=2):
    """Rational H and Sigma_N = diag + U U'; the first assay is a pure reference (h = 0)."""
    H = [[F(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(r)] for _ in range(p)]
    H[0] = [F(0)] * r
    U = [[F(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(factors)] for _ in range(p)]
    S = mul(U, tr(U))
    for i in range(p):
        S[i][i] += F(rng.randint(1, 6), rng.randint(1, 5))
    return H, S


def odds(H, S, A):
    """det(I + H_A' S_AA^-1 H_A), directly."""
    r = len(H[0])
    J = mul(mul(tr([H[i] for i in A]), inv(sub(S, A, A))), [H[i] for i in A]) if A else [[F(0)] * r for _ in range(r)]
    return det([[J[a][b] + int(a == b) for b in range(r)] for a in range(r)])


def to_float(A):
    return np.array([[float(v) for v in row] for row in A])


def exact_schur():
    """Block inverse by Schur complement, and the rank-one gain, against direct inversion over Q."""
    rng = random.Random(1)
    for trial in range(30):
        p, r = rng.randint(4, 7), rng.randint(1, 3)
        H, S = random_problem(rng, p, r)
        A, K, J = [], [], [[F(0)] * r for _ in range(r)]
        for i in rng.sample(range(p), p):
            w = [sum(K[a][b] * S[A[b]][i] for b in range(len(A))) for a in range(len(A))]
            u = S[i][i] - sum(S[i][A[a]] * w[a] for a in range(len(A)))
            g = [H[i][c] - sum(w[a] * H[A[a]][c] for a in range(len(A))) for c in range(r)]
            before = odds(H, S, A)
            M = inv([[J[a][b] + int(a == b) for b in range(r)] for a in range(r)])
            gMg = sum(g[a] * M[a][b] * g[b] for a in range(r) for b in range(r))
            K = [[K[a][b] + w[a] * w[b] / u for b in range(len(A))] + [-w[a] / u] for a in range(len(A))]
            K.append([-v / u for v in w] + [1 / u])
            J = [[J[a][b] + g[a] * g[b] / u for b in range(r)] for a in range(r)]
            A.append(i)
            check("exact_schur", "block inverse", K == inv(sub(S, A, A)))
            check("exact_schur", "rank-one determinant step", odds(H, S, A) == before * (1 + gMg / u))
        for drop in range(len(A)):
            keep = [t for t in range(len(A)) if t != drop]
            down = [[K[a][b] - K[a][drop] * K[drop][b] / K[drop][drop] for b in keep] for a in keep]
            check("exact_schur", "downdate", down == inv(sub(S, [A[t] for t in keep], [A[t] for t in keep])))


def library_against_exact():
    rng = random.Random(2)
    for trial in range(25):
        p, r = rng.randint(4, 7), rng.randint(1, 3)
        H, S = random_problem(rng, p, r)
        pr = cs.AssayProblem(to_float(H), to_float(S))
        A = rng.sample(range(p), rng.randint(0, p - 3))
        ref = [0.5 * math.log(odds(H, S, A + [i]) / odds(H, S, A)) if i not in A else -math.inf for i in range(p)]
        st = cs.SchurState(pr, A)
        free = [i for i in range(p) if i not in A]
        s = "library_vs_exact"
        close(s, "information", cs.information(pr, A), 0.5 * math.log(odds(H, S, A)), 1e-10)
        close(s, "marginal gain", [st.marginal_gain(i) for i in free], [ref[i] for i in free], 1e-10)
        close(s, "all gains", st.gains_all()[free], [ref[i] for i in free], 1e-10)
        pg = st.pair_gains()
        for i, j in itertools.combinations(free, 2):
            close(s, "pair gain", pg[i, j], 0.5 * math.log(odds(H, S, A + [i, j]) / odds(H, S, A)), 1e-9)
        st.add(free[0]).add(free[1]).remove(free[0])
        B = A + [free[1]]
        close(s, "inverse after add, add, remove", st.Kinv, to_float(inv(sub(S, B, B))), 1e-9)
        close(s, "Fisher information after remove", 0.5 * math.log(np.linalg.det(np.eye(r) + st.J)),
              0.5 * math.log(odds(H, S, B)), 1e-9)
    # A non-identity signal prior must act through H Sigma_S H'.
    H, S = random_problem(rng, 5, 2)
    P = [[F(2), F(1, 2)], [F(1, 2), F(1)]]
    A = [0, 2, 4]
    J = mul(mul(tr([H[i] for i in A]), inv(sub(S, A, A))), [H[i] for i in A])
    want = det([[mul(P, J)[a][b] + int(a == b) for b in range(2)] for a in range(2)])
    close("library_vs_exact", "signal prior",
          cs.information(cs.AssayProblem(to_float(H), to_float(S), to_float(P)), A), 0.5 * math.log(want), 1e-10)


def reference_pair():
    """y1 = s + rho M u + e1, y2 = M u + e2: the second assay has no signal and cancels the nuisance."""
    s = "reference_pair"

    def scores(rho, M, noise):
        S = [[rho * rho * M * M + noise, rho * M * M], [rho * M * M, M * M + noise]]
        K = inv(S)
        return 1 / S[0][0], F(0) / S[1][1], K[0][0], S
    alone, ref, both, S = scores(F(1), F(10), F(1, 10))
    check(s, "signal assay alone", alone == F(10, 1001))
    check(s, "reference alone is exactly zero", ref == 0)
    check(s, "pair", both == F(10010, 2001))
    check(s, "gain is 1002001/2001", both / alone == F(1002001, 2001))
    for rho, M, v in itertools.product((F(1, 2), F(1), F(2)), (F(1), F(10), F(50)), (F(1, 10), F(1, 4), F(3))):
        a, _, b, _ = scores(rho, M, v)
        check(s, "closed form", b / a == 1 + rho ** 2 * M ** 4 / (v * (v + M ** 2 * (1 + rho ** 2))))
    pr = cs.AssayProblem([1.0, 0.0], to_float(S))
    st = cs.SchurState(pr)
    check(s, "library: zero gain alone", st.marginal_gain(1) == 0.0)
    st.add(0)
    close(s, "library: gain ratio", math.expm1(2 * cs.information(pr, [0, 1])) / math.expm1(2 * cs.information(pr, [0])),
          1002001 / 2001, 1e-8)
    check(s, "positive gain next to the signal assay (not submodular)", st.marginal_gain(1) > 0.5)
    # Two clean but weak decoys: one-step greedy never finds the pair, pair-aware greedy does.
    big = np.diag([0.0, 0.0, 1.0, 1.0])
    big[:2, :2] = to_float(S)
    decoy = cs.AssayProblem([1.0, 0.0, 0.3, 0.3], big)
    check(s, "one-step greedy misses it", set(cs.greedy(decoy, 2, pairs=False).panel) == {2, 3})
    check(s, "pair step finds it", set(cs.greedy(decoy, 2, pairs=True).panel) == {0, 1})
    check(s, "design_panel finds it", set(cs.design_panel(decoy, 2).panel) == {0, 1})


def float_problem(rng, p, r=1, factors=2, scale=1.5):
    U = rng.normal(size=(p, factors)) * scale
    H = rng.normal(size=(p, r)) * (rng.random(p) < 0.6)[:, None]
    return cs.AssayProblem(H, U @ U.T + np.diag(rng.uniform(0.2, 1.0, p)), None, rng.uniform(1, 10, p))


def loop_information(pr, A):
    A = list(A)
    J = pr.H[A].T @ np.linalg.inv(pr.Sigma_N[np.ix_(A, A)]) @ pr.H[A]
    return 0.5 * math.log(np.linalg.det(np.eye(pr.r) + J))


def stale_lazy(pr, k):
    """Textbook lazy greedy, which trusts old gains as upper bounds."""
    A, bound = [], {i: loop_information(pr, [i]) for i in range(pr.p)}
    while len(A) < k:
        while True:
            i = max(bound, key=bound.get)
            fresh = loop_information(pr, A + [i]) - (loop_information(pr, A) if A else 0.0)
            bound[i] = fresh
            if fresh >= max((v for j, v in bound.items() if j != i), default=-1) - 1e-12:
                break
        A.append(i)
        del bound[i]
    return A


def design_search():
    s, rng = "design_search", np.random.default_rng(3)
    ratio, stale_wrong, saved = [], 0, 0
    for trial in range(30):
        pr = float_problem(rng, 11, r=1 + trial % 2)
        best = max(loop_information(pr, A) for A in itertools.combinations(range(11), 4))
        got = cs.design_panel(pr, 4)
        close(s, "reported information", got.information, loop_information(pr, got.panel), 1e-9)
        check(s, "never above the optimum", got.information <= best + 1e-9)
        ratio.append(got.information / best)
        one = cs.greedy(pr, 5, pairs=False)
        path = []
        for _ in range(5):
            path.append(max((i for i in range(11) if i not in path), key=lambda i: loop_information(pr, path + [i])))
        check(s, "greedy follows its definition", one.panel == path)
        lazy = cs.lazy_greedy(pr, 5)
        check(s, "certified lazy greedy equals greedy", lazy.panel == path)
        saved += lazy.evaluations < sum(11 - t for t in range(5))
        stale_wrong += stale_lazy(pr, 5) != path
        swapped = cs.swap_refine(pr, path[:4])
        check(s, "swap never loses information", swapped.information >= loop_information(pr, path[:4]) - 1e-9)
        for a in swapped.panel:
            for b in set(range(11)) - set(swapped.panel):
                check(s, "swap result is 1-swap optimal",
                      loop_information(pr, [b if t == a else t for t in swapped.panel]) <= swapped.information + 1e-7)
        money = float(np.quantile(pr.cost, 0.5) * 3)
        d = cs.design_budget(pr, money, k_max=5)
        allowed = [A for m in range(1, 6) for A in itertools.combinations(range(11), m) if pr.cost[list(A)].sum() <= money]
        check(s, "within budget", d.cost <= money + 1e-9 and len(d.panel) <= 5)
        top = max(loop_information(pr, A) for A in allowed)
        check(s, "budget design not above the optimum", d.information <= top + 1e-9)
        check(s, "budget design at least 85% of the optimum", d.information >= 0.85 * top)
    check(s, "at least 90% of the optimum on every instance", min(ratio) >= 0.90, str(min(ratio)))
    check(s, "optimum found on most instances", np.mean(np.array(ratio) > 1 - 1e-9) >= 0.8)
    check(s, "stale lazy greedy is wrong on some instance", stale_wrong > 0)
    check(s, "certified lazy greedy saves evaluations on some instance", saved > 0)


def estimation():
    s, rng = "estimation", np.random.default_rng(4)
    for n, p in ((12, 5), (9, 14)):
        Z = rng.normal(size=(n, p)) @ (np.eye(p) + 0.4 * rng.normal(size=(p, p)))
        Z -= Z.mean(axis=0)
        S = sum(np.outer(z, z) for z in Z) / n
        mu = np.trace(S) / p
        d2 = np.linalg.norm(S - mu * np.eye(p)) ** 2 / p
        b2 = min(sum(np.linalg.norm(np.outer(z, z) - S) ** 2 for z in Z) / n ** 2 / p, d2)
        got, w = nuisance.ledoit_wolf(Z)
        close(s, "Ledoit-Wolf weight", w, b2 / d2, 1e-10)
        close(s, "Ledoit-Wolf matrix", got, b2 / d2 * mu * np.eye(p) + (1 - b2 / d2) * S, 1e-10)
    p, n = 60, 400
    U = rng.normal(size=(p, 2))
    truth = nuisance.known_nuisance(np.full(p, 0.5), U, np.array([1.0, 0.7]))
    close(s, "known nuisance", truth, 0.5 * np.eye(p) + np.outer(U[:, 0], U[:, 0]) + 0.7 * np.outer(U[:, 1], U[:, 1]), 1e-12)
    X = rng.multivariate_normal(np.zeros(p), truth, size=n, method="cholesky")
    err = {}
    for m in nuisance.ESTIMATORS:
        S, _ = nuisance.estimate_nuisance(X, m)
        check(s, "positive definite", np.linalg.eigvalsh(S)[0] > 0)
        close(s, "variances kept", np.trace(S), X.var(axis=0).sum(), 0.05 * np.trace(S))
        # Stein loss: what matters for whitening is the inverse, not the largest entries.
        R = np.linalg.solve(S, truth)
        err[m] = np.trace(R) - np.linalg.slogdet(R)[1] - p
    check(s, "factor estimate at least halves the Stein loss", err["factor"] <= 0.5 * err["sample"])
    check(s, "Ledoit-Wolf lowers the Stein loss", err["lw_identity"] < err["sample"])
    best, score = nuisance.select_nuisance_estimator(X[:60], np.arange(60) % 4)
    check(s, "selector returns its own maximum", score[best] == max(score.values()))
    # A nuisance shared by only two assays: no eigenvalue stands out and uniform shrinkage erases it.
    centre, plate = np.repeat(np.arange(6), 50), np.repeat(np.arange(30), 10)
    for _ in range(3):
        sub_, drift = rng.integers(0, 2, 300), rng.normal(size=30)[plate]
        Y = rng.normal(size=(300, 40))
        Y[:, 0] += 0.9 * sub_ + 3 * drift
        Y[:, 1] += 3 * drift
        well = sub_ == 0
        method, _ = nuisance.select_nuisance_estimator(Y[well], centre[well])
        S, _ = nuisance.estimate_nuisance(Y[well], method)
        check(s, "correlation of an isolated pair survives", S[0, 1] / math.sqrt(S[0, 0] * S[1, 1]) > 0.75)
        h, _, _ = nuisance.estimate_signal(Y, sub_, plate)
        check(s, "isolated reference pair is selected", set(cs.design_panel(cs.AssayProblem(h, S), 2).panel) == {0, 1})
        S, _ = nuisance.estimate_nuisance(Y[well][:30], "factor")
        check(s, "still positive definite with fewer samples than assays", np.linalg.eigvalsh(S)[0] > 0)
    # Signal: plate shifts must not reach the contrast, and shrinkage must reduce error.
    H = np.zeros((p, 2))
    H[:6] = rng.normal(0.8, 0.2, size=(6, 2))
    sub_, plate = rng.integers(0, 3, size=240), np.repeat(np.arange(24), 10)
    clean = rng.normal(size=(240, p)) + np.vstack([np.zeros(p), H.T])[sub_]
    post, raw, _ = nuisance.estimate_signal(clean, sub_, plate)
    post2, raw2, _ = nuisance.estimate_signal(clean + rng.normal(size=(24, p))[plate] * 50, sub_, plate)
    close(s, "plate shifts cancel", raw, raw2, 1e-9)
    close(s, "plate shifts cancel after shrinkage", post, post2, 1e-8)
    D = np.column_stack([sub_ == 1, sub_ == 2] + [plate == b for b in range(24)]).astype(float)
    close(s, "contrast equals least squares with plate effects", raw.T, np.linalg.lstsq(D, clean, rcond=None)[0][:2], 1e-9)
    check(s, "shrinkage reduces error", np.sum((post - H) ** 2) < np.sum((raw - H) ** 2))


def scores_and_baselines():
    s, rng = "scores_and_baselines", np.random.default_rng(5)
    for _ in range(5):
        v, y = np.round(rng.normal(size=60), 1), rng.random(60) < 0.4
        pairs = [(a > b) + 0.5 * (a == b) for a in v[y] for b in v[~y]]
        close(s, "AUC by pair counting", decoding.roc_auc(v, y), np.mean(pairs), 1e-12)
        for spec in (0.95, 0.98):
            t = min(c for c in v[~y] if np.mean(v[~y] <= c) >= spec - 1e-12)
            close(s, "sensitivity at specificity", decoding.sensitivity_at_specificity(v, y, spec), np.mean(v[y] > t), 1e-12)
    X = rng.normal(size=(150, 12)) @ (np.eye(12) + 0.3 * rng.normal(size=(12, 12)))
    y = X[:, 0] - X[:, 1] + rng.normal(size=150) > 0
    k = 5
    auc = [np.mean([(a > b) + 0.5 * (a == b) for a in X[y, j] for b in X[~y, j]]) for j in range(12)]
    check(s, "univariate order", baselines.univariate_auc(X, y, k) == sorted(range(12), key=lambda j: -abs(auc[j] - 0.5))[:k])
    R, yc = np.corrcoef(X.T), np.array([np.corrcoef(X[:, j], y)[0, 1] for j in range(12)])

    def gmi(c):
        return -0.5 * math.log(1 - c * c)
    for form in ("quotient", "difference"):
        A = [int(np.argmax(np.abs(yc)))]
        while len(A) < k:
            def value(j, A=tuple(A)):
                red = np.mean([gmi(R[j, a]) for a in A])
                return gmi(yc[j]) / (red + 1e-3) if form == "quotient" else gmi(yc[j]) - red
            A.append(max((j for j in range(12) if j not in A), key=value))
        check(s, f"mRMR {form}", baselines.mrmr(X, y, k, form) == A)
    dmean = X[y].mean(axis=0) - X[~y].mean(axis=0)
    E = np.vstack([X[y] - X[y].mean(axis=0), X[~y] - X[~y].mean(axis=0)])
    W, A = E.T @ E / 148, []
    while len(A) < k:
        A.append(max((j for j in range(12) if j not in A),
                     key=lambda j: dmean[A + [j]] @ np.linalg.inv(W[np.ix_(A + [j], A + [j])]) @ dmean[A + [j]]))
    check(s, "stepwise LDA", baselines.stepwise_lda(X, y, k) == A)
    Z, lam = (X - X.mean(axis=0)) / X.std(axis=0), 0.05
    for loss in ("logistic", "squared"):
        b, b0 = baselines._prox_fit(Z, y.astype(float), lam, np.zeros(12), 0.0, loss, tol=1e-11, max_iter=20000)
        eta = Z @ b + b0
        res = (1 / (1 + np.exp(-eta)) if loss == "logistic" else eta) - y
        g = Z.T @ res / 150
        check(s, "L1 optimality, inactive", np.all(np.abs(g[b == 0]) <= lam + 1e-6))
        close(s, "L1 optimality, active", g[b != 0], -lam * np.sign(b[b != 0]), 1e-6)
        close(s, "L1 optimality, intercept", res.mean(), 0.0, 1e-6)
        path = baselines.l1_path(X, y, (2, 4), loss)
        check(s, "L1 path sizes", len(path[2]) == 2 and len(path[4]) == 4)
    lab = np.where(y, rng.integers(1, 3, size=150), 0)
    m = decoding.MixtureLDA().fit(X[:, :3], lab)
    S = m.L @ m.L.T
    x = X[7, :3] / m.sd

    def dens(c):
        e = x - m.means[c]
        return math.exp(-0.5 * e @ np.linalg.inv(S) @ e)
    want = math.log((m.weights[0] * dens(1) + m.weights[1] * dens(2)) / dens(0))
    close(s, "mixture score", m.score(X[7:8, :3])[0], want, 1e-9)


def bedside():
    s, rng = "triage", np.random.default_rng(6)
    p, K = 8, 4
    L = rng.normal(size=(p, 2))
    model = cs.TriageModel(np.array([0.4, 0.2, 0.25, 0.15]), rng.normal(size=(K, p)),
                           L @ L.T + np.diag(rng.uniform(0.3, 1, p)), np.array([False, False, True, True]),
                           rng.uniform(5, 300, p), rng.uniform(2, 90, p))
    X = np.array([rng.multivariate_normal(model.means[k], model.Sigma, method="cholesky")
                  for k in rng.choice(K, 40, p=model.prior)])

    def posterior(x, A):
        P = np.linalg.inv(model.Sigma[np.ix_(A, A)])
        w = np.array([model.prior[k] * math.exp(-0.5 * (x[A] - model.means[k, A]) @ P @ (x[A] - model.means[k, A]))
                      for k in range(K)])
        return w / w.sum()

    def grid_information(x, A, i):
        P = np.linalg.inv(model.Sigma[np.ix_(A, A)])
        c = model.Sigma[i, A] @ P
        sd = math.sqrt(model.Sigma[i, i] - c @ model.Sigma[A, i])
        mean = [model.means[k, i] + c @ (x[A] - model.means[k, A]) for k in range(K)]
        w, t = posterior(x, A), np.linspace(min(mean) - 9 * sd, max(mean) + 9 * sd, 6001)
        f = [w[k] * np.exp(-0.5 * ((t - mean[k]) / sd) ** 2) / (sd * math.sqrt(2 * math.pi)) for k in range(K)]
        out = 0.0
        for grp in ([0, 1], [2, 3]):
            g, q = sum(f[k] for k in grp), sum(w[k] for k in grp)
            out += np.sum(np.where(g > 0, g * np.log(np.maximum(g, 1e-300) / (q * np.maximum(sum(f), 1e-300))), 0)) * (t[1] - t[0])
        return out
    path = cs.rollout(model, X, [0, 1], settle=(0.0, 1.0))
    for n in range(40):
        eng = cs.TriageEngine(model).observe(0, X[n, 0]).observe(1, X[n, 1])
        A = [0, 1]
        if n < 12:
            info = eng.belief.information()[0]
            for i in range(2, p):
                close(s, "expected information against a dense grid", info[i], grid_information(X[n], A, i), 3e-3)
        for t in range(p - 2):
            i, _, _ = eng.recommend()
            check(s, "batch rollout follows the bedside engine", i == path["path"][n, t])
            eng.observe(i, X[n, i])
            A.append(i)
            close(s, "posterior against the full Gaussian", [eng.probability, path["prob"][n, t + 1]],
                  [posterior(X[n], A)[2:].sum()] * 2, 1e-9)
        check(s, "nothing left to recommend", eng.recommend() is None)
        close(s, "dollars", path["dollars"][n, -1], model.cost.sum(), 1e-9)
    frozen, full = cs.rollout(model, X, [0, 1]), path
    for hi, lo in ((0.95, 0.01), (0.99, 0.001), (0.8, 0.1)):
        a, b = triage.stop(frozen, hi, lo), triage.stop(full, hi, lo)
        for key in a:
            close(s, "freezing settled patients changes nothing", a[key], b[key], 1e-12)
        for n in range(40):
            t = next((t for t in range(p - 1) if full["prob"][n, t] >= hi or full["prob"][n, t] <= lo), p - 2)
            check(s, "stops at the first crossing", b["steps"][n] == t)
    try:
        triage.stop(frozen, 0.9999, 0.01)
        check(s, "thresholds outside the settled range are refused", False)
    except ValueError:
        check(s, "thresholds outside the settled range are refused", True)
    short = cs.rollout(model, X, [0, 1], order=[2], settle=(0.0, 1.0))
    check(s, "fixed order can stop before exhausting the assay pool", short["path"].shape == (len(X), 1)
          and np.all(short["path"] == 2))
    close(s, "short fixed order cost", short["dollars"][:, -1], model.cost[:3].sum(), 1e-9)

    import bench2_icu_triage as b2
    paths = {"prob": np.array([[0.6, 0.99], [0.4, 0.02], [0.4, 0.4]]),
             "dollars": np.zeros((3, 2)), "minutes": np.zeros((3, 2)), "settle": (0.0, 1.0),
             "extra_assays": np.array([0, 3])}
    scores = b2.judge(paths, np.array([2, 0, 1]), 0.95, 0.05)
    close(s, "one tier can contain three additional assays", scores["extra_assays"], 3, 0.0)
    close(s, "accuracy includes unresolved rows in the denominator", scores["accuracy"], 2 / 3, 1e-12)
    bundle = b2.at_column(paths, 1)
    static = b2.judge(bundle, np.array([2, 0, 1]), 0.95, 0.05)
    close(s, "one static decision still includes its follow-up assays", static["extra_assays"], 3, 0.0)


# ---------------------------------------------------------------- exact information theory

def prime_log(q, weight, out):
    """Add weight * log(q) to ``out`` as {prime: coefficient}."""
    for n, sign in ((q.numerator, 1), (q.denominator, -1)):
        d = 2
        while n > 1:
            while n % d == 0:
                out[d] += sign * weight
                n //= d
            d = d + 1 if d * d <= n else max(n, d + 1)


def exact_entropy(t, axes, sign=1, out=None):
    out = defaultdict(F) if out is None else out
    m = defaultdict(F)
    for k, q in t.items():
        m[tuple(k[a] for a in axes)] += q
    for q in m.values():
        prime_log(q, -sign * q, out)
    return out


def exact_mi(t, a, b, c=(), sign=1, out=None):
    out = exact_entropy(t, a + c, sign, out)
    exact_entropy(t, b + c, sign, out)
    exact_entropy(t, a + b + c, -sign, out)
    return exact_entropy(t, c, -sign, out)


def value(form):
    return math.fsum(float(c) * math.log(n) for n, c in form.items())


def random_table(rng, markov, nx=2, ny=3, ne=2, nz=3):
    raw = {(x, y, e): F(rng.randint(0, 6)) for x in range(nx) for y in range(ny) for e in range(ne)}
    raw[0, 0, 0] += 1
    raw[1, 1, 0] += 1
    n = sum(raw.values())
    t = {}
    kernel = {}
    for (x, y, e), q in raw.items():
        key = (y, e) if markov else (x, y, e)
        if key not in kernel:
            c = [rng.randint(0, 4) for _ in range(nz)]
            c[rng.randrange(nz)] += 1
            kernel[key] = [F(v, sum(c)) for v in c]
        for z in range(nz):
            if q * kernel[key][z]:
                t[x, y, e, z] = q / n * kernel[key][z]
    return t


def information_audit():
    s, rng = "information_audit", random.Random(7)
    X, Y, E, Z = (0,), (1,), (2,), (3,)
    violated = exceeded = 0
    for trial in range(80):
        t = random_table(rng, markov=trial % 4 != 0)
        rep = cs.audit(t)
        lhs = exact_mi(t, X, Z)
        exact_mi(t, X, Y, sign=-1, out=lhs)
        rhs = exact_mi(t, X, E, Y)
        exact_mi(t, X, Y + E, Z, sign=-1, out=rhs)
        hidden = exact_mi(t, X, Z, Y + E)
        gap = defaultdict(F, lhs)
        for part, sg in ((rhs, -1), (hidden, -1)):
            for n, c in part.items():
                gap[n] += sg * c
        check(s, "identity, all rational coefficients zero", not any(gap.values()))
        check(s, "library reports the identity as exact", rep.identity_exact)
        ye, xye, yez = defaultdict(F), defaultdict(F), defaultdict(F)
        for (x, y, e, z), q in t.items():
            ye[y, e] += q
            xye[x, y, e] += q
            yez[y, e, z] += q
        markov = all(t.get((x, y, e, z), 0) * ye[y, e] == q * r for (x, y, e), q in xye.items()
                     for (y2, e2, z), r in yez.items() if (y2, e2) == (y, e))
        check(s, "Markov decision", rep.markov == markov and (rep.markov_violation == 0) == markov)
        check(s, "hidden term is zero exactly when Markov", markov == (not any(hidden.values())))
        for got, want in ((rep.baseline_information, exact_mi(t, X, Y)), (rep.score_information, exact_mi(t, X, Z)),
                          (rep.new_evidence, exact_mi(t, X, E, Y)), (rep.compression_loss, exact_mi(t, X, Y + E, Z)),
                          (rep.undeclared_information, hidden)):
            close(s, "information values", float(got), value(want), 1e-13)
            check(s, "zero test", got.is_zero() == (not any(want.values())))
        close(s, "double-precision identity", value(lhs) - value(rhs) - value(hidden), 0.0, 1e-14)
        budget = value(rhs) + value(exact_mi(t, X, Y + E, Z))
        if markov:
            check(s, "gain within the evidence", value(lhs) <= budget + 1e-13)
            check(s, "score error at or above the floor", rep.bayes_error["Z"] >= rep.bayes_error["Y,E"])
        else:
            violated += 1
            exceeded += value(lhs) > budget + 1e-9
            check(s, "violation is flagged", any(f.startswith("MARKOV_VIOLATION") for f in rep.flags))
        for name, axes in (("Y", Y), ("Y,E", Y + E), ("Z", Z)):
            seen = sorted({tuple(k[a] for a in axes) for k in t})
            rules = min(sum(q for k, q in t.items() if k[0] != rule[seen.index(tuple(k[a] for a in axes))])
                        for rule in itertools.product((0, 1), repeat=len(seen)))
            check(s, "Bayes error by trying every rule", rep.bayes_error[name] == rules)
            check(s, "Fano bound below the Bayes error", rep.fano_bound[name] <= float(rules) + 1e-12)
    check(s, "negative control: some undeclared scores exceed the evidence", violated == 20 and exceeded > 0)

    q = F(1, 4)
    coins = {(x, a, x ^ a, a): q for x in (0, 1) for a in (0, 1)}
    r = grounding_audit.prefix_audit(coins)
    check(s, "omitted stage: apparent gain is exactly log 2", (r["apparent"] - grounding_audit.LogForm({2: F(1)})).is_zero())
    check(s, "omitted stage: actual gain is exactly 0", r["actual"].is_zero() and r["leak"])
    check(s, "omitted stage: independent value", dict(exact_mi(coins, (0,), (3,), (2,))) == {2: F(1)})
    loss = {("s", "act"): 0, ("s", "wait"): 20, ("h", "act"): 1, ("h", "wait"): 0}
    two = {("h", 0): F(8, 10), ("h", 1): F(1, 10), ("s", 0): F(1, 100), ("s", 1): F(9, 100)}
    check(s, "asymmetric loss", grounding_audit.bayes_risk(two, 0, (1,), loss) == F(1, 5) + F(1, 10))
    for bad, err in (({(0, 0, 0, 0): 0.5, (1, 0, 0, 0): 0.5}, TypeError), ({(0, 0, 0, 0): F(-1), (1, 0, 0, 0): F(2)}, ValueError)):
        try:
            cs.audit(bad)
            check(s, "bad input refused", False)
        except err:
            check(s, "bad input refused", True)
    rng2 = np.random.default_rng(8)
    y, e = rng2.integers(0, 3, 600), rng2.integers(0, 3, 600)
    for effect, small in ((0.0, False), (0.35, True)):
        x = (rng2.random(600) < 0.3 + effect * (e == 2)).astype(int)
        c = np.zeros((2, 3, 3), dtype=int)
        np.add.at(c, (x, y, e), 1)
        obs, null, pval = grounding_audit.permutation_test(c, np.random.default_rng(9), 199)
        close(s, "plug-in value", obs, value(exact_mi(grounding_audit.as_table(c, 3), (0,), (2,), (1,))), 1e-12)
        check(s, "permutation test", (pval <= 0.01) == small and null > 0)


def no_leakage():
    """The panels must not change when only the unseen hospitals change."""
    import bench1_liquid_biopsy as b1
    a = b1.replicate((77, {}, (8,), False))["sizes"][8]
    b = b1.replicate((77, {"external_shift": (1.0, 9.0), "external_cases": 100, "loading_drift": 0.0}, (8,), False))["sizes"][8]
    for name in a:
        check("no_leakage", "same panel", a[name]["cost"] == b[name]["cost"] and a[name]["true_info"] == b[name]["true_info"])
        check("no_leakage", "different evaluation data", a[name]["auc"] != b[name]["auc"])


def package():
    s = "package"
    files = [os.path.relpath(os.path.join(d, f), ROOT) for d, _, fs in os.walk(ROOT) for f in fs]
    check(s, "no __pycache__", not any("__pycache__" in f or f.endswith(".pyc") for f in files))
    for f in sorted(files):
        with open(os.path.join(ROOT, f), encoding="utf-8") as fh:
            text = fh.read()
        check(s, "no home-directory path", ("/" + "home/") not in text, f)
        if f.endswith(".py"):
            check(s, "no bare assert", not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(text))), f)
    sums = os.path.join(ROOT, "SHA256SUMS")
    if "--sums" in sys.argv:
        with open(sums, encoding="utf-8") as fh:
            listed = dict(reversed(line.rstrip("\n").split("  ", 1)) for line in fh)
        check(s, "SHA256SUMS lists every file", sorted(listed) == sorted(f for f in files if f != "SHA256SUMS"))
        for f, digest in listed.items():
            with open(os.path.join(ROOT, f), "rb") as fh:
                check(s, "digest", hashlib.sha256(fh.read()).hexdigest() == digest, f)
        import report
        with open(os.path.join(ROOT, "README.md"), encoding="utf-8") as fh:
            readme = fh.read()
        for block in report.tables():
            check(s, "README table matches results", block in readme, block.splitlines()[0])


SECTIONS = (exact_schur, library_against_exact, reference_pair, design_search, estimation,
            scores_and_baselines, bedside, information_audit, no_leakage, package)


def main():
    wanted = [a for a in sys.argv[1:] if not a.startswith("-")]
    unknown = set(wanted) - {f.__name__ for f in SECTIONS}
    if unknown:
        raise SystemExit(f"unknown sections: {sorted(unknown)}")
    for section in SECTIONS:
        if not wanted or section.__name__ in wanted:
            section()
    for name, n in COUNTS.items():
        print(f"{name:22s} {n:6d} passed")
    print(f"{'total':22s} {sum(COUNTS.values()):6d} passed")


if __name__ == "__main__":
    main()
