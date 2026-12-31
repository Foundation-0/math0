"""Standard panel selectors used for comparison.

All take the pooled training rows ``X`` (discovery cohort plus healthy calibration samples) and the
binary disease label, and return an ordered list of assay indices.
"""

from __future__ import annotations

import numpy as np
from scipy.special import expit
from scipy.stats import rankdata

from .assay_optimizer import AssayProblem, greedy


def univariate_auc(X, y, k):
    """Top k assays by |AUC - 1/2|."""
    y = np.asarray(y, dtype=bool)
    n1, n0 = y.sum(), (~y).sum()
    auc = (rankdata(X, axis=0)[y].sum(axis=0) - n1 * (n1 + 1) / 2) / (n1 * n0)
    return [int(i) for i in np.argsort(-np.abs(auc - 0.5), kind="stable")[:k]]


def _gaussian_mi(rho):
    return -0.5 * np.log1p(-np.minimum(rho * rho, 1 - 1e-12))


def mrmr(X, y, k, form="quotient"):
    """Minimum redundancy, maximum relevance with Gaussian mutual information.

    ``form`` is ``"quotient"`` (relevance / redundancy) or ``"difference"``.
    """
    Z = (X - X.mean(axis=0)) / X.std(axis=0)
    t = np.asarray(y, dtype=float)
    t = (t - t.mean()) / t.std()
    relevance = _gaussian_mi(Z.T @ t / len(t))
    chosen, redundancy = [int(np.argmax(relevance))], np.zeros(X.shape[1])
    while len(chosen) < k:
        redundancy += _gaussian_mi(Z.T @ Z[:, chosen[-1]] / len(t))
        mean = redundancy / len(chosen)
        value = relevance / (mean + 1e-3) if form == "quotient" else relevance - mean
        value[chosen] = -np.inf
        chosen.append(int(np.argmax(value)))
    return chosen


def _prox_fit(Z, y, lam, b, b0, loss, tol=1e-7, max_iter=3000):
    """FISTA with restart for (1/n) loss + lam |b|_1 with a free intercept."""
    n = len(y)
    step = 1.0 / ((0.25 if loss == "logistic" else 1.0) * (np.linalg.norm(Z, 2) ** 2 / n + 1.0))
    v, v0, t = b.copy(), b0, 1.0
    for _ in range(max_iter):
        eta = Z @ v + v0
        res = (expit(eta) if loss == "logistic" else eta) - y
        g = v - step * (Z.T @ res) / n
        new = np.sign(g) * np.maximum(np.abs(g) - step * lam, 0.0)
        new0 = v0 - step * res.mean()
        if (v - new) @ (new - b) + (v0 - new0) * (new0 - b0) > 0:
            t = 1.0
        t2 = (1 + np.sqrt(1 + 4 * t * t)) / 2
        change = max(np.max(np.abs(new - b), initial=0.0), abs(new0 - b0))
        v, v0 = new + (t - 1) / t2 * (new - b), new0 + (t - 1) / t2 * (new0 - b0)
        b, b0, t = new, new0, t2
        if change < tol:
            break
    return b, b0


def l1_path(X, y, sizes, loss="logistic", ratio=0.93, max_steps=150):
    """L1 path; for each k, the k largest standardised coefficients at the first penalty with k active.

    ``loss='logistic'`` is the L1 logistic model. ``loss='squared'`` on the class label is the
    least-squares form of sparse linear discriminant analysis.
    """
    Z = (X - X.mean(axis=0)) / X.std(axis=0)
    y = np.asarray(y, dtype=float)
    n, p = Z.shape
    b, b0 = np.zeros(p), (np.log(y.mean() / (1 - y.mean())) if loss == "logistic" else y.mean())
    grad = Z.T @ ((expit(np.full(n, b0)) if loss == "logistic" else np.full(n, b0)) - y) / n
    lam = np.max(np.abs(grad))
    out, todo = {}, sorted(sizes)
    for _ in range(max_steps):
        new = lam * ratio
        act = (np.abs(grad) >= 2 * new - lam) | (b != 0)
        while True:
            idx = np.flatnonzero(act)
            bb, b0 = _prox_fit(Z[:, idx], y, new, b[idx], b0, loss)
            b = np.zeros(p)
            b[idx] = bb
            eta = Z @ b + b0
            grad = Z.T @ ((expit(eta) if loss == "logistic" else eta) - y) / n
            bad = (np.abs(grad) > new * (1 + 1e-4)) & ~act
            if not bad.any():
                break
            act |= bad
        lam = new
        order = np.argsort(-np.abs(b), kind="stable")
        nnz = int(np.count_nonzero(b))
        while todo and nnz >= todo[0]:
            k = todo.pop(0)
            out[k] = [int(i) for i in order[:k]]
        if not todo:
            break
    for k in todo:
        out[k] = [int(i) for i in order[:k]]
    return out


def d_optimal_unwhitened(H, Sigma_N, Sigma_S, k):
    """D-optimal design that treats nuisance as independent between assays."""
    return greedy(AssayProblem(H, np.diag(np.diag(Sigma_N)), Sigma_S), k, pairs=False).panel


def stepwise_lda(X, y, k):
    """Classical forward stepwise discriminant analysis (largest Mahalanobis distance).

    It uses the pooled within-class sample covariance, so unlike the rankings above it does account
    for shared nuisance. It is the strongest conventional competitor here.
    """
    y = np.asarray(y, dtype=bool)
    d = X[y].mean(axis=0) - X[~y].mean(axis=0)
    E = X - np.where(y[:, None], X[y].mean(axis=0), X[~y].mean(axis=0))
    S = E.T @ E / (len(y) - 2)
    return greedy(AssayProblem(d, S), k, pairs=False).panel
