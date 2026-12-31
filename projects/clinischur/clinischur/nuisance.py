"""Nuisance covariance and disease signal estimated from data a developer actually has.

The nuisance covariance comes only from healthy controls: the controls of the discovery study plus
healthy calibration samples run at several centres and on several plates. The signal comes from
within-plate case/control contrasts. Nothing here takes deployment-site data.
"""

from __future__ import annotations

import numpy as np


def known_nuisance(sigma2, U, Lam):
    """diag(sigma2) + U Lam U'."""
    U = np.asarray(U, dtype=float)
    Lam = np.asarray(Lam, dtype=float)
    Lam = np.diag(Lam) if Lam.ndim == 1 else Lam
    return np.diag(np.asarray(sigma2, dtype=float)) + U @ Lam @ U.T


def ledoit_wolf(Z):
    """Ledoit-Wolf shrinkage of the covariance of centred rows ``Z`` towards a scaled identity.

    Returns ``(covariance, shrinkage weight)``.
    """
    n, p = Z.shape
    S = Z.T @ Z / n
    mu = np.trace(S) / p
    d2 = (np.sum(S * S) - p * mu * mu) / p
    b2 = (np.sum(np.sum(Z * Z, axis=1) ** 2) / n - np.sum(S * S)) / (n * p)
    w = 1.0 if d2 <= 0 else float(np.clip(b2 / d2, 0.0, 1.0))
    return (1 - w) * S + w * mu * np.eye(p), w


def _shrink_offdiagonal(Z):
    """Schaefer-Strimmer shrinkage of correlations towards zero; variances are kept."""
    n = Z.shape[0]
    R = Z.T @ Z / n
    var = (np.square(Z).T @ np.square(Z) / n - R * R) / n
    np.fill_diagonal(var, 0.0)
    off = R - np.diag(np.diag(R))
    w = float(np.clip(var.sum() / max(np.sum(off * off), 1e-300), 0.0, 1.0))
    return np.diag(np.diag(R)) + (1 - w) * off, w


def _factor_plus_sparse(Z):
    """Low rank, plus individually significant residual correlations, plus a diagonal.

    * Low rank: eigenvalues above the Marchenko-Pastur edge, debiased and shrunk. This captures
      nuisance shared by many assays. Unequal noise between assays widens the bulk, so a few weak extra
      factors are usually kept; the shrinkage leaves them with little weight.
    * Sparse: a residual correlation is kept only if it clears a Bonferroni-type threshold. This
      captures nuisance shared by a handful of assays, which is invisible to the eigenvalue step and
      which uniform shrinkage would erase.
    """
    n, p = Z.shape
    R = Z.T @ Z / n
    w, V = np.linalg.eigh(R)
    gamma = p / n
    bulk = np.median(w[w > 1e-10]) / _mp_median(gamma)
    lam = w / bulk
    keep = lam > (1 + np.sqrt(gamma)) ** 2 * 1.05
    a = lam[keep] + 1 - gamma
    ell = (a + np.sqrt(np.maximum(a * a - 4 * lam[keep], 0.0))) / 2
    cos2 = (1 - gamma / (ell - 1) ** 2) / (1 + gamma / (ell - 1))
    strength = np.clip((ell - 1) * cos2, 0.0, None) * bulk
    low = (V[:, keep] * strength) @ V[:, keep].T
    var = np.diag(R)
    scale = np.sqrt(np.minimum(1.0, 0.99 * var / np.maximum(np.diag(low), 1e-300)))
    low = low * np.outer(scale, scale)

    own = var - np.diag(low)
    C = (R - low) / np.sqrt(np.outer(own, own))
    # Sampling noise of a residual covariance is set by the total variances, not the residual ones.
    noise = np.sqrt(np.outer(var, var) / np.outer(own, own) / n)
    C = np.where(np.abs(C) > np.sqrt(2 * np.log(max(p * (p - 1) / 2, 2))) * noise, np.clip(C, -0.99, 0.99), 0.0)
    np.fill_diagonal(C, 1.0)
    if np.count_nonzero(C) > p:
        least = np.linalg.eigvalsh(C)[0]
        if least < 0.02:
            C = np.where(np.eye(p, dtype=bool), 1.0, C * 0.98 / (1 - least))
    return low + C * np.sqrt(np.outer(own, own)), int(keep.sum())


def _mp_median(gamma):
    """Median of the positive part of the Marchenko-Pastur law with unit variance."""
    lo, hi = (1 - np.sqrt(gamma)) ** 2, (1 + np.sqrt(gamma)) ** 2
    t = lo + (hi - lo) * (1 - np.cos(np.linspace(0, np.pi, 4001))) / 2
    f = np.sqrt(np.maximum((hi - t) * (t - lo), 0.0)) / np.maximum(t, 1e-12)
    c = np.concatenate([[0.0], np.cumsum((f[1:] + f[:-1]) / 2 * np.diff(t))])
    return float(np.interp(c[-1] / 2, c, t))


ESTIMATORS = ("lw_identity", "lw_diagonal", "factor", "sample")


def estimate_nuisance(X, method="lw_identity", center=None):
    """Covariance of healthy samples ``X`` (n, p). Shrinkage acts on standardised assays.

    Rows are taken about their overall mean, so centre-to-centre and plate-to-plate variation stays in
    the estimate, as it must if it is to be whitened.
    """
    X = np.asarray(X, dtype=float)
    mean = X.mean(axis=0) if center is None else center
    sd = np.sqrt(np.mean((X - mean) ** 2, axis=0))
    sd = np.where(sd > 0, sd, 1.0)
    Z = (X - mean) / sd
    if method == "lw_identity":
        C, info = ledoit_wolf(Z)
    elif method == "lw_diagonal":
        C, info = _shrink_offdiagonal(Z)
    elif method == "factor":
        C, info = _factor_plus_sparse(Z)
    elif method == "sample":
        C, info = Z.T @ Z / Z.shape[0], 0.0
    else:
        raise ValueError(f"unknown estimator {method!r}")
    return C * np.outer(sd, sd), info


def select_nuisance_estimator(X, center_id, methods=("lw_identity", "lw_diagonal", "factor")):
    """Choose an estimator by leave-one-centre-out Gaussian likelihood on healthy samples.

    Returns ``(best method, {method: mean held-out log-likelihood per sample})``.
    """
    X, center_id = np.asarray(X, dtype=float), np.asarray(center_id)
    score = {}
    for m in methods:
        total = 0.0
        for c in np.unique(center_id):
            train, test = X[center_id != c], X[center_id == c]
            S, _ = estimate_nuisance(train, m)
            L = np.linalg.cholesky(S)
            E = np.linalg.solve(L, (test - train.mean(axis=0)).T)
            total += -0.5 * np.sum(E * E) - test.shape[0] * np.sum(np.log(np.diag(L)))
        score[m] = float(total / X.shape[0])
    return max(methods, key=lambda m: score[m]), score


def estimate_signal(X, subtype, block, method="factor"):
    """Disease sensitivities ``H`` (p, r) by empirical Bayes from within-block contrasts.

    ``subtype`` is 0 for controls and 1..r for disease subtypes; ``block`` is the plate. Each assay is
    regressed on plate effects and subtype indicators, which removes plate and centre shifts from the
    contrast. The noise of the raw estimate is correlated across assays in the same way as the
    residuals, so the posterior mean under ``h ~ N(0, tau^2 I)`` uses that whole covariance.
    ``tau^2`` maximises the marginal likelihood.
    """
    X = np.asarray(X, dtype=float)
    subtype, block = np.asarray(subtype), np.asarray(block)
    r = int(subtype.max())
    T = (subtype[:, None] == np.arange(1, r + 1)[None, :]).astype(float)
    Xw, Tw = X.copy(), T.copy()
    blocks = np.unique(block)
    for b in blocks:
        m = block == b
        Xw[m] -= Xw[m].mean(axis=0)
        Tw[m] -= Tw[m].mean(axis=0)
    G = np.linalg.inv(Tw.T @ Tw)
    raw = (G @ (Tw.T @ Xw)).T
    resid = Xw - Tw @ raw.T
    dof = X.shape[0] - blocks.size - r
    resid *= np.sqrt(X.shape[0] / dof)
    S, _ = estimate_nuisance(resid, method, center=np.zeros(X.shape[1]))
    sd = np.sqrt(np.diag(S))
    w, V = np.linalg.eigh(S / np.outer(sd, sd))
    w = np.maximum(w, 1e-10)
    # Rotate subtypes so that their estimation errors are uncorrelated.
    g, Q = np.linalg.eigh(G)
    Y = V.T @ (raw / sd[:, None]) @ Q
    taus = np.concatenate([[0.0], np.geomspace(1e-5, 1.0, 101)])
    ll = [-0.5 * np.sum(np.log(t + np.outer(w, g)) + Y * Y / (t + np.outer(w, g))) for t in taus]
    tau2 = float(taus[int(np.argmax(ll))])
    post = V @ (Y * tau2 / (tau2 + np.outer(w, g))) @ Q.T * sd[:, None]
    return post, raw, tau2
