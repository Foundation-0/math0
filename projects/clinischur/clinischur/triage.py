"""Sequential bedside triage: which single assay to run next, and when to stop.

Patients belong to one of K latent states with Gaussian assay profiles and a shared nuisance
covariance; some states are the target condition. After each result the predictive mean, the residual
covariance and the state weights are updated exactly by a rank-one Schur complement step. The next
assay maximises

    I(target; y_i | results so far) / (dollars_i + minute_value * minutes_i)

where the mutual information is that of the actual Gaussian mixture, computed by Gauss-Hermite
quadrature. The rule looks one assay ahead.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np

_NODES, _WEIGHTS = np.polynomial.hermite_e.hermegauss(9)
_WEIGHTS = _WEIGHTS / _WEIGHTS.sum()


@dataclass
class TriageModel:
    prior: np.ndarray      # (K,)
    means: np.ndarray      # (K, p)
    Sigma: np.ndarray      # (p, p) nuisance covariance within a state
    target: np.ndarray     # (K,) bool
    cost: np.ndarray       # (p,) dollars
    minutes: np.ndarray    # (p,) turnaround

    def unwhitened(self):
        """The same model with correlations between assays ignored."""
        return TriageModel(self.prior, self.means, np.diag(np.diag(self.Sigma)), self.target,
                           self.cost, self.minutes)


def _normalise(logw):
    w = np.exp(logw - logw.max(axis=-1, keepdims=True))
    return w / w.sum(axis=-1, keepdims=True)


def target_information(w, m, u, target):
    """I(target; y_i | state weights) in nats.

    ``w`` (n, K) weights, ``m`` (n, K, p) predictive means, ``u`` (n, p) predictive variances.
    """
    K = w.shape[1]
    z = np.moveaxis(m, 1, 2) / np.sqrt(u)[:, :, None]                      # (n, p, K)
    diff = z[:, :, :, None] - z[:, :, None, :]                             # drawn from k, density of j
    phi = np.exp(-0.5 * (diff[..., None] + _NODES) ** 2) * w[:, None, None, :, None]
    in_t, in_f = phi[:, :, :, target].sum(axis=3), phi[:, :, :, ~target].sum(axis=3)
    mass = np.where(target, w[:, target].sum(axis=1)[:, None], w[:, ~target].sum(axis=1)[:, None])
    own = np.where(np.asarray(target)[:, None], in_t, in_f)
    ratio = (own + 1e-300) / (in_t + in_f + 1e-300) / np.maximum(mass, 1e-300)[:, None, :, None]
    return np.maximum(np.einsum("nk,npk->np", w, np.log(ratio) @ _WEIGHTS), 0.0)


class _Belief:
    """Joint state of n patients: log weights, predictive means, residual covariances."""

    def __init__(self, model, n):
        K, p = model.means.shape
        self.model = model
        self.logw = np.broadcast_to(np.log(model.prior), (n, K)).copy()
        self.m = np.broadcast_to(model.means, (n, K, p)).copy()
        self.U = np.broadcast_to(model.Sigma, (n, p, p)).copy()
        self.rows = np.arange(n)

    def observe(self, i, x):
        """``i`` (n,) assay per patient, ``x`` (n,) result."""
        r = self.rows
        col = self.U[r, :, i]
        u = np.maximum(col[r, i], 1e-12)
        e = x[:, None] - self.m[r, :, i]
        self.logw += -0.5 * e * e / u[:, None]
        self.m += e[:, :, None] * (col / u[:, None])[:, None, :]
        self.U -= col[:, :, None] * (col / u[:, None])[:, None, :]

    def keep(self, mask):
        """Drop patients that need no further work."""
        self.logw, self.m, self.U = self.logw[mask], self.m[mask], self.U[mask]
        self.rows = np.arange(self.logw.shape[0])

    def variance(self):
        return np.maximum(np.einsum("nii->ni", self.U), 1e-12)

    def weights(self):
        return _normalise(self.logw)

    def posterior(self):
        return self.weights()[:, self.model.target].sum(axis=1)

    def information(self, assays=None):
        """I(target; y_i) for all assays, or for the per-patient lists ``assays`` (n, q)."""
        m, u = self.m, self.variance()
        if assays is not None:
            m = np.take_along_axis(m, assays[:, None, :], axis=2)
            u = np.take_along_axis(u, assays, axis=1)
        return target_information(self.weights(), m, u, self.model.target)


class TriageEngine:
    """One patient at the bedside."""

    def __init__(self, model, minute_value=2.0, rule_in=0.95, rule_out=0.01):
        self.model = model
        self.price = model.cost + minute_value * model.minutes
        self.rule_in, self.rule_out = rule_in, rule_out
        self.reset()

    def reset(self):
        self.belief = _Belief(self.model, 1)
        self.done = np.zeros(self.model.means.shape[1], dtype=bool)
        return self

    def observe(self, assay, value):
        if self.done[assay]:
            raise ValueError("assay already reported")
        self.belief.observe(np.array([assay]), np.array([float(value)]))
        self.done[assay] = True
        return self

    @property
    def probability(self):
        return float(self.belief.posterior()[0])

    def decision(self):
        q = self.probability
        return "rule_in" if q >= self.rule_in else "rule_out" if q <= self.rule_out else "continue"

    def recommend(self):
        """``(assay, information in nats, information per price)``, or None when nothing is left."""
        if self.done.all():
            return None
        info = self.belief.information()[0]
        rate = np.where(self.done, -np.inf, info / self.price)
        i = int(np.argmax(rate))
        return i, float(info[i]), float(rate[i])


def rollout(infer, X, baseline, order=None, select=None, minute_value=2.0, dollar_value=1.0,
            settle=(0.0005, 0.999), chunk=250):
    """Run every patient in ``X`` until settled or out of assays, and record the whole path.

    ``baseline`` assays are drawn together at time zero. After that the order is either the fixed list
    ``order`` of follow-up assays or chosen adaptively under the model ``select`` (default: ``infer``). Probabilities
    always come from ``infer``. Stopping rules are applied afterwards by :func:`stop`, which is
    possible because the order does not depend on the stopping thresholds. A patient whose probability
    leaves the open interval ``settle`` is frozen; :func:`stop` refuses thresholds outside it.
    """
    n, p = X.shape
    if n > chunk:
        parts = [rollout(infer, X[s:s + chunk], baseline, order, select, minute_value, dollar_value,
                         settle, chunk) for s in range(0, n, chunk)]
        out = {key: np.concatenate([q[key] for q in parts]) for key in ("prob", "dollars", "minutes", "path")}
        return dict(out, settle=settle)
    baseline = [int(i) for i in baseline]
    fixed = None if order is None else [i for i in order if i not in baseline]
    steps = p - len(baseline) if fixed is None else len(fixed)
    beliefs = [_Belief(infer, n)]
    if order is None and select is not None and select is not infer:
        beliefs.append(_Belief(select, n))
    for i in baseline:
        for b in beliefs:
            b.observe(np.full(n, i), X[:, i])
    price = dollar_value * infer.cost + minute_value * infer.minutes
    prob = np.empty((n, steps + 1))
    dollars = np.full((n, steps + 1), infer.cost[baseline].sum())
    clock = np.full((n, steps + 1), infer.minutes[baseline].max() if baseline else 0.0)
    path = np.full((n, steps), -1)
    prob[:, :] = beliefs[0].posterior()[:, None]
    left = np.tile([i for i in range(p) if i not in baseline], (n, 1)).astype(int)
    live = np.arange(n)
    for t in range(steps):
        q = prob[live, t]
        go = (q > settle[0]) & (q < settle[1])
        if not go.all():
            live, left = live[go], left[go]
            for b in beliefs:
                b.keep(go)
        if live.size == 0:
            break
        if fixed is None:
            j = np.argmax(beliefs[-1].information(left) / price[left], axis=1)
            i = left[np.arange(live.size), j]
            left = left[left != i[:, None]].reshape(live.size, -1)
        else:
            i = np.full(live.size, fixed[t])
        for b in beliefs:
            b.observe(i, X[live, i])
        prob[live, t + 1:] = beliefs[0].posterior()[:, None]
        dollars[live, t + 1:] += infer.cost[i][:, None]
        clock[live, t + 1:] += infer.minutes[i][:, None]
        path[live, t] = i
    return {"prob": prob, "dollars": dollars, "minutes": clock, "path": path, "settle": settle}


def stop(paths, rule_in=0.95, rule_out=0.01):
    """Apply action thresholds to recorded paths.

    Returns per patient: the decision (+1 rule-in, -1 rule-out, 0 unresolved at the end), the
    dollars and minutes spent, and the number of assays run after baseline.
    """
    if rule_out < paths["settle"][0] or rule_in > paths["settle"][1]:
        raise ValueError("thresholds lie outside the settle interval used by rollout")
    q = paths["prob"]
    hit = (q >= rule_in) | (q <= rule_out)
    first = np.where(hit.any(axis=1), hit.argmax(axis=1), q.shape[1] - 1)
    r = np.arange(q.shape[0])
    final = q[r, first]
    decision = np.where(final >= rule_in, 1, np.where(final <= rule_out, -1, 0))
    return {"decision": decision, "dollars": paths["dollars"][r, first],
            "minutes": paths["minutes"][r, first], "steps": first}
