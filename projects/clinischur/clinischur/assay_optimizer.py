r"""Confounder-whitened D_s-optimal panel design.

Model. For a panel ``A`` the measured assays are ``y_A = H_A s + n_A`` with disease signal
``s ~ (0, Sigma_S)`` and correlated nuisance ``n ~ (0, Sigma_N)``. The information a panel carries
about ``s`` once the nuisance has been whitened out is

    I(A) = 1/2 log det(I + R' H_A' Sigma_N[A,A]^-1 H_A R),      Sigma_S = R R'.

Adding assay ``i`` changes it by ``1/2 log(1 + g' M g / u)`` where ``u`` is the Schur complement of
``Sigma_N[A,A]`` in ``Sigma_N[A+i,A+i]``, ``g`` is the sensitivity of ``y_i`` that the panel does not
already explain, and ``M = (I + J_A)^-1``.

``I`` is monotone but NOT submodular when ``Sigma_N`` has off-diagonal terms: a reference assay with
``h_i = 0`` has zero gain on its own and a positive gain next to an assay that shares its nuisance.
Two consequences are handled here.

* A stale gain is not an upper bound, so textbook lazy greedy is wrong. ``lazy_greedy`` uses the bound
  ``1/2 log(v_i(A) / u_i(everything else))``, which is valid for every superset of ``A``.
* One-step greedy can miss signal/reference pairs, so ``greedy`` can also look at pairs.
"""

from __future__ import annotations

import heapq
from dataclasses import dataclass, field

import numpy as np

_FLOOR = 1e-12


def _factor(S):
    """R with S = R R' for a symmetric positive semidefinite S."""
    w, V = np.linalg.eigh((S + S.T) / 2)
    if w.size and w[0] < -1e-9 * max(1.0, w[-1]):
        raise ValueError("Sigma_S must be positive semidefinite")
    return V * np.sqrt(np.clip(w, 0.0, None))


class AssayProblem:
    """Sensitivities ``H`` (p, r), nuisance ``Sigma_N`` (p, p), signal prior ``Sigma_S``, costs."""

    def __init__(self, H, Sigma_N, Sigma_S=None, cost=None):
        H = np.asarray(H, dtype=float)
        self.H = H[:, None] if H.ndim == 1 else H
        self.p, self.r = self.H.shape
        self.Sigma_N = np.asarray(Sigma_N, dtype=float)
        if self.Sigma_N.shape != (self.p, self.p):
            raise ValueError("Sigma_N must be p x p")
        self.diag_N = np.diag(self.Sigma_N).copy()
        if np.any(self.diag_N <= 0):
            raise ValueError("every assay needs positive nuisance variance")
        self.Sigma_S = np.eye(self.r) if Sigma_S is None else np.atleast_2d(np.asarray(Sigma_S, dtype=float))
        self.HR = self.H @ _factor(self.Sigma_S)
        self.cost = np.ones(self.p) if cost is None else np.asarray(cost, dtype=float)
        if self.cost.shape != (self.p,) or np.any(self.cost <= 0):
            raise ValueError("cost must be p positive numbers")


def information(problem, panel):
    """I(A) in nats from one Cholesky factorisation, without any incremental state."""
    A = list(panel)
    if not A:
        return 0.0
    L = np.linalg.cholesky(problem.Sigma_N[np.ix_(A, A)])
    W = np.linalg.solve(L, problem.HR[A])
    return 0.5 * float(np.linalg.slogdet(np.eye(problem.r) + W.T @ W)[1])


class SchurState:
    """A panel with its inverse nuisance block, updated in O(|A|^2) per added or removed assay."""

    def __init__(self, problem, panel=()):
        self.problem = problem
        self.panel = []
        self.Kinv = np.zeros((0, 0))
        self.J = np.zeros((problem.r, problem.r))
        for i in panel:
            self.add(i)

    def _pieces(self, i):
        pr, A = self.problem, self.panel
        w = self.Kinv @ pr.Sigma_N[A, i]
        u = max(pr.diag_N[i] - pr.Sigma_N[A, i] @ w, _FLOOR * pr.diag_N[i])
        return w, u, pr.HR[i] - w @ pr.HR[A]

    def marginal_gain(self, i):
        """I(A + i) - I(A) for one assay."""
        _, u, g = self._pieces(i)
        x = np.linalg.solve(np.eye(self.problem.r) + self.J, g)
        return 0.5 * float(np.log1p(max(g @ x, 0.0) / u))

    def add(self, i):
        if i in self.panel:
            raise ValueError("assay already in the panel")
        w, u, g = self._pieces(i)
        k = len(self.panel)
        K = np.empty((k + 1, k + 1))
        K[:k, :k] = self.Kinv + np.outer(w, w) / u
        K[:k, k] = K[k, :k] = -w / u
        K[k, k] = 1.0 / u
        self.Kinv = K
        self.J = self.J + np.outer(g, g) / u
        self.panel.append(int(i))
        return self

    def remove(self, i):
        j = self.panel.index(i)
        keep = [t for t in range(len(self.panel)) if t != j]
        c = self.Kinv[keep, j]
        # J loses exactly the rank-one term that adding i last would have contributed.
        d = self.Kinv[j] @ self.problem.HR[self.panel]
        self.J = self.J - np.outer(d, d) / self.Kinv[j, j]
        self.Kinv = self.Kinv[np.ix_(keep, keep)] - np.outer(c, c) / self.Kinv[j, j]
        self.panel.pop(j)
        return self

    def residuals(self):
        """For all assays: residual nuisance variance u, residual sensitivity G, solve weights W."""
        pr, A = self.problem, self.panel
        C = pr.Sigma_N[A]
        W = self.Kinv @ C
        u = np.maximum(pr.diag_N - np.einsum("ij,ij->j", C, W), _FLOOR * pr.diag_N)
        return u, pr.HR - W.T @ pr.HR[A], W

    def gains_all(self):
        """Marginal gains of all p assays; panel members get -inf."""
        u, G, _ = self.residuals()
        M = np.linalg.inv(np.eye(self.problem.r) + self.J)
        out = 0.5 * np.log1p(np.maximum(np.einsum("ij,jk,ik->i", G, M, G), 0.0) / u)
        out[self.panel] = -np.inf
        return out

    def pair_gains(self, candidates=None):
        """I(A + i + j) - I(A) for all pairs of candidates, as a symmetric matrix."""
        pr, A = self.problem, self.panel
        c = np.arange(pr.p) if candidates is None else np.asarray(candidates)
        u, G, W = self.residuals()
        U = pr.Sigma_N[np.ix_(c, c)] - pr.Sigma_N[np.ix_(A, c)].T @ W[:, c]
        G, u = G[c], u[c]
        GMG = G @ np.linalg.inv(np.eye(pr.r) + self.J) @ G.T
        v = u + np.diag(GMG)
        # log det of each 2x2 block, as variances times (1 - correlation^2), before and after.
        corr_v = (U + GMG) / np.sqrt(v)[:, None] / np.sqrt(v)
        corr_u = U / np.sqrt(u)[:, None] / np.sqrt(u)
        rest = np.maximum(1 - corr_v * corr_v, _FLOOR) / np.maximum(1 - corr_u * corr_u, _FLOOR)
        one = 0.5 * np.log(v / u)
        out = np.maximum(0.5 * np.log(rest) + one[:, None] + one, 0.0)
        np.fill_diagonal(out, -np.inf)
        inside = np.isin(c, A)
        out[inside, :] = out[:, inside] = -np.inf
        return out


@dataclass
class PanelDesign:
    panel: list
    information: float
    cost: float
    method: str
    trace: list = field(default_factory=list)
    evaluations: int = 0


def _finish(problem, panel, method, trace=(), evaluations=0):
    panel = [int(i) for i in panel]
    return PanelDesign(panel, information(problem, panel), float(problem.cost[panel].sum()), method,
                       list(trace), int(evaluations))


def greedy(problem, k=None, budget=None, per_cost=False, pairs=True, start=()):
    """Forward selection by marginal gain, or by gain per unit cost.

    With ``pairs`` a step may add two assays when their joint gain per slot (or per unit cost) beats
    the best single assay. This is what lets a zero-signal reference assay enter together with the
    contaminated assay it cleans.
    """
    if k is None and budget is None:
        raise ValueError("give k, budget or both")
    k = problem.p if k is None else min(int(k), problem.p)
    left = np.inf if budget is None else float(budget)
    state, trace, evals = SchurState(problem, start), [], 0
    left -= float(problem.cost[state.panel].sum())
    c = problem.cost
    while len(state.panel) < k:
        gain = state.gains_all()
        evals += problem.p
        gain[c > left + 1e-12] = -np.inf
        rate = gain / c if per_cost else gain
        i = int(np.argmax(rate))
        if not np.isfinite(rate[i]):
            break
        step, best, got = [i], rate[i], gain[i]
        if pairs and k - len(state.panel) >= 2:
            pg = state.pair_gains()
            evals += problem.p * (problem.p - 1) // 2
            cc = c[:, None] + c[None, :]
            pg[cc > left + 1e-12] = -np.inf
            pr = pg / cc if per_cost else pg / 2.0
            a, b = divmod(int(np.argmax(pr)), problem.p)
            if pr[a, b] > best * (1 + 1e-9):
                step, got = [a, b] if gain[a] >= gain[b] else [b, a], pg[a, b]
        if got <= 1e-15:
            break
        for j in step:
            state.add(j)
            left -= c[j]
        trace.append((tuple(step), float(got)))
    name = "greedy" + ("+cost" if per_cost else "") + ("+pairs" if pairs else "")
    return _finish(problem, state.panel, name, trace, evals)


def lazy_greedy(problem, k):
    """One-step greedy with lazy evaluation that stays exact without submodularity.

    ``v_i(A) = Var(y_i | y_A)`` can only fall as ``A`` grows, and ``u_i(A) = Var(y_i | y_A, s)`` can
    never fall below its value given all other assays, ``1 / (Sigma_N^-1)_ii``. So
    ``1/2 log(v_i / u_i_min)`` bounds every future gain of ``i``.
    """
    u_min = np.maximum(1.0 / np.diag(np.linalg.inv(problem.Sigma_N)), _FLOOR * problem.diag_N)
    v0 = problem.diag_N + np.einsum("ij,ij->i", problem.HR, problem.HR)
    heap = [(-0.5 * np.log(v0[i] / u_min[i]), i) for i in range(problem.p)]
    heapq.heapify(heap)
    state, trace, evals = SchurState(problem), [], 0
    while len(state.panel) < min(k, problem.p):
        M = np.linalg.inv(np.eye(problem.r) + state.J)
        best, best_i, seen = -np.inf, -1, []
        while heap and -heap[0][0] >= best - 1e-13:
            _, i = heapq.heappop(heap)
            _, u, g = state._pieces(i)
            q = max(float(g @ M @ g), 0.0)
            gain = 0.5 * float(np.log1p(q / u))
            evals += 1
            seen.append((-0.5 * np.log((u + q) / u_min[i]), i))
            if gain > best + 1e-13 or (abs(gain - best) <= 1e-13 and i < best_i):
                best, best_i = gain, i
        for item in seen:
            if item[1] != best_i:
                heapq.heappush(heap, item)
        if best <= 1e-15:
            break
        state.add(best_i)
        trace.append(((best_i,), best))
    return _finish(problem, state.panel, "lazy_greedy", trace, evals)


def swap_refine(problem, panel, budget=None, max_swaps=200, tol=1e-9):
    """Best-improvement local search: replace one assay at a time while I(A) rises."""
    panel = list(panel)
    cap = np.inf if budget is None else float(budget) + 1e-12
    current, evals, swaps = information(problem, panel), 0, 0
    while swaps < max_swaps and panel:
        spent, best = problem.cost[panel].sum(), (current + tol, None, None)
        full = SchurState(problem, panel)
        base_J, base_K = full.J, full.Kinv
        for i in panel:
            full.panel, full.J, full.Kinv = list(panel), base_J, base_K
            full.remove(i)
            gain = full.gains_all()
            evals += problem.p
            gain[i] = -np.inf
            gain[spent - problem.cost[i] + problem.cost > cap] = -np.inf
            j = int(np.argmax(gain))
            value = 0.5 * np.linalg.slogdet(np.eye(problem.r) + full.J)[1] + gain[j]
            if value > best[0]:
                best = (value, i, j)
        if best[1] is None:
            break
        candidate = [t for t in panel if t != best[1]] + [best[2]]
        value = information(problem, candidate)
        if value <= current + tol:
            break
        panel, current, swaps = candidate, value, swaps + 1
    out = _finish(problem, panel, "swap", evaluations=evals)
    out.trace = [("swaps", swaps)]
    return out


def design_panel(problem, k, pairs=True, swap=True):
    """Panel of ``k`` assays: the better of one-step and pair-aware greedy, each refined by swaps."""
    runs = [greedy(problem, k, pairs=False)] + ([greedy(problem, k, pairs=True)] if pairs else [])
    if swap:
        runs = [swap_refine(problem, run.panel) for run in runs]
    best = max(runs, key=lambda run: run.information)
    best.method = "schureig"
    return best


def design_budget(problem, budget, k_max=None, pairs=True, swap=True):
    """Panel within a cost budget: the best of gain-per-cost and plain greedy, refined by swaps.

    Gain-per-cost greedy alone can be arbitrarily poor, so both orders are tried. After the swaps any
    money left over is offered to one more greedy pass.
    """
    runs = []
    for per_cost in (True, False):
        for use_pairs in ((False, True) if pairs else (False,)):
            run = greedy(problem, k_max, budget, per_cost=per_cost, pairs=use_pairs)
            if swap:
                run = swap_refine(problem, run.panel, budget)
                run = greedy(problem, k_max, budget, per_cost=per_cost, pairs=False, start=run.panel)
            runs.append(run)
    best = max(runs, key=lambda run: run.information)
    best.method = "schureig_budget"
    return best
