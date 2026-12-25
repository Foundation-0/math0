r"""Exact information audit of a finite diagnostic pipeline.

``X`` is the disease state, ``Y`` the baseline evidence, ``E`` a follow-up assay, ``Z`` the reported
score. For every finite joint distribution

    I(X;Z) - I(X;Y) = I(X;E|Y) - I(X;(Y,E)|Z) + I(X;Z|Y,E).

If the score is computed from ``(Y, E)`` and independent randomness only, then ``X -> (Y,E) -> Z``, the
last term is 0, and the gain over ``Y`` is at most ``I(X;E|Y)``. A positive last term means the score
used something that was not declared.

Probabilities are rational. Entropies are kept as rational combinations of logarithms of integers, so
"equal to zero" is decided exactly, by rewriting those integers over a pairwise coprime base.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, log

import numpy as np

_DIGITS = 60


class LogForm:
    """sum_n c_n log(n) with rational c_n and integers n > 1."""

    def __init__(self, terms=None):
        self.terms = {n: c for n, c in (terms or {}).items() if c and n != 1}

    @staticmethod
    def of_log(q, weight=1):
        """weight * log(q) for a positive rational q."""
        q, out = Fraction(q), defaultdict(Fraction)
        out[q.numerator] += Fraction(weight)
        out[q.denominator] -= Fraction(weight)
        return LogForm(out)

    def _combine(self, other, sign):
        out = defaultdict(Fraction, self.terms)
        for n, c in other.terms.items():
            out[n] += sign * c
        return LogForm(out)

    def __add__(self, other):
        return self._combine(other, 1)

    def __sub__(self, other):
        return self._combine(other, -1)

    def is_zero(self):
        base = _coprime_base(self.terms)
        for b in base:
            total = Fraction(0)
            for n, c in self.terms.items():
                e = 0
                while n % b == 0:
                    n //= b
                    e += 1
                total += e * c
            if total:
                return False
        return True

    def decimal(self, digits=_DIGITS):
        with localcontext() as ctx:
            ctx.prec = digits
            return +sum((Decimal(c.numerator) / Decimal(c.denominator) * Decimal(n).ln()
                         for n, c in sorted(self.terms.items())), Decimal(0))

    def sign(self):
        value = self.decimal()
        if abs(value) > Decimal(10) ** (-_DIGITS // 2):
            return 1 if value > 0 else -1
        if self.is_zero():
            return 0
        raise ArithmeticError("nonzero value below working precision")

    def __float__(self):
        return float(self.decimal())


def _coprime_base(numbers):
    """Pairwise coprime integers > 1 over which every input factors completely."""
    base, todo = [], [n for n in numbers if n > 1]
    while todo:
        n = todo.pop()
        if n == 1:
            continue
        for i, b in enumerate(base):
            g = gcd(n, b)
            if g > 1:
                if g == b:
                    todo.append(n // b)
                else:
                    base.pop(i)
                    todo.extend([g, b // g, n // g])
                break
        else:
            base.append(n)
    return base


def as_table(joint, axes):
    """Normalised ``{key: Fraction}`` from a dict of rationals or an integer count array."""
    if isinstance(joint, np.ndarray):
        if not np.issubdtype(joint.dtype, np.integer):
            raise TypeError("arrays must hold integer counts; use Fractions for probabilities")
        items = {tuple(map(int, idx)): int(joint[tuple(idx)]) for idx in np.argwhere(joint != 0)}
        ndim = joint.ndim
    else:
        items = dict(joint)
        ndim = len(next(iter(items)))
    if ndim != axes:
        raise ValueError(f"expected {axes} axes, got {ndim}")
    if any(isinstance(v, float) for v in items.values()):
        raise TypeError("floating-point probabilities cannot be audited exactly; use counts or Fractions")
    if any(v < 0 for v in items.values()):
        raise ValueError("negative mass")
    total = Fraction(sum(Fraction(v) for v in items.values()))
    if total == 0:
        raise ValueError("empty table")
    return {k: Fraction(v) / total for k, v in items.items() if v}


def marginal(table, axes):
    out = defaultdict(Fraction)
    for key, q in table.items():
        out[tuple(key[a] for a in axes)] += q
    return dict(out)


def entropy(table, axes):
    out = LogForm()
    for q in marginal(table, axes).values():
        out = out - LogForm.of_log(q, q)
    return out


def mutual_information(table, a, b, given=()):
    """I(A;B|C) as an exact LogForm; ``a``, ``b``, ``given`` are tuples of axes."""
    a, b, c = tuple(a), tuple(b), tuple(given)
    return entropy(table, a + c) + entropy(table, b + c) - entropy(table, a + b + c) - entropy(table, c)


def bayes_risk(table, x, w, loss=None):
    """Least expected loss of any rule that sees axes ``w``; 0/1 loss by default, so an error rate.

    ``loss[(truth, call)]`` gives other losses.
    """
    states = sorted({key[x] for key in table})
    groups = defaultdict(lambda: defaultdict(Fraction))
    for key, q in table.items():
        groups[tuple(key[a] for a in w)][key[x]] += q
    if loss is None:
        return 1 - sum(max(g.values()) for g in groups.values())
    calls = sorted({c for _, c in loss})
    return sum(min(sum(g[s] * Fraction(loss[s, c]) for s in states) for c in calls) for g in groups.values())


def fano_lower_bound(cond_entropy, m):
    """Smallest error rate compatible with H(X|W) nats for m states."""
    if m < 2 or cond_entropy <= 0:
        return 0.0

    def f(e):
        h = 0.0 if e in (0.0, 1.0) else -e * log(e) - (1 - e) * log(1 - e)
        return h + e * log(m - 1)
    lo, hi = 0.0, 1 - 1 / m
    if cond_entropy >= f(hi):
        return hi
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < cond_entropy else (lo, mid)
    return lo


@dataclass
class AuditReport:
    baseline_information: LogForm           # I(X;Y)
    score_information: LogForm              # I(X;Z)
    new_evidence: LogForm                   # I(X;E|Y)
    compression_loss: LogForm               # I(X;(Y,E)|Z)
    undeclared_information: LogForm         # I(X;Z|Y,E)
    markov: bool
    markov_violation: Fraction
    identity_exact: bool
    bayes_error: dict
    fano_bound: dict
    flags: list = field(default_factory=list)

    @property
    def gain(self):
        return self.score_information - self.baseline_information

    def summary(self):
        f = float
        return {
            "I(X;Y)": f(self.baseline_information), "I(X;Z)": f(self.score_information),
            "I(X;E|Y)": f(self.new_evidence), "I(X;Y,E|Z)": f(self.compression_loss),
            "I(X;Z|Y,E)": f(self.undeclared_information), "gain": f(self.gain),
            "markov": self.markov, "identity_exact": self.identity_exact,
            "bayes_error": {k: str(v) for k, v in self.bayes_error.items()},
            "fano_bound": self.fano_bound, "flags": list(self.flags),
        }


def audit(joint):
    """Audit a joint table over axes ``(X, Y, E, Z)`` given as counts or Fractions."""
    t = as_table(joint, 4)
    X, Y, E, Z = (0,), (1,), (2,), (3,)
    ixy, ixz = mutual_information(t, X, Y), mutual_information(t, X, Z)
    new = mutual_information(t, X, E, Y)
    lost = mutual_information(t, X, Y + E, Z)
    hidden = mutual_information(t, X, Z, Y + E)
    identity = (ixz - ixy - new + lost - hidden).is_zero()

    pxye, pyez, pye = marginal(t, (0, 1, 2)), marginal(t, (1, 2, 3)), marginal(t, (1, 2))
    zs = {}
    for (y, e, z), q in pyez.items():
        zs.setdefault((y, e), []).append((z, q))
    worst = Fraction(0)
    for (x, y, e), q in pxye.items():
        for z, r in zs[y, e]:
            worst = max(worst, abs(t.get((x, y, e, z), Fraction(0)) * pye[y, e] - q * r) / pye[y, e] ** 2)
    markov = worst == 0

    views = {"prior": (), "Y": Y, "Y,E": Y + E, "Z": Z}
    err = {name: bayes_risk(t, 0, w) for name, w in views.items()}
    m = len(marginal(t, X))
    fano = {name: fano_lower_bound(float(entropy(t, X + w) - entropy(t, w)), m) for name, w in views.items()}

    flags = []
    if not markov:
        flags.append("MARKOV_VIOLATION: the score depends on the disease state beyond (Y, E)")
        if (ixz - ixy - new).sign() > 0:
            flags.append("GAIN_EXCEEDS_EVIDENCE: I(X;Z) - I(X;Y) > I(X;E|Y)")
        if err["Z"] < err["Y,E"]:
            flags.append("ERROR_BELOW_FLOOR: the score beats the Bayes error of (Y, E)")
    if new.is_zero():
        flags.append("NO_NEW_EVIDENCE: I(X;E|Y) = 0, so no score of (Y, E) can beat Y")
    elif err["Y,E"] == err["Y"]:
        flags.append("INFORMATIVE_BUT_SAME_ERROR: E adds information but does not lower the Bayes error")
    if not lost.is_zero():
        flags.append("COMPRESSION_LOSS: the score discards information in (Y, E)")
    return AuditReport(ixy, ixz, new, lost, hidden, markov, worst, identity, err, fano, flags)


def prefix_audit(joint):
    """Axes ``(X, P, Y, E)``: what E appears to add when the earlier stage P is left out, and what it adds.

    ``leak`` is true when the apparent gain exceeds the gain given the full record.
    """
    t = as_table(joint, 4)
    apparent = mutual_information(t, (0,), (3,), (2,))
    actual = mutual_information(t, (0,), (3,), (1, 2))
    return {"apparent": apparent, "actual": actual, "leak": (apparent - actual).sign() > 0}


def rank_followups(tables, cost=None):
    """Rank candidate follow-ups, each a table over ``(X, Y, E)``, by I(X;E|Y) per unit cost."""
    rows = []
    for name, joint in tables.items():
        t = as_table(joint, 3)
        gain = mutual_information(t, (0,), (2,), (1,))
        c = 1 if cost is None else cost[name]
        rows.append({"assay": name, "conditional": float(gain), "alone": float(mutual_information(t, (0,), (2,))),
                     "bayes_error": bayes_risk(t, 0, (1, 2)), "per_cost": float(gain) / float(c)})
    return sorted(rows, key=lambda row: (-row["per_cost"], row["assay"]))


def permutation_test(counts, rng, draws=999):
    """Is I(X;E|Y) in a sampled count table (X, Y, E) more than sampling noise?

    The plug-in estimate is biased upwards, so a positive value alone means little. E is permuted
    within each level of Y. Returns ``(plug-in value, mean under the null, p-value)`` in nats.
    """
    counts = np.asarray(counts)
    n = counts.sum()

    def value(c):
        def h(a):
            a = a[a > 0] / n
            return -np.sum(a * np.log(a))
        return h(c.sum(axis=2)) + h(c.sum(axis=0)) - h(c) - h(c.sum(axis=(0, 2)))
    observed, null = value(counts), np.zeros(draws)
    strata = []
    for y in range(counts.shape[1]):
        c = counts[:, y, :]
        strata.append((np.repeat(np.arange(c.shape[0]), c.sum(axis=1)),
                       np.repeat(np.arange(c.shape[1]), c.sum(axis=0))))
    for d in range(draws):
        c = np.zeros_like(counts)
        for y, (xs, es) in enumerate(strata):
            np.add.at(c, (xs, y, rng.permutation(es)), 1)
        null[d] = value(c)
    return float(observed), float(null.mean()), float((1 + np.sum(null >= observed - 1e-12)) / (draws + 1))
