"""Exact verification on a finite filtration with a single initial atom.

A row gives one value per outcome. A process or filtration gives one row
per time, starting at zero. Labels identify atoms within a row only.
"""

from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import count
from operator import eq, ge, le


Row = tuple[Fraction, ...]
Process = tuple[Row, ...]
Partition = tuple[tuple[int, ...], ...]
_RELATION = {"martingale": eq, "submartingale": ge, "supermartingale": le}


def _sequence(values) -> tuple:
    if isinstance(values, (str, bytes, bytearray)) or not isinstance(values, Sequence):
        raise ValueError("expected an ordered sequence")
    return tuple(values)


def _rational(x) -> Fraction:
    if type(x) not in (int, Fraction):
        raise ValueError("expected an integer or Fraction")
    return Fraction(x)


def _measurable(row, partition: Partition) -> bool:
    return all(row[i] == row[cell[0]] for cell in partition for i in cell)


def _exp_certificate(x: Fraction, probability: Fraction) -> tuple[Fraction, Fraction]:
    """Prove probability <= exp(-x) for x > 0 by bounding exp(x).

    The terms after term k shrink by factors at most r = x/(k+1).
    Once r < 1 a geometric sum bounds the remainder. Strict separation
    from a rational probability follows from irrationality of exp(-x).
    """
    term = total = Fraction(1)
    for k in count(1):
        term *= x / k
        total += term
        if probability * total >= 1:
            raise ValueError("tail exceeds Azuma bound")
        ratio = x / (k + 1)
        if ratio < 1:
            remainder = term * ratio / (1 - ratio)
            if remainder * (1 << 40) <= total and probability * (total + remainder) <= 1:
                return 1 / (total + remainder), 1 / total


@dataclass(frozen=True, slots=True, init=False)
class Filtration:
    """Positive exact path masses and nested partitions of the same outcomes."""

    probabilities: Row
    atoms: tuple[tuple[int, ...], ...]
    _cells: tuple[Partition, ...] = field(repr=False)

    def __init__(self, probabilities, atoms):
        weights = tuple(_rational(p) for p in _sequence(probabilities))
        if any(p <= 0 for p in weights) or sum(weights) != 1:
            raise ValueError("path weights must be positive and sum to one")
        labels = tuple(_sequence(row) for row in _sequence(atoms))
        if not labels:
            raise ValueError("missing initial partition")
        partitions = []
        for t, row in enumerate(labels):
            if len(row) != len(weights):
                raise ValueError("partition size differs from path count")
            groups = {}
            for i, label in enumerate(row):
                if type(label) is not int or label < 0:
                    raise ValueError("atom labels must be nonnegative integers")
                groups.setdefault(label, []).append(i)
            cells = tuple(tuple(group) for group in groups.values())
            if t == 0 and len(cells) != 1:
                raise ValueError("the initial partition must have one atom")
            if t > 0 and not _measurable(labels[t - 1], cells):
                raise ValueError(f"partition at time {t} merges earlier atoms")
            partitions.append(cells)
        object.__setattr__(self, "probabilities", weights)
        object.__setattr__(self, "atoms", labels)
        object.__setattr__(self, "_cells", tuple(partitions))

    @property
    def horizon(self) -> int:
        return len(self.atoms) - 1

    def _row(self, row) -> Row:
        values = _sequence(row)
        if len(values) != len(self.probabilities):
            raise ValueError("row size differs from path count")
        return tuple(_rational(x) for x in values)

    def _adapted(self, process) -> Process:
        rows = _sequence(process)
        if len(rows) != len(self.atoms):
            raise ValueError("process length differs from filtration length")
        values = tuple(self._row(row) for row in rows)
        for t, row in enumerate(values):
            if not _measurable(row, self._cells[t]):
                raise ValueError(f"process is not adapted at time {t}")
        return values

    def expect(self, row) -> Fraction:
        """Integrate one random variable over all outcomes."""
        return sum(p * x for p, x in zip(self.probabilities, self._row(row)))

    def conditional(self, row, t: int) -> Row:
        """Return E[row | F_t] repeated over the members of each atom."""
        if type(t) is not int or not 0 <= t <= self.horizon:
            raise ValueError("conditioning time outside the filtration")
        values = self._row(row)
        p = self.probabilities
        means = list(values)
        for cell in self._cells[t]:
            mass = sum(p[i] for i in cell)
            mean = sum(p[i] * values[i] for i in cell) / mass
            for i in cell:
                means[i] = mean
        return tuple(means)

    def _checked(self, process, kind) -> Process:
        if type(kind) is not str or kind not in _RELATION:
            raise ValueError("unknown process kind")
        rows = self._adapted(process)
        for t, future in enumerate(rows[1:]):
            means = self.conditional(future, t)
            if not all(_RELATION[kind](m, x) for m, x in zip(means, rows[t])):
                raise ValueError(f"{kind} condition failed at time {t}")
        return rows

    def check(self, process, kind="martingale") -> None:
        """Verify adaptedness and the given one-step relation on every atom."""
        self._checked(process, kind)

    def decompose(self, process) -> tuple[Process, Process]:
        """Construct M, A with X = X_0 + M + A and M_0 = A_0 = 0."""
        x = self._adapted(process)
        zero = (Fraction(0),) * len(self.probabilities)
        martingale, drift = [zero], [zero]
        for t, future in enumerate(x[1:]):
            means = self.conditional(future, t)
            drift.append(tuple(a + m - y for a, m, y in zip(drift[t], means, x[t])))
            martingale.append(tuple(y - x0 - a for y, x0, a in zip(future, x[0], drift[-1])))
        return tuple(martingale), tuple(drift)

    def check_decomposition(self, process, martingale, drift) -> None:
        """Verify the defining constraints, which force a unique solution.

        Conditioning each increment forces A_t-A_{t-1} to equal the
        conditional mean increment of X. A_0 then fixes A and hence M.
        """
        x, m, a = map(self._adapted, (process, martingale, drift))
        if any(m[0]) or any(a[0]):
            raise ValueError("martingale and drift must start at zero")
        for t in range(1, self.horizon + 1):
            if not _measurable(a[t], self._cells[t - 1]):
                raise ValueError(f"drift is not predictable at time {t}")
            for y, start, z, b in zip(x[t], x[0], m[t], a[t]):
                if y != start + z + b:
                    raise ValueError(f"decomposition identity failed at time {t}")
        self.check(m)

    def _stops(self, tau) -> tuple[int, ...]:
        times = _sequence(tau)
        if len(times) != len(self.probabilities):
            raise ValueError("expected one stopping time per outcome")
        if any(type(t) is not int or not 0 <= t <= self.horizon for t in times):
            raise ValueError("stopping time must be an integer in the horizon")
        for t, cells in enumerate(self._cells):
            if not _measurable(tuple(s == t for s in times), cells):
                raise ValueError(f"stopping event is not measurable at time {t}")
        return times

    def check_stop(self, tau) -> None:
        """Check membership of every event {tau = t} in F_t."""
        self._stops(tau)

    def optional(self, process, tau) -> Fraction:
        """Check bounded stopping by verifying the entire stopped martingale."""
        x = self._checked(process, "martingale")
        times = self._stops(tau)
        stopped = tuple(
            tuple(x[min(t, s)][i] for i, s in enumerate(times))
            for t in range(self.horizon + 1)
        )
        self.check(stopped)
        mean = self.expect(stopped[-1])
        if mean != x[0][0]:
            raise ValueError("stopped mean differs from the start")
        return mean

    def _nonnegative(self, process, kind) -> Process:
        x = self._checked(process, kind)
        if any(y < 0 for row in x for y in row):
            raise ValueError("expected a nonnegative process")
        return x

    def _maximal(self, process, threshold, kind) -> tuple[Fraction, Fraction, Fraction]:
        x = self._nonnegative(process, kind)
        c = _rational(threshold)
        if c <= 0:
            raise ValueError("threshold must be positive")
        # Stop at the first crossing, or at the horizon if no crossing occurs.
        stopped = tuple(next((y for y in path if y >= c), path[-1]) for path in zip(*x))
        probability = self.expect(tuple(int(y >= c) for y in stopped))
        if kind == "submartingale":
            middle = self.expect(tuple(z if y >= c else 0 for y, z in zip(stopped, x[-1])))
            limit = self.expect(x[-1])
        else:
            middle = self.expect(stopped)
            limit = x[0][0]
        if not c * probability <= middle <= limit:
            raise ValueError("maximal inequality failed")
        return probability, c * probability, limit

    def doob(self, process, threshold) -> tuple[Fraction, Fraction, Fraction]:
        """Return crossing probability, c times that probability, and E[X_T]."""
        return self._maximal(process, threshold, "submartingale")

    def ville(self, process, threshold) -> tuple[Fraction, Fraction, Fraction]:
        """Return crossing probability, c times that probability, and X_0."""
        return self._maximal(process, threshold, "supermartingale")

    def l2(self, process) -> tuple[Fraction, Fraction]:
        """Check the integrated maximal bound and its L² consequence."""
        x = self._nonnegative(process, "submartingale")
        peaks = tuple(max(path) for path in zip(*x))
        lhs = self.expect(tuple(y * y for y in peaks))
        mixed = self.expect(tuple(y * z for y, z in zip(peaks, x[-1])))
        rhs = 4 * self.expect(tuple(z * z for z in x[-1]))
        if lhs > 2 * mixed or lhs > rhs:
            raise ValueError("quadratic maximal inequality failed")
        return lhs, rhs

    def azuma(self, process, bounds, deviation) -> tuple[Fraction, Fraction, Fraction]:
        """Check a one-sided Azuma-Hoeffding bound for a supermartingale.

        Require deterministic absolute increment bounds b_t and deviation d.
        Return P(X_T-X_0 >= d) and a rational enclosure of exp(-d²/(2 sum b_t²)).
        """
        x = self._checked(process, "supermartingale")
        b = tuple(_rational(v) for v in _sequence(bounds))
        d = _rational(deviation)
        if len(b) != self.horizon or any(v < 0 for v in b) or not any(b) or d <= 0:
            raise ValueError("need nonnegative bounds with positive square sum and d > 0")
        for t, bound in enumerate(b):
            if any(abs(y - z) > bound for y, z in zip(x[t + 1], x[t])):
                raise ValueError(f"increment exceeds bound at time {t + 1}")
        probability = self.expect(tuple(int(y - x[0][0] >= d) for y in x[-1]))
        exponent = d * d / (2 * sum(v * v for v in b))
        # Cauchy bounds the largest possible displacement. Avoid a Taylor
        # expansion for arbitrarily large deviations by using exp(x) >= 1+x.
        if exponent > Fraction(self.horizon, 2):
            if probability:
                raise ValueError("positive probability for an impossible deviation")
            return probability, Fraction(0), 1 / (1 + exponent)
        return (probability, *_exp_certificate(exponent, probability))
