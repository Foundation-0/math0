"""Deterministic binary64 counterexamples. Keep floating arithmetic out of the proofs."""

import sys
from fractions import Fraction as Q
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from markovcert.codec import require, same


def barbell(k, bridge):
    """Uniform steps inside each block, replacing some holding mass by one bridge."""
    require(type(k) is int and k >= 2 and type(bridge) is Q and 0 < bridge <= Q(1, k),
            "invalid barbell parameters")
    n = 2 * k
    matrix = [[Q(int(i // k == j // k), k) for j in range(n)] for i in range(n)]
    for i, j in [(k - 1, k), (k, k - 1)]:
        matrix[i][i] -= bridge
        matrix[i][j] += bridge
    for i, row in enumerate(matrix):
        require(sum(row) == 1 and min(row) >= 0, "transition mass")
        require(all(x == matrix[j][i] for j, x in enumerate(row)), "uniform balance")
    return matrix


def _power():
    # The integer vector after t steps has common denominator scale**t.
    # Block sums avoid a dense big-integer matrix product at every step.
    scale, k, steps = 10**10, 4, 4096
    matrix = barbell(k, Q(1, scale))
    weights = [[float(p) for p in row] for row in matrix]
    exact = [1] + [0] * (2 * k - 1)
    approx = list(map(float, exact))
    for _ in range(steps):
        net = exact[k - 1] - exact[k]
        exact = ([sum(exact[:k]) * (scale // k)] * k
                 + [sum(exact[k:]) * (scale // k)] * k)
        exact[k - 1] -= net
        exact[k] += net
        dest = [0.0] * (2 * k)
        for v, row in zip(approx, weights):
            for j, value in enumerate(row):
                dest[j] += v * value
        approx = dest
    require(min(exact) > 0 and sum(exact) == scale**steps, "integer rollout mass")
    # Measure the stored vector exactly, even for errors smaller than one ulp.
    drift = sum(map(Q, approx)) - 1
    require(drift != 0, "expected rounded mass loss")
    return {"id": "drift-power", "kind": "drift", "k": k, "bridge": str(Q(1, scale)),
            "steps": steps, "exact_mass": "1", "binary64": [x.hex() for x in approx],
            "mass_error": str(drift)}


def _rayleigh():
    k, bridge = 9, Q(1, 10**18)
    matrix = barbell(k, bridge)
    x = [1] * k + [-1] * k
    exact, approx = Q(), 0.0
    for xi, row in zip(x, matrix):
        exact += xi * sum(p * xj for p, xj in zip(row, x))
        value = 0.0
        for p, xj in zip(row, x):
            value += float(p) * xj
        approx += xi * value
    bound = 1 - exact / len(x)
    rounded = 1.0 - approx / len(x)
    require(sum(x) == 0 and bound == 2 * bridge / k and rounded < 0 < bound,
            "expected Rayleigh sign reversal")
    return {"id": "drift-rayleigh", "kind": "drift", "k": k, "bridge": str(bridge),
            "rayleigh_gap_upper": str(bound), "binary64": rounded.hex()}


def _thomas(n, p, q, left, right):
    """Eliminate a tridiagonal ruin system, keeping both boundaries explicit."""
    above = [0.0] * n
    rhs = [left] + [0.0] * (n - 1) + [right]
    for i in range(1, n):
        pivot = 1.0 - q * above[i - 1]
        above[i] = p / pivot
        rhs[i] = q * rhs[i - 1] / pivot
    for i in range(n - 1, 0, -1):
        rhs[i] += above[i] * rhs[i + 1]
    return rhs


def _ruin():
    n, p = 180, Q(99, 100)
    q = 1 - p
    win = _thomas(n, float(p), float(q), 0.0, 1.0)
    loss = _thomas(n, float(p), float(q), 1.0, 0.0)
    r = q / p
    exact = [(r**i - r**n) / (1 - r**n) for i in range(n + 1)]
    require(exact[0] == 1 and exact[-1] == 0, "wrong boundaries")
    for i in range(1, n):
        require(exact[i] == q * exact[i - 1] + p * exact[i + 1], "loss residual")
    error = Q(win[1]) + Q(loss[1]) - 1
    require(error != 0 and loss[-2] == 0 < exact[-2], "expected underflow and mass error")
    return {"id": "drift-ruin", "kind": "drift", "n": n, "p": str(p),
            "win_1": win[1].hex(), "loss_1": loss[1].hex(), "mass_error_1": str(error),
            "loss_penultimate": str(exact[-2]), "binary64": loss[-2].hex()}


CASES = {"drift-power": _power, "drift-rayleigh": _rayleigh, "drift-ruin": _ruin}


def records():
    return [case() for case in CASES.values()]


def verify(record):
    """Replay both computations, including the order of rounded operations."""
    require(sys.float_info.mant_dig == 53 and sys.float_info.radix == 2
            and sys.float_info.max_exp == 1024, "binary64 required")
    require(type(record) is dict and type(record.get("id")) is str
            and record["id"] in CASES, "unknown drift example")
    require(same(record, CASES[record["id"]]()), "drift replay mismatch")


if __name__ == "__main__":
    for item in records():
        verify(item)
