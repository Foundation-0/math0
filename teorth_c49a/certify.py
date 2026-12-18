"""Generate and check tight bounds for both 15-bit transfer matrices."""

import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
SEED = "904797776488631220fde8db15f98fe2764b28ce18496e0cc928ccbc0388756f"
SCALE = 10**18


def transfer(path):
    data = path.read_bytes()
    if path.name == "gupta.txt" and hashlib.sha256(data).hexdigest() != SEED:
        raise ValueError("unexpected reference automaton")
    values = iter(map(int, data.split()))
    n = next(values)
    for _ in range(3 * next(values)):
        next(values)
    m = [[0] * n for _ in range(n)]
    for _ in range(next(values)):
        i, j, count = next(values), next(values), next(values)
        words = {next(values) for _ in range(count)}
        if m[i][j] or len(words) != count or count < 1:
            raise ValueError("invalid edge list")
        m[i][j] = count
    if next(values, None) is not None:
        raise ValueError("trailing data")
    return m


def multiply(m, v):
    return [sum(row[j] * v[j] for j in range(len(m))) for row in m]


def certify(m):
    n = len(m)
    v = [1] * n
    for _ in range(96):
        v = multiply(m, v)
    # Compact integer witness. Only the inequalities below matter.
    top = max(v)
    v = [(x * 10**24 + top // 2) // top for x in v]
    if min(v) <= 0:
        raise ValueError("nonpositive witness")
    w = multiply(m, v)
    q = 10**21
    p = min(q * y // x for x, y in zip(v, w))
    if any(q * y < p * x for x, y in zip(v, w)):
        raise ValueError("failed lower estimate")

    lo, hi = SCALE, 2 * SCALE
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if q * mid**15 < p * SCALE**15:
            lo = mid
        else:
            hi = mid
    if q * lo**15 >= p * SCALE**15:
        raise ValueError("rate below claimed interval")
    if any(SCALE**15 * y >= hi**15 * x for x, y in zip(v, w)):
        raise ValueError("upper estimate too weak")

    terminal = [1, 1] + [0] * (n - 2)
    for k in range(1, n + 1):
        terminal = multiply(m, terminal)
        if min(terminal) > 0:
            break
    else:
        raise ValueError("missing terminal path")
    d = max((x + t - 1) // t for x, t in zip(v, terminal))
    return dict(n=n, M=m, subEig=v, P_num=p, Q_den=q, K0_init=k,
                D_init=d, bound_num=lo, bound_den=SCALE, bound=f"{lo}/{SCALE}")


def main():
    old = certify(transfer(ROOT.joinpath("gupta.txt")))
    new = certify(transfer(ROOT.joinpath("automaton.txt")))
    a, b = old["bound_num"], new["bound_num"]
    if not a + 1 < 1571642688887 * 10**6 < b:
        raise ValueError("no strict separation")
    if (ROOT.joinpath("certificate.json")).read_text(encoding="ascii") != render(new):
        raise ValueError("certificate differs from recomputation")
    # Check each leading principal submatrix of the final matrix.
    for size in range(8, new["n"]):
        m = [row[:size] for row in new["M"][:size]]
        r = certify(m)["bound_num"]
        print(f"{size} states, {sum(map(sum, m))} words, {r}/{SCALE} < rate < {r+1}/{SCALE}")
    u = [1, 1] + [0] * (new["n"] - 2)
    m = new["M"]
    mt = list(zip(*m))
    left = multiply(mt, multiply(mt, u))
    right = multiply(m, multiply(m, u))
    if min(left) < 1 or min(right) < 1 or new["K0_init"] != 2:
        raise ValueError("two-step cover")
    if any(x > new["D_init"] * y for x, y in zip(new["subEig"], right)):
        raise ValueError("insufficient cover")
    print("Two-step start and finish minima", min(left), min(right))
    # Bernoulli's inequality applied to (lambda / (b/SCALE)^15)^t.
    # This gives a finite witness at k = t + K, in addition to the limit.
    k = new["K0_init"]
    t = 2**100
    start = sum(new["subEig"][:2])
    num, den = new["P_num"] * SCALE**15, new["Q_den"] * b**15
    if start * (den + t * (num - den)) * SCALE**(15*k + 2) <= (
            new["D_init"] * den * b**(15*k + 2)):
        raise ValueError("finite count")
    print(f"More than ({b}/{SCALE})^n sets at n = {15*(t+k)+2}")
    print(f"{a}/{SCALE} < old rate < {a + 1}/{SCALE}")
    print(f"{b}/{SCALE} < new rate < {b + 1}/{SCALE}")
    print(f"{b - a - 1}/{SCALE} < gain < {b - a + 1}/{SCALE}")


def render(c):
    return json.dumps(c, indent=2) + "\n"


if __name__ == "__main__":
    main()
