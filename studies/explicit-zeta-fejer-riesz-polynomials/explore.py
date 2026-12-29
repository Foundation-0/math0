"""Rational search for conductor and height directions, at fixed degree."""

from math import isqrt

from dual_search import S, solve


def r2_score(r, b):
    # Cubed cost to within integer search precision. The verifier brackets
    # the angle again, using independent polynomial inequalities.
    lo, hi = S // 2, 3 * S // 2
    while hi - lo > 1:
        u = (hi + lo) // 2
        c = t = S
        for i in range(2, 36, 2):
            t = -t * u * u // (S * S * i * (i - 1))
            c += t
        v = t = u
        for i in range(3, 37, 2):
            t = -t * u * u // (S * S * i * (i - 1))
            v += t
        if v**3 > r * (S * v - u * c):
            lo = u
        else:
            hi = u
    return b * b * (S + b) * S**4 // c**6


def explore(which, d):
    costs = [
        S if which in ("disc", "kv", "landau") or k % int(which) else S // 2
        for k in range(1, d + 1)
    ]
    best = None
    for step in (50, 5, 1):
        rows = (
            range(16200, 18201, step)
            if best is None
            else range(best[1] - step * 8, best[1] + step * 8 + 1, step)
        )
        for j in rows:
            f = j * S // 10000
            a, _ = solve(d, f, costs[1:], 20000)
            s = sum(c * v for c, v in zip(costs, a[1:])) // S
            if which == "kv":
                score = r2_score(f, s)
            else:
                score = ((S if which == "disc" else 0) + s) * S * S // (isqrt(f * S) - S) ** 2
            if best is None or score < best[0]:
                best = score, j
    print(which, d, best[1], best[0] * 10**9 // S, flush=True)


def landau_scan(d):
    # Fixed-ratio LP lower surrogates. Only the recovered squares give
    # feasible upper bounds. Return five nearby candidates for recovery.
    trials = []
    for j in range(173670 if d == 20 else 173690, 173791, 5):
        f = j * S // 100000
        a, _ = solve(d, f, tol=1000)
        trials.append((sum(a[1:]) * S * 10**12 // (isqrt(f * S) - S) ** 2, j))
    return sorted(trials)[:5]


if __name__ == "__main__":
    import sys

    if sys.argv[1:]:
        for n in sys.argv[1:]:
            print(n, landau_scan(int(n)), flush=True)
        sys.exit(0)
    for what in ("kv", "disc", "2", "3", "4", "6"):
        explore(what, 60 if what in ("kv", "disc") else 40)
