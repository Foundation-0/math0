"""Exact Diophantine wave rounding and wave-slack allocation (int / Fraction only).

W(s) = ceil(w s / P),  slack r(s) = P W(s) - w s = (-w s) mod P,
C(s) = W(s)/s + alpha (1 - 1/s) = w/P + alpha + (r(s) - alpha P)/(P s),   rho(s) = w s/(P W(s)).
"""
from fractions import Fraction
from itertools import product
from math import gcd

PS = (48, 132, 142)
WIDTHS = (16, 20, 32, 40, 64, 76, 80, 128, 152, 160)


def waves(w, s, P):
    return -((-w * s) // P)


def slack(w, s, P):
    return (-w * s) % P


def cost(w, s, P, alpha):
    return Fraction(waves(w, s, P), s) + Fraction(alpha) * (1 - Fraction(1, s))


def efficiency(w, s, P):
    return Fraction(w * s, P * waves(w, s, P))


def slack_records(w, P, S):
    """Strict running minima (s, r(s)) of the slack for s = 1..S, by the Stern-Brocot /
    subtractive-Euclid walk (upper intermediate convergents of w/P); no scan over s."""
    su, ru = 1, (-w) % P        # best from above: r = -w s mod P
    sl, rl = 1, w % P           # best from below: l =  w s mod P
    out = [(su, ru)]
    if ru == 0:
        return out
    while su + sl <= S:
        s = su + sl
        if ru >= rl:
            su, ru = s, ru - rl
            out.append((su, ru))
            if ru == 0:
                return out
        else:
            sl, rl = s, rl - ru
    return out


def hull(records):
    """Vertices of the lower convex hull of the records (the truncated Klein sail)."""
    h = []
    for s, r in records:
        while len(h) >= 2:
            (s1, r1), (s2, r2) = h[-2], h[-1]
            if (r2 - r1) * (s - s1) >= (r - r1) * (s2 - s1):
                h.pop()
            else:
                break
        h.append((s, r))
    return h


def phase_diagram(w, P, S):
    """[(s, alpha_lo, alpha_hi)]: s is the smallest minimiser of C on [1,S] exactly for
    alpha_lo <= alpha < alpha_hi (alpha_hi = None means +infinity); alpha >= 0."""
    h = hull(slack_records(w, P, S))
    out, hi = [], None
    for k, (s, r) in enumerate(h):
        if k + 1 == len(h):
            lo = Fraction(0)
        else:
            s2, r2 = h[k + 1]
            lo = max(Fraction(0), Fraction(s2 * r - s * r2, P * (s2 - s)))
        if hi is None or lo < hi:
            out.append((s, lo, hi))
        hi = lo
        if lo == 0:
            break
    return out


def optimal_split(w, P, S, alpha):
    """Smallest optimal split factor, from the phase diagram (no search over s)."""
    alpha = Fraction(alpha)
    if alpha < 0:
        raise ValueError("alpha >= 0 required")
    for s, lo, hi in phase_diagram(w, P, S):
        if lo <= alpha and (hi is None or alpha < hi):
            return s
    raise RuntimeError("phase diagram does not cover alpha")


def optimal_split_exhaustive(w, P, S, alpha):
    return min(range(1, S + 1), key=lambda s: (cost(w, s, P, alpha), s))


def best_power_of_two(w, P, S, alpha):
    c = []
    s = 1
    while s <= S:
        c.append(s)
        s *= 2
    return min(c, key=lambda s: (cost(w, s, P, alpha), s))


def upper_farey_neighbour(w, P, S):
    """Smallest fraction >= w/P with denominator <= S (reduced), by scanning denominators."""
    return min(Fraction(waves(w, s, P), s) for s in range(1, S + 1))


# ---------------------------------------------------------------- upgrades
def delta_waves(w, s, P, ratio=2):
    """Closed form for integer ratio: (ratio-1) W - floor(ratio * slack / P)."""
    return (ratio - 1) * waves(w, s, P) - ratio * slack(w, s, P) // P


def delta_waves_general(w, w2, s, P):
    """Any w2 >= w: ceil(((w2-w) s - slack)/P), floored at 0."""
    return max(0, -((slack(w, s, P) - (w2 - w) * s) // P))


def is_free(w, s, P, ratio=2):
    return ratio * w * s <= P


def is_subproportional(w, s, P, ratio=2):
    return ratio * slack(w, s, P) >= P


def allocate(jobs, D):
    """jobs = [(delta_waves, value)], budget D extra waves. Free jobs first, DP on the rest."""
    chosen = [j for j, (d, v) in enumerate(jobs) if d == 0]
    total = sum(jobs[j][1] for j in chosen)
    paid = [(j, d, v) for j, (d, v) in enumerate(jobs) if d > 0]
    best = [0] * (D + 1)
    take = []
    for j, d, v in paid:
        row = [False] * (D + 1)
        for b in range(D, d - 1, -1):
            if best[b - d] + v > best[b]:
                best[b] = best[b - d] + v
                row[b] = True
        take.append(row)
    b = D
    for (j, d, v), row in zip(reversed(paid), reversed(take)):
        if row[b]:
            chosen.append(j)
            b -= d
    return total + best[D], sorted(chosen)


def allocate_exhaustive(jobs, D):
    best = 0
    for bits in product((0, 1), repeat=len(jobs)):
        if sum(d for (d, _), t in zip(jobs, bits) if t) <= D:
            best = max(best, sum(v for (_, v), t in zip(jobs, bits) if t))
    return best


def allocate_two_budgets(jobs, D, M):
    """jobs = [(delta_waves, delta_blocks, value)]; budgets D waves and M blocks."""
    best = [[0] * (M + 1) for _ in range(D + 1)]
    for d, m, v in jobs:
        for b in range(D, d - 1, -1):
            for k in range(M, m - 1, -1):
                best[b][k] = max(best[b][k], best[b - d][k - m] + v)
    return best[D][M]


def allocate_two_exhaustive(jobs, D, M):
    best = 0
    for bits in product((0, 1), repeat=len(jobs)):
        if (sum(j[0] for j, t in zip(jobs, bits) if t) <= D
                and sum(j[1] for j, t in zip(jobs, bits) if t) <= M):
            best = max(best, sum(j[2] for j, t in zip(jobs, bits) if t))
    return best


def allocate_multichoice(options, budget):
    """options[j] = [(exact cost, value), ...]; pick one per job, total cost <= budget.
    Pareto-frontier DP, exact for rational costs. Returns best value or None."""
    front = [(Fraction(0), 0)]
    for opts in options:
        cand = sorted(((c + d, v + u) for c, v in front for d, u in opts if c + d <= budget),
                      key=lambda t: (t[0], -t[1]))
        front, top = [], None
        for c, v in cand:
            if top is None or v > top:
                front.append((c, v))
                top = v
    return front[-1][1] if front else None


def job_options(w, value, P, S, alpha, ratio=2):
    """Undominated (cost, value) choices for a job: each mode at its own optimal split."""
    out = []
    for width, v in ((w, 0), (ratio * w, value)):
        s = optimal_split(width, P, S, alpha)
        out.append((cost(width, s, P, alpha), v))
    return out


def table(S, alpha):
    rows = []
    for P in PS:
        for w in WIDTHS:
            s = optimal_split(w, P, S, alpha)
            t = best_power_of_two(w, P, S, alpha)
            cs, ct = cost(w, s, P, alpha), cost(w, t, P, alpha)
            rows.append((P, w, P // gcd(P, w), s, waves(w, s, P), cs, efficiency(w, s, P), t, ct, ct / cs))
    return rows


if __name__ == "__main__":
    for S, alpha in ((32, Fraction(0)), (32, Fraction(1, 50))):
        print("S_max", S, "alpha", alpha)
        print("P w P/g s* W C* rho pow2 Cpow2 ratio")
        for row in table(S, alpha):
            print(*row)
