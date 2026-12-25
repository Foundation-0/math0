"""Independent exact check of the Erdos #635 window theorem.

Shares no code with the Lean development. All arithmetic is on Python integers.

For 1 <= t and A in {1..N}, a pair a < b in A conflicts when d = b - a >= t and d | b.
M(t, N) is the largest size of a conflict-free subset of {1..N}. The script computes
M(t, N) exactly (branch and bound on the conflict graph, cross-checked against exhaustive
subset enumeration for small N) and compares it with

    F(t, N) = N                                              if N <= 2t - 1,
    F(t, N) = (N+1)//2 + t - 1 + max(0, N//8 - (t-1)//2)     if N >= 2t.

Every mismatch raises ValueError.
"""

import sys


def conflict(t, a, b):
    if a > b:
        a, b = b, a
    d = b - a
    return d >= t and d > 0 and b % d == 0


def formula(t, n):
    if n <= 2 * t - 1:
        return n
    return (n + 1) // 2 + t - 1 + max(0, n // 8 - (t - 1) // 2)


def neighbours(t, n):
    nb = [0] * (n + 1)
    for b in range(2, n + 1):
        for d in range(max(t, 1), b):
            if b % d == 0:
                a = b - d
                nb[a] |= 1 << b
                nb[b] |= 1 << a
    return nb


def max_independent(t, n):
    nb = neighbours(t, n)
    memo = {}

    def solve(mask):
        if mask == 0:
            return 0
        if mask in memo:
            return memo[mask]
        best_v, best_deg = -1, -1
        m = mask
        while m:
            low = m & -m
            v = low.bit_length() - 1
            m ^= low
            deg = bin(nb[v] & mask).count("1")
            if deg <= 1:
                res = 1 + solve(mask & ~(1 << v) & ~nb[v])
                memo[mask] = res
                return res
            if deg > best_deg:
                best_v, best_deg = v, deg
        v = best_v
        res = max(solve(mask & ~(1 << v)), 1 + solve(mask & ~(1 << v) & ~nb[v]))
        memo[mask] = res
        return res

    full = 0
    for i in range(1, n + 1):
        full |= 1 << i
    return solve(full)


def brute_force(t, n):
    """Largest conflict-free subset by enumerating every subset of {1..n}."""
    pairs = [(a, b) for b in range(1, n + 1) for a in range(1, b) if conflict(t, a, b)]
    best = 0
    for s in range(1 << n):
        size = bin(s).count("1")
        if size <= best:
            continue
        ok = True
        for a, b in pairs:
            if (s >> (a - 1)) & 1 and (s >> (b - 1)) & 1:
                ok = False
                break
        if ok:
            best = size
    return best


def construction(t, n, drop_5t):
    out = []
    for k in range(1, n + 1):
        if k <= 2 * t - 1 or k % 2 == 1 or (k % 8 == 0 and k >= 4 * t):
            if not (drop_5t and k == 5 * t):
                out.append(k)
    return out


def conflict_free(t, xs):
    for i in range(len(xs)):
        for j in range(i + 1, len(xs)):
            if conflict(t, xs[i], xs[j]):
                return False
    return True


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def main():
    stats = {"window": 0, "boundary_exact": 0, "boundary_drop": 0, "upper_only": 0,
             "brute": 0, "constructions": 0, "negative": 0, "first_failure": 0}
    T_MAX, N_CAP = 40, 240

    # 1. exact maxima against F
    for t in range(1, T_MAX + 1):
        for n in range(1, min(6 * t - 1, N_CAP) + 1):
            m = max_independent(t, n)
            f = formula(t, n)
            if n < 5 * t:
                require(m == f, f"window mismatch t={t} N={n}: M={m} F={f}")
                stats["window"] += 1
            elif n == 5 * t:
                if t % 8 == 0:
                    require(m == f - 1, f"boundary drop fails t={t}: M={m} F={f}")
                    stats["boundary_drop"] += 1
                else:
                    require(m == f, f"boundary exact fails t={t}: M={m} F={f}")
                    stats["boundary_exact"] += 1
            else:
                require(m <= f, f"upper bound fails t={t} N={n}: M={m} F={f}")
                stats["upper_only"] += 1

    # 2. exhaustive subset enumeration agrees with branch and bound for small N
    for t in range(1, 7):
        for n in range(1, 15):
            bf = brute_force(t, n)
            mi = max_independent(t, n)
            require(bf == mi, f"brute force {bf} != branch and bound {mi} at t={t} N={n}")
            stats["brute"] += 1

    # 3. the explicit constructions realise the values
    for t in range(1, 41):
        for n in range(1, 5 * t + 1):
            drop = n == 5 * t and t % 8 == 0
            xs = construction(t, n, drop)
            require(conflict_free(t, xs), f"construction not admissible t={t} N={n}")
            want = formula(t, n) - (1 if drop else 0)
            require(len(xs) == want, f"construction size {len(xs)} != {want} at t={t} N={n}")
            stats["constructions"] += 1

    # 4. negative controls
    neg = 0
    # conflicting pairs are rejected
    for t, a, b in [(1, 1, 2), (2, 2, 4), (8, 8, 16), (8, 16, 24), (8, 16, 32), (8, 32, 40),
                    (3, 6, 9), (5, 15, 20)]:
        require(conflict(t, a, b), f"control: ({a},{b}) should conflict for t={t}")
        require(not conflict_free(t, [a, b]), "control: conflicting pair accepted")
        neg += 1
    # non-conflicts are accepted
    for t, a, b in [(2, 1, 2), (8, 7, 14), (8, 9, 17), (1, 3, 5), (4, 5, 9)]:
        require(not conflict(t, a, b), f"control: ({a},{b}) should not conflict for t={t}")
        neg += 1
    # the undropped construction fails at N = 5t when 8 | t (pair (4t, 5t))
    for t in range(8, 41, 8):
        xs = construction(t, 5 * t, False)
        require(not conflict_free(t, xs), f"control: undropped set admissible at t={t}")
        require(4 * t in xs and 5 * t in xs, "control: (4t, 5t) not both present")
        neg += 1
    # sizes above the maximum are impossible: no admissible set of size M + 1 for small N
    for t in range(1, 5):
        for n in range(2, 13):
            m = brute_force(t, n)
            pairs = [(a, b) for b in range(1, n + 1) for a in range(1, b) if conflict(t, a, b)]
            found = False
            for s in range(1 << n):
                if bin(s).count("1") != m + 1:
                    continue
                if all(not ((s >> (a - 1)) & 1 and (s >> (b - 1)) & 1) for a, b in pairs):
                    found = True
                    break
            require(not found, f"control: admissible set of size M+1 at t={t} N={n}")
            neg += 1
    # the window check itself is sensitive: a perturbed formula (F + 1 or F - 1) must be
    # rejected by the same comparison that section 1 applies, on every window pair checked
    for delta in (1, -1):
        for t in range(1, T_MAX + 1):
            for n in range(1, min(5 * t - 1, N_CAP) + 1):
                m = max_independent(t, n)
                caught = False
                try:
                    require(m == formula(t, n) + delta, "perturbed formula")
                except ValueError:
                    caught = True
                require(caught, f"control: perturbed formula F{delta:+d} not rejected t={t} N={n}")
                neg += 1
    # the boundary check is sensitive too: swapping the drop and no-drop cases is rejected
    for t in range(1, T_MAX + 1):
        m = max_independent(t, 5 * t)
        wrong = formula(t, 5 * t) - (0 if t % 8 == 0 else 1)
        require(m != wrong, f"control: swapped boundary law matched at t={t}")
        neg += 1
    # F is not exact at (8, 40), the smallest failure at N = 5t
    require(max_independent(8, 40) == 28 and formula(8, 40) == 29, "control: (8, 40)")
    neg += 1
    # the 12-pair matching certifying M(8, 40) <= 28
    matching = [(8, 16), (9, 18), (10, 20), (12, 24), (14, 28), (15, 30), (17, 34), (19, 38),
                (22, 33), (26, 39), (27, 36), (32, 40)]
    used = [v for p in matching for v in p]
    require(len(set(used)) == 24 and all(conflict(8, a, b) for a, b in matching),
            "control: (8, 40) matching")
    require(40 - len(matching) == 28, "control: matching size")
    neg += 1
    stats["negative"] = neg

    # 5. observation: first N with M(t, N) != F(t, N), for t <= 24 (searched up to N = 8t)
    first = []
    for t in range(1, 25):
        hit = 0
        for n in range(1, 8 * t + 1):
            if max_independent(t, n) != formula(t, n):
                hit = n
                break
        require(hit >= 5 * t, f"first failure below 5t at t={t}")
        first.append((t, hit))
        stats["first_failure"] += 1
    expected = [8, 16, 24, 24, 32, 32, 40, 40, 64, 64, 64, 64, 80, 80, 80, 80, 96, 96, 120, 120,
                120, 120, 120, 120]
    require([h for _, h in first] == expected, "first-failure table changed")
    print("first N with M != F (t = 1..24): " + " ".join(f"{t}:{h}" for t, h in first))

    total = sum(stats.values())
    for key in ["window", "boundary_exact", "boundary_drop", "upper_only", "brute",
                "constructions", "negative", "first_failure"]:
        print(f"{key}: {stats[key]}")
    print(f"total checks: {total}")
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
