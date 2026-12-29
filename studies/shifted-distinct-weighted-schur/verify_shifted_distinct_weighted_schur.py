"""Exact integer R4 verification oracle for shifted distinct weighted Schur thresholds.

Verifies:
1. Original parametric range k in [2, 15], s in [1, 5] (70 cases, 140 negative controls):
   - canonical 2-interval colouring avoids distinct x + k*y = z on [s, D_k(s) - 1]
     and fails at D_k(s);
   - explicit forcing hypergraph on [s, D_k(s)] is DPLL-unsatisfiable, and becomes
     satisfiable upon deleting the endpoint D_k(s).
2. Complete k = 1 closure (s = 1 sporadic exception D_1(1) = 9, and s in [2, 20]
   matching D_1(s) = 5*s + 3):
   - avoiding colourings and endpoint-failure negative controls;
   - exact 9-vertex (s=1,2), 10-vertex (s=3), and 12-vertex symbolic (s>=4) forcing
     cores (UNSAT on [s, D_1(s)], SAT after dropping D_1(s)).
3. Boundary non-uniqueness at s = 1, k >= 3 (flipping 2*k + 2 = 2 + k*2):
   - flipped colouring avoids on [1, D_k(1) - 1] and fails at D_k(1) for k in [3, 15];
   - negative control at k = 2, s = 1 where flipping 2*2 + 2 = 6 creates 1 + 2*6 = 13;
   - exhaustive DPLL colouring counts at D_k(s) - 1 for k in [1, 4], s in [1, 3].

Pure integer arithmetic only: zero bare asserts, zero floats.
"""


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def colorable(edges, c):
    c = dict(c)
    while True:
        size, branch = len(c), None
        for e in edges:
            seen = {c[x] for x in e if x in c}
            if len(seen) == 2:
                continue
            free = [x for x in e if x not in c]
            if not free:
                return False
            if len(free) == 1:
                c[free[0]] = 1 - seen.pop()
            elif branch is None:
                branch = free[0]
        if len(c) == size:
            return branch is None or any(
                colorable(edges, {**c, branch: i}) for i in (0, 1)
            )


def count_avoiding(k, s, n, limit=10):
    edges = [
        (x, y, x + k * y)
        for y in range(s, (n - s) // k + 1)
        for x in range(s, n - k * y + 1)
        if x != y
    ]
    sols = []

    def solve(c):
        if len(sols) >= limit:
            return
        c = dict(c)
        while True:
            changed = False
            for x, y, z in edges:
                cx, cy, cz = c.get(x), c.get(y), c.get(z)
                vals = [v for v in (cx, cy, cz) if v is not None]
                if len(vals) == 3:
                    if cx == cy == cz:
                        return
                elif len(vals) == 2 and vals[0] == vals[1]:
                    col = 1 - vals[0]
                    if cx is None:
                        c[x] = col
                    elif cy is None:
                        c[y] = col
                    else:
                        c[z] = col
                    changed = True
            if not changed:
                break
        for v in range(s, n + 1):
            if v not in c:
                for col in (0, 1):
                    solve({**c, v: col})
                return
        sols.append(c)

    solve({s: 0})
    return sols


def avoids_fn(k, s, t, fn):
    for y in range(s, (t - s) // k + 1):
        for x in range(s, t - k * y + 1):
            if x != y and fn(x) == fn(y) == fn(x + k * y):
                return False
    return True


def check_k_ge2(k, s):
    p = (k + 1) * s + 1
    m = (k + 1) * p + 1
    n = (k * k + 3 * k + 1) * s + k + 2
    q = p + 1 - k

    def blue(x):
        return p <= x < m

    need(avoids_fn(k, s, n - 1, blue), f"k={k},s={s} avoiding failed at {n - 1}")
    need(not avoids_fn(k, s, n, blue), f"k={k},s={s} negative control failed at {n}")

    v = {
        s, s + 1, s + 2, 2 * s, p, p + 1, q, p + k * s, p + 1 + k * s,
        p + k * q, p + k * q + k * s, m, n,
    }
    for b in {s + 1, 2 * s, min(s + 2, 2 * s)}:
        d = s + 1 if b != s + 1 else max(s + 2, 4)
        v.add(s + b)
        for x in (d, d + k * s, d + k * b):
            v.update((x, x + k * s, x + k * b, x + k * (s + b)))
    need(min(v) == s and max(v) == n, f"k={k},s={s} vertex range mismatch")
    edges = [
        (x, y, x + k * y)
        for y in sorted(v)
        for x in sorted(v)
        if x != y and x + k * y in v
    ]
    need(not colorable(edges, {s: 0}), f"k={k},s={s} forcing core satisfiable")
    need(
        colorable([e for e in edges if e[2] < n], {s: 0}),
        f"k={k},s={s} truncated core unsatisfiable",
    )


def check_k1():
    # Sporadic exception s = 1: D_1(1) = 9
    def blue_s1(x):
        return x in (3, 5, 6, 7)

    need(avoids_fn(1, 1, 8, blue_s1), "k=1,s=1 avoiding failed at 8")
    need(not avoids_fn(1, 1, 9, blue_s1), "k=1,s=1 negative control failed at 9")
    # Also confirm canonical [3, 6] fails at 8 via 1 + 7 = 8 (1, 2, 7, 8 red)
    need(
        not avoids_fn(1, 1, 8, lambda x: 3 <= x < 7),
        "k=1,s=1 canonical control should fail at 8",
    )
    v1 = list(range(1, 10))
    e1 = [(x, y, x + y) for x in v1 for y in v1 if x < y and x + y in v1]
    need(not colorable(e1, {1: 0}), "k=1,s=1 core satisfiable at 9")
    need(
        colorable([e for e in e1 if e[2] < 9], {1: 0}),
        "k=1,s=1 truncated core unsatisfiable at 8",
    )

    # All s in [2, 20]: D_1(s) = 5*s + 3
    for s in range(2, 21):
        n = 5 * s + 3
        p = 2 * s + 1
        m = 4 * s + 3

        def blue(x):
            return p <= x < m

        need(avoids_fn(1, s, n - 1, blue), f"k=1,s={s} avoiding failed at {n - 1}")
        need(not avoids_fn(1, s, n, blue), f"k=1,s={s} negative control failed at {n}")
        if s == 2:
            verts = [2, 3, 4, 5, 6, 7, 9, 11, 13]
        elif s == 3:
            verts = [3, 4, 5, 7, 8, 9, 10, 12, 15, 18]
        else:
            verts = [
                s, s + 1, s + 2, s + 3,
                2 * s, 2 * s + 1, 2 * s + 2, 2 * s + 3,
                3 * s, 3 * s + 3, 4 * s + 3, 5 * s + 3,
            ]
        vset = set(verts)
        need(min(verts) == s and max(verts) == n, f"k=1,s={s} core endpoints mismatch")
        edges = [
            (x, y, x + y)
            for x in verts
            for y in verts
            if x < y and x + y in vset
        ]
        need(not colorable(edges, {s: 0}), f"k=1,s={s} core satisfiable at {n}")
        need(
            colorable([e for e in edges if e[2] < n], {s: 0}),
            f"k=1,s={s} truncated core unsatisfiable",
        )


def check_nonuniqueness():
    # Negative control at k = 2, s = 1: flipping 2*k + 2 = 6 fails via 1 + 2*6 = 13
    p2, m2, n2 = 4, 13, 15
    need(
        not avoids_fn(2, 1, n2 - 1, lambda x: p2 <= x < m2 and x != 6),
        "k=2,s=1 flipped-6 negative control should fail",
    )
    # Positive checks for k in [3, 15], s = 1: flipping 2*k + 2 avoids on [1, D_k(1) - 1]
    for k in range(3, 16):
        p = k + 2
        m = (k + 1) * p + 1
        n = (k + 1) * (k + 3)

        def flipped(x):
            return p <= x < m and x != 2 * k + 2

        need(avoids_fn(k, 1, n - 1, flipped), f"k={k},s=1 flipped coloring failed")
        need(
            not avoids_fn(k, 1, n, flipped),
            f"k={k},s=1 flipped negative control failed at {n}",
        )

    # Exhaustive counts for k in [1, 4], s in [1, 3]
    for k in range(1, 5):
        for s in range(1, 4):
            d = 9 if (k == 1 and s == 1) else (k * k + 3 * k + 1) * s + k + 2
            sols = count_avoiding(k, s, d - 1, limit=5)
            expected = 2 if (s == 1 and k >= 3) else 1
            need(
                len(sols) == expected,
                f"k={k},s={s} expected {expected} colorings, got {len(sols)}",
            )


def main():
    for k in range(2, 16):
        for s in range(1, 6):
            check_k_ge2(k, s)
    check_k1()
    check_nonuniqueness()
    print(
        "PASS: 70 k>=2 cases (140 neg controls), 20 k=1 cases (41 neg controls), "
        "13 non-uniqueness witnesses + 1 k=2 neg control + 12 exhaustive uniqueness checks"
    )


if __name__ == "__main__":
    main()
