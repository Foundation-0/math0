#!/usr/bin/env python3
"""Exact finite checks accompanying the three proofs. No data files by default."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def check_refs():
    base = Path(__file__).resolve().parent
    report = (base / "COMPARATOR_TITANS_SOLVES.md").read_text(encoding="utf-8")
    snapshot = (
        ("MatrixRemoval", 63, 71, "1db0fac5a4ddc57a90e9950cfd4e7e4e1681b4c8ce755e6ba5c169f3656b77e9"),
        ("MetricEntropyDuality", 45, 53, "56e4e4aaa1c1cb998e03aca8f659471996a0428e35736316dfa4cb31f9457cc8"),
        ("C1EntropyCounterexample", 65, 67, "b9f1cb9746a9a6a1fecbd02ae44612cba8a91d19a7067deb8c0bef198797330a"),
    )
    for name, lo, hi, digest in snapshot:
        raw = (base / "refs" / "ComparatorChallenges" / (name + ".lean")).read_bytes()
        check(sha256(raw).hexdigest() == digest, "changed source " + name)
        excerpt = "\n".join(raw.decode("utf-8").splitlines()[lo - 1:hi])
        check(report.count(excerpt) == 1 and f"{name}.lean:{lo}–{hi}" in report,
              "changed quotation " + name)
    print("Sources PASS | 3 file hashes and declaration spans")


def fixed(i, j):
    if i < 64 and j < 64:
        if i >= 32 and j >= 59:
            return ((i - 32) >> (63 - j)) & 1
        return int(i != j)
    if i < 64 or j < 64:
        return int(abs(j - i) == 64)
    return int(i == 65 or j == 64)


CORNER = tuple(fixed(i, j) for i in (64, 65) for j in (64, 65))
DUMMY = (-1, 0, 0, 0)


def axis(h, first, level=0, node=0):
    """A tree position stores depth, sign (zero at leaves), node, offset."""
    if level == h:
        yield (level, 0, node, 0)
        return
    width = 1 << (h - level)
    for k in range(width):
        yield (level, first, node, k)
    for child in (2 * node, 2 * node + 1):
        yield from axis(h, first, level + 1, child)
    for k in range(width):
        yield (level, -first, node, k)


def entry(x, y):
    i, sx, p, _ = x
    j, sy, q, _ = y
    if i < 0 or j < 0:
        return 1
    if i == j and sx == sy:
        return int(p < q or (p == q and sx >= 0))
    if i == j + 1 and sx in (0, sy):
        return int(p // 2 < q or (p // 2 == q and sy > 0))
    return 0


def roles(h, rows, cols):
    def block(seq, i, sign, parity=None):
        return [x for x in seq if x[0] == i and x[1] in (sign, 0)
                and (parity is None or x[2] % 2 == parity)]

    dummy = [(-1, 0, 0, k) for k in range(1 << h)]
    for i in range(1, h + 1):
        for sign in (1, -1):
            pr, pc = (block(seq, i - 1, sign) for seq in (rows, cols))
            cr = block(rows, i, sign)
            yield ("V", i, sign, None), (cr, pr, dummy, pc) if sign > 0 else (pr, cr, dummy, pc)
            for parity in (0, 1):
                cr, cc = (block(seq, i, sign, parity) for seq in (rows, cols))
                yield ("W", i, sign, parity), (cr, dummy, pc, cc) if sign > 0 else (cr, dummy, cc, pc)


def matrix_checks():
    check(CORNER == (1, 0, 1, 1), "pattern orientation")
    anchor = [tuple(fixed(i, j) for j in range(64)) for i in range(64)]
    for lines in (anchor, list(zip(*anchor))):
        check(len(set(lines)) == 64 and min(map(sum, lines)) >= 48, "rigid groups")
        check(min(sum(row[:32]) for row in lines) == 31, "dense prefix")
    check([row[59:] for row in anchor[32:]] == list(product((0, 1), repeat=5)), "five bits")
    for k in (0, 1):
        unit = tuple(int(i == k) for i in range(64))
        check(tuple(fixed(i, k + 64) for i in range(64)) == unit ==
              tuple(fixed(k + 64, i) for i in range(64)), "body signatures")

    # Exhaust all child and intermediate bits, with and without the shared leaf.
    avoiding = set()
    for u, w, v, z in product(range(2), repeat=4):
        if CORNER not in ((1, u, 1, 1), (1, 0, 1, w), (u, v, 1, 1), (z, w, 1, 1)):
            avoiding.add((u, w, v, z))
    check(avoiding == {(1, 0, 1, 0)}, "propagation or split-leaf control")
    check(not any(v == z for _, _, v, z in avoiding), "shared leaf consistency")
    budgets = 0
    for h in range(1, 5):
        m = 1 << h
        rows, cols = list(axis(h, -1)), list(axis(h, 1))
        ri, ci = ({x: k for k, x in enumerate(seq)} for seq in (rows, cols))
        check(len(ri) == len(ci) == (2*h + 1)*m, "ordered axis")
        check(len(rows) + m + 6*h*64*m == (386*h + 2)*m, "host size")
        touch_r, touch_c = Counter(), Counter()
        survival, diagonal = Counter(), Counter()
        groups = list(roles(h, rows, cols))
        check(len(groups) == 6*h, "mode count")
        for (kind, i, sign, parity), (a, b, c, d) in groups:
            check(set(a).isdisjoint(b) and set(c).isdisjoint(d), "ambiguous roles")
            touch_r.update(a + b)
            touch_c.update(c + d)
            width = m >> i
            offsets = [width if seq[0][0] == i else 2*width
                       for seq in (a, b, c, d) if seq[0][0] >= 0]
            mass = Q(1, (1 << i)*m*m**128)
            for length in offsets:
                mass /= length
            check(mass <= Q(1, 2*m**130), "sample weight")
            check((mass == Q(1, 2*m**130)) == (i == h and kind == "W"), "sharp weight")
            for x, y, v, w in product(a, b, c, d):
                if ri.get(x, len(rows)) >= ri.get(y, len(rows)) or ci.get(v, -1) >= ci.get(w, -1):
                    continue
                pairs = ((x, v), (x, w), (y, v), (y, w))
                bits = tuple(entry(r, s) for r, s in pairs)
                swapped = tuple(t ^ int(r[0] == s[0] == h and r[2] == s[2])
                                for t, (r, s) in zip(bits, pairs))
                if swapped == CORNER:
                    diagonal[kind, i, sign] += 1
                # Clearing changes only a required bottom one, never the top zero.
                cleared = [r[3]*m + s[2] for r, s in pairs if r[0] < 0 and s[0] == h]
                if cleared:
                    check(y[0] < 0 and len(cleared) == 1, "edit location")
                if bits == CORNER:
                    check((kind, i, sign, parity) == ("W", h, -1, x[2] % 2)
                          and x[2] == v[2] and x[2] // 2 == w[2], "unforced copy")
                    survival[cleared[0]] += 1
        check(max(touch_r[r] for r in rows) <= 4 and max(touch_c[c] for c in cols) <= 4,
              "sparse signatures")
        check(diagonal == {("W", h, 1): 2*m*m}, "hitting control")
        check(survival == {i: 2 for i in range(m*m)}, "edit multiplicities")
        for e in range(m*m + 1):
            lengths = [min(m, max(0, e - j*m)) for j in range(m)]
            check(len(set(lengths)) <= 3 and sum(lengths) == e, "dummy prefixes")
            copies = sum(count for j, count in survival.items() if j >= e) * m**128
            check(copies == (1 - Q(e, m*m))*2*m**130, "profile")
            budgets += 1

        # Independently count the compatible (leaf, offset) pairs for every node.
        for i in range(h + 1):
            size = m >> i
            hits = Counter((z // size, k) for z in range(m) for k in range(size))
            check(len(hits) == m and set(hits.values()) == {size}, "tree marginal")
            check(Q(size, m*size*m) == Q(1, m*m), "protected marginal")
    for exponent, threshold in ((1, Q(1, 10)), (66, Q(1, 1000)), (100, Q(1, 10**20))):
        h = 1
        while 2*Q(386*h + 2)**(2*exponent - 132) >= threshold*4**h:
            h *= 2
            check(h <= 8192, "depth search")
        d, m = 386*h + 2, 1 << h
        check(2*m**130 < threshold*Q(1, d*d)**exponent*(d*m)**132, "strict normalized ratio")
    print(f"A PASS | 66x66 pattern, depths 1..4, {budgets} budgets, split-leaf and diagonal controls")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def det4(rows):
    total = 0
    for order in permutations(range(4)):
        term = 1
        for i, j in enumerate(order):
            term *= rows[i][j]
            if sum(k > j for k in order[:i]) % 2:
                term = -term
        total += term
    return total


def contraction(z, a, b):
    x, y, w, v = z
    return x + a*w, y + a*v, x + b*y, w + b*v


def tensor_checks():
    # Small rank-two, two-slot model. A single choice must work for all lists.
    u, p = 6, 1009
    check(all(p % j for j in range(2, 32)), "test field")
    pairs = tuple(product(range(u), repeat=2))
    lists = [seq for seq in combinations(pairs, 4)
             if sum(len(set(t)) for t in seq) == len(set().union(*seq))]
    check(any(all(i == j for i, j in seq) for seq in lists), "repeated indices absent")
    for base in range(2, 32):
        a = [pow(base, i, p) for i in range(u)]
        b = [pow(base, 2*i, p) for i in range(u)]
        E = {(i, j): (1, b[j], a[i], a[i]*b[j] % p) for i, j in pairs}
        if all(det4([E[t] for t in seq]) % p for seq in lists):
            break
    else:
        raise ValueError("no simultaneous specialization")
    # Removing disjointness can make even distinct rows dependent.
    check(det4([E[0, j] for j in range(4)]) % p == 0, "overlap control")
    shared = [(1, a[i], a[i], a[i]**2) for i in range(4)]
    check(det4(shared) == 0, "identical-slot control")
    forms = list(product((-1, 0, 1), repeat=4)) + [(-a[i], 0, 1, 0) for i in range(u)]
    for z in forms:
        if not any(z):
            continue
        remaining = set(range(u))
        for i, j in pairs:
            val = dot(E[i, j], z) % p
            l = contraction(z, a[i], b[i])
            r = contraction(z, a[j], b[j])
            check(val == (l[0] + l[1]*b[j]) % p == (r[2] + a[i]*r[3]) % p,
                  "slot contraction")
            if i in remaining and j in remaining and val == 0:
                remaining.difference_update((i, j))
        check(remaining and all(dot(E[i, j], z) % p for i, j in product(remaining, repeat=2)),
              "maximal deletion")
    # A length-two path in a different tiny field. Each edge admits a nonzero difference.
    f = 3
    points = list(product(range(f), repeat=4))
    labels = [[tuple(t % f for t in contraction(x, i, (i+1) % f)) for x in points]
              for i in range(f)]
    check(all(len(set(row)) > 1 for row in labels), "trivial labels")
    paths = 0
    for i, j in product(range(f), repeat=2):
        row = (1, (j+1) % f, i, i*((j+1) % f))
        for y in range(len(points)):
            left = [k for k, t in enumerate(labels[i]) if t == labels[i][y] and k != y]
            right = [k for k, t in enumerate(labels[j]) if t == labels[j][y] and k != y]
            for x, z in product(left, right):
                check(dot(row, points[x]) % f == dot(row, points[z]) % f, "path telescoping")
                paths += 1
    check(paths > 0, "no paths")
    return len(lists), paths


def signed_code():
    # The label classes are pairs of neighboring vertices or singletons.
    # Omitting index i cuts the path at exactly the edges of color i.
    s = u = 8
    X = range(71)
    H = s*s*(1 << u)
    colors = range(u)
    labels = [[x-1 if x and (x-1) % u == i else x for x in X] for i in colors]

    def ball(v, missing, radius):
        left, right = max(0, v-radius), min(len(X)-1, v+radius)
        if missing >= 0:
            left = max(left, v - (v-1-missing) % u)
            right = min(right, v + (missing-v) % u)
        return set(range(left, right+1))

    for i in colors:
        for x in X:
            for missing in [-1, *colors]:
                if i != missing:
                    check(labels[i][x] in ball(x, missing, 1), "pivot replacement")
    radii = [3**j - 1 for j in range(s)]
    check(all(3*a + 2 == b for a, b in zip(radii, radii[1:])), "dilation recurrence")
    def excess(seq, dist):
        return sum(r < dist <= 3*r+2 for r in seq)
    check(all(excess(radii, d) <= 1 for d in range(3*radii[-1]+4)), "telescoping")
    check(excess([2**j - 1 for j in range(s)], 2) == 2, "wrong radius control")
    tested = Counter()
    for shift in range(16):
        # Every missing index has positive mass, including a unique minimum.
        weights = (47, -31, 17, -11, 9, -7, 5, -3, 2)
        total = sum(map(abs, weights))
        lam = {((7*j+shift) % len(X), j-1): Q(w, total) for j, w in enumerate(weights)}
        def omitted(i):
            return sum(abs(z) for (_, k), z in lam.items() if i == k)
        i = min(colors, key=omitted)
        check(0 < omitted(i) <= Q(1, s), "common index")
        truth = [Q(0) for _ in X]
        approx = truth.copy()
        expanded = Counter()
        for rho in radii:
            balls = {y: ball(*y, rho) for y in lam}
            for y in lam:
                for x in balls[y]:
                    truth[x] += lam[y]/s
            todo = [y for y in lam if y[1] != i]
            groups = Counter()
            slots = []
            for pivot in X:
                attached = [y for y in todo if pivot in balls[y]]
                if sum(abs(lam[y]) for y in attached) <= Q(1, s):
                    continue
                rep = labels[i][pivot]
                slots.append(rep)
                for y in attached:
                    todo.remove(y)
                    v, missing = y
                    groups[len(slots)-1, missing] += lam[y]
                    modified = ball(rep, missing, 2*rho+1)
                    check(balls[y] <= modified <= ball(v, missing, 3*rho+2), "ball sandwich")
                    for x in modified - balls[y]:
                        expanded[x, y] += 1
                    tested["moved"] += int(rep != pivot)
            check(len(slots) <= s, "slot budget")
            check(all(sum(abs(lam[y]) for y in todo if x in balls[y]) <= Q(1, s) for x in X),
                  "residual budget")
            for (slot, missing), w in groups.items():
                value = Q((H*w) // 1, H)
                check(-1 <= value <= w <= 1 and w - value < Q(1, H), "signed floor")
                tested["negative"] += int(value < w < 0)
                for x in ball(slots[slot], missing, 2*rho+1):
                    approx[x] += value/s
        check(expanded and max(expanded.values()) == 1, "expanded shell overlap")
        check(max(abs(x-y) for x, y in zip(truth, approx)) <= Q(4, s), "uniform error")
    check(min(tested["negative"], tested["moved"]) > 0, "inactive coding branch")
    check(Q(s*(1 << u), H) == Q(1, s), "rounding constant")


def metric_checks():
    lists, paths = tensor_checks()
    signed_code()
    # Cancel r^(h-1) symbolically before instantiating the large parameters.
    for a, b in ((Q(1), Q(1)), (Q(17, 16), Q(7, 5)), (Q(9, 2), Q(10))):
        s, B = -((-24*a) // 1), -((-b) // 1)
        h = 3**(s-1)
        r = 2*B*h*s*s
        check(2*B < r and Q(B*s*s*h, r) == Q(1, 2), "exponent split")
        check(max(Q(2, s), Q(24, s)) <= 1/a, "hull polarity")
    check(Q(26, 24) > 1, "Minkowski sum would miss this bound")
    check(max(abs(v - 1) for v in (0, 2)) == 1 and 3 > 2, "closed cube control")
    delta = (Q(-1, 2), Q(1, 3), Q(-1, 6))
    check(max(dot(delta, v) for v in product((-1, 1), repeat=3)) == sum(map(abs, delta)) == 1,
          "one-sided polar")
    print(f"B PASS | {lists} disjoint lists, {paths} paths, 16 signed codes, rank/radius/cube controls")


def smooth(x):
    y = min(Q(1), max(Q(0), x))
    return y*y*(3-2*y)


def cut(x, a, b, c, d):
    check(a < b <= c < d, "cutoff endpoints")
    return smooth(Q(x-a, b-a))*smooth(Q(d-x, d-c))


def dynamics_checks():
    half, pad = Q(1, 2), Q(1, 8)
    starts = (Q(16), Q(33, 2))
    def beta(x, i):
        a = starts[i]
        return cut(x, a-pad, a, a+half, a+half+pad)
    def alpha(x):
        return cut(x, 4, 5, 6, 7)
    def beta_gate(t, r):
        b = smooth(abs(t-10)*half)
        return b + (1-b)*smooth(4*r-2)
    def register_radius(r, gain):
        z = smooth(r-1)
        return gain*((1-z)*r + 2*z)*(1-smooth(Q(r-3*gain, gain)))

    # Polynomial identities at more points than their degrees, plus endpoint tests.
    for j in range(17):
        x = Q(j, 16)
        slope = 6*x*(1-x)
        check(Q(3, 2)-slope == 6*(x-half)**2 and slope >= 0, "slope certificate")
        check(smooth(x) + smooth(1-x) == 1, "constant extension")
        check(2*x-smooth(x) == x*(2*(x-Q(3, 4))**2 + Q(7, 8)), "clock barrier")
        check(beta_gate(10-2*x, half) <= 2*x and beta_gate(10-2*x, Q(3, 4)) == 1,
              "trap and release")
        check(beta_gate(10, half) == 0, "stationary clock")
    check(Q(1) + Q(3, 4) + 6 == Q(31, 4) < 8, "clock derivative")
    check(half + 2*pad < 1 and starts[0]+half == starts[1] and starts[1]+half == 17,
          "read plateaux")
    check(cut(Q(16), 15, 16, 17, 18) == cut(Q(17), 15, 16, 17, 18) == 1,
          "wide-window control")
    check(cut(1, 2, 3, 19, 20) == alpha(1) == beta(1, 0) == beta(1, 1) == 0, "reset")
    check(cut(half, Q(1, 3), half, 2, 3) == cut(2, Q(1, 3), half, 2, 3) == 1, "signal annulus")

    # Unit-step phases can differ before and after the slow region.
    # Keep only the injection and read times, adding arbitrary intervening delays.
    cases = 0
    for k in (2, 3, 7, 16):
        R = 64*k
        for j in range(2*k+2):
            r = Q(j, k)
            check(1+r**(2*k)-r**(k-1)*(1+r*r) == (1-r**(k-1))*(1-r**(k+1)) >= 0,
                  "round metric derivative")
        check(max(Q(k, R), Q(8, R)) < 1 and Q(8, 8) == 1, "series ratio and control")
        for r in (Q(0), Q(1, R**4), half, Q(1), Q(3, 2), Q(2), Q(2*R), Q(3*R), Q(4*R)):
            y = register_radius(r, R)
            check(0 <= y <= 2*R and (r > 1 or y == R*r), "amplifier")
            for _ in range(8):
                y = register_radius(y, R)
            check(y in (0, 2*R), "fixed register")
        for first in range(8):
            prep = [(n, alpha(n + Q(first, 8))) for n in range(4, 8) if alpha(n + Q(first, 8))]
            check(len(prep) <= 3 and max(t for _, t in prep) == 1, "injection timing")
            for last in range(16):
                reads = [(n, i, beta(n + Q(last, 16), i)) for i in range(2)
                         for n in range(15, 19) if beta(n + Q(last, 16), i)]
                check(len(reads) == len({i for _, i, _ in reads}) and max(v for _, _, v in reads) == 1,
                      "read uniqueness and coverage")
                for delay in (0, 3, 80):
                    largest = Q(0)
                    for n, _, weight in reads:
                        read = n + delay
                        accum = Q(0)
                        for j, pre in prep:
                            gap = read-j
                            signal = pre*weight*Q(1, 4*R**(gap-1))
                            accum += signal*R**(gap-1)
                            # Rational phases in turns, modulo one.
                            angle = Q(pow(k, j, 101), 101)
                            check((angle*k**(gap+1)) % 1 == Q(pow(k, read+1, 101), 101),
                                  "phase alignment")
                        check(0 < accum <= Q(3, 4), "linear range")
                        for back in (0, 1, 3):
                            check(accum/R**back <= Q(3, 4*R**back), "early linearity")
                        largest = max(largest, 8*weight*accum)
                    check(largest >= 2, "escape impulse on the plateau")
                    cases += 1
    check(8*Q(1, 4*128) < 2 and 4*Q(1, 4) < 2, "lost amplification or gain control")
    check((Q(1, 7)*2**4) % 1 != (Q(1, 7)*2**5) % 1, "phase lag control")
    # Product homology with a bit for each fundamental class.
    terms = []
    for clock, main, aux1, aux2 in product(range(2), repeat=4):
        degree = clock+2*(main+aux1+aux2)
        eigen = 0 if aux1 or aux2 else 2**main
        terms.append((degree, eigen))
    check(max(deg for deg, _ in terms) == 7 and (2, 2) in terms, "degree-two eigenclass")
    check({v for _, v in terms} == {0, 1, 2}, "total spectrum")
    for v, a, b in product(range(3), range(-3, 4), range(-3, 4)):
        check(((v-a)**2+b*b == 0) == (v == a and b == 0), "pair determinant")
    # Exception schedules. Work in integer cover sizes before taking logs.
    for blocks, m, a in product(range(1, 9), (1, 4, 11), (1, 3)):
        allowed = blocks // 3 + 1
        strings = sum(a**(blocks+(m-1)*sum(bad))
                      for bad in product((0, 1), repeat=blocks) if sum(bad) <= allowed)
        check(strings <= 2**blocks * a**(blocks+m*allowed), "block-cover count")
    print(f"C PASS | {cases} timing cases, 16 homology classes, derivative/phase/gain/window controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-refs", action="store_true", help="also check the local upstream snapshot")
    args = parser.parse_args()
    if args.check_refs:
        check_refs()
    matrix_checks()
    metric_checks()
    dynamics_checks()
    print("PASS | finite arithmetic checks only | NO_FORCED_LINK to universal claims")


if __name__ == "__main__":
    main()
