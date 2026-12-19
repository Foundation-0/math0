"""Finite arithmetic for the winding proof. Standard library only."""
import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path

counts = Counter()


def check(name, condition):
    if not condition:
        raise ArithmeticError(name)
    counts[name] += 1


def impossible(name, rows):
    """Fourier-Motzkin on (coefficients, upper bound, strict) rows.

    Scale by positive rationals and add. Retain strictness if either
    summand is strict. A contradictory constant row finishes the proof.
    """
    while True:
        reduced = {}
        for coeff, bound, strict in rows:
            scale = next((abs(c) for c in coeff if c), None)
            if scale is None:
                if bound < 0 or (strict and not bound):
                    check(name, True)
                    return
                continue
            key = tuple(F(c, scale) for c in coeff)
            val = (F(bound, scale), not strict)
            if key not in reduced or val < reduced[key]:
                reduced[key] = val
        if not reduced:
            raise ArithmeticError(name + " admits a counterexample")
        neg, pos, rows = [], [], []
        for coeff, (bound, weak) in reduced.items():
            head, tail = coeff[0], coeff[1:]
            if not head:
                rows.append((tail, bound, not weak))
            else:
                (pos if head > 0 else neg).append((abs(head), tail, bound, weak))
        for (a, x, p, w), (b, y, q, v) in product(pos, neg):
            rows.append((tuple(b*i + a*j for i, j in zip(x, y, strict=True)),
                         b*p + a*q, not (w and v)))


def descent(H, M, short, long):
    # Variables a, W. The signed edge is z = a + j W.
    # In the retained case, the advance bounds in (D3) are established
    # independently of the threshold L. Test the proposed threshold
    # against these bounds, including the exceptional negative advance.
    retained_margin = F(41, 10)
    for mode, j, sign, large in product(range(4), range(-3, 4), (-1, 1), (False, True)):
        if j == sign * int(large) - int(sign < 0):
            continue
        delta = (0, -short, long, long)[mode]
        lo, margin = ((0, 0), (-short, -short), (retained_margin, retained_margin),
                      (-retained_margin, 0))[mode]
        rows = [((0, -1), -H-(9 if mode == 1 else 0), mode == 1),
                ((-1, 0), -lo, mode != 3),
                ((1, -1), -margin, True),
                ((-sign, -sign*j), -M, True),
                ((sign, sign*j), 2*H-M, True)]
        if mode == 3:
            rows += [((1, 0), 0, True)]
            if j != -1:
                continue
        if large:
            rows.append(((-sign, 1-sign*j), -delta, True))
        else:
            rows.append(((sign, sign*j-1), delta, False))
        if mode == 1:
            # For positive z either a < W-short or z <= H.
            for option in ([((1, -1), -short, True), ((1, j), H, False)]
                           if sign == 1 else [((-1, 0), -short, True), ((-1, -j), H, False)]):
                impossible("descent", rows + [option])
        else:
            impossible("descent", rows)


def antipodes(Q):
    H, gamma = 2*Q, Q-21
    # Eliminate z_i,z_j,ell_i,ell_j,k. Substitute D' using the
    # scaled equation. Test every selection of the counts.
    for ci, cj, chi, side in product(range(3), range(3), range(2), (-1, 1)):
        m = ci-cj-2*(1-chi)
        sg = 2*chi-1
        h = F(319 if side < 0 else 299, 10)
        rows = [((0, 0, 0, 0, 1), 20 if side < 0 else 18, False),
                ((0, 0, 0, 0, -1), 0, False),
                ((0, 0, 1, -1, -1), H, False),
                ((0, 0, -1, 1, -1), H, False),
                ((0, 0, -1, 1, -m), m*H-Q+8, False),
                ((0, 0, 1, -1, m-1), Q+8-m*H, False),
                ((sg, -sg, 0, 0, 0), 6-Q, True),
                ((-sg, sg, 0, 0, 0), 4*Q-gamma, True)]
        for idx, count in enumerate((ci, cj)):
            for sign in (1, -1):
                row = [0]*5
                row[idx] = sign
                rows.append((row, H, False))
            for low in (0, 1):
                sign = -1 if count+low >= 2 else 1
                row = [0]*5
                row[idx], row[idx+2], row[-1] = sign, -sign, sign*low*side
                rows.append((row, -h-sign*low*H, True))
        if ci == cj == 0:
            rows.append(((0, 1, 0, 0, 0), -Q-6, True))
        if ci == cj == 2:
            rows.append(((-1, 0, 0, 0, 0), -Q-6, True))
        impossible("antipodes", rows)


def replay(data):
    check("schema", set(data) == {"quarter", "radius", "anchor", "odd", "steps",
                                  "short", "long", "junction", "bound", "gain"})
    Q, T = F(data["quarter"]), data["radius"]
    H, N, q, M, a, gamma = 2*Q, 4*Q, Q-4, Q-12, Q-2, Q-21
    short, long, junction = map(F, (data["short"], data["long"], data["junction"]))
    bound, gain = F(data["bound"]), F(data["gain"])
    check("ratio", (N+Q-1)/N == bound < F(249, 200))
    check("ratio", F(249, 200)-bound == gain > 0)
    check("strip", type(T) is int and T+2*gamma == H and Q == F(4999, 100))
    check("strip", Q-4-T > 0 and H-(Q-4-T) <= H-T+q-6)
    check("strip", (Q+2)/2+2 < Q-10 and 4+T < Q)
    # Both odd cycles. The sign reversal also reverses edge order.
    n = data["odd"]
    check("cycles", type(n) is int and 2*n+1 == 47 and 0 < q/n <= 2)
    cycle = [F(2), a]
    for j in range(n):
        cycle.extend([a-(j+1)*q/n-Q, a-(j+1)*q/n])
    for path in (cycle, [-x for x in reversed(cycle)]):
        check("cycles", path[0] == path[-1] and all(2 <= abs(x) <= a for x in path))
        diffs = [y-x for x, y in zip(path, path[1:])]
        check("cycles", diffs.count(q) == 1 and sum(x % H for x in diffs) == 46*Q)
        for x, y in zip(path, path[1:]):
            check("cycles", y-x == q or (x*y < 0 and Q <= abs(x-y) <= Q+2))

    # Coordinates in hundredths. Intervals between consecutive anchors
    # are covered by the common radius, by the strict four-cycle test.
    left, right, rad = data["anchor"]
    check("anchors", all(type(x) is int for x in data["anchor"]))
    check("anchors", left <= 2490 and right >= 2610 and rad >= 2296)
    check("anchors", left >= 2490 and right <= 2610)
    check("anchors", 2*rad + 1 <= 4594 and F(4594, 100)+2*T+12 < H+T)
    check("anchors", F(4601, 100)+F(419, 10)+12 < H)
    # The fixed endpoints include the anchors used in the chains in part 2.
    # For real coordinates 2 <= x <= y <= a+1 with y-x <= 22.90,
    # clamp x to the anchor interval and round to the nearest anchor.
    # If x is to the left, the diameter is at most max(y-x, left_edge-2). If x is
    # inside, rounding adds at most half a step to y-x. If x is to the
    # right, the diameter is at most (a+1)-right_edge. These bounds
    # cover every point of the closed interval, including ties.
    left_edge, right_edge, radius = (F(x, 100) for x in (left, right, rad))
    maximum_gap, step = F(229, 10), F(1, 100)
    check("anchors", 0 <= left_edge-2 <= radius)
    check("anchors", maximum_gap+step/2 <= radius)
    check("anchors", 0 <= a+1-right_edge <= radius)
    for k in (0, T):
        W, A, b = H+k, F(k, 2)+3, F(k, 2)+8
        check("anchors", 40+2*k+16 < W and F(rad, 100)+A < W/2)
        check("anchors", q+4*A <= W+F(1, 100) and q+2*b == W-M)
        check("orientation", 2*b < 2*M and 37+F(1, 2) < M and 2*b < M+21)
        check("orientation", k+8 < M+F(121, 10) and W-3*Q+12 < long)
        check("orientation", M+F(2, 10)+F(46, 10)-F(78, 10) < 35)
        check("orientation", W/2-k-junction == M-b+F(1, 5))
        check("orientation", q+1+3*A-W/2 <= k+8)
        # The four upper bounds for cross terms in the strict rise.
        for v in (F("24.09")+2+2*b+F(k, 2),
                  max(3+24, F("24.09")+8)+k+b,
                  F("22.09")+k+10+b, 25+3*A):
            check("rise", v-M < W/2)
    check("orientation", 2*(50+F("12.1")) < H+29 and 2*q-F("12.1") > 50+F("12.1"))
    check("orientation", 40 < Q-8 and 40-M < short < 9)
    check("orientation", 3*10+8-F(1, 10) < M and 3*9+8+F(1, 2) < M)
    check("orientation", F("4.01") < long < M)
    check("orientation", Q-48+42+2 == q and Q-48+long+4 <= H-q)
    check("inset", Q+24 < (Q-12)+(Q-13) and 3*Q-27 > H+20)
    # Linear expressions in f on the interval where the inset is needed.
    for f in (F(2, 3), F(2)):
        r = 2-f
        check("inset", 4+2*max(f, r) <= 7+f/2)
        check("inset", 4*f+r <= 8 and 2*f <= 2+f)
        check("inset", 17+f/2 <= 18 and 17+f/2+r <= 21-f)
    # Winding grid, distinct from the two cycles above.
    steps = data["steps"]
    check("grid", len(steps) == n and all(type(x) is int and 199 <= x <= 200 for x in steps))
    half = [F(2)]
    for x in steps:
        half.append(half[-1]+F(x, 100))
    check("grid", half[-1] == a and steps == steps[::-1])
    grid = [x-Q for x in half] + half

    def g(i):
        return grid[i % 48] + (i//48)*H

    for i in range(48):
        check("grid", g(i+24)-g(i) == Q and g(i+48)-g(i) == H)
        check("grid", g(i+23)-g(i) >= Q-2 or g(i+23)-g(i) == q)
        check("grid", g(i+15)-g(i) <= 32)
        for j in range(24, 46):
            check("grid", Q <= g(i+j)-g(i) <= H)
        t, v = grid[i], grid[(i+1) % 48]
        s, u = grid[(i+24) % 48], grid[(i+25) % 48]
        if t*v > 0:
            S = max(abs(s), abs(u))
            check("grid", S == a or 4 <= S <= Q-4)
            check("grid", min(abs(s), abs(u)) >= 6 or max(abs(s), abs(u)) <= 6)
            if 5 <= S <= Q-4:
                check("grid", 4 <= min(abs(t), abs(v)) <= max(abs(t), abs(v)) <= a-2)
            if 19 < S < 21:
                check("grid", abs(v-t) == 2)
        else:
            check("grid", abs(t) == abs(v) and abs(t) in (2, a))

    check("tests", T+14 < 2*gamma and T+junction < 2*(Q-19) and gamma > 27)
    check("tests", 20+junction < Q-10 and 18+junction < M)
    check("tests", Q-18 > F("31.9") > 20+10 and Q-20 > F("29.9") > 18+10)
    for f in map(F, (0, 2)):
        r = 2-f
        for B, P, lo, hi in [(12, 18, -4, 4), (18+r, 20, 0, 2),
                             (12+r, 19, -4, 4), (18+r, 21, 2, 4)]:
            check("tests", B+f-P <= lo and hi <= P-4)
        check("tests", 34+f <= 40-2*f and 17+f/2+r <= 19)
        check("tests", 21-f-17 >= f and 8+f+9 <= 19)
        for shift in (28, 32):
            for x in (-19, -17-r, H-17-2*f, H-17-f):
                check("trials", 44 <= abs(x-shift) <= 56)
    price = min(44-2, H-2-56)
    check("trials", H-price < 17+price and 17+2 < price)
    check("terminal", Q-20 > gamma and Q+2 < 2*gamma and Q-18 > 31)
    check("terminal", T+junction < 62 and H+T < N-Q)
    descent(H, M, short, long)
    antipodes(Q)
    return bound, gain


def mutants(data):
    for key, value in [
        ("quarter", "50"), ("quarter", "49"), ("radius", 41), ("radius", 43),
        ("odd", 22), ("odd", 24), ("long", "4"), ("long", "5"),
        ("short", "2"), ("short", "10"), ("junction", "20"),
        ("bound", "249/200"), ("bound", "24894/19996"),
        ("gain", "1/999801"), ("gain", "-1/999800"),
        ("anchor", [2490, 2610, 2300]), ("anchor", [2491, 2610, 2296]),
        ("anchor", [2490, 2609, 2296]), ("steps", [200]*23),
        ("steps", [199]+[200]*22), ("steps", data["steps"][:-1]),
        ("steps", [201, 198]+[200]*21)
    ]:
        altered = deepcopy(data)
        altered[key] = value
        yield key, value, altered


def main():
    data = json.loads(Path(__file__).with_name("certificate.json").read_text(encoding="utf-8"))
    bound, gain = replay(data)
    original = dict(counts)
    rejected = []
    for key, value, mutant in mutants(data):
        try:
            replay(mutant)
        except ArithmeticError as error:
            rejected.append((key, value, str(error)))
        else:
            raise ArithmeticError(f"undetected mutation: {key}={value}")
    if len(rejected) != 22:
        raise ArithmeticError("missing controls")
    print("C95 <=", bound, "gain", gain)
    print(" ".join(f"{k}={v}" for k, v in sorted(original.items())))
    print("checks", sum(original.values()), "rejected mutations", len(rejected))
    for key, value, reason in rejected:
        print(f"rejected {key}={value}: {reason}")


if __name__ == "__main__":
    main()
