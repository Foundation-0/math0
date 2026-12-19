#!/usr/bin/env python3
"""Witness checker B, written independently of check_a.py and generate.py (no shared code).
Uses the binomial form  F_k(a) = k! * C(a+k, k), so the identity is  C(m+k,k) == N*C(n+k,k).
Square k=2 decision by brute force: from (t*Y-X)(t*Y+X)=t^2-1 (X=2m+3,Y=2n+3) one gets tY+X <= t^2-1,
hence Y < t, i.e. 2n+3 < t; every such n is tested with an exact integer square root."""
import sys, json, hashlib

def binom(a, k):
    if k < 0 or a < k:
        return 0
    r = 1
    for i in range(k):
        r = r * (a - i) // (i + 1)
    return r

def isq(x):
    if x < 0:
        return -1
    lo, hi = 0, 1
    while hi * hi <= x:
        hi <<= 1
    while hi - lo > 1:
        md = (lo + hi) >> 1
        if md * md <= x:
            lo = md
        else:
            hi = md
    return lo

def valid(N, k, m, n):
    for v in (N, k, m, n):
        if isinstance(v, bool) or not isinstance(v, int):
            return False
    if N <= 1 or k <= 1 or n < 0 or m - n < k:
        return False
    return binom(m + k, k) == N * binom(n + k, k)

def square_k2_rep_exists(t):
    n = 0
    while 2 * n + 3 < t:
        rhs = t * t * (n + 1) * (n + 2)          # (m+1)(m+2) = rhs  <=>  (2m+3)^2 = 4 rhs + 1
        s = isq(4 * rhs + 1)
        if s * s == 4 * rhs + 1 and s % 2 == 1:
            m = (s - 3) // 2
            if m >= n + 2 and (m + 1) * (m + 2) == rhs:
                return True
        n += 1
    return False

CONTROLS = [
    (4, 12, 4, 3), (4, 2, 2, -8), (6, 10, 2, -12), (5, 1, 9, 1), (3, 1, 2, 0), (1, 2, 5, 5),
    (2, 0, 3, 0), (36, 2, 6, 0), (36, 2, 8, 0), (36, 2, 7, 1), (36, 3, 7, 0), (35, 2, 7, 0),
    (37, 2, 7, 0), (9, 3, 25, 12), (9, 2, 25, 11), (16, 3, 13, 5), (32, 2, 1919, 339),
    (32, 2, 1920, 338), (2, 2, 4, 3), (4, 2, 10, 4), (25, 2, 30, 5), (49, 3, 100, 10),
    (64, 6, 200, 90), (81, 2, 80, 8), (2, 2, 3.0, 0), (2, 2, "3", 0), (True, 2, 7, 0),
]

def main():
    with open(sys.argv[1]) as handle:
        data = json.load(handle)
    top = data["NMAX"]
    good, fails = [], []
    for key in sorted(data["witnesses"], key=int):
        w = data["witnesses"][key]
        N, k, m, n = int(key), int(w["k"]), int(w["m"]), int(w["n"])
        (good if valid(N, k, m, n) else fails).append((N, k))
    t, sq = 2, []
    while t * t <= top:
        if not square_k2_rep_exists(t):
            sq.append(t * t)
        t += 1
    have = {N for N, _ in good}
    missing = [N for N in range(2, top + 1) if N not in have]
    rejected = sum(1 for c in CONTROLS if not valid(*c))
    pos_ok = valid(6, 2, 2, 0) and valid(36, 2, 7, 0) and valid(9, 3, 25, 11)
    src = json.dumps({"acc": sorted(good), "sq_no_k2": sq, "missing": missing})
    out = {"verifier": "B", "witnesses_accepted": len(good), "witnesses_rejected": len(fails),
           "squares_not_2_rep": len(sq), "negative_controls": "%d/%d" % (rejected, len(CONTROLS)),
           "positive_controls_ok": pos_ok, "digest": hashlib.sha256(src.encode()).hexdigest()}
    print(json.dumps(out))
    if fails or rejected != len(CONTROLS) or not pos_ok or sq != data["squares_not_2_representable"]:
        sys.exit(1)

main()
