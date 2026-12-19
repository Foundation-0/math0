#!/usr/bin/env python3
"""Witness checker A (independent of the generator and of check_b.py). Exact integers only.
Checks every witness (k>=2, n>=0, m>=n+k, prod_{i=1..k}(m+i) == N*prod(n+i)), decides k=2
representability of every square t^2 in range by divisor pairs of t^2-1, runs negative controls,
and prints a canonical digest."""
import sys, json, hashlib

def block(a, k):
    r = 1
    for i in range(1, k + 1):
        r *= a + i
    return r

def check(N, k, m, n):
    if not all(type(x) is int for x in (N, k, m, n)):
        return False
    if N < 2 or k < 2 or n < 0 or m < n + k:
        return False
    return block(m, k) == N * block(n, k)

def k2_square_has_rep(t):
    # (t*Y - X)(t*Y + X) = t^2 - 1 with X=2m+3, Y=2n+3
    M = t * t - 1
    d = 1
    while d * d <= M:
        if M % d == 0:
            e = M // d
            if (e - d) % 2 == 0 and (d + e) % (2 * t) == 0:
                X, Y = (e - d) // 2, (d + e) // (2 * t)
                if X % 2 and Y % 2 and Y >= 3 and X >= Y + 4:
                    return True
        d += 1
    return False

NEG = [  # (N,k,m,n, reason) -- all must be rejected
    (4, 12, 4, 3, "overlap: F12(4)=4F12(3) but m<n+k"),
    (4, 2, 2, -8, "negative n identity (k=2N-2 style)"),
    (6, 10, 2, -12, "negative n: k=2N-2, m=2, n=-2N"),
    (5, 1, 9, 1, "k=1 trivial ratio"),
    (3, 1, 2, 0, "k=1 trivial ratio"),
    (1, 2, 5, 5, "N=1 identity"),
    (2, 0, 3, 0, "k=0 empty product"),
    (36, 2, 6, 0, "m off by -1"),
    (36, 2, 8, 0, "m off by +1"),
    (36, 2, 7, 1, "n off by +1"),
    (36, 3, 7, 0, "k off by +1"),
    (35, 2, 7, 0, "N off by -1"),
    (37, 2, 7, 0, "N off by +1"),
    (9, 3, 25, 12, "n off"),
    (9, 2, 25, 11, "wrong k"),
    (16, 3, 13, 5, "n off"),
    (32, 2, 1919, 339, "n off"),
    (32, 2, 1920, 338, "m off"),
    (2, 2, 4, 3, "m<n+k"),
    (6, 2, 2, 0, "positive control: 3*4/(1*2)=6 with m=n+k"),
    (4, 2, 10, 4, "not equal"),
    (25, 2, 30, 5, "not equal"),
    (49, 3, 100, 10, "not equal"),
    (64, 6, 200, 90, "not equal"),
    (81, 2, 80, 8, "not equal"),
    (2, 2, 3.0, 0, "float m"),
    (2, 2, "3", 0, "string m"),
    (True, 2, 7, 0, "bool N"),
]

if __name__ == "__main__":
    with open(sys.argv[1]) as handle:
        W = json.load(handle)
    NMAX = W["NMAX"]
    acc = []
    bad = 0
    for Ns, r in W["witnesses"].items():
        N, k, m, n = int(Ns), int(r["k"]), int(r["m"]), int(r["n"])
        if check(N, k, m, n):
            acc.append((N, k))
        else:
            bad += 1
            print("REJECTED witness", N)
    squares_no_k2 = [t * t for t in range(2, NMAX + 1) if t * t <= NMAX and not k2_square_has_rep(t)]
    claimed = W["squares_not_2_representable"]
    covered = sorted(N for N, _ in acc)
    missing = [N for N in range(2, NMAX + 1) if N not in set(covered)]
    # negative controls
    rej = 0
    for (N, k, m, n, why) in NEG:
        if N == 6 and k == 2 and m == 2:
            ok = check(N, k, m, n)  # m=n+k=2 and 12/2=6: a valid representation used as a positive control
            if not ok:
                print("POSITIVE CONTROL FAILED"); sys.exit(1)
            continue
        if not check(N, k, m, n):
            rej += 1
        else:
            print("NEGATIVE CONTROL ACCEPTED:", why); sys.exit(1)
    nneg = len(NEG) - 1
    digest_src = json.dumps({"acc": sorted(acc), "sq_no_k2": squares_no_k2, "missing": missing})
    dig = hashlib.sha256(digest_src.encode()).hexdigest()
    print(json.dumps({"verifier": "A", "witnesses_accepted": len(acc), "witnesses_rejected": bad,
                      "squares_not_2_rep": len(squares_no_k2), "matches_generator_claim": squares_no_k2 == claimed,
                      "N_without_witness": missing, "negative_controls": "%d/%d" % (rej, nneg), "digest": dig}))
    if bad or squares_no_k2 != claimed or rej != nneg:
        sys.exit(1)
