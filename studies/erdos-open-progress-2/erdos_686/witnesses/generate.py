#!/usr/bin/env python3
"""Generate explicit witnesses (k,m,n) with F_k(m) = N F_k(n), k>=2, n>=0, m>=n+k, for N in [2,NMAX].
 * Non-square N: Pell construction.  (z,w) fundamental solution of z^2-Nw^2=1,
   (z',w')=(z^2+Nw^2, 2zw), m=(z'+Nw'-3)/2, n=(z'+w'-3)/2, k=2.
 * Square N=t^2: complete k=2 decision via divisor pairs u*v=t^2-1;
   if no k=2 representation, exact modular search (compiled msearch.c) for k in 3..KMAX, n<=NSEARCH,
   survivors re-checked with exact integers.
Usage: python3 generate.py NMAX KMAX NSEARCH path/to/msearch   (the archived run used 10000 12 200000).
Exact integer arithmetic only."""
import os, sys, json, subprocess
from math import isqrt, prod

def F(a, k):
    return prod(range(a + 1, a + k + 1))

def pell_fundamental(N):
    a0 = isqrt(N)
    if a0 * a0 == N:
        raise ValueError("square")
    m, d, a = 0, 1, a0
    p_prev, p = 1, a0
    q_prev, q = 0, 1
    while p * p - N * q * q != 1:
        m = d * a - m
        d = (N - m * m) // d
        a = (a0 + m) // d
        p_prev, p = p, a * p + p_prev
        q_prev, q = q, a * q + q_prev
    return p, q

def nonsquare_witness(N):
    z, w = pell_fundamental(N)
    z2, w2 = z * z + N * w * w, 2 * z * w
    X, Y = z2 + N * w2, z2 + w2
    if X % 2 == 0 or Y % 2 == 0:
        raise RuntimeError("parity")
    return 2, (X - 3) // 2, (Y - 3) // 2

def square_k2_all(t):
    """All (m,n) with (m+1)(m+2)=t^2(n+1)(n+2), n>=0, m>=n+2 (complete list)."""
    M = t * t - 1
    sols = []
    u = 1
    while u * u <= M:
        if M % u == 0:
            v = M // u
            if (v - u) % 2 == 0 and (u + v) % (2 * t) == 0:
                X, Y = (v - u) // 2, (u + v) // (2 * t)
                if X % 2 == 1 and Y % 2 == 1 and Y >= 3 and X >= Y + 4:
                    sols.append(((X - 3) // 2, (Y - 3) // 2))
        u += 1
    return sols

if __name__ == "__main__":
    NMAX = int(sys.argv[1]); KMAX = int(sys.argv[2]); NSEARCH = int(sys.argv[3]); MSEARCH = sys.argv[4]
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import bracket
    P2 = 2305843009213693921
    wit, k2_none, unresolved = {}, [], []
    for N in range(2, NMAX + 1):
        t = isqrt(N)
        if t * t != N:
            k, m, n = nonsquare_witness(N)
            wit[N] = {"k": k, "m": m, "n": n, "method": "pell"}
            continue
        s = square_k2_all(t)
        if s:
            m, n = min(s, key=lambda x: x[0])
            wit[N] = {"k": 2, "m": m, "n": n, "method": "square_k2_divisor"}
            continue
        k2_none.append(N)
        found = None
        for k in range(3, KMAX + 1):
            alo, ahi = bracket.lam(N, k, 40)
            p = subprocess.run([MSEARCH, str(k), str(N), "0", str(NSEARCH), str(alo), str(ahi), "40", str(P2)],
                               capture_output=True, text=True, check=True)
            for line in p.stdout.splitlines():
                if line.startswith("SURVIVOR"):
                    d = dict(x.split("=") for x in line.split()[1:])
                    n, m = int(d["n"]), int(d["m"])
                    if F(m, k) == N * F(n, k) and m >= n + k:
                        found = (k, m, n); break
            if found:
                break
        if found:
            wit[N] = {"k": found[0], "m": found[1], "n": found[2], "method": "square_search"}
        else:
            unresolved.append(N)
    for N, r in wit.items():
        if not (F(r["m"], r["k"]) == N * F(r["n"], r["k"]) and r["m"] >= r["n"] + r["k"] and r["k"] >= 2 and r["n"] >= 0):
            raise SystemExit("self-check failed at %d" % N)
    out = {"NMAX": NMAX, "search": {"KMAX": KMAX, "NSEARCH": NSEARCH},
           "witnesses": {str(N): {"k": r["k"], "m": str(r["m"]), "n": str(r["n"]), "method": r["method"]} for N, r in wit.items()},
           "squares_not_2_representable": k2_none, "no_witness_found": unresolved}
    import hashlib
    acc = sorted([N, r["k"]] for N, r in wit.items())
    src = json.dumps({"acc": acc, "sq_no_k2": k2_none, "missing": unresolved})
    out["generator_digest"] = hashlib.sha256(src.encode()).hexdigest()
    with open("witnesses.json", "w") as handle:
        json.dump(out, handle, indent=0)
    print("generator digest", out["generator_digest"])
    print("witnesses", len(wit), "squares_no_k2", len(k2_none), "unresolved", len(unresolved))
    print("unresolved:", unresolved)
    print("square witnesses via search:", {N: (r["k"], r["m"], r["n"]) for N, r in wit.items() if r["method"] == "square_search"})
