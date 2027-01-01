"""Apply Supplement Theorem C prime and the December table at every target."""
import json
import sys
from math import gcd, isqrt
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % x for x in range(2, isqrt(n)+1))


def power(n):
    if n < 2:
        return False
    p = next(j for j in range(2, n+1) if n % j == 0)
    while n % p == 0:
        n //= p
    return n == 1


def weighted(n):
    # D >= d(d-1), k >= d^2+2 and q >= k+2(d-1).
    # Thus 2d(d-1) < a, q > A > a/2 and a*q <= n.
    for a in range(2, isqrt(2*n)+1):
        if not prime(a):
            continue
        for d in range(2, isqrt(a)+1):
            if not prime(a+d):
                continue
            J = sum(gcd(u, v) == 1 for u in range(1, d) for v in range(1, d))
            D = max(d*(d-1), 2*d-1, 1+2*J)
            k, A = a-D, a-d*(d-1)
            for q in range((n+a+d-1)//(a+d), n//a+1):
                if not power(q) or A >= q or k+2*(d-1) > q:
                    continue
                t = (n-a*q) % d
                c = 0 if t == 0 else d*(d+t-1)
                if k >= max(d*d+2, 2*c):
                    yield (k*q*A, a, d, q)


EXCLUDED = {52, 123, 124, 171, 172, 175, 291, 292, 295, 296, 297}


def products(n, mols):
    return max((min(mols[i], mols[n//i]) for i in range(2, isqrt(n)+1)
                if n % i == 0), default=0)


def sweep(data):
    table = data["table_rows"]
    mols = list(data["handbook"])
    if len(mols) != 601 or sum(map(len, table.values())) != 601:
        raise ValueError("incomplete tables")
    for k, v in data["updates"].items():
        mols[int(k)] = max(v, mols[int(k)])
    for n in range(2, 601):
        mols[n] = max(mols[n], products(n, mols), n-1 if power(n) else 0)
    for n in range(3, 601):
        if n in EXCLUDED:
            continue
        reported = table[str(n//10*10)][n % 10]
        w = max(weighted(n), default=None)
        q = isqrt(n-1)
        grid = (q-1)*n if q*q == n-1 and power(q) else 0
        kron = products(n-1, mols)*(n-1)
        previous = max(reported, n*mols[n], kron, grid, w[0] if w else 0)
        r = n-q*q
        candidate = (q-1)*(q*q-1)+r if 2*r <= q and power(q) else 0
        yield dict(n=n, d=n-1, q=q, r=r, table=reported, mols=n*mols[n],
                   kronecker=kron, ipc=grid, weighted=list(w) if w else None,
                   previous=previous, size=candidate, gain=candidate-previous)


def check(arrays):
    data = json.loads(Path("sources.json").read_text(encoding="utf8"))
    rows = list(sweep(data))
    cells = [x for x in rows if x["gain"] > 0]
    if len(rows) != 587 or cells != data["cells"]:
        raise ValueError("comparison failed")
    actual = [tuple(map(int, line.split())) for line in
              Path("counts.txt").read_text(encoding="ascii").splitlines()]
    if actual != [(x["n"], x["d"], x["size"], x["size"]*(x["size"]-1)//2)
                  for x in cells]:
        raise ValueError("array counts")
    if {f.name for f in Path(arrays).iterdir()} != {str(x["n"])+".pa" for x in cells}:
        raise ValueError("unexpected witness list")
    for x in rows:
        print(x["n"], x["table"], x["mols"], x["kronecker"], x["ipc"],
              (x["weighted"] or [0])[0], x["previous"], x["size"], max(0, x["gain"]))


if __name__ == "__main__":
    check(sys.argv[1])
