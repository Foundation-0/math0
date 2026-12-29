"""Apply Supplement Theorem C prime and the December table at every target."""
import json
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


def results(rows):
    for p in (7, 11, 13, 17):
        for r in range(1, p//2+1):
            n = p*p+r
            table = rows[str(n//10*10)][n % 10]
            w = max(weighted(n), default=None)
            prev = max(table, w[0] if w else 0)
            m = (p-1)*(p*p-1)
            if m > prev:
                yield dict(n=n, d=n-1, p=p, r=r, table=table,
                           weighted=list(w) if w else None, previous=prev, size=m,
                           gain=m-prev, upper=n*(n-1)-(5 if n == 297 else 0))


if __name__ == "__main__":
    data = json.loads(Path("sources.json").read_text(encoding="utf8"))
    cells = list(results(data["table_rows"]))
    if cells != data["cells"]:
        raise ValueError("baseline mismatch")
    actual = Path("counts.txt").read_text(encoding="ascii")
    for h in cells:
        print(h["n"], h["table"], h["weighted"], h["previous"], h["size"], h["gain"])
    if [(h["n"], h["d"], h["size"]) for h in cells] != [
            tuple(map(int, line.split()[:3])) for line in actual.splitlines()]:
        raise ValueError("certificate list")
