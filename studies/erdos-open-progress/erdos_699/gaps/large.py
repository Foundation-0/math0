"""Exact CRT tests for large even n. Run with python3 -B large.py [generate]."""
from functools import lru_cache
import json
from math import gcd, prod
from pathlib import Path
from subprocess import check_output
import sys

cache = Path(__file__).with_name("lucas.json")
evidence = {}


def check(ok, label):
    if not ok:
        raise ValueError(label)


def inputs():
    # The powers of odd primes force n-1, n-2, n-3, n-5 to be composite.
    for v in (61, 66, 71, 76):
        a = 1 << v
        m = a * 2
        for q, r in [(3**6, 1), (5**3, 2), (7**2, 3), (11, 5)]:
            a += m * ((r - a) * pow(m, -1, q) % q)
            m *= q
        for k in range(1, 33):
            n = a + k*m
            check(n % (2 << v) == 1 << v and n > 10**24, "CRT error")
            check((n-1) % 729 == (n-2) % 125 == (n-3) % 49 == (n-5) % 11 == 0, "CRT error")
            yield v, n


@lru_cache(None)
def hints(n):
    # Generation only. No verifier decision relies on the utility.
    return [int(q) for q in check_output(["factor", str(n)], text=True).split()[1:]]


def add_prime(p):
    if p == 2 or str(p) in evidence:
        return
    factors = hints(p - 1)
    for q in set(factors):
        add_prime(q)
    for g in range(2, p):
        if pow(g, p - 1, p) == 1 and all(
            gcd(pow(g, (p - 1)//q, p) - 1, p) == 1 for q in set(factors)
        ):
            evidence[str(p)] = [g, factors]
            return
    raise ValueError("failed to find primitive root")


def generate():
    examples = []
    for v, n in inputs():
        for p in range(n-1, n-20000, -2):
            if pow(2,p-1,p) == 1 and hints(p) == [p]:
                break
        else:
            raise ValueError("prime search exhausted")
        add_prime(p)
        rows = [hints(n-r) for r in range(3)]
        for q in set(sum(rows, [])):
            add_prime(q)
        examples.append([n, p, rows])
        if len(examples)%16 == 0:
            print("generated", len(examples), "rows", len(evidence), "roots", flush=True)
    cache.write_text(json.dumps([evidence, examples], sort_keys=True, separators=(",", ":"))+"\n")


def check_primes(roots):
    known = {2}
    for key in sorted(roots, key=int):
        p = int(key)
        g, factors = roots[key]
        check(p > 2 and prod(factors) == p - 1 and set(factors) <= known, "incomplete factor tree")
        check(1 < g < p and pow(g, p-1, p) == 1, "invalid generator")
        for q in set(factors):
            check(gcd(pow(g, (p-1)//q, p)-1, p) == 1, "failed order")
        known.add(p)
    return known


def candidates(tests, n, a=0, m=1):
    # Enumerate j with all j mod q <= r, j > 3, j <= floor(n/2).
    if a > n//2:
        return 0
    if m > n//2:
        if a <= 3 or any(a % q > r for r, q in tests):
            return 0
        return 1
    check(tests, "insufficient modulus")
    r, q = tests[0]
    inv = pow(m,-1,q)
    return sum(candidates(tests[1:], n, a+m*((b-a)*inv%q), m*q)
               for b in range(r+1))


def verify():
    roots, examples = json.loads(cache.read_text())
    known = check_primes(roots)
    print("certified_primes", len(known))
    by_v = {}
    for (v, expected), (n, p, rows) in zip(inputs(), examples, strict=True):
        check(expected == n and len(rows)==3, "wrong sample")
        check(n//2 < p <= n-8 and p in known, "gap endpoint")
        tests = []
        for r, factors in enumerate(rows):
            check(prod(factors)==n-r and set(factors)<=known, "factor mismatch")
            for f in sorted(set(factors), reverse=True):
                if f > n-p:
                    tests.append((r, f**factors.count(f)))
        check(candidates(tests, n)==0, f"surviving constraints for {n}")
        by_v.setdefault(v, []).append((n, n-p))
    for v, group in by_v.items():
        print("v2", v, "rows", len(group), "min", min(group)[0], "max", max(group)[0],
              "max_offset", max(d for n, d in group),
              "triples", sum(n//2*(n//2-1)//2 for n, d in group), "survivors", 0)


if __name__ == "__main__":
    if sys.argv[1:] == ["generate"]:
        generate()
    verify()
