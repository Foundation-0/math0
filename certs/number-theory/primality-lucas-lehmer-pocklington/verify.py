"""Independently check the corpus. The verifier never imports the constructor."""

import argparse
import hashlib
import json
from functools import cache
from math import gcd, isqrt, lcm, prod
from pathlib import Path

DATA = Path(__file__).with_name("data")
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
PRATT = (2, 3, 5, 17, 257, 65537, 2147483647, 4294967291,
         2305843009213693951, 18446744073709551557,
         170141183460469231731687303715884105727,
         340282366920938463463374607431768211297)
POCK = {2113: 64, 2148913153: 995328, 9223457253586108417: 990677827584,
        170141183460514346777263145182298112001: 504857282956046106624000}
LL_PRIMES = {3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127}
SPSP = (2047, 1373653, 25326001, 3215031751)


class Invalid(ValueError):
    """A certificate or a corpus invariant failed."""


def need(ok, message):
    if not ok:
        raise Invalid(message)


def fields(obj, names):
    need(type(obj) is dict and obj.keys() == set(names.split()), f"expected {names}")


def array(value):
    need(type(value) is list, "expected array")
    return value


def integer(value):
    need(type(value) is int, "expected integer")
    return value


def small_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


@cache
def korselt_scan():
    """Sieve the lcm of q-1 over all prime divisors and flag repeated primes."""
    end = 100000
    periods = [1] * end
    squarefree = bytearray([1]) * end
    composite = bytearray(end)
    for q in range(2, end):
        if composite[q]:
            continue
        for n in range(2 * q, end, q):
            composite[n] = 1
            periods[n] = lcm(periods[n], q - 1)
        for n in range(q * q, end, q * q):
            squarefree[n] = 0
    return tuple(n for n in range(4, end) if composite[n] and squarefree[n]
                 and (n - 1) % periods[n] == 0)


def domains():
    return {
        "carmichael": ("n", korselt_scan()),
        "exponents": ("b", tuple(b for b in range(4, 128) if not small_prime(b))),
        "mersenne": ("p", tuple(p for p in range(3, 128) if small_prime(p))),
        "pepin": ("k", (1, 2, 3, 4, 5)),
        "pocklington": ("n", tuple(POCK)),
        "pratt": ("n", PRATT),
        "pseudoprime": ("n", SPSP),
    }


def coverage(name, rows):
    key, expected = domains()[name]
    need(all(type(r) is dict and key in r for r in rows), f"missing {key}")
    need(tuple(integer(r[key]) for r in rows) == expected, f"{name} coverage")


def parse(payload):
    rows = []
    for line in payload.splitlines(keepends=True):
        try:
            row = json.loads(line)
            encoded = json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n"
        except (ValueError, RecursionError) as exc:
            raise Invalid("invalid JSON") from exc
        need(encoded.encode("ascii") == line, "noncanonical or duplicate JSON field")
        rows.append(row)
    return rows


def read_data(directory):
    names = sorted(domains())
    expected = {f"{key}.jsonl" for key in names} | {"SHA256SUMS"}
    need({p.name for p in directory.iterdir()} == expected, "file set")
    corpus, sums = {}, []
    for key in names:
        path = directory / f"{key}.jsonl"
        payload = path.read_bytes()
        sums.append(hashlib.sha256(payload).hexdigest() + "  " + path.name + "\n")
        corpus[key] = parse(payload)
        coverage(key, corpus[key])
    need((directory / "SHA256SUMS").read_bytes() == "".join(sums).encode(), "SHA256SUMS")
    return corpus


def power(a, e, n):
    """Left-to-right binary powering, independent of built-in modular pow."""
    x = 1
    for bit in range(e.bit_length() - 1, -1, -1):
        x = x * x % n
        if (e >> bit) & 1:
            x = x * a % n
    return x


def strong_chain(n, a):
    """Compute each entry directly at its own exponent, including the Fermat end."""
    e = n - 1
    values = [power(a, e, n)]
    while e % 2 == 0:
        e //= 2
        values.append(power(a, e, n))
    values.reverse()
    passed = values[0] == 1 or n - 1 in values[:-1]
    return passed, values


def complete(n, factors):
    qs = [integer(q) for q in array(factors)]
    need(len(qs) >= 2 and qs == sorted(qs) and prod(qs) == n, "factor product")
    need(all(2 <= q < n and small_prime(q) for q in qs), "prime factors")
    return qs


class Checker:
    def __init__(self):
        self.nodes = 0
        self.units = 0
        self.powers = set()

    def mod(self, a, e, n):
        if n < 2**64:
            self.powers.add((n, a, e))
        return power(a, e, n)

    def pratt(self, node, parent=None):
        fields(node, "n a factors")
        n, a = integer(node["n"]), integer(node["a"])
        need(n >= 2 and (parent is None or n < parent), "Pratt descent")
        self.nodes += 1
        if n == 2:
            need(a == 0 and node["factors"] == [], "Pratt leaf")
        else:
            self.order(n, a, node["factors"], n - 1, partial=False)
        return n

    def order(self, n, a, factors, target, partial):
        need(n >= 3 and n % 2 and 1 < a < n, "witness domain")
        remaining, last = target, 1
        need(self.mod(a, n - 1, n) == 1, "Fermat condition")
        for item in array(factors):
            need(len(array(item)) == 2, "factor pair")
            e = integer(item[0])
            q = self.pratt(item[1], n)
            need(last < q and 1 <= e <= remaining.bit_length(), "prime power")
            last = q
            remaining, rem = divmod(remaining, q**e)
            need(rem == 0, "prime power divisibility")
            z = self.mod(a, (n - 1) // q, n) - 1
            if partial:
                need(gcd(z, n) == 1, "Pocklington gcd")
            else:
                need(z != 0, "primitive order")
        need(remaining == 1, "incomplete factored part")

    def pocklington(self, row):
        fields(row, "n f r a factors")
        n, f, r, a = (integer(row[k]) for k in ("n", "f", "r", "a"))
        need(f > 1 and r > 1 and f * r == n - 1, "partial factorization")
        need(f * f > n and gcd(f, r) == 1, "Pocklington bound or coprimality")
        self.order(n, a, row["factors"], f, partial=True)
        need(POCK.get(n) == f, "Pocklington case")

    def pepin(self, row):
        fields(row, "k n residue factors")
        k, n = integer(row["k"]), integer(row["n"])
        need(1 <= k <= 5 and n == (1 << (1 << k)) + 1, "Fermat number")
        x = self.mod(3, n >> 1, n)
        need(integer(row["residue"]) == x and (x == n - 1) == (k < 5), "Pépin")
        if k == 5:
            need(complete(n, row["factors"]) == [641, 6700417], "Euler factor")
        else:
            need(row["factors"] == [], "unexpected Fermat factors")

    def mersenne(self, row):
        fields(row, "p n residues factors perfect sigma")
        p, n = integer(row["p"]), integer(row["n"])
        need(3 <= p <= 127 and small_prime(p) and n + 1 == 1 << p, "Mersenne number")
        seq = array(row["residues"])
        need(len(seq) == p - 1 and seq[0] == 4, "Lucas-Lehmer length or seed")
        # Trace of (2 + sqrt(3))^(2^j) in the quadratic algebra modulo n.
        # Compute both coordinates, independently of the scalar recurrence.
        u, v = 2, 1
        for j, value in enumerate(seq):
            need(integer(value) == (2 * u) % n, f"quadratic trace {j}")
            if j:
                need((seq[j - 1] * seq[j - 1] - value - 2) % n == 0, "recurrence")
            u, v = (u * u + 3 * v * v) % n, (2 * u * v) % n
        need((seq[-1] == 0) == (p in LL_PRIMES), "Lucas-Lehmer verdict")
        factors = array(row["factors"])
        m, sigma = integer(row["perfect"]), integer(row["sigma"])
        if seq[-1] == 0:
            need(not factors and m == n << (p - 1), "even perfect number")
            need(sigma == ((1 << p) - 1) * (n + 1) == 2 * m, "divisor sum")
            return
        need(m == sigma == 0 and len(factors) >= 2, "composite record")
        primes = [self.pratt(t, n) for t in factors]
        need(primes == sorted(primes) and prod(primes) == n, "Mersenne factorization")
        for d in primes:
            need(d % (2 * p) == 1 and d % 8 in (1, 7), "Euler congruences")

    def exponents(self, row):
        fields(row, "a b quotient")
        a, b, q = (integer(row[k]) for k in ("a", "b", "quotient"))
        need(1 < a < b <= 127 and b % a == 0, "exponent divisor")
        need(all(b % i for i in range(2, a)), "least divisor")
        need(q > 1 and q * ((1 << a) - 1) == (1 << b) - 1, "geometric quotient")

    def carmichael(self, row):
        fields(row, "n a x factors phi")
        n, a, x, phi = (integer(row[k]) for k in ("n", "a", "x", "phi"))
        need(3 < n < 100000 and n % 2 == 1, "Carmichael domain")
        qs = complete(n, row["factors"])
        need(len(qs) == len(set(qs)) >= 3, "squarefree, at least three primes")
        need(all((n - 1) % (q - 1) == 0 for q in qs), "Korselt divisibility")
        need(phi == prod(q - 1 for q in qs), "totient")
        need(a in BASES and gcd(n, a) == 1, "coprime MR base")
        passed, chain = strong_chain(n, a)
        need(not passed and 1 < x < n - 1 and x * x % n == 1, "nontrivial root")
        need((x, 1) in zip(chain, chain[1:]) and 1 < gcd(x - 1, n) < n, "MR chain")
        need(all(strong_chain(n, b)[0] for b in BASES[:BASES.index(a)]), "earlier MR base")
        count = 0
        for b in range(1, n):
            if gcd(b, n) == 1:
                need(power(b, n - 1, n) == 1, "Fermat counterexample")
                count += 1
        need(count == phi, "unit count")
        self.units += count

    def pseudoprime(self, row):
        fields(row, "n factors passes reject")
        n = integer(row["n"])
        need(n in SPSP, "strong pseudoprime domain")
        complete(n, row["factors"])
        j = 1 + SPSP.index(n)
        passes = tuple(integer(b) for b in array(row["passes"]))
        need(passes == BASES[:j] and integer(row["reject"]) == BASES[j], "MR bases")
        for a in BASES[:j + 1]:
            need(strong_chain(n, a)[0] == (a in passes), "strong pseudoprime result")

    def verify(self, corpus):
        for name, rows in corpus.items():
            for i, row in enumerate(rows, 1):
                try:
                    getattr(self, name)(row)
                except Invalid as exc:
                    raise Invalid(f"{name} line {i} ({exc})") from exc


def fixtures(corpus, powers, destination):
    """Project exact checks to decimal fields that the C verifier can replay."""
    requests = powers.copy()
    for rows in corpus.values():
        for row in rows:
            n = row.get("n", 0)
            if 3 <= n < 2**64:
                requests.update((n, a, n - 1) for a in BASES)
    records = []
    for n, a, e in sorted(requests):
        passed, _ = strong_chain(n, a)
        records.append(f"M {n} {a} {e} {power(a, e, n)} {int(passed)}")
    for row in corpus["pocklington"]:
        n, f, r = row["n"], row["f"], row["r"]
        if n < 2**64:
            records.extend([f"P {n} {f} {r} 1", f"P {n} {r} {f} 0", f"P {n} {f} {r+1} 0"])
    records.append("P 73 12 6 0")
    for row in corpus["carmichael"] + corpus["pseudoprime"]:
        n = row["n"]
        for q in row["factors"]:
            records.append(f"K {n} {q} {int((n - 1) % (q - 1) == 0)}")
            records.append(f"K {n} {q+1} 0")  # n odd, q+1 even
    records.append(f"END {len(records)}")
    destination.write_text("\n".join(records) + "\n", encoding="ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=DATA)
    parser.add_argument("--fixtures", type=Path)
    args = parser.parse_args()
    corpus = read_data(args.data)
    checker = Checker()
    checker.verify(corpus)
    if args.fixtures:
        fixtures(corpus, checker.powers, args.fixtures)
    series = corpus["mersenne"]
    print(" ".join(f"{name}={len(rows)}" for name, rows in corpus.items()))
    print(f"PASS nodes={checker.nodes} units={checker.units} "
          f"LL_states={sum(len(r['residues']) for r in series)} "
          f"perfect={sum(bool(r['perfect']) for r in series)} "
          f"Mersenne_factors={sum(len(r['factors']) for r in series)}")


if __name__ == "__main__":
    main()
