"""Replay the exact certificates and exercise both C++ programs."""

import argparse
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, isqrt, prod
from pathlib import Path
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "receipts"
SRC = ROOT / "src"
PUBLISHED = (1, 3, 27, 1083, 296081, 696779523, 16503494334993,
             3439079361325736243)
CLAIMS = {9: 6939097800033895442470737, 10: 121040215950296718995771508111153}
PRIMES = (2147483647, 2147483629, 2147483587, 2147483579, 2147483563)
POINTS = ((3, 0), (1, 1), (0, 3))


def equal(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: got {actual!r}, expected {expected!r}")


def scores(n, games, results):
    totals = [0] * n
    for (home, away), (h, a) in zip(games, results, strict=True):
        totals[home] += h
        totals[away] += a
    return tuple(totals)


def brute(n):
    games = list(permutations(range(n), 2))
    seen = 0
    tied = Counter()
    for results in product(POINTS, repeat=len(games)):
        table = scores(n, games, results)
        seen += 1
        if len(set(table)) == 1:
            tied[table[0]] += 1
    equal(seen, 3**(n*(n-1)), "assignments visited")
    print("exhaustive", n, seen, sum(tied.values()))
    return dict(tied)


def two_halves(n):
    games = list(combinations(range(n), 2))
    single = Counter(scores(n, games, outcome)
                     for outcome in product(POINTS, repeat=len(games)))
    return {s: sum(count * single[tuple(s-x for x in v)]
                   for v, count in single.items()) for s in range(2*n-2, 3*n-2)}


def parse(text, n):
    lines = text.splitlines()
    equal(len(lines), n+1, f"row count for {n}")
    result = {}
    for row in lines[:-1]:
        teams, score, count = map(int, row.split())
        equal(teams, n, "team index")
        if count < 0:
            raise ValueError("negative coefficient")
        result[score] = count
    equal(sorted(result), list(range(2*n-2, 3*n-2)), "score coverage")
    equal(lines[-1], f"{n} all {sum(result.values())}", "sum")
    return result


def crt(tables):
    modulus = prod(PRIMES)
    if modulus <= 3**90 or len(set(PRIMES)) != len(PRIMES):
        raise ValueError("insufficient modulus")
    for q in PRIMES:
        if any(q % k == 0 for k in range(2, isqrt(q)+1)):
            raise ValueError("composite modulus")
    basis = [(modulus//q)*pow(modulus//q, -1, q) for q in PRIMES]
    lines = (DATA / "residues.txt").read_text().splitlines()
    expected = [(n, s) for n in range(1, 11) for s in sorted(tables[n])]
    for (n, s), line in zip(expected, lines, strict=True):
        a, b, *r = map(int, line.split())
        equal((a, b), (n, s), "residue indices")
        value = sum(x*y for x, y in zip(r, basis, strict=True)) % modulus
        equal(r, [value % p for p in PRIMES], "canonical residues")
        equal(value, tables[n][s], f"CRT for {n} teams on {s} points")
    print("CRT", len(lines), "coefficients, modulus", modulus)


def structure(tables):
    rotor = run_path(str(SRC / "rotations.py"))
    endpoints = run_path(str(SRC / "endpoints.py"))
    rows = []
    ends = []
    for n, top in enumerate(endpoints["decisive"](12), 1):
        extra = endpoints["one_extra"](n)
        ends.append(f"{n} {extra} {top}")
        equal(tables[n][2*n-2], 1, "all draws")
        equal(tables[n].get(2*n-1, 0), extra, "derangements")
        equal(tables[n][3*n-3], top, "no draws")
        for p, s, fixed in rotor["checks"](n):
            rows.append(f"{n} {p} {s} {fixed}")
            equal(tables[n][s] % p, fixed % p, f"rotation {n} {p} {s}")
            if n % p == 0:
                k = n // p
                j, h = divmod(s - 2*(n-1), p)
                lower = tables[k][2*(k-1)+j]
                equal(tables[n][s] % p, lower * (comb(p-1, h) * 2**h)**k % p,
                      "equal block coefficient")
                factor = 0 if pow(-2, k, p) == 1 else 1
                equal(sum(tables[n].values()) % p, sum(tables[k].values()) * factor % p,
                      "equal block sum")
    equal(rows, (DATA / "rotations.txt").read_text().splitlines(), "fixed counts")
    equal(ends, (DATA / "endpoints.txt").read_text().splitlines(), "endpoints")
    print("rotations", len(rows), "endpoint rows", len(ends))


def binaries(tables, full, threads):
    with TemporaryDirectory(dir=ROOT) as folder:
        direct = Path(folder) / "count"
        forward = Path(folder) / "forward"
        compiler = ["g++", "-std=c++20", "-O3", "-march=native", "-Wall", "-Wextra"]
        subprocess.run(compiler + [SRC / "count.cpp", "-pthread", "-lgmpxx", "-lgmp",
                                   "-o", direct], check=True)
        subprocess.run(compiler + [SRC / "forward.cpp", "-o", forward], check=True)
        for n in range(1, 13 if full else 10):
            result = subprocess.run([direct, str(n), str(threads)], check=True,
                                    capture_output=True, text=True)
            equal(parse(result.stdout, n), tables[n], "compiled count")
        for args in (["0"], ["13"], ["6", "5"], ["5x"]):
            equal(subprocess.run([direct, *args], check=False).returncode, 2, "bad arguments")
        output = subprocess.check_output([forward] + ([] if full else ["--quick"]), text=True)
        rows = (DATA / "residues.txt").read_text().splitlines()
        equal(output.splitlines(), rows if full else rows[:36], "compiled forward")
        print("compiled programs", "full" if full else "quick")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true", help="rerun both counters at full size")
    parser.add_argument("--threads", type=int, choices=range(1, 5), default=1)
    args = parser.parse_args()
    tables = {n: parse((DATA / f"{n}.txt").read_text(), n) for n in range(1, 13)}
    for n in range(1, 5):
        equal(brute(n), tables[n], "brute force")
    equal(two_halves(5), tables[5], "joining single rounds")
    for n, expected in enumerate(PUBLISHED, 1):
        equal(sum(tables[n].values()), expected, "published value")
    crt(tables)
    for n, claim in CLAIMS.items():
        total = sum(tables[n].values())
        equal(total, claim, "claim")
        print(n, total, "VERIFIED", "xor", total ^ claim, "difference", total-claim)
    structure(tables)
    run_path(str(ROOT / "tests" / "remainders.py"))["check"]()
    binaries(tables, args.full, args.threads)
    print("PASS")


if __name__ == "__main__":
    main()
