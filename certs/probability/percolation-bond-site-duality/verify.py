"""Read and challenge the stored proofs without loading any generator code."""

import argparse
from fractions import Fraction
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).resolve().parent
GRAPHS = {"K4": (6, 4), "2x3": (7, 6), "3x3": (12, 9),
          "reduced-2x3": (5, 6), "reduced-3x4": (13, 12),
          "triangular-2x3": (9, 6), "hexagonal-2x5": (11, 10)}
EVENTS = ("LR", "TB", "NW-SE", "NE-SW")


def check(ok, label):
    if not ok:
        raise ValueError(label)


def read(name):
    lines = (ROOT / "data" / (name + ".jsonl")).read_bytes().splitlines(keepends=True)
    rows = [json.loads(line) for line in lines]
    for row, line in zip(rows, lines, strict=True):
        canonical = json.dumps(row, separators=(",", ":"), sort_keys=True, allow_nan=False)
        check(line == (canonical + "\n").encode("ascii"), "noncanonical JSON")
    return rows


def reject(test, *args):
    try:
        test(*args)
    except ValueError:
        return 1
    raise RuntimeError(f"corruption escaped {test.__name__}")


def histogram(c, m):
    check(len(c) == m+1 and all(type(v) is int and 0 <= v <= comb(m, i)
                                for i, v in enumerate(c)), "invalid histogram")


def homogeneous(c, p):
    m = len(c) - 1
    return sum(v * p**k * (1-p)**(m-k) for k, v in enumerate(c))


def crossing(row, proof):
    n = row["n"]
    m = 2*n*(n-1) + 1
    c, f, df = row["counts"], row["power"], row["derivative"]
    check(row["kind"] == "crossing" and row["bonds"] == m and
          row["configurations"] == 2**m and row["flips"] == m*2**(m-1), "box")
    histogram(c, m)
    check(len(f) == m+1 and df == [i*f[i] for i in range(1, m+1)], "derivative")
    edges = row["pivotal_by_edge"]
    check((c, row["table_sha256"], edges) == proof, "simple-path reconstruction")
    check(len(edges) == m, "pivotal edge count")
    for counts in edges:
        histogram(counts, m-1)
        check(any(counts), "irrelevant edge")
    pivotal = [sum(v) for v in zip(*edges)]
    check(pivotal == row["pivotal_by_rank"], "pivotal sum")
    # m+1 exact points determine the degree <= m residual polynomials.
    for j in range(m+1):
        p = Fraction(j, m)
        value = homogeneous(c, p)
        check(value == sum(a*p**i for i, a in enumerate(f)), "power expansion")
        check(value + homogeneous(c, 1-p) == 1, "duality")
        check(homogeneous(pivotal, p) == sum(a*p**i for i, a in enumerate(df)),
              "pivotal interpolation")
    half = Fraction(1, 2)
    check(homogeneous(c, half) == Fraction(row["probability_half"]) == half, "half")
    check(homogeneous(pivotal, half) == Fraction(row["slope_half"]), "slope")


def rhombus(n):
    """Scalar flood on each colouring. The six shifts preserve row boundaries."""
    m = n*n
    left = sum(1 << i for i in range(0, m, n))
    right = left << (n-1)
    top = (1 << n) - 1
    bottom = top << (m-n)

    def connects(mask, source, goal):
        seen = mask & source
        while seen and not seen & goal:
            east, west = (seen & ~right) << 1, (seen & ~left) >> 1
            neighbours = east | west | ((seen | east) << n) | ((seen | west) >> n)
            more = neighbours & mask & ~seen
            if not more:
                return False
            seen |= more
        return bool(seen & goal)

    c = [0] * (m+1)
    for state in range(1 << m):
        lr = connects(state, left, right)
        tb = connects((1 << m) - 1 - state, top, bottom)
        check(lr != tb, "rhombus crossing")
        c[state.bit_count()] += int(lr)
    check(sum(c) == 2**(m-1), "rhombus half")
    return dict(kind="triangular_site", n=n, sites=m, counts=c, probability_half="1/2")


def packed(c, m, base):
    """Encode a nonnegative polynomial in the odds variable as one integer.

    Every product or elevated marginal here has degree <= D and coefficients
    bounded by binom(D,k) < base = 2^(D+1). No digits carry. In particular,
    checking a + gap == b proves coefficient equality with a nonnegative gap.
    """
    histogram(c, m)
    return sum(v * base**k for k, v in enumerate(c))


def correlation(row, marginals):
    m = row["variables"]
    a, b = row["pair"]
    base = 1 << (2*m + 1)
    factor = (1 + base)**m
    product = packed(marginals[a], m, base) * packed(marginals[b], m, base)
    both = packed(row["joint"], m, base)
    disjoint = packed(row["disjoint"], m, base)
    check(factor*both == product + packed(row["fkg_gap"], 2*m, base), "FKG")
    check(product == factor*disjoint + packed(row["bk_gap"], 2*m, base), "BK")
    if a == b:
        check(row["joint"] == marginals[a], "repeated event")


def domination(row, bond, site):
    d = max(len(bond), len(site)) - 1
    check(d == row["degree"], "elevation degree")
    base = 1 << (d + 1)
    a = packed(bond, len(bond)-1, base) * (1+base)**(d+1-len(bond))
    b = packed(site, len(site)-1, base) * (1+base)**(d+1-len(site))
    gap = packed(row["bond_minus_site"], d, base)
    check(a == b + gap and gap > 0, "strict domination")


def corrupt(row, key):
    vector = row[key].copy()
    vector[len(vector)//2] ^= 1
    return {**row, key: vector}


def review_events(rows, tables):
    index = {}
    for r in rows:
        kind = r["kind"]
        category = r.get("trial", "")
        event = tuple(r["pair"]) if kind == "correlation" else r.get("event")
        key = (r["graph"], category, event)
        check(key not in index, "duplicate event")
        index[key] = r
    rejected = 0
    for graph, sizes in GRAPHS.items():
        results = {}
        for trial, m in zip(("bond", "site"), sizes):
            group = index.pop((graph, trial, None))
            counts = group["counts"]
            check(group["kind"] == "events" and group["variables"] == m and
                  set(counts) == set(EVENTS), "marginals")
            results[trial] = counts
            if graph.startswith("reduced") and trial == "bond":
                check(counts["LR"] == tables["box 2" if graph == "reduced-2x3" else "box 3"], "reduced grid")
            for pair in combinations_with_replacement(EVENTS, 2):
                row = index.pop((graph, trial, pair))
                check(row["variables"] == m and row["kind"] == "correlation", "pair")
                correlation(row, counts)
                for field in ("joint", "disjoint", "fkg_gap", "bk_gap"):
                    rejected += reject(correlation, corrupt(row, field), counts)
                if trial == "bond" and graph in ("2x3", "3x3") and "NE-SW" not in pair:
                    for k in ("joint", "disjoint"):
                        tables[" ".join((graph, *pair, k))] = row[k]
        for event in EVENTS:
            row = index.pop((graph, "", event))
            check(row["kind"] == "domination", "comparison row")
            args = results["bond"][event], results["site"][event]
            domination(row, *args)
            rejected += reject(domination, corrupt(row, "bond_minus_site"), *args)
    check(not index, "unexpected event rows")
    return rejected


def match_native(lines, tables):
    expected = sorted("counts " + tag + " " + " ".join(map(str, counts))
                      for tag, counts in tables.items())
    check(len(expected) == 28 and sorted(lines) == expected, "native histograms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", type=Path, help="output from the native --tables run")
    options = parser.parse_args()
    tables = {}
    rejected = 0
    derive = run_path(str(ROOT / "path_proof.py"))["derive"]
    previous = 0
    for n, row in enumerate(read("crossings"), 1):
        check(n <= 4 and n == row["n"] and Fraction(row["slope_half"]) > previous, "slope order")
        proof = derive(n)
        crossing(row, proof)
        rejected += reject(crossing, {**row, "table_sha256": "0"*64}, proof)
        for i, edge in enumerate(row["pivotal_by_edge"]):
            changed = row["pivotal_by_edge"].copy()
            changed[i] = [0] * len(edge)
            rejected += reject(crossing, {**row, "pivotal_by_edge": changed}, proof)
        previous = Fraction(row["slope_half"])
        for field in ("counts", "power", "derivative", "pivotal_by_rank"):
            rejected += reject(crossing, corrupt(row, field), proof)
        tables[f"box {n}"] = row["counts"]
    check(len(tables) == 4, "missing box")
    rhombi = read("rhombi")
    check(len(rhombi) == 4, "missing rhombus")
    for n, row in enumerate(rhombi, 1):
        expected = rhombus(n)
        check(row == expected, "triangular site")
        rejected += reject(check, corrupt(row, "counts") == expected, "triangular site")
    rejected += review_events(read("events"), tables)
    thresholds = read("thresholds")
    reader = run_path(str(ROOT / "review_thresholds.py"))
    reader["review"](thresholds)
    rejected += reader["mutations"](thresholds)
    if options.tables:
        lines = [s for s in options.tables.read_text(encoding="ascii").splitlines()
                 if s.startswith("counts ")]
        match_native(lines, tables)
        rejected += reject(match_native, lines[:-1], tables)
        rejected += reject(match_native, [lines[0] + " 1", *lines[1:]], tables)
        print(f"native_histograms={len(tables)} differing_coefficients=0")
    print("verified FKG=140 BK=140 strict_domination=28 residuals=0",
          f"rejected_corruptions={rejected}")


if __name__ == "__main__":
    main()
