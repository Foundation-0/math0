"""Deterministic C/Python cross-checks and the packet corruption sweep."""

import math
import os
import subprocess
import sys
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import explicit
import jets

BIN = Path(os.environ["ENGINE_BIN"]).resolve()


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def scan_check():
    result = subprocess.check_output([BIN / "abc_scan", "20000", "--hits"], text=True)
    lines = result.splitlines()
    summary = next(row for row in lines if row.startswith("scan"))
    print(summary)
    check(summary.split()[1:4] == ["20000", "60795198", "204"], "sweep count")
    hits = []
    for line in lines:
        if not line.startswith("hit"):
            continue
        _, a, b, c, r, q = line.split()
        a, b, c, r = map(int, (a, b, c, r))
        check(1 <= a <= b and a + b == c and math.gcd(a, b) == 1, "primitive sum")
        check(explicit.radical(a * b * c) == r < c, "radical")
        check(abs(float(q) - math.log(c) / math.log(r)) < 1e-13, "quality")
        hits.append((a, b, c))
    expected = [
        (a, c - a, c)
        for c in range(2, 201)
        for a in range(1, c // 2 + 1)
        if math.gcd(a, c) == 1 and explicit.radical(a * (c - a) * c) < c
    ]
    check([t for t in hits if t[2] <= 200] == expected, "small exhaustive scan")
    check(len(set(hits)) == len(hits) == 204, "hit count")
    check(lines[-5].split()[1:5] == ["1", "4374", "4375", "210"], "best hit")
    print(lines[-5])
    eps = Q(1, 2)
    check(max(explicit.multiplier_power(t, eps) for t in hits) == Q(3125, 1512), "finite maximum")
    check(
        explicit.threshold(eps) == 3 * 10**15 and explicit.threshold(Q(3, 7)) == 4 * 10**15,
        "exact threshold",
    )
    for triple, expected_q in zip(
        explicit.RECORDS.values(), (1.6299116841, 1.6259905201, 1.5807560334, 1.5269992246)
    ):
        q = math.log(triple[2]) / math.log(math.prod(map(explicit.radical, triple)))
        check(abs(q - expected_q) < 1e-10, "historical quality")
    ratio = explicit.multiplier_power(explicit.RECORDS["Reyssat"], eps)
    check(ratio == Q(3404825447, 279726264), "record multiplier")
    for bad in ("-1", "1", "2000x", "1000001"):
        check(
            subprocess.run([BIN / "abc_scan", bad], check=False, stderr=subprocess.PIPE).returncode
            == 2,
            "scanner accepted an invalid limit",
        )
    check(
        subprocess.run([BIN / "jet_lines"], check=False, input=b"0 1 2").returncode == 2,
        "partial packet",
    )


def dual_check():
    masks = (-1, 0, 2)
    basis = [tuple(int(j == i) for j in range(5)) for i in range(5)]
    cases = 0
    for label, bad in product((0, 1), range(3)):
        spaces = [
            basis if i == bad else [jets.section(m + label, 1, 0), jets.section(m + label, 0, 1)]
            for i, m in enumerate(masks)
        ]
        for vectors in product(*spaces):
            expected = tuple(
                (1 - label) * math.prod(v[j] for v, j in zip(vectors, indices))
                for indices in product(range(2), repeat=3)
            )
            check(jets.dual_decode(masks, vectors) == expected, "dual packet pairing")
            cases += 1
    vectors = [jets.section(m, Q(2, 3), -1) for m in masks]
    original = jets.dual_decode(masks, vectors)
    vectors[1] = (*vectors[1][:2], 14, 17, -43)
    check(jets.dual_decode(masks, vectors) == original, "kernel perturbation")
    vectors[1] = basis[1]
    check(jets.dual_decode(masks, vectors) != original, "changed projection must propagate")
    print(f"dual packet basis cases={cases}")


def corruption_sweep():
    poly = {(a, b): Q(2 * a + 1, 3 * b + 7) for a in range(5) for b in range(5 - a)}
    clean = jets.encode(poly)
    max_error = 0
    for count, expected in enumerate(((1, 1, 1), (7, 7, 2), (21, 0, 1), (0, 0, 0))):
        exact = dict.fromkeys(jets.METHODS, 0)
        binary = exact.copy()
        trials = 0
        for positions in combinations(range(len(jets.NODES)), count):
            trials += 1
            channels = {m: list(samples) for m, samples in clean.items()}
            for m, i in product(jets.SLOPES, positions):
                channels[m][i] = (101 + i, 102 + m, 103 - i)
            decoded = jets.decode_binary(channels, BIN / "jet_lines")
            for method in jets.METHODS:
                exact[method] += jets.decode(channels, method) == poly
                if decoded[method] is not None:
                    error = max(abs(decoded[method][term] - float(c)) for term, c in poly.items())
                    if error <= 1e-8:
                        max_error = max(max_error, error)
                        binary[method] += 1
        print(f"faults/line={count} trials={trials} exact={exact} binary64={binary}")
        check(tuple(exact.values()) == expected and exact == binary, "corruption sweep")
    print(f"maximum recovered binary64 coefficient error={max_error:.3e}")

    # Vary positions by slope and damage only the derivative channels.
    channels = {m: list(samples) for m, samples in clean.items()}
    for m in jets.SLOPES:
        for i in (m + 2, m + 3):
            value, _, _ = channels[m][i]
            channels[m][i] = (value, 777, 999)
    check(jets.decode(channels) == poly, "derivative-only damage")

    # The binary64 map already loses the offset at the input.
    stressed = dict(poly)
    stressed[0, 0] = Q(2**60 + 1)
    channels = jets.encode(stressed)
    check(jets.decode(channels) == stressed, "large constant over Q")
    binary = jets.decode_binary(channels, BIN / "jet_lines")["jets"]
    check(binary is None or binary[0, 0] != stressed[0, 0], "binary64 precision warning")


if __name__ == "__main__":
    scan_check()
    dual_check()
    corruption_sweep()
