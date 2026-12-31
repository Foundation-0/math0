"""Tamper tests: each altered claim or altered table must be rejected by the verifier.

Usage: python3 -I -B src/test_tamper.py
"""

import importlib.util
import sys
from dataclasses import replace
from fractions import Fraction
from math import comb
from pathlib import Path

SPEC = importlib.util.spec_from_file_location(
    "verify_independent", Path(__file__).resolve().parent / "verify_independent.py")
V = importlib.util.module_from_spec(SPEC)
sys.modules["verify_independent"] = V
SPEC.loader.exec_module(V)

BASE = V.Claims()


def drop_set(n, m):
    return V.special_family(n, m) - {m}


def drop_single(n, m):
    return V.special_family(n, m) - {m & -m}


def swap_layer(n, m):
    return frozenset(x for x in V.special_family(n, m) if x != m) | {m ^ (m & -m)}


CLAIMS = {
    "maximum 1+1/(C(n,2)+1)": (replace(BASE, maximum=lambda n: 1 + Fraction(1, comb(n, 2) + 1)), "exhaustive"),
    "maximum 1+1/(n+2)": (replace(BASE, maximum=lambda n: 1 + Fraction(1, n + 2)), "exhaustive"),
    "maximum 1+1/(n+2), profiles": (replace(BASE, maximum=lambda n: 1 + Fraction(1, n + 2)), "profiles"),
    "maximum 1": (replace(BASE, maximum=lambda n: Fraction(1)), "profiles"),
    "threshold at 9/10": (replace(BASE, threshold=Fraction(9, 10)), "exhaustive"),
    "threshold at 11/10": (replace(BASE, threshold=Fraction(11, 10)), "exhaustive"),
    "sets M of size one allowed": (replace(BASE, low_size=1), "exhaustive"),
    "sets M of size n-1 allowed": (replace(BASE, high_gap=1), "exhaustive"),
    "sets M of size two excluded": (replace(BASE, low_size=3), "exhaustive"),
    "family without M": (replace(BASE, family=drop_set), "special"),
    "family without one singleton": (replace(BASE, family=drop_single), "special"),
    "family with M shrunk": (replace(BASE, family=swap_layer), "special"),
    "whole lattice adds one": (replace(BASE, whole_extra=1), "whole"),
    "whole lattice adds three": (replace(BASE, whole_extra=3), "whole"),
    "Ramsey number k+1": (replace(BASE, ramsey=lambda k: k + 1), "ramsey"),
    "Ramsey number k+3": (replace(BASE, ramsey=lambda k: k + 3), "ramsey"),
    "family count off by one": (replace(BASE, counts={**BASE.counts, 5: 11478}), "exhaustive"),
    "inner layer saves two": (replace(BASE, saving_inner=2), "layers"),
    "gap-two layer saves three": (replace(BASE, saving_gap_two=3), "layers"),
    "bottom layer saves three": (replace(BASE, saving_bottom=3), "layers"),
}

RUN = {
    "exhaustive": lambda c: V.check_exhaustive(c, 5),
    "whole": V.check_whole_lattice,
    "special": lambda c: V.check_special(c, 6),
    "layers": lambda c: V.check_layer_estimates(c, 12),
    "profiles": lambda c: V.check_profiles(c, 12),
    "ramsey": V.check_ramsey,
}


def rejected(run):
    try:
        run()
    except V.CheckError:
        return True
    return False


def main():
    failed = []
    for name, run in RUN.items():
        if rejected(lambda: run(BASE)):
            failed.append(f"true claims rejected: {name}")
    for name, (claims, which) in CLAIMS.items():
        if not rejected(lambda: RUN[which](claims)):
            failed.append(f"altered claim accepted: {name}")
    text = V.PARITY.read_text(encoding="utf-8")
    if rejected(lambda: V.check_parity(text)):
        failed.append("true parity table rejected")
    tables = {
        "flag flipped": text.replace("true,", "false,", 1),
        "weight changed": text.replace(", 7, 6)", ", 8, 6)", 1),
        "row removed": text.replace(text.splitlines()[7] + "\n", "", 1),
        "mask changed": text.replace("[1, 2, 3,", "[1, 2, 5,", 1),
    }
    for name, bad in tables.items():
        if bad == text or not rejected(lambda: V.check_parity(bad)):
            failed.append(f"altered table accepted: {name}")
    for line in failed:
        print(f"FAIL {line}")
    print(f"{len(CLAIMS) + len(tables)} alterations, {len(failed)} problems")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
