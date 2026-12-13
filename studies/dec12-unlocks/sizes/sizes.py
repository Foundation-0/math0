#!/usr/bin/env python3
"""How large are the explicit constants in the December 2026 claims?

Every constant is written as tower(h, x) = 2^2^...^x (h twos) with an exact
integer or exact rational-exponent top x.  The "storey count" is the number
of times log2 must be applied before the value drops below 2^64, which is
about the size of the largest exhaustive searches.  A constant with storey
count 0 can be reached by a computer search; anything of 2 or more cannot.

Bounds on a logarithmic height or on log(denominator) are converted to
bounds on the quantity itself (one more storey) before counting.
Standard library only, exact integer arithmetic.
"""
import json
import sys
from math import factorial

SEARCH_BITS = 64


def log2_ceil(n):
    """Least k with 2^k >= n, for a positive integer n."""
    return (n - 1).bit_length()


def storeys(h, top):
    """Storeys of tower(h, top) above the search scale; top a positive int."""
    count = h
    while top > SEARCH_BITS:
        top = log2_ceil(top)
        count += 1
    return max(count - 1, 0)   # one log2 is free: 2^64 itself is reachable


def tower_top_from_power(base, exponent):
    """Upper bound for log2(base^exponent), as an integer."""
    return log2_ceil(base) * exponent


def nat_log2(n):
    return n.bit_length() - 1


def rows():
    out = []

    def add(name, source, parameter, h, top, bounds, note=""):
        out.append({"claim": name, "source": source, "at": parameter,
                    "form": f"tower({h}, top)", "top_bits": top.bit_length(),
                    "top": top if top < 10**12 else None,
                    "bounds": bounds, "storeys": storeys(h, top), "note": note})

    # abc over Q, PR #97 AbcInequalityRationals: K = tower 3 (12 n + 90), eps = 1/(n+1)
    for n in (0, 1, 9):
        add("abc over Q", "PR #97 AbcInequalityRationals", f"eps = 1/{n + 1}",
            3, 12 * n + 90, "multiplier K in c <= K rad^(1+eps)")
    # abc, OpenAI: K = tow_6(10^15 N), N = 1 + ceil(1/eps)
    for eps_inv in (1, 2, 10):
        add("abc over Q", "OpenAI, The abc conjecture (11 Dec)", f"eps = 1/{eps_inv}",
            6, 10**15 * (1 + eps_inv), "multiplier K in c <= max(K, rad^(1+eps))")
    # effective Roth: log y >= 2^(2^64 (n+1)^6 (log2(e(n+1)) + 2)^5) (1 + log |f|_1)
    for e, n in ((3, 0), (3, 2), (4, 2)):
        top = 2**64 * (n + 1)**6 * (nat_log2(e * (n + 1)) + 2)**5
        add("effective Roth", "PR #97 EffectiveRoth",
            f"degree {e}, exponent 2 + 1/{n + 1}", 2, top,
            "least denominator y the statement speaks about",
            "one storey added: the file bounds log y")
    # effective Ridout: log y >= 2^(((d+t+2)^((2d+4)^(24(t+1)^2+2)) + 2)^16000)
    d, t = 2, 0
    inner_log2 = tower_top_from_power(d + t + 2, (2 * d + 4)**(24 * (t + 1)**2 + 2))
    add("effective Ridout", "PR #97 EffectiveRidout", "degree 2, exponent 3",
        2, (inner_log2 + 1) * 16000, "least denominator y",
        "top is an upper bound for the exponent; one storey added")
    # effective subspace: h(x) > 2^((16(r+R+1))^(3r+70) (d+1)^7 (t+1)^6 (log2((d+1)(t+1))+1)^7)
    r, R, d, t = 2, 2, 1, 0
    top = (16 * (r + R + 1))**(3 * r + 70) * (d + 1)**7 * (t + 1)**6 \
        * (nat_log2((d + 1) * (t + 1)) + 1)**7
    add("effective subspace", "PR #97 EffectiveSubspace", "r = R = 2 over Q, eps = 1",
        2, top, "least height of x the statement speaks about",
        "one storey added: the file bounds a logarithmic height")
    # effective Mordell: h <= (15 delta d)^(2e9 d) (1 + H + log disc) + (15 delta d)^(4e16 d)
    for delta, d in ((4, 1), (6, 1), (4, 2)):
        top = tower_top_from_power(15 * delta * d, 4 * 10**16 * d)
        add("effective Mordell", "PR #97 EffectiveMordell.Plane",
            f"plane degree {delta}, field degree {d}", 2, top,
            "height of a rational point", "one storey added: logarithmic height")
    add("effective Mordell, all degrees", "PR #97 EffectiveMordellSharp.Mordell",
        "plane degree 4", 2, tower_top_from_power(4, 2**420),
        "height of a rational point", "one storey added: logarithmic height")
    # Serre uniformity over Q: p > 2^(2^161)
    add("Serre uniformity over Q", "PR #97 SerreUniformityQuestion (d)", "all non-CM E/Q",
        2, 161, "least prime with guaranteed surjective mod-p image",
        "conjectured value 37")
    add("Serre uniformity, number fields", "PR #97 SerreUniformityQuestion (a)", "degree 1",
        3, 20, "least prime with image containing SL2")
    # abc over number fields, fixed degree: C = 2^2^((d+3)!^160 (n+2)^2), additive on log height
    for dd, n in ((1, 0), (2, 0)):
        add("abc over number fields", "PR #97 AbcInequalityFields (b)",
            f"degree {dd}, eps = 1/{n + 1}", 3,
            tower_top_from_power(factorial(dd + 3), 160) + 2 * log2_ceil(n + 2),
            "multiplier exp(C)", "one storey added: additive on a logarithmic height")
    add("explicit injective polynomial x^n + 3y^n", "PR #97 FueterPolyaExplicit",
        "odd n", 6, 421, "least exponent n covered")
    add("class-group torsion and field counts", "PR #97 ClassGroupsAndFields",
        "degree 2, eps = 1/2", 5, 2**(7 * 6**4) * 2**6, "constant C in |Cl[l]| <= C |disc|^eps")
    add("sum-product", "PR #97 ErdosSzemeredi", "degree 1, eps = 1/2",
        9, 10**9 * 4 + 1, "least set size N covered")
    return out


BEYOND_TOWERS = [
    ("four-term equations", "FourTermEquation", "ack 13 28"),
    ("effective Faltings off cosets", "EffectiveFaltings", "ack 17 (b+5)"),
    ("effective Shafarevich for curves", "EffectiveShafarevich", "ack 28 (g+[F:Q]+5)"),
    ("torsion of abelian varieties", "TorsionConjecture", "(ack 6 (g+9) d)^(ack 6 (g+9))"),
    ("uniform Bombieri-Lang", "UniformBombieriLang", "ack 23 (sigma+1)"),
    ("uniform Mordell count", "UniformMordellCountSharp", "ack 11 (g+[F:Q]+5)"),
]

NO_CONSTANT = [
    ("extended Riemann hypothesis", "ExtendedRiemannHypothesis"),
    ("Artin holomorphy", "ArtinHolomorphy"),
    ("Dedekind conjecture", "DedekindConjecture"),
]


def main():
    table = rows()
    out = {"search_bits": SEARCH_BITS, "towers": table,
           "ackermann": [{"claim": a, "file": b, "constant": c} for a, b, c in BEYOND_TOWERS],
           "no_constant": [{"claim": a, "file": b} for a, b in NO_CONSTANT],
           "reachable": [r["claim"] for r in table if r["storeys"] == 0]}
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
