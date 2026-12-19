"""A polynomial ideal certificate of the explicit five-stage RK barrier."""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as F
from math import prod
from pathlib import Path


@dataclass(frozen=True)
class Poly:
    """Sparse Q-polynomial. Monomials are sorted tuples of variable names."""

    terms: dict

    def __add__(self, other):
        result = self.terms.copy()
        for key, value in polynomial(other).terms.items():
            result[key] = result.get(key, 0) + value
            if not result[key]:
                del result[key]
        return Poly(result)

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        result = {}
        right = polynomial(other).terms
        for a, x in self.terms.items():
            for b, y in right.items():
                key = tuple(sorted(a + b))
                result[key] = result.get(key, 0) + x * y
        return Poly({k: v for k, v in result.items() if v})

    __rmul__ = __mul__


def polynomial(x):
    if isinstance(x, Poly):
        return x
    if isinstance(x, str):
        return Poly({(x,): 1})
    return Poly({(): F(x)} if x else {})


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def cross(x, y):
    return [x[i] * y[j] - x[j] * y[i] for i, j in ((1, 2), (2, 0), (0, 1))]


class InvalidCertificate(ValueError):
    """A claimed polynomial consequence did not expand to the given sum."""


def certificate():
    # Use one-based mathematical subscripts on symbols. No relations among
    # the ten entries below the diagonal or the five weights are imposed.
    stages = range(1, 6)
    A = [[polynomial(f"a{i}{j}" if j < i else 0) for j in stages] for i in stages]
    b = [polynomial(f"b{i}") for i in stages]
    c = [sum(row) for row in A]
    half = F(1, 2)
    assumptions, steps = {}, []

    def derive(key, claim, factors):
        steps.append((key, polynomial(claim), factors))

    def condition(word):
        # The rightmost letter acts first on e. For the exact flow each c
        # multiplies by x, each A integrates from 0 to x, and b integrates
        # from 0 to 1. Thus the degree before the nth letter is n - 1.
        if word not in assumptions:
            v = [polynomial(1)] * 5
            density = len(word) + 1
            for n, op in enumerate(reversed(word), 1):
                if op == "A":
                    v = [dot(row, v) for row in A]
                    density *= n
                elif op == "c":
                    v = [ci * vi for ci, vi in zip(c, v, strict=True)]
                else:
                    raise InvalidCertificate(word)
            if len(word) > 4:
                raise InvalidCertificate(word)
            assumptions[word] = dot(b, v) - F(1, density)
        return word

    # Form all four rows on the full tableau. Products use stages 2,3,4.
    c2, c4, c5 = c[1], c[3], c[4]
    r = [dot(b, col) for col in zip(*A)]
    rc = [x * y for x, y in zip(r, c)]
    g = [dot(r, col) - half * (r[j] - rc[j]) for j, col in enumerate(zip(*A))]
    k = [(x - y * (1 - z)) * (z - c5) for x, y, z in zip(r, b, c)]
    rows = {
        "r": (r, {"A": 1}),
        "s": (rc, {"Ac": 1}),
        "g": (g, {"AA": 1, "A": -half, "Ac": half}),
        "k": (k, {"Ac": 1, "c": -1 - c5, "cc": 1, "A": -c5, "": c5}),
    }
    Ac = [dot(row, c) for row in A]
    cc = [x * x for x in c]
    d = [x - half * y for x, y in zip(Ac, cc)]
    h = {"r": (F(1, 6), F(1, 12)), "s": (F(1, 12), F(1, 20)),
         "g": (0, 0), "k": (0, 0)}
    x, y = {}, {}
    for name, (row, prefixes) in rows.items():
        u, v = h[name]
        for suffix, col, target in (("c", c, u), ("cc", cc, v), ("Ac", Ac, half * v)):
            derive(name + suffix, dot(row[1:4], col[1:4]) - target,
                   {condition(p + suffix): a for p, a in prefixes.items()})
        for tag, out, col, value in (("x", x, c, u), ("y", y, cc, v)):
            out[name] = d[1] * dot(row, col) - col[1] * dot(row, d)
            derive(name + tag, out[name] - d[1] * value,
                   {name + "c": d[1] if tag == "x" else 0,
                    name + "cc": half * col[1] + (d[1] if tag == "y" else 0),
                    name + "Ac": -col[1]})

    # The chain condition makes c2 and w units modulo the order equations.
    w = b[4] * A[4][3]
    a = 120 * A[2][1] * A[3][2]
    t = a * w * c2
    derive("chain", t - 1, {"AAAc": 120})
    for last in ("g", "k"):
        names = ("r", "s", last)
        X, Y = [x[n] for n in names], [y[n] for n in names]
        Z = [rows[n][0][3] for n in names]
        X0 = [d[1] * h[n][0] for n in names]
        # det(X,Y,Z) vanishes identically. Replace X then Y by the columns
        # predicted by the order equations and check both cofactor expansions.
        derive(last + "det", dot(X, cross(Y, Z)), {})
        first = {n + "x": -v for n, v in zip(names, cross(Y, Z))}
        derive(last + "first", dot(X0, cross(Y, Z)), {last + "det": 1, **first})
        second = {n + "y": -v for n, v in zip(names, cross(Z, X0))}
        derive(last + "minor", F(1, 720) * d[1] * d[1] * Z[2],
               {last + "first": 1, **second})
        # Multiply the minor by 2880 (a w)^4. Subtract (t^4 - 1) Z[2].
        derive(last + "4", Z[2],
               {last + "minor": 2880 * prod([a * w] * 4),
                "chain": -(1 + t + t * t + t * t * t) * Z[2]})

    derive("node4", 1 - c4, {"g4": -2 * a * c2, "chain": c4 - 1})
    derive("delta", w * (1 - c5), {"k4": 1, "node4": w + b[3] * (c4 - c5)})
    derive("node5", 1 - c5, {"delta": a * c2, "chain": c5 - 1})
    AAc = [dot(row, Ac) for row in A]
    derive("contradiction", 1,
           {"AAc": -120, condition("cAAc"): 120, "node4": 120 * b[3] * AAc[3],
            "node5": 120 * b[4] * AAc[4]})
    return assumptions, steps


def verify(assumptions, steps):
    """Check every identity in Q[a_ij,b_i] before using the new zero."""
    zeros = assumptions.copy()
    for key, claim, factors in steps:
        expansion = sum((scale * zeros[k] for k, scale in factors.items()), polynomial(0))
        if key in zeros or claim != expansion:
            raise InvalidCertificate(key)
        zeros[key] = claim
    if zeros.get("contradiction") != polynomial(1):
        raise InvalidCertificate("missing unit")


def mutations(assumptions, steps):
    # Change each order target. For each proof line, corrupt one coefficient
    # multiplying a nonzero polynomial, or the claim for a pure identity.
    for word, residual in assumptions.items():
        yield {**assumptions, word: residual + 1}, steps
    known = assumptions.copy()
    for i, (key, claim, factors) in enumerate(steps):
        corrupted = steps.copy()
        for ref in factors:
            if known[ref].terms:
                changed = {**factors, ref: factors[ref] + 1}
                corrupted[i] = (key, claim, changed)
                break
        else:
            corrupted[i] = (key, claim + 1, factors)
        yield assumptions, corrupted
        known[key] = claim


def records(assumptions, steps):
    """Encode the ideal calculation without trusting any claimed result."""
    for word in assumptions:
        tree = "()"
        for letter in reversed(word):
            # A wraps the tree. A new leaf sorts last among siblings.
            tree = "(" + tree + ")" if letter == "A" else tree[:-1] + "())"
        yield {"key": word, "tree": tree}
    for key, _, factors in steps:
        multipliers = {}
        for ref, factor in factors.items():
            terms = polynomial(factor).terms
            if terms:
                multipliers[ref] = [[str(v), m] for m, v in sorted(terms.items())]
        yield {"key": key, "multipliers": multipliers}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write barrier.jsonl in this directory")
    parser.add_argument("--check", action="store_true", help="compare the saved certificate")
    args = parser.parse_args()
    assumptions, steps = certificate()
    verify(assumptions, steps)
    if args.output or args.check:
        data = "".join(json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n"
                       for r in records(assumptions, steps)).encode("ascii")
        path = (args.output or Path(__file__).parent / "data") / "barrier.jsonl"
        if args.check:
            if path.read_bytes() != data:
                raise SystemExit("barrier.jsonl differs from the polynomial certificate")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            return
    killed = 0
    for inputs, lines in mutations(assumptions, steps):
        try:
            verify(inputs, lines)
        except InvalidCertificate:
            killed += 1
        else:
            raise InvalidCertificate("undetected mutation")
    print(f"Five-stage barrier PASS, {len(assumptions)} order equations, "
          f"{len(steps)} polynomial identities, unit derived, {killed} mutations rejected")


if __name__ == "__main__":
    main()
