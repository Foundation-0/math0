"""Deterministic negative probes for the certificate readers.

Most edits retain the grammar and change a mathematical claim. Several
coordinate edits, signed circulations and compensating substitutions
preserve all but one of the relevant identities. No verifier is called
when constructing or selecting these probes.
"""

from fractions import Fraction as Q
from itertools import permutations


def _document(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode("ascii")


def _encoding():
    # Every alternate spelling of 0 or 1 would otherwise prove a true claim.
    base = b"OT1 general 1 1\nmu 1\nnu 1\ncost 0\nplan 1\nf 0\ng 0\nvalue 0\n"
    for token in ("+1", "01", "1/1", "2/2", "1/0", "1/-1", "1/01", "1.0",
                  "1e0", "1_0", "/1", "1/", "1/2/3", "9" * 100):
        yield f"number-{token}", base.replace(b"mu 1", b"mu " + token.encode())
    for token in ("-0", "0/2", "00"):
        yield f"number-{token}", base.replace(b"f 0", b"f " + token.encode())
    for key, replacement in (
        ("version", b"OT2 general 1 1"), ("unknown", b"OT1 plain 1 1"),
        ("tab", b"OT1\tgeneral 1 1"), ("double-space", b"OT1  general 1 1"),
        ("nul", b"OT1 general\x00 1 1"), ("non-ascii", b"OT1 gener\xffl 1 1"),
        ("negative", b"OT1 general -1 1"), ("zero", b"OT1 general 0 1"),
        ("large", b"OT1 general 1 33"), ("index", b"OT1 general 01 1"),
    ):
        yield key, base.replace(b"OT1 general 1 1", replacement)
    yield "crlf", base.replace(b"\n", b"\r\n")
    yield "truncated", base[:-1]
    yield "trailing-nul", base + b"\x00"
    yield "multiple", base * 2
    yield "empty", b""
    yield "oversize", base + b" " * 65536
    yield "duplicate-field", base.replace(b"plan", b"mu 1\nplan")
    yield "swapped-fields", base.replace(b"f 0\ng 0", b"g 0\nf 0")
    yield "extra-entry", base.replace(b"mu 1", b"mu 1 0")
    # Otherwise valid, testing the component bound even with exact reduction.
    huge = b"1000000000000000000"
    for name, q in (("numerator", huge), ("denominator", b"1/" + huge)):
        yield name, base.replace(b"cost 0", b"cost " + q).replace(
            b"f 0", b"f " + q).replace(b"value 0", b"value " + q)
    # Legal individual components. The third denominator overflows a
    # signed 128-bit common denominator. The sum is not a probability.
    yield "large-lcm", (
        b"OT1 general 3 1\nmu 1/999999999999999989 1/999999999999999991 "
        b"1/999999999999999997\nnu 1\ncost 0 0 0\nplan 1 0 0\nf 0 0 0\ng 0\nvalue 0\n"
    )


def _birkhoff(rows):
    n = int(rows[0][2])
    perm = rows[3][2:]
    for name, term in (
        ("duplicate-index", [perm[1], *perm[1:]]),
        ("out-of-range", [n, *perm[1:]]),
        ("wrong-matching", [perm[1], perm[0], *perm[2:]]),
    ):
        yield name, _document([*rows[:3], [*rows[3][:2], *term], *rows[4:]])
    weight = Q(rows[3][1])
    for name, w in (("zero-weight", 0), ("negative-weight", -weight),
                    ("wrong-total", weight + 1)):
        yield name, _document([*rows[:3], ["term", w, *perm], *rows[4:]])
    if len(rows) >= 5:
        # Conserve mass and positivity but alter the convex combination.
        delta = weight / 2
        yield "transfer-weight", _document([
            *rows[:3], ["term", delta, *perm],
            ["term", Q(rows[4][1]) + delta, *rows[4][2:]], *rows[5:],
        ])
    # Row and column sums stay exactly one, reconstruction changes.
    p = list(map(Q, rows[1][1:]))
    a, b = map(int, perm[:2])
    for cell in (a, n + b):
        p[cell] -= weight / 2
    for cell in (b, n + a):
        p[cell] += weight / 2
    yield "balanced-rectangle", _document([rows[0], ["matrix", *p], *rows[2:]])
    yield "false-count", _document([*rows[:2], ["terms", len(rows) - 2], *rows[3:]])


def _transport(rows):
    kind, _, n = rows[0][1:]
    n = int(n)
    fields = {name: list(map(Q, values)) for name, *values in rows[1:]}

    def edit(**changes):
        updated = fields | changes
        return _document([rows[0], *([key, *v] for key, v in updated.items())])

    def change(name, index, q):
        values = fields[name].copy()
        values[index] = q
        return edit(**{name: values})

    # Use exact small perturbations, including an active and an inactive edge.
    step = Q(1, 997)
    active = next(k for k, p in enumerate(fields["plan"]) if p)
    indices = {"plan": active, "f": active // n, "g": active % n}
    for name in ("mu", "nu", "plan", "f", "g", "value"):
        k = indices.get(name, 0)
        yield name, change(name, k, fields[name][k] + step)
    yield "active-cost", change("cost", active, fields["cost"][active] + step)
    if 0 in fields["plan"]:
        k = fields["plan"].index(0)
        bound = fields["f"][k // n] + fields["g"][k % n]
        yield "unused-dual-violation", change("cost", k, bound - step)
    # Scale probabilities, primal cost and dual cost consistently. This
    # remains a balanced optimal flow, but total mass is no longer one.
    yield "nonunit", edit(**{key: [2 * x for x in fields[key]]
                            for key in ("mu", "nu", "plan", "value")})
    if kind in ("line1", "line2", "concave"):
        for name in ("x", "y", "northwest", "reference"):
            yield name, change(name, 0, fields[name][0] + step)
        # Reflection preserves every cost while violating sorting.
        yield "reflection", edit(x=[-x for x in fields["x"]], y=[-y for y in fields["y"]])
        yield "duplicate-atom", change("x", 1, fields["x"][0])
        if kind == "concave":
            # Replace the northwest plan by the true optimum along with
            # its correct cost. The strict counterexample disappears.
            yield "lost-strictness", edit(northwest=fields["plan"], reference=fields["value"])
    elif kind in ("cycle2", "cycle3"):
        for name in ("rows", "cols"):
            yield f"{name}-repeated", change(name, 1, fields[name][0])
            yield f"{name}-reordered", edit(**{name: fields[name][::-1]})
        for name in ("amount", "drop"):
            yield name, change(name, 0, fields[name][0] + step)
            yield f"{name}-sign", change(name, 0, -fields[name][0])
        yield "partial-pivot", edit(amount=[fields["amount"][0] / 2],
                                    drop=[fields["drop"][0] / 2])
        yield "already-optimal", edit(bad=fields["plan"])
    elif kind == "brenier":
        for name in ("x", "y", "psi", "conjugate", "margin"):
            yield name, change(name, 0, fields[name][0] + step)
        for i, j in enumerate(fields["map"]):
            yield f"atom-{i}", change("map", i, (int(j) + 1) % n)
        yield "out-of-range", change("map", 0, n)
        # Fenchel slack and the map are unchanged. The half-cost
        # potentials no longer correspond to the supplied full-cost dual.
        yield "unpaired-gauge", edit(psi=[q + step for q in fields["psi"]],
                                    conjugate=[q - step for q in fields["conjugate"]])
    elif kind in ("gap", "impossible"):
        yield "miscount", change("count", 0, fields["count"][0] + 1)
        if kind == "gap":
            for i, j in enumerate(fields["map"]):
                yield f"map-{i}", change("map", i, (int(j) + 1) % n)
            for name in ("gap", "best"):
                yield name, change(name, 0, fields[name][0] + step)
            yield "shifted-bound", edit(best=[fields["best"][0] + step],
                                       gap=[fields["gap"][0] + step])
            yield "zero-gap", edit(best=fields["value"], gap=[0])
    elif kind == "sinkhorn":
        for name in ("delta", "ratio", "bias", "gibbs", "divergence"):
            yield name, change(name, 0, fields[name][0] + step)
        for i, factor in enumerate(fields["factors"]):
            yield f"factor-{i}", change("factors", i, factor + step)
        yield "common-factor", edit(factors=[2 * q for q in fields["factors"]])
        yield "zero-temperature-limit", edit(ratio=[0], gibbs=fields["plan"],
                                            bias=[0], factors=[n] * 3)
        yield "infinite-temperature-limit", edit(
            ratio=[1], gibbs=[Q(1, n * n)] * (n * n),
            bias=[fields["delta"][0] * (n - 1) / n], factors=[1] * 3)
        if n == 3:
            # A directed circulation preserves marginals, Gibbs cost and
            # all scalar identities, but destroys the pointwise Gibbs law.
            p = fields["gibbs"].copy()
            delta = p[1] / 2
            for i in range(n):
                p[i * n + (i + 1) % n] += delta
                p[i * n + (i - 1) % n] -= delta
            yield "gibbs-circulation", edit(gibbs=p)


def _edge_cases():
    # Equalities, zero gap and all cycle inequalities still hold.
    yield "signed-plan", (
        b"OT1 general 2 2\nmu 1/2 1/2\nnu 1/2 1/2\ncost 0 0 0 0\n"
        b"plan 1 -1/2 -1/2 1\nf 0 0\ng 0 0\nvalue 0\n"
    )
    # Both couplings are optimal. Only one is the quantile coupling.
    yield "wrong-quantiles", (
        b"OT1 line1 2 2\nmu 1/2 1/2\nnu 1/2 1/2\ncost 2 3 1 2\n"
        b"plan 1/2 0 0 1/2\nf 0 -1\ng 2 3\nvalue 2\nx 0 1\ny 2 3\n"
        b"northwest 0 1/2 1/2 0\nreference 2\n"
    )
    # Negative square root with the corresponding *valid* LP solution.
    yield "sqrt-sign", (
        b"OT1 concave 2 2\nmu 1/2 1/2\nnu 1/2 1/2\ncost 3 -5 0 4\n"
        b"plan 0 1/2 1/2 0\nf 0 0\ng 0 -5\nvalue -5/2\nx 0 9\ny 9 25\n"
        b"northwest 1/2 0 0 1/2\nreference 7/2\n"
    )
    # Valid pivot to the optimum, but a two-pair move already improves it.
    yield "shorter-cycle", (
        b"OT1 cycle3 3 3\nmu 1/3 1/3 1/3\nnu 1/3 1/3 1/3\n"
        b"cost 1 0 1/2 1/2 1 0 0 1/2 1\nplan 0 1/3 0 0 0 1/3 1/3 0 0\n"
        b"f 0 0 0\ng 0 0 0\nvalue 0\nbad 1/3 0 0 0 1/3 0 0 0 1/3\n"
        b"rows 0 1 2\ncols 0 1 2\namount 1/3\ndrop 1\n"
    )
    # A deterministic optimal plan can lie on a cell boundary.
    yield "cell-tie", (
        b"OT1 brenier 2 2\nmu 1/2 1/2\nnu 1/2 1/2\ncost 2 2 2 2\n"
        b"plan 1/2 0 0 1/2\nf 0 0\ng 2 2\nvalue 2\nx -1 0 1 0\ny 0 -1 0 1\n"
        b"psi 1/2 1/2\nconjugate -1/2 -1/2\nmap 0 1\nmargin 0\n"
    )
    # Both power-cell assignments are strict. The segments still cross
    # at (15/2, 0) at distinct interpolation times 3/4 and 1/2.
    yield "transverse-crossing", (
        b"OT1 brenier 2 2\nmu 1/2 1/2\nnu 1/2 1/2\ncost 100 145 50 85\n"
        b"plan 1/2 0 0 1/2\nf 100 45\ng 0 40\nvalue 185/2\nx 0 0 3 1\ny 10 0 12 -1\n"
        b"psi -50 -35/2\nconjugate 50 105/2\nmap 0 1\nmargin 5/2\n"
    )
    # The unequal marginals still admit a deterministic map.
    yield "false-impossibility", (
        b"OT1 impossible 3 2\nmu 1/2 1/4 1/4\nnu 1/2 1/2\ncost 0 1 1 0 1 0\n"
        b"plan 1/2 0 0 1/4 0 1/4\nf 0 0 0\ng 0 0\nvalue 0\ncount 0\n"
    )
    # The reported map is feasible and has exactly the reported cost and
    # positive gap. The other feasible map is cheaper at 9/8.
    yield "second-best-map", (
        b"OT1 gap 3 2\nmu 1/2 1/4 1/4\nnu 1/2 1/2\ncost 1/4 9/4 0 4 4 0\n"
        b"plan 1/4 1/4 1/4 0 0 1/4\nf 1/4 0 -2\ng 0 2\nvalue 5/8\n"
        b"count 2\nmap 1 0 0\nbest 17/8\ngap 3/2\n"
    )
    # All six permutations reconstruct the barycentre exactly. K <= 5 fails.
    yield "too-many-terms", _document([
        ["OT1", "birkhoff", 3, 3], ["matrix", *(["1/3"] * 9)], ["terms", 6],
        *(["term", "1/6", *p] for p in permutations(range(3))),
    ])
    identity = b"OT1 birkhoff 3 3\nmatrix 1 0 0 0 1 0 0 0 1\nterms 2\n"
    yield "repeat-permutation", identity + b"term 1/2 0 1 2\n" * 2
    yield "redundant-zero", identity + b"term 1 0 1 2\nterm 0 1 2 0\n"


def mutations(samples: dict[str, bytes]):
    """Yield a unique description and the complete corrupted bytes."""
    for stem, data in sorted(samples.items()):
        rows = [row.split() for row in data.decode("ascii").splitlines()]
        probes = _birkhoff(rows) if rows[0][1] == "birkhoff" else _transport(rows)
        for name, payload in probes:
            yield f"{stem}/{name}", payload
    for group, probes in (("encoding", _encoding()), ("edge", _edge_cases())):
        for name, payload in probes:
            yield f"{group}/{name}", payload
