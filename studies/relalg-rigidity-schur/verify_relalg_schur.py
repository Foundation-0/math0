#!/usr/bin/env python3
"""Companion checks for the NOR-composition and block-Schur development.

Stdlib only. Checks are explicit branches, so optimized and unoptimized runs
print the same receipt.
"""

from __future__ import annotations

import pathlib
import re
import sys


def require(cond, msg):
    if not cond:
        raise SystemExit(msg)


def load_lean():
    path = pathlib.Path(__file__).resolve().parent / "RelAlgRigidityAndSchur.lean"
    text = path.read_text(encoding="utf-8")
    require("\r" not in text, "lean source has CR")
    return text


def scan_lean(text):
    """Source inventory only. This does not compile Lean or validate theorem statements."""
    require(text.startswith("import Init\n"), "lean import is not Init")
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("import ") and stripped != "import Init":
            raise SystemExit("unexpected import")
    banned = ("sorry", "native_decide", "Mathlib", "axiom")
    for word in banned:
        if re.search(r"\b" + word + r"\b", text):
            raise SystemExit("banned token " + word)
    required = (
        "PreservesNor.map_neg",
        "PreservesNor.map_bor",
        "PreservesNor.map_band",
        "PreservesNor.map_bimp",
        "PreservesNor.map_bot",
        "PreservesNor.map_top",
        "PreservesNor.map_subset",
        "PreservesNor.map_disjoint",
        "two_sided_unit_unique",
        "surj_comp_hom_preserves_id",
        "conv_eq_iff",
        "brief_offdiag_pair_is_one_inclusion",
        "schroeder",
        "conv_unique_of_schroeder",
        "conv_preserved",
        "induced_point_preserves_membership",
        "fixed_edge_preserves_membership",
        "twin_free_necessary",
        "fin_twin_free_necessary",
        "quad2_strict_coercive_iff",
        "schur2_congruence",
        "quad3_coercive_iff",
        "schur3_reduce",
    )
    for name in required:
        require(name in text, "missing theorem " + name)


def nor_boolean():
    def nor(a, b):
        return not (a or b)

    def neg(a):
        return nor(a, a)

    def bor(a, b):
        return neg(nor(a, b))

    def band(a, b):
        return nor(neg(a), neg(b))

    def bimp(a, b):
        return bor(neg(a), b)

    for a in (False, True):
        for b in (False, True):
            require(neg(a) is (not a), "neg")
            require(bor(a, b) is (a or b), "bor")
            require(band(a, b) is (a and b), "band")
            require(bimp(a, b) is ((not a) or b), "bimp")
            require(band(a, neg(a)) is False, "bot")
            require(bor(a, neg(a)) is True, "top")


def pack(n, rows):
    bits = 0
    for i in range(n):
        for j in range(n):
            if rows[i][j]:
                bits |= 1 << (i * n + j)
    return bits


def unpack_bit(n, mask, i, j):
    return (mask >> (i * n + j)) & 1


def nor_mask(n, r, s):
    full = (1 << (n * n)) - 1
    return (~(r | s)) & full


def comp_mask(n, r, s):
    out = 0
    for i in range(n):
        for k in range(n):
            hit = 0
            for j in range(n):
                if unpack_bit(n, r, i, j) and unpack_bit(n, s, j, k):
                    hit = 1
                    break
            if hit:
                out |= 1 << (i * n + k)
    return out


def conv_mask(n, r):
    out = 0
    for i in range(n):
        for j in range(n):
            if unpack_bit(n, r, j, i):
                out |= 1 << (i * n + j)
    return out


def ident_mask(n):
    out = 0
    for i in range(n):
        out |= 1 << (i * n + i)
    return out


def twin_obstruction():
    n = 3
    # 0 and 1 are structural twins: both point only at 2, and nothing points back.
    edge = pack(n, (
        (0, 0, 1),
        (0, 0, 1),
        (0, 0, 0),
    ))
    et = conv_mask(n, edge)
    seen = {edge, et}
    stack = [edge, et]
    while stack:
        cur = stack.pop()
        for other in tuple(seen):
            for nxt in (nor_mask(n, cur, other), comp_mask(n, cur, other), comp_mask(n, other, cur)):
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
    ident = ident_mask(n)
    require(ident not in seen, "identity appeared in a twin span")
    for mask in seen:
        for z in range(n):
            require(unpack_bit(n, mask, 0, z) == unpack_bit(n, mask, 1, z), "twin row")
            require(unpack_bit(n, mask, z, 0) == unpack_bit(n, mask, z, 1), "twin col")
    # A twin-free tournament edge on two points does generate the diagonal.
    e2 = pack(2, ((0, 1), (0, 0)))
    et2 = conv_mask(2, e2)
    seen2 = {e2, et2}
    stack2 = [e2, et2]
    while stack2:
        cur = stack2.pop()
        for other in tuple(seen2):
            for nxt in (nor_mask(2, cur, other), comp_mask(2, cur, other), comp_mask(2, other, cur)):
                if nxt not in seen2:
                    seen2.add(nxt)
                    stack2.append(nxt)
    require(ident_mask(2) in seen2, "twin-free edge failed to reach identity")
    return len(seen), len(seen2)


def quad2(a, b, c, x, y):
    return a * x * x + 2 * b * x * y + c * y * y


def disc2(a, b, c):
    return a * c - b * b


def quad3(a, b, c, d, e, f, x, y, z):
    return (
        a * x * x
        + b * y * y
        + c * z * z
        + 2 * d * x * y
        + 2 * e * x * z
        + 2 * f * y * z
    )


def det3(a, b, c, d, e, f):
    return a * b * c + 2 * d * e * f - a * f * f - b * e * e - c * d * d


def schur_numeric():
    samples = (
        (1, 0, 1),
        (2, 1, 2),
        (3, -4, 6),
        (1, 2, 3),
        (5, 5, 5),
        (-2, 1, -2),
        (4, -3, 3),
    )
    points = tuple(range(-4, 5))
    for a, b, c in samples:
        syl = a > 0 and disc2(a, b, c) > 0
        for x in points:
            for y in points:
                q = quad2(a, b, c, x, y)
                left = a * q
                right = (a * x + b * y) * (a * x + b * y) + disc2(a, b, c) * y * y
                require(left == right, "schur2 identity")
                if syl and (x != 0 or y != 0):
                    require(q > 0, "schur2 positive")
        q_axis = quad2(a, b, c, 1, 0)
        require(q_axis == a, "axis")
        q_vec = quad2(a, b, c, -b, a)
        require(q_vec == a * disc2(a, b, c), "schur vector")
        if not syl:
            if not a > 0:
                require(q_axis <= 0, "nonpositive pivot")
            else:
                require(a > 0 and disc2(a, b, c) <= 0, "disc witness setup")
                require(q_vec <= 0, "nonpositive disc witness")
                require(-b != 0 or a != 0, "witness zero")


def schur3_numeric():
    triples = (
        (2, 3, 4, 1, 0, 1),
        (3, 3, 3, 1, 1, 1),
        (1, 1, 1, 1, 0, 0),
        (2, 2, 2, 0, 0, 3),
        (4, 1, 4, 2, 2, 1),
        (1, 2, 1, 0, 1, 0),
        (5, -1, 5, 2, -2, 1),
    )
    coords = (-3, -1, 0, 1, 2)
    for a, b, c, d, e, f in triples:
        p = a * b - d * d
        det = det3(a, b, c, d, e, f)
        syl = a > 0 and p > 0 and det > 0
        for x in coords:
            for y in coords:
                for z in coords:
                    q = quad3(a, b, c, d, e, f, x, y, z)
                    lin = a * x + d * y + e * z
                    q2 = quad2(p, a * f - d * e, a * c - e * e, y, z)
                    require(a * q == lin * lin + q2, "schur3 reduce")
                    disc = p * (a * c - e * e) - (a * f - d * e) * (a * f - d * e)
                    require(disc == a * det, "disc factor")
                    if syl and (x != 0 or y != 0 or z != 0):
                        require(q > 0, "schur3 positive")
        require(quad3(a, b, c, d, e, f, 1, 0, 0) == a, "axis3")
        require(quad3(a, b, c, d, e, f, -d, a, 0) == a * p, "pivot3")
        cx = d * f - b * e
        cy = d * e - a * f
        cz = p
        require(
            a * cx + d * cy + e * cz == 0,
            "linear form",
        )
        if a != 0 and p != 0:
            require(quad3(a, b, c, d, e, f, cx, cy, cz) == p * det, "cofactor value")
        if not syl:
            if not a > 0:
                require(quad3(a, b, c, d, e, f, 1, 0, 0) <= 0, "pivot fail")
            elif not p > 0:
                witness = quad3(a, b, c, d, e, f, -d, a, 0)
                require(witness <= 0, "schur pivot fail")
                require(a != 0, "pivot vector")
            else:
                witness = quad3(a, b, c, d, e, f, cx, cy, cz)
                require(witness <= 0, "det witness")
                require(cz != 0, "det vector")


def main():
    text = load_lean()
    scan_lean(text)
    nor_boolean()
    twin_n, twin_free_n = twin_obstruction()
    schur_numeric()
    schur3_numeric()
    sys.stdout.write(
        "\n".join(
            (
                "RELALG_SCHUR_VERIFY",
                "lean_source_text_scan=pass",
                "lean_proof_check=not_run",
                "nor_boolean=pass",
                "twin_span_size=" + str(twin_n),
                "twin_free_span_size=" + str(twin_free_n),
                "twin_obstruction=pass",
                "schur2_identity=pass",
                "schur2_iff_witness=pass",
                "schur3_identity=pass",
                "schur3_iff_witness=pass",
                "status=pass",
            )
        )
        + "\n"
    )


if __name__ == "__main__":
    main()
