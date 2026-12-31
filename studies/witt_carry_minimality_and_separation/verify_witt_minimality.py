#!/usr/bin/env python3
"""Recompute the finite Witt-carry and seven-label certificates."""
import argparse
import io
import json
import os
import stat
import sys
import tempfile
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, pairwise, product
from pathlib import Path
from math import isqrt

CERTIFICATE = Path(__file__).with_name("witt_minimality_certificates.json")
CERTIFICATE_TOP_KEYS = {
    "bundle", "certified_results", "thin_mode", "lift_census",
    "fano_core", "extended_core", "global_separation", "seven_labels",
    "prime_cube",
}

LABELS = 75
THIN_DIMENSION = 3


class VerificationFailure(Exception):
    """A failed mathematical or certificate check with a stable identifier."""

    def __init__(self, check_id, detail=""):
        super().__init__(f"{check_id}: {detail}" if detail else check_id)
        self.check_id = check_id
        self.detail = detail


def require(condition, check_id, detail=""):
    if not condition:
        raise VerificationFailure(check_id, detail)


def gcd2(a, b):
    """Exact integer greatest common divisor (Euclid)."""
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def gcd_all(values):
    result = 0
    for value in values:
        result = gcd2(result, value)
    return result


def lcm_all(values):
    result = 1
    for value in values:
        if value:
            result = result * value // gcd2(result, value)
    return result


def frac_str(value):
    """Canonical string form of an exact rational."""
    return f"{value.numerator}/{value.denominator}"


def bits(x):
    while x:
        a = x & -x
        yield a.bit_length() - 1
        x ^= a


def cols(x):
    return [1 << i for i in range(x)]


def xor(values):
    total = 0
    for value in values:
        total ^= value
    return total


# ---------------------------------------------------------------------------
# Connected-span census: normalized pure bases of F_2^{4x4} (rank 7 and 8)
# ---------------------------------------------------------------------------


def first(r):
    # Normalized leading basis; traverse equivalent normalized forms.
    seen = set()
    for other in combinations_with_replacement(range(1, 16), r - 4):
        if other in seen:
            continue
        todo = [other]
        seen.add(other)
        while todo:
            w = todo.pop()
            for i in range(4):
                p = 1 << i
                q = 1 << ((i + 1) % 4)
                for a in [p ^ q] + [x ^ p for x in w if x & p and x != p]:
                    v = tuple(
                        sorted(
                            y
                            ^ (
                                a
                                if (bool(y & p) ^ bool(y & q) if a == p ^ q else y & p)
                                else 0
                            )
                            for y in w
                        )
                    )
                    if a != p ^ q:
                        vs = list(v)
                        vs.remove(p)
                        vs.append(a ^ p)
                        v = tuple(sorted(vs))
                    if v not in seen:
                        todo.append(v)
                        seen.add(v)
        yield cols(4) + list(other)


def echelon(r):
    def rec(v, d):
        if len(v) == r:
            if d == 4:
                yield v
            return
        if d < 4:
            yield from rec(v + [1 << d], d + 1)
        if r - len(v) > 4 - d:
            for i in range(1, 1 << d):
                yield from rec(v + [i], d)

    yield from rec([], 0)


def masks(Y):
    return [sum(1 << i for i, y in enumerate(Y) if y & p) for p in cols(4)]


def census_pairs(r):
    """All surviving (left, right) normalized basis pairs at rank r."""
    Z = list(echelon(r))
    # wh[s] is the bitset of right-factor lists whose sum on s is zero.
    wh = [bytearray((len(Z) + 7) // 8) for _ in range(1 << r)]
    for j, z in enumerate(Z):
        K = [0]
        D = {}
        for i, v in enumerate(z):
            u = 1 << i
            while v and v.bit_length() in D:
                t, b = D[v.bit_length()]
                v ^= t
                u ^= b
            if v:
                D[v.bit_length()] = v, u
            else:
                K += [x ^ u for x in K]
        for s in K:
            wh[s][j // 8] |= 1 << (j % 8)
    wh = [int.from_bytes(a, "little") for a in wh]
    left = list(first(r))
    pairs = []
    for y in left:
        Y = masks(y)
        ok = wh[0]
        subsets = []
        for s in range(1, 1 << r):
            if not s & (s - 1):
                continue
            V = [s & t for t in Y]
            dep = wh[0]
            for u in V:
                dep &= wh[u]
            ok &= ~dep
            pure = 0
            for i, u in enumerate(V):
                if u:
                    a = wh[0]
                    for j, v in enumerate(V):
                        if j < i:
                            a &= wh[v]
                        if j > i:
                            a &= wh[v] | wh[v ^ u]
                    pure |= a
            # A smaller first factor would improve the chosen basis.
            top = max(y[i] for i in bits(s))
            smaller = 0
            equal = wh[0]
            for i in range(3, -1, -1):
                zeros = wh[V[i]]
                if top >> i & 1:
                    smaller |= equal & zeros
                    equal &= ~zeros
                else:
                    equal &= zeros
            ok &= ~(pure & smaller)
            subsets.append((s, pure ^ dep))
        # Connectivity by simultaneous propagation for all right lists.
        live = [ok] + [0] * (r - 1)
        for _ in range(r - 1):
            old = live[:]
            for s, pure in subsets:
                ix = list(bits(s))
                z = 0
                for i in ix:
                    z |= live[i]
                z &= pure
                if z:
                    for i in ix:
                        live[i] |= z
            if old == live:
                break
        for x in live:
            ok &= x
        ties = [(i, j) for i, j in combinations(range(r), 2) if y[i] == y[j]]
        for j in bits(ok):
            z = Z[j]
            if all(
                a < b and a < (a ^ b) and b < (a ^ b)
                for i, h in ties
                for a, b in [(z[i], z[h])]
            ):
                pairs.append((y, z))
    return left, Z, pairs


def reduce2(x, B):
    while x and x.bit_length() in B:
        x ^= B[x.bit_length()]
    return x


def basis(rows):
    b = {}
    for w in rows:
        w = reduce2(w, b)
        if w:
            b[w.bit_length()] = w
    return b


def mul(x, y):
    return sum(y << (4 * i) for i in bits(x))


pure = {mul(x, y): (x, y) for x, y in product(range(1, 16), repeat=2)}
tang = {
    w: [mul(x, t) for t in cols(4)] + [mul(t, y) for t in cols(4)]
    for w, (x, y) in pure.items()
}


def lift(y, z):
    """Simultaneous lift system for one normalized basis pair.

    Returns 0 when the fixed basis lifts suffice, 1 when a common
    adjustment is required. Raises if the system is inconsistent.
    """
    r = len(y)
    L = [mul(i, j) for i, j in zip(y, z)]
    sums = [(0, 0)]
    checks = []
    failed = False
    for i, t in enumerate(L):
        for s in range(1 << i):
            w, k = sums[s]
            k ^= w & t
            w ^= t
            sums.append((w, k))
            if not s or w not in pure:
                continue
            B = basis(L + tang[w])
            if len(B) == 16:
                continue
            if not failed and k and reduce2(k, B):
                failed = True
            checks.append((s | (1 << i), B, k))
    if not failed:
        return 0
    eq = {}
    for s, B, k in checks:
        # Reduce linear combinations into the complement of W + T(P).
        vec = [1 << j for j in range(16)]
        for j in sorted(B):
            vec[j - 1] = xor(vec[i] for i in bits(B[j] ^ (1 << (j - 1))))
        rows = [0] * 16

        def put(t, m, vec=vec, rows=rows):
            for h in bits(xor(vec[j] for j in bits(t))):
                rows[h] |= m

        put(k, 1)
        for h in bits(s):
            for j, u in enumerate(tang[L[h]]):
                put(u, 2 << (8 * h + j))
        for a in rows:
            a = reduce2(a, eq)
            if a:
                eq[a.bit_length()] = a
    require(1 not in eq, f"census{r}.consistency", "inconsistent lift system")
    return 1


def verify_lift_census(r):
    """Run the full simultaneous-lift census at rank r."""
    left, Z, pairs = census_pairs(r)
    require(bool(pairs), f"census{r}.nonempty")
    counts = Counter(lift(y, z) for y, z in pairs)
    print(f"4x4 rank {r}: {len(left)} left lists, {len(Z)} right lists,"
          f" {len(pairs)} connected pairs, fixed/adjusted"
          f" ({counts[0]}, {counts[1]})", flush=True)
    return {
        "rank": r,
        "left_lists": len(left),
        "right_lists": len(Z),
        "connected_pairs": len(pairs),
        "fixed_basis_lifts": counts[0],
        "common_adjustment_lifts": counts[1],
        "all_systems_consistent": True,
    }


# ---------------------------------------------------------------------------
# Thin-mode (three-dimensional factor) finite checks
# ---------------------------------------------------------------------------


def verify_thin_mode():
    """Seven-point checks behind the exact minimum 28 with a 3D mode."""
    pts = range(1, 8)
    kernel = {s for s in range(128) if xor(j for j in pts if s >> (j - 1) & 1) == 0}
    affine = {
        sum((((x & b).bit_count() + a) % 2) << (x - 1) for x in pts)
        for b in range(8)
        for a in range(2)
    }
    require(kernel == affine, "thin.affine")
    inc = [[j for j in pts if (x & j).bit_count() % 2 == 0] for x in pts]
    good = [
        s
        for s in range(128)
        if all(not xor(j for j in line if s >> (j - 1) & 1) for line in inc)
    ]
    require(good == [0, (1 << len(pts)) - 1], "thin.trace_masks", f"got {good}")
    half_dot = sum((x & j).bit_count() // 2 for x, line in zip(pts, inc) for j in line)
    require(half_dot % 2 == 1, "thin.incidence_sum", f"got {half_dot}")
    dualbases = 0
    for Y in product(pts, repeat=3):
        if len(basis(Y)) < 3:
            continue
        Z = [
            next(
                z
                for z in pts
                if all((y & z).bit_count() % 2 == (i == k) for k, y in enumerate(Y))
            )
            for i in range(3)
        ]
        require(
            any(
                xor(j for i, j in enumerate(inc[0]) if (y & z) >> i & 1)
                for y, z in zip(Y, Z)
            ),
            "thin.three_summands",
        )
        dualbases += 1
    require(dualbases == (8 - 1) * (8 - 2) * (8 - 4), "thin.dual_bases")
    print(f"thin-mode checks: {len(affine)} affine patterns, trace masks {good},"
          f" half-dot sum {half_dot}, dual bases {dualbases}", flush=True)
    return {
        "affine_patterns": len(affine),
        "trace_masks": good,
        "incidence_half_dot_sum": half_dot,
        "dual_bases": dualbases,
        "three_summand_checks": dualbases,
    }


# ---------------------------------------------------------------------------
# Tensor helpers (binary, bit-packed)
# ---------------------------------------------------------------------------


def pair(a, b, n):
    return sum(b << (i * n) for i in bits(a))


def triple(v, shape):
    x, y, z = v
    return pair(x, pair(y, z, shape[2]), shape[1] * shape[2])


def replace(v, i, t):
    return v[:i] + (t,) + v[i + 1:]


def dependencies(L):
    D = {}
    for i, v in enumerate(L):
        s = 1 << i
        while v and v.bit_length() in D:
            w, u = D[v.bit_length()]
            v ^= w
            s ^= u
        if v:
            D[v.bit_length()] = v, s
        else:
            yield s


def dual_form(d1, d2, pts):
    """Diagonal dual form Lambda(x,y,z) = sum_j (j.x) y_j z_j, bit-packed."""
    return sum(1 << ((i * d1 + z - 1) * d2 + z - 1) for z in pts for i in bits(z))


def check_tuple(U, shape, pts, tag):
    """Cancellation, carry representative, tangent rank and annihilator."""
    w = k = 0
    for v in U:
        t = triple(v, shape)
        k ^= w & t
        w ^= t
    lam = dual_form(shape[1], shape[2], pts)
    require(w == 0, f"{tag}.cancellation")
    require((lam & k).bit_count() % 2 == 1, f"{tag}.pairing")
    B = basis(
        triple(replace(v, i, e), shape)
        for v in U
        for i, d in enumerate(shape)
        for e in cols(d)
    )
    require(
        all((lam & t).bit_count() % 2 == 0 for t in B.values()),
        f"{tag}.annihilation",
    )
    require(bool(reduce2(k, B)), f"{tag}.nonzero_class")
    return k, len(B), lam


# ---------------------------------------------------------------------------
# Fano core, extended core, and the 28^3 global witnesses
# ---------------------------------------------------------------------------


def build_fano_terms():
    """The 28 input Fano terms in shape (3, 7, 7)."""
    pts = range(1, 8)
    U = []
    for x in pts:
        line = [1 << (j - 1) for j in pts if not (x & j).bit_count() % 2]
        m = sum(line)
        U.extend([(x, m, m)] + [(x, j, m ^ j) for j in line])
    require(len(U) == len(pts) * (1 + (1 << (THIN_DIMENSION - 1)) - 1), "fano.length")
    return U


def verify_fano_core():
    """The length-28 Fano witness attaining the 3D-mode minimum."""
    pts = range(1, 8)
    U = build_fano_terms()
    shape = (THIN_DIMENSION, len(pts), len(pts))
    ambient = shape[0] * shape[1] * shape[2]
    k, rank, lam = check_tuple(U, shape, pts, "fano")
    print(f"Fano {shape}: tangent rank {rank}/{ambient}, carry weight {k.bit_count()},"
          f" pairing 1", flush=True)
    return {
        "shape": list(shape),
        "length": len(U),
        "ambient_dimension": ambient,
        "tangent_rank": rank,
        "carry_weight": k.bit_count(),
        "dual_pairing_mod_2": (k & lam).bit_count() % 2,
    }


def build_separation_data():
    """Extended (3, 14, 7) core, pair spaces, and the recovery enumeration."""
    pts = range(1, 8)
    U = build_fano_terms()
    size = len(U)
    # Extend the seven Y rows inside ker(XZ), retaining their order.
    rows = [sum(1 << j for j, (_, y, _) in enumerate(U) if e & y) for e in cols(7)]
    for w in dependencies(pair(x, z, 7) for x, y, z in U):
        if reduce2(w, basis(rows)):
            rows.append(w)
    U = [
        (x, sum(1 << j for j, u in enumerate(rows) if (u >> i) & 1), z)
        for i, (x, y, z) in enumerate(U)
    ]
    dims = (THIN_DIMENSION, len(rows), len(pts))
    require(
        tuple(len(basis(v)) for v in zip(*U)) == dims,
        "extended.saturation",
        f"got {tuple(len(basis(v)) for v in zip(*U))}",
    )
    k, rank, _ = check_tuple(U, dims, pts, "extended")
    W = []
    pair_ranks = []
    for i, d in enumerate(dims):
        j, h = [j for j in range(3) if j != i]
        B = basis(pair(v[j], v[h], dims[h]) for v in U)
        require(len(B) == size - d, f"extended.pair_rank_{i}", f"got {len(B)}")
        pair_ranks.append(len(B))
        W.append(list(B.values()))
    # Minimum contraction dimensions behind the row-code minimum weights.
    contractions = []
    for i, j, minimum in ((0, 2, 3), (2, 0, 2)):
        smallest = min(
            len(basis(v[j] for v in U if (v[i] & q).bit_count() % 2))
            for q in range(1, 1 << dims[i])
        )
        require(smallest >= minimum, f"extended.contraction_{i}", f"got {smallest}")
        contractions.append(smallest)
    # Enumerate the possible Y factors for each nonzero Z by intersection.
    feasible = set()
    pure_products = 0
    for z in range(1, 1 << dims[2]):
        columns = [pair(y, z, dims[2]) for y in cols(dims[1])]
        choices = [0]
        for w in dependencies(columns + W[0]):
            u = w & ((1 << dims[1]) - 1)
            require(u != 0, "extended.pair_basis")
            choices += [t ^ u for t in choices]
        for y in choices[1:]:
            pure_products += 1
            for x in pts:
                if not reduce2(pair(x, z, dims[2]), basis(W[1])) and not reduce2(
                    pair(x, y, dims[1]), basis(W[2])
                ):
                    feasible.add((x, y, z))
    require(feasible == set(U), "extended.compatible_triples")
    require(len({(y, z) for _, y, z in feasible}) == size, "extended.distinct_pairs")
    return {
        "U": U,
        "dims": dims,
        "k": k,
        "W": W,
        "size": size,
        "core_rank": rank,
        "core_weight": k.bit_count(),
        "pair_ranks": pair_ranks,
        "contractions": contractions,
        "pure_products": pure_products,
        "compatible_triples": len(feasible),
    }


def verify_extended_core():
    data = build_separation_data()
    a, b, c = data["dims"]
    print(f"extended Fano {tuple(data['dims'])}: core tangent rank {data['core_rank']},"
          f" carry weight {data['core_weight']}, pair ranks {data['pair_ranks']},"
          f" contractions {data['contractions']}, rank-one products"
          f" {data['pure_products']}, compatible triples {data['compatible_triples']}",
          flush=True)
    return {
        "shape": list(data["dims"]),
        "length": data["size"],
        "ambient_dimension": a * b * c,
        "core_tangent_rank": data["core_rank"],
        "carry_weight": data["core_weight"],
        "pair_ranks": data["pair_ranks"],
        "min_contraction_dimensions": data["contractions"],
        "rank_one_pair_products": data["pure_products"],
        "compatible_triples": data["compatible_triples"],
        "saturation_sums": [
            data["dims"][i] + data["pair_ranks"][i] for i in range(3)
        ],
    }


def verify_global_separation():
    """The 28^3 incomparable witnesses of weight 541 and 396."""
    pts = range(1, 8)
    data = build_separation_data()
    U, dims, k, W, size = data["U"], data["dims"], data["k"], data["W"], data["size"]
    big = (size,) * 3
    # E = H + K_U: core carry plus the three matched primed parts.
    core = xor(
        triple(tuple(1 << a for a in (p // (dims[1] * dims[2]), p // dims[2] % dims[1], p % dims[2])), big)
        for p in bits(k)
    )
    marker = 0
    for i, B in enumerate(W):
        j, h = [j for j in range(3) if j != i]
        for a, w in enumerate(B, dims[i]):
            for p in bits(w):
                v = [0] * 3
                v[i] = 1 << a
                v[j] = 1 << (p // dims[h])
                v[h] = 1 << (p % dims[h])
                marker ^= triple(v, big)
    E = core ^ marker
    # Recover all three slice spaces by flattening the constructed tensor.
    S = [[0] * size for _ in big]
    for p in bits(E):
        v = (p // (size * size), p // size % size, p % size)
        for i in range(3):
            a, b = v[:i] + v[i + 1:]
            S[i][v[i]] ^= 1 << (a * size + b)
    flattening_ranks = []
    for i, L in enumerate(S):
        d = dims[i]
        j, h = [j for j in range(3) if j != i]
        require(len(basis(L)) == size, f"global.flattening_{i}")
        flattening_ranks.append(len(basis(L)))
        for a, b in [(True, False), (False, True)]:
            mask = sum(
                1 << (u * size + v)
                for u, v in product(range(size), repeat=2)
                if (u >= dims[j]) == a and (v >= dims[h]) == b
            )
            require(
                len(basis(w & mask for w in L[:d])) == d
                and all(not w & mask for w in L[d:]),
                f"global.cross_block_{i}_{a}_{b}",
            )
        mask = sum(
            1 << (u * size + v)
            for u in range(dims[j], size)
            for v in range(dims[h], size)
        )
        require(not any(w & mask for w in L), f"global.marker_corner_{i}")
        require(
            L[d:]
            == [
                sum(1 << ((p // dims[h]) * size + p % dims[h]) for p in bits(w))
                for w in W[i]
            ],
            f"global.marker_basis_{i}",
        )
    # Verify membership by explicit integer lifts and the separating form.
    total = carry = 0
    for v in U:
        t = triple(v, big)
        carry ^= total & t
        total ^= t
    require(total == 0, "global.lift_cancellation")
    for i in range(3):
        j, h = [j for j in range(3) if j != i]
        D = {}
        for v in U:
            t = pair(v[j], v[h], dims[h])
            w = triple(replace(v, i, 1), big)
            while t and t.bit_length() in D:
                f, g = D[t.bit_length()]
                t ^= f
                w ^= g
            if t:
                D[t.bit_length()] = t, w
        for a, (t, w) in enumerate(D.values(), dims[i]):
            carry ^= w << (a * size ** (2 - i))
    require(carry == E, "global.witt_target")
    lam = sum(1 << ((i * size + z - 1) * size + z - 1) for z in pts for i in bits(z))
    require((lam & E).bit_count() % 2 == 1, "global.separator_pairing")
    require(
        all(
            (lam & triple(replace(v, i, e), big)).bit_count() % 2 == 0
            for v in U
            for i in range(3)
            for e in cols(size)
        ),
        "global.separator_annihilation",
    )
    require((marker & lam).bit_count() % 2 == 0, "global.degree_pairing")
    print(f"global 28^3: flattening ranks {flattening_ranks}, marker dimensions"
          f" {data['pair_ranks']}, Witt-only weight {E.bit_count()},"
          f" degree-only weight {marker.bit_count()}", flush=True)
    return {
        "shape": [size, size, size],
        "flattening_ranks": flattening_ranks,
        "marker_dimensions": data["pair_ranks"],
        "witt_only_weight": E.bit_count(),
        "degree_one_only_weight": marker.bit_count(),
        "separator_pairing_mod_2": (lam & E).bit_count() % 2,
        "degree_only_pairing_mod_2": (lam & marker).bit_count() % 2,
        "lift_reconstruction_exact": carry == E,
        "witt_only_support": list(bits(E)),
        "degree_one_only_support": list(bits(marker)),
    }


# ---------------------------------------------------------------------------
# Seven-label projector extension
# ---------------------------------------------------------------------------

SOURCE_MOMENTS = {
    ("", 0): 1,
    ("222", 1): F(273, 5402),
    ("2222", 0): F(-1061, 97236),
    ("22222", 0): F(-5873, 3068336),
    ("22224", 2): F(80701, 27615024),
    ("222222", 2): F(817891, 322175280),
    ("222222", 0): F(41189, 241631460),
    ("22244", 3): F(-19, 10000),
    ("44444", 10): 0,
    ("222244", 0): F(11, 25000),
    ("222224", 1): F(-100019053, 201359550000),
    ("222244", 2): F(-11222387, 604078650000),
    ("222444", 4): F(27, 100000),
    ("224444", 6): F(-1, 8000),
    ("244444", 7): 0,
    ("444444", 8): 0,
}

M = dict(SOURCE_MOMENTS)
P = {}


def fw(a):
    w = 1
    while w < len(a):
        for i in range(0, len(a), 2 * w):
            for j in range(i, i + w):
                a[j], a[j + w] = a[j] + a[j + w], a[j] - a[j + w]
        w *= 2
    return a


def graph(n, mask):
    adj = [0] * n
    for j, (i, k) in enumerate(combinations(range(1, n), 2)):
        if mask >> j & 1:
            adj[i] |= 1 << k
            adj[k] |= 1 << i
    for i in range(1, n):
        if adj[i].bit_count() % 2:
            adj[i] |= 1
            adj[0] |= 1 << i
    return adj


def key(adj):
    return (
        "".join(sorted(str(x.bit_count()) for x in adj if x)),
        sum(
            (a & b).bit_count()
            for i, a in enumerate(adj)
            for j, b in enumerate(adj)
            if a >> j & 1
        )
        // 6,
    )


def walk(a, *p):
    b = a + [0] * (max(p) + 1 - len(a))
    for i, j in pairwise(p):
        if i == j:
            return None
        b[i] ^= 1 << j
        b[j] ^= 1 << i
    return b


def cubic():
    """Five-anchor conditional cubic; determines the 15 new moments."""
    out = {}
    for m in range(64):
        for j in range(5):
            a = walk(graph(5, m), 0, j) if j else graph(5, m)
            c = Counter()
            for k in range(6):
                for l in range(6 + (k == 5)):
                    if k == 5 and l == 5:
                        continue
                    b = walk(a, 0, k, l, j)
                    if b:
                        c[key(b)] += (LABELS - 5 if k == 5 or l == 5 else 1) * (
                            LABELS - 6 if l == 6 else 1
                        )
                b = walk(a, 0, k, j)
                if b:
                    c[key(b)] -= 14 * (LABELS - 5 if k == 5 else 1)
            if j:
                c[key(walk(a, 0, j))] -= 38
            else:
                c[key(a)] += 763
            d = sum(M.get(r, 0) * t for r, t in c.items())
            unknown = [r for r in c if r not in M]
            if unknown:
                require(len(unknown) == 1, "cubic.unique_unknown")
                require(c[unknown[0]] == (LABELS - 5) * (LABELS - 6), "cubic.multiplier")
                (r,) = unknown
                out.setdefault(r, set()).add(F(-d, c[r]))
            else:
                require(not d, "cubic.determined")
    return out


def law(n, marked):
    coeff = []
    for i in range(1 << ((n - 1) * (n - 2) // 2)):
        a = graph(n, i)
        u = key(a)
        v = M.get(u, 0)
        if marked and u == ("444444", 8) and all(a[:6]):
            v += F(1, 10**6)
        coeff.append(v)
    d = lcm_all(x.denominator for x in coeff)
    w = fw([int(d * x) for x in coeff])
    require(min(w) > 0 and sum(w) == len(w) * d, "law.positivity")
    return [F(x, d * len(w)) for x in w]


@lru_cache(None)
def matrices(n):
    out = []
    for mask in range(1 << ((n - 1) * (n - 2) // 2)):
        H = [[int(i != j) for i in range(n)] for j in range(n)]
        for p, (i, j) in enumerate(combinations(range(1, n), 2)):
            if mask >> p & 1:
                H[i][j] = H[j][i] = -1
        out.append(tuple(map(tuple, H)))
    return out


def add(H, u):
    return tuple(r + (v,) for r, v in zip(H, u)) + (u + (0,),)


@lru_cache(None)
def types(n):
    return [(1,) + x for x in product((1, -1), repeat=n - 1)]


@lru_cache(None)
def index(H):
    return sum(
        1 << j
        for j, (i, k) in enumerate(combinations(range(1, len(H)), 2))
        if H[i][k] < 0
    )


def prob(H, m=False):
    return P[len(H), m and len(H) >= 6][index(H)]


def moment(H, i, j, m=False):
    n = len(H)
    w = prob(H, m)
    t = w * sum(x * y for x, y in zip(H[i], H[j])) + (LABELS - n) * sum(
        prob(add(H, u), m) * u[i] * u[j] for u in types(n)
    )
    return (w * (i == j), w * H[i][j], t)


def block(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def psd(A):
    """Exact PSD rank via elimination with positive row scalings."""
    require(A == [list(r) for r in zip(*A)], "projector.symmetric")
    d = lcm_all(x.denominator for r in A for x in r)
    A = [[int(d * x) for x in r] for r in A]
    rank = 0
    for k in range(len(A)):
        p = A[k][k]
        if p == 0:
            require(not any(A[k][k:]), "projector.null_row")
            continue
        require(p > 0, "projector.positive_pivot", f"pivot {p} at {k}")
        rank += 1
        for i in range(k + 1, len(A)):
            q = A[i][k]
            row = [p * x - q * y for x, y in zip(A[i][k + 1:], A[k][k + 1:])]
            g = gcd_all(row) or 1
            A[i][k + 1:] = [x // g for x in row]
    return rank


def verify_blocks(W):
    n = len(W)
    Pm = block(
        n, n, lambda i, j: F(W[i][j][2] - 21 * W[i][j][1] + 109 * W[i][j][0], 305)
    )
    A = block(n, n, lambda i, j: W[i][j][0] - Pm[i][j])
    B = block(n, n, lambda i, j: 2 * W[i][j][1] - 21 * W[i][j][0] + 35 * Pm[i][j])
    return psd(Pm), psd(
        [a + b for a, b in zip(A, B)] + [b + [5 * x for x in a] for a, b in zip(A, B)]
    )


def scale(t, w):
    return tuple(t * x for x in w)


def plus(*args):
    return tuple(map(sum, zip(*args)))


def proj4(H):
    T = types(4)
    J = block(4, 4, lambda i, j: moment(H, i, j))
    K = block(4, 8, lambda i, j: moment(add(H, T[j]), i, 4))
    U = block(8, 8, lambda i, j: moment(add(H, T[i]), 4, 4) if i == j else (0, 0, 0))

    def outside(m):
        return block(
            8,
            8,
            lambda i, j: plus(
                *(moment(add(add(H, T[i]), T[j] + (s,)), 4, 5, m) for s in (1, -1))
            ),
        )

    V = outside(False)
    C = outside(True)
    for R in (J, U, V, C):
        require(R == list(map(list, zip(*R))), "projector.symmetric_moment")
    require(V != C, "projector.mark_visible")

    def contrast(B):
        return verify_blocks(
            block(8, 8, lambda i, j: plus(U[i][j], scale(-1, B[i][j])))
        )

    def constant(groups):
        labels = [(g, t) for g in range(len(groups)) for t in range(8)]

        def entry(i, j):
            if i > j:
                return entry(j, i)
            if j < 4:
                return J[i][j]
            b, v = labels[j - 4]
            nb = groups[b]
            if i < 4:
                return scale(nb, K[i][v])
            a, u = labels[i - 4]
            na = groups[a]
            if a != b:
                return scale(na * nb, V[u][v])
            W = C if na == 2 else V
            return scale(na, plus(U[u][v], scale(na - 1, W[u][v])))

        n = 4 + len(labels)
        return verify_blocks(block(n, n, entry))

    return contrast(V), constant([LABELS - 4]), contrast(C), constant([2, LABELS - 6])


def seidel_trace():
    closed_triangles = LABELS * (LABELS - 1) * (LABELS - 2)
    tr = closed_triangles * SOURCE_MOMENTS["222", 1]
    require(tr.denominator == 1, "trace.integral")
    formal_residue = int(tr % 4)
    seidel_residue = closed_triangles % 4
    require(formal_residue != seidel_residue, "trace.outcome_II")
    return int(tr), formal_residue, seidel_residue


def verify_seven_labels():
    """Five-anchor cubic, both laws, all projector blocks, Outcome II trace."""
    M.clear()
    M.update(SOURCE_MOMENTS)
    P.clear()
    D = cubic()
    require(all(len(s) == 1 for s in D.values()), "cubic.compatibility")
    new_moments = {k: min(s) for k, s in D.items()}
    M.update(new_moments)
    complete_key = key(graph(7, (1 << 15) - 1))
    M[complete_key] = F(-1, 1000)
    print(f"five-anchor cubic: {len(D)} new moments determined", flush=True)
    minima = {}
    for m in (False, True):
        for n in range(4 + 2 * m, 8):
            P[n, m] = law(n, m)
            if n >= 5:
                for H in matrices(n - 1):
                    require(
                        sum(prob(add(H, u), m) for u in types(n - 1)) == prob(H, m),
                        "law.marginal",
                    )
        minima[m] = min(P[7, m])
        print("marked" if m else "ordinary", "seven-label min", minima[m], flush=True)
    ranks = Counter(proj4(H) for H in matrices(4))
    print(f"projector ranks {dict(ranks)}", flush=True)
    tr, formal_residue, seidel_residue = seidel_trace()
    print(f"formal cubic trace {tr} residue {formal_residue}"
          f" Seidel residue {seidel_residue}", flush=True)
    moment_table = [
        {"degrees": k[0], "triangles": k[1], "moment": frac_str(v)}
        for k, v in sorted(new_moments.items())
    ]
    moment_table.append({"degrees": complete_key[0], "triangles": complete_key[1],
                         "moment": frac_str(M[complete_key])})
    return {
        "new_cubic_moments": len(D),
        "moment_table": moment_table,
        "ordinary_min_mass": frac_str(minima[False]),
        "marked_min_mass": frac_str(minima[True]),
        "anchor_patterns_checked": sum(ranks.values()),
        "projector_patterns": len(ranks),
        "projector_ranks_per_pattern": [
            [list(sector) for sector in pattern] for pattern in sorted(ranks)
        ],
        "formal_cubic_trace": int(tr),
        "formal_trace_residue_mod_4": formal_residue,
        "seidel_trace_residue_mod_4": seidel_residue,
        "outcome_II_persists": formal_residue != seidel_residue,
    }


# ---------------------------------------------------------------------------
# Certificate assembly and command line
# ---------------------------------------------------------------------------


def sparse_product(factors):
    """Products indexed by a tuple of coordinates, with integer coefficients."""
    return {
        tuple(i for i, _ in entries): integer_product(v for _, v in entries)
        for entries in product(*(v.items() for v in factors))
    }


def integer_product(values):
    value = 1
    for factor in values:
        value *= factor
    return value


def add_sparse(target, source, multiplier, modulus):
    for key, value in source.items():
        updated = (target.get(key, 0) + multiplier * value) % modulus
        if updated:
            target[key] = updated
        else:
            target.pop(key, None)


def sparse_pivots(vectors, p):
    """Highest-coordinate elimination, tracking the relations on inputs."""
    pivots = {}
    relations = []
    for index, vector in enumerate(vectors):
        rem, relation = dict(vector), {index: 1}
        while rem and (key := max(rem)) in pivots:
            row, coefficients = pivots[key]
            scalar = -rem[key]
            add_sparse(rem, row, scalar, p)
            add_sparse(relation, coefficients, scalar, p)
        if rem:
            scale = pow(rem[max(rem)], -1, p)
            pivots[max(rem)] = (
                {i: x * scale % p for i, x in rem.items()},
                {i: x * scale % p for i, x in relation.items()},
            )
        else:
            relations.append(relation)
    return list(pivots.values()), relations


def prime_incidence_terms(p):
    require(p > 2 and all(p % d for d in range(2, isqrt(p) + 1)), "prime.field")
    normals = [(1, b, -i) for b in (0, -1) for i in range(p)]
    normals.extend((0, 1, -t) for t in range(2))
    rows = []
    for i in range(p):
        rows.append(((i, 0, 1), {i: 1, p + i: -1, 2 * p: -1}))
        rows.append(((i, 1, 1), {i: -1, p + (i - 1) % p: 1, 2 * p + 1: 1}))
    rows.append(((0, 1, 0), {i: 1 for i in range(p)}))
    rows.append(((1, 1, 0), {p + i: -1 for i in range(p)}))
    terms = []
    for coords, row in rows:
        x = {i: v for i, v in enumerate(coords) if v}
        a = {j: v % p for j, v in row.items()}
        terms.append((x, dict.fromkeys(a, 1), a))
        for j in a:
            terms.append((x, {j: 1}, {h: -v % p for h, v in a.items() if h != j}))
    dual = {(i, j, j): v for j, normal in enumerate(normals)
            for i, v in enumerate(normal) if v}
    return terms, [len(normals[0]), len(normals), len(normals)], dual


def prime_carry(terms, p):
    total = {}
    for term in terms:
        add_sparse(total, sparse_product(term), 1, p * p)
    require(all(value % p == 0 for value in total.values()), "prime.cancellation")
    return {coord: value // p for coord, value in total.items()}


def verify_prime_cube():
    p = 3
    terms, dims, dual = prime_incidence_terms(p)
    original_length = len(terms)

    def pairing(tensor):
        return sum(dual.get(coord, 0) * value for coord, value in tensor.items()) % p

    initial = pairing(prime_carry(terms, p))
    require(initial != 0, "prime.detected")
    # Replay length restoration by splitting one term and projecting back.
    x, y, z = terms[0]
    terms[:1] = [({**x, dims[0]: 1}, y, z), ({dims[0]: p - 1}, y, z)]
    dims[0] += 1
    length = len(terms)
    require(pairing(prime_carry(terms, p)) == initial, "prime.split")

    def opposite(term, axis):
        return sparse_product(tuple(v for i, v in enumerate(term) if i != axis))

    for axis in range(3):
        _, relations = sparse_pivots((opposite(t, axis) for t in terms), p)
        rows = [{j: t[axis][u] for j, t in enumerate(terms) if u in t[axis]}
                for u in range(dims[axis])]
        require(len(sparse_pivots(rows, p)[0]) == len(rows), "prime.factor_span")
        require(len(relations) >= len(rows), "prime.kernel_contains_rows")
        for relation in relations:
            if len(sparse_pivots(rows + [relation], p)[0]) > len(rows):
                rows.append(relation)
        require(len(rows) == len(relations), "prime.saturated_rows")
        for j, term in enumerate(terms):
            terms[j] = replace(term, axis, {u: row[j] for u, row in enumerate(rows) if j in row})
        dims[axis] = len(rows)

    carry = prime_carry(terms, p)
    require(pairing(carry) == initial, "prime.projected_carry")
    markers = {}
    lifted = [[dict(v) for v in term] for term in terms]
    pair_ranks = []
    for axis in range(3):
        basis_rows, _ = sparse_pivots((opposite(t, axis) for t in terms), p)
        pair_ranks.append(len(basis_rows))
        require(len(basis_rows) + dims[axis] == length, "prime.saturation")
        for pos, (row, coefficients) in enumerate(basis_rows, dims[axis]):
            for ij, value in row.items():
                markers[ij[:axis] + (pos,) + ij[axis:]] = value
            for j, coefficient in coefficients.items():
                lifted[j][axis][pos] = p * coefficient
    target = {**carry, **markers}
    require(prime_carry(lifted, p) == target, "prime.explicit_lift")
    require(pairing(target) == initial, "prime.target_pairing")
    flattening = []
    for axis in range(3):
        cross = [i for i in range(3) if i != axis]
        a, b = cross
        slices = [{} for _ in range(length)]
        for coord, value in target.items():
            slices[coord[axis]][coord[a], coord[b]] = value
        for i, j in ((a, b), (b, a)):
            q = cross.index(i)
            part = [{uv: v for uv, v in row.items()
                     if uv[q] >= dims[i] and uv[1 - q] < dims[j]}
                    for row in slices[:dims[axis]]]
            require(len(sparse_pivots(part, p)[0]) == dims[axis], "prime.cross_rank")
        require(all(not (u >= dims[a] and v >= dims[b]) for row in slices for u, v in row),
                "prime.corner")
        rank = len(sparse_pivots(slices, p)[0])
        require(rank == length, "prime.flattening")
        flattening.append(rank)
        for term in terms:
            for i in range(length):
                variation = sparse_product(replace(term, axis, {i: 1}))
                require(pairing(variation) == 0, "prime.tangent_pairing")
    print(f"prime cube p={p}: length {length}, core {dims}, ranks {flattening}", flush=True)
    return {"prime": p, "source_length": original_length, "length": length,
            "core_shape": dims, "pair_ranks": pair_ranks, "flattening_ranks": flattening,
            "dual_pairing": pairing(target)}


def span_bound():
    # In a shortest counterexample a+b+c <= L+1 by connectedness.
    # Once a thin mode is excluded, a pair larger than d,d first
    # occurs at sorted dimensions d,d+1,d+1.
    d = THIN_DIMENSION + 1
    first_other_shape = d + 2 * (d + 1) - 1
    max_excluded = first_other_shape - 1
    return first_other_shape, range(2 * d - 1, max_excluded - d + 1)


def build_certificates(expected=None):
    """Recompute every section and assemble the canonical certificate data."""
    def evaluate(name, calculate):
        value = calculate()
        if expected is not None:
            require(value == expected[name], f"certificate.section.{name}")
        return value

    global_sep = evaluate("global_separation", verify_global_separation)
    seven = evaluate("seven_labels", verify_seven_labels)
    fano = evaluate("fano_core", verify_fano_core)
    extended = evaluate("extended_core", verify_extended_core)
    thin = evaluate("thin_mode", verify_thin_mode)
    floor, ranks = span_bound()
    census = {f"rank_{r}": verify_lift_census(r) for r in ranks}
    total_checks = sum(section["connected_pairs"] for section in census.values())
    return {
        "bundle": "witt_carry_minimality_and_separation",
        "certified_results": {
            "binary_length_floor": {
                "certified_interval": [floor, fano["length"]],
                "simultaneous_lift_checks": total_checks,
                "all_systems_consistent": True,
            },
            "three_dimensional_mode": {
                "exact_minimum_length": fano["length"],
                "witness_shape": fano["shape"],
                "other_modes_at_least": (1 << fano["shape"][0]) - 1,
            },
            "global_union_separation": {
                "shape": global_sep["shape"],
                "witt_only_weight": global_sep["witt_only_weight"],
                "degree_one_only_weight": global_sep["degree_one_only_weight"],
            },
            "seven_label_outcome_II": {
                "formal_trace": seven["formal_cubic_trace"],
                "formal_residue_mod_4": seven["formal_trace_residue_mod_4"],
                "seidel_residue_mod_4": seven["seidel_trace_residue_mod_4"],
            },
        },
        "thin_mode": thin,
        "lift_census": census,
        "prime_cube": verify_prime_cube(),
        "fano_core": fano,
        "extended_core": extended,
        "global_separation": global_sep,
        "seven_labels": seven,
    }


def certificate_bytes(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode("utf-8")


def reject_nulls(value, path="certificate"):
    if value is None:
        raise VerificationFailure("certificate.null", f"null value at {path}")
    if isinstance(value, dict):
        for key, item in value.items():
            reject_nulls(item, f"{path}.{key}")
    elif isinstance(value, list):
        for position, item in enumerate(value):
            reject_nulls(item, f"{path}[{position}]")


def load_sealed_certificate():
    """Read and schema-validate the sealed certificate. Strictly read-only."""
    if not CERTIFICATE.is_file():
        raise VerificationFailure(
            "certificate.missing",
            f"{CERTIFICATE.name} not found; run with --write to seal it",
        )
    raw = CERTIFICATE.read_bytes()
    try:
        data = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, ValueError) as error:
        raise VerificationFailure("certificate.invalid", f"not valid JSON: {error}")
    if not isinstance(data, dict):
        raise VerificationFailure(
            "certificate.null", "certificate must be a non-null JSON object"
        )
    if set(data) != CERTIFICATE_TOP_KEYS:
        raise VerificationFailure(
            "certificate.keys",
            f"top-level keys {sorted(data)} differ from {sorted(CERTIFICATE_TOP_KEYS)}",
        )
    reject_nulls(data)
    return raw


def atomic_write(path, blob):
    """Install one complete artifact atomically. Called only in write mode."""
    fd, tmp = tempfile.mkstemp(dir=str(path.parent), prefix="." + path.name + ".")
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(blob)
        if path.exists():
            os.chmod(tmp, stat.S_IMODE(path.stat().st_mode))
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="compare against the sealed certificate (default; strictly read-only)",
    )
    mode.add_argument(
        "--write", action="store_true", help="recompute and atomically reseal the certificate"
    )
    mode.add_argument(
        "--emit-certificate",
        action="store_true",
        help="print the canonical certificate JSON for the orchestrator",
    )
    args = parser.parse_args(argv)
    try:
        if args.emit_certificate:
            with redirect_stdout(io.StringIO()):
                data = build_certificates()
            sys.stdout.write(certificate_bytes(data).decode("utf-8"))
            return 0
        sealed = None if args.write else load_sealed_certificate()
        data = build_certificates(None if sealed is None else json.loads(sealed))
        blob = certificate_bytes(data)
        if args.write:
            atomic_write(CERTIFICATE, blob)
            print(f"wrote {CERTIFICATE.name} ({len(blob)} bytes)")
        else:
            require(
                sealed == blob,
                "certificate.bytes",
                "sealed certificate differs from the exact recomputation",
            )
        print("PASS")
        return 0
    except VerificationFailure as error:
        print(json.dumps({"verdict": "rejected", "check": error.check_id,
                          "detail": error.detail}, sort_keys=True), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
