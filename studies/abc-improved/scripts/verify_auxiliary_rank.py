#!/usr/bin/env python3
"""Exact rank of the linear system behind the auxiliary polynomial.

Source: lsernau/abc-lean@6b1a33c, New/Vojta/AuxiliaryPolynomial/Main.lean
(`IsAuxiliary`), Poles.lean (`HasPoleOrderLE`, `poleOrder`) and
New/Vojta/Abc/AuxiliaryPolynomial.lean (`exists_isAuxiliary_two_pow`).

Fix a prime p, m >= 1 and D <= M.  The unknown is a polynomial P over F_p in
the Witt coordinates x_0..x_m of one vector x, where x_j has weight p^j:

* every monomial of P has weight at most M p^m;
* for the centres c = 0, 1 and every k with 0 < |k| < p, the product
  u_0^(a p^m) P(c + u^k w) is a polynomial in the coordinates of the Witt
  vectors u and w, with a = D - D k for k > 0 and a = D + M |k| for k < 0.

These are linear conditions on the coefficients of P.  The script computes
the dimension of the solution space by exact elimination over F_p, and the
least M with a nonzero solution, M_min(p, m, D).  The source proves that a
solution exists by a weighted count of unknowns against conditions; here the
system itself is solved.

Three routes are implemented and compared.

General route (any m).  The substitution x = u^k w is carried out
symbolically with the Witt sum and product polynomials, which are computed
over the integers from the ghost components.  The conditions at the centre 0
are homogeneous in the weight, so they are solved weight by weight; the
centre 1 is the same space pulled back along the translation x -> 1 + x.

Direct route (small cases).  Both centres are substituted symbolically and
one matrix is reduced, without the translation.

Fast route (m = 1).  At the centre 0 the conditions hold monomial by
monomial: x_0^a x_1^b passes if and only if
    k a + p (k - 1) (b - D) >= 0  for 0 < k < p   and   a + 2 p b <= (M + D) p
(the second only matters for b > D).  This description is checked against
the general route before it is used.  The number of such monomials minus
the number of conditions their translates can violate is "the count": a
lower bound for the dimension of the solution space.

What the run checks:

1. The table of M_min posted on ahrazzle/definiton#4 (m = 1: p = 3, 5, 7,
   D = 1..5; m = 2: p = 3, 5, 7 for small D), and the two ranks at p = 5.
2. m = 1, p = 5, 7, 11, 13, 17, D = 1..12: M_min is the least M with a
   positive count, or one less; the solution space exceeds the count by at
   most 4.
3. m = 1: the count is positive for every prime p > D + 1 exactly when
   2 (D + 1) j + 2 h (j - h - 1) - D (D + 1) >= 0, with j = M - D, h = j // 2.
   The least such j is about 0.4495 D; it is first below D / 2 at D = 15.
4. m = 2, p = 5, D = 2, M = 3: the solutions at the centre 0 have dimension
   441, and only 431 monomials satisfy the conditions on their own.
5. With --extended, m = 2: M_min equals the value for m = 1 at p = 5,
   D = 4, 5, 6 and at p = 7, D = 3, 4.
6. With --grid-laws, the laws posted on ahrazzle/definiton#7 for the
   dimensions ker0 (solutions at the centre 0) and kerJ (both centres), on
   567 systems with m = 1 and 36 with m = 2:
   kerJ <= max(0, ker0 - L0) with L0 = ceil(D p^m (p - 2) / (p - 1)) holds
   in all of them; for p = 2 the two dimensions are equal; for p = 3 the
   posted formula holds for M <= D + 1 and needs a correction beyond.  For
   m = 1, kerJ equals max(ker0 - E, 0) in 549 of the 567 systems, where E is
   the number of conditions the translates can violate.
7. The count of lean/AbcImproved/PlainCount.lean: unknowns x_0^a x_1^b with
   a + p b <= (D + j) p and a + 2 p b <= (2 D + j) p against the conditions
   a + p b < D p at two centres.  The difference is
   p s / 2 + (D + 1) + (j // 2) with the s of item 3; for (D, j) = (24, 11)
   it is 600 p + 30 against 2 * 300 p.  Among the pairs with D < 400 the
   certificate of that file gives no inner exponent below 59, and (24, 11)
   has the least D that gives 59.

Integer arithmetic only; no floating point, no third-party modules.
"""
import argparse
import operator
import sys
from array import array
from functools import lru_cache
from math import comb


def check(condition, label):
    if not condition:
        raise ValueError(f"FAILED: {label}")


# --------------------------------------------------------------------------
# Sparse polynomials.  Keys are exponent tuples; the first exponent (u_0) may
# be negative.
# --------------------------------------------------------------------------

def pmul(f, g, p):
    out = {}
    get = out.get
    add = operator.add
    for ea, ca in f.items():
        for eb, cb in g.items():
            e = tuple(map(add, ea, eb))
            out[e] = get(e, 0) + ca * cb
    return {e: c % p for e, c in out.items() if c % p}


def padd(f, g, p, scale=1):
    out = dict(f)
    for e, c in g.items():
        c = (out.get(e, 0) + scale * c) % p
        if c:
            out[e] = c
        else:
            out.pop(e, None)
    return out


def ppow(f, k, p, one):
    out = dict(one)
    base = f
    while k:
        if k & 1:
            out = pmul(out, base, p)
        k >>= 1
        if k:
            base = pmul(base, base, p)
    return out


# --------------------------------------------------------------------------
# Witt sum and product polynomials modulo p, from the ghost components.
# --------------------------------------------------------------------------

def _zmul(f, g):
    out = {}
    for ea, ca in f.items():
        for eb, cb in g.items():
            e = tuple(map(operator.add, ea, eb))
            out[e] = out.get(e, 0) + ca * cb
    return {e: c for e, c in out.items() if c}


def _zadd(f, g, scale=1):
    out = dict(f)
    for e, c in g.items():
        c = out.get(e, 0) + scale * c
        if c:
            out[e] = c
        else:
            out.pop(e, None)
    return out


def _zpow(f, k, nvars):
    out = {(0,) * nvars: 1}
    base = f
    while k:
        if k & 1:
            out = _zmul(out, base)
        k >>= 1
        if k:
            base = _zmul(base, base)
    return out


_WITT_CACHE = {}


def witt_polynomials(p, m):
    """Sum and product polynomials for the coordinates 0..m, reduced mod p.

    Variables: x_0..x_m, y_0..y_m.  The integer polynomials are determined by
    the ghost components; the division by p^k is checked to be exact.
    """
    if (p, m) in _WITT_CACHE:
        return _WITT_CACHE[p, m]
    nvars = 2 * (m + 1)

    def var(index):
        return {tuple(1 if i == index else 0 for i in range(nvars)): 1}

    xs = [var(i) for i in range(m + 1)]
    ys = [var(m + 1 + i) for i in range(m + 1)]

    def ghost(coords, k):
        total = {}
        for i in range(k + 1):
            total = _zadd(total, _zpow(coords[i], p ** (k - i), nvars), p ** i)
        return total

    sums, prods = [], []
    for k in range(m + 1):
        for target, known in ((_zadd(ghost(xs, k), ghost(ys, k)), sums),
                              (_zmul(ghost(xs, k), ghost(ys, k)), prods)):
            rest = target
            for i in range(k):
                rest = _zadd(rest, _zpow(known[i], p ** (k - i), nvars), -(p ** i))
            quotient = {}
            for e, c in rest.items():
                check(c % p ** k == 0, f"ghost division, p={p}, k={k}")
                quotient[e] = c // p ** k
            known.append(quotient)
    result = ([{e: c % p for e, c in f.items() if c % p} for f in sums],
              [{e: c % p for e, c in f.items() if c % p} for f in prods])
    _WITT_CACHE[p, m] = result
    return result


class WittRing:
    """Witt vectors of length m + 1 over F_p[u_0^(+-1), u_1..u_m, w_0..w_m]."""

    def __init__(self, p, m):
        self.p, self.m = p, m
        self.nvars = 2 * (m + 1)
        self.one_poly = {(0,) * self.nvars: 1}
        self.sums, self.prods = witt_polynomials(p, m)

    def var(self, index):
        return {tuple(1 if i == index else 0 for i in range(self.nvars)): 1}

    def _evaluate(self, universal, a, b):
        p, m = self.p, self.m
        args = list(a) + list(b)
        cache = {}

        def power(i, e):
            if (i, e) not in cache:
                cache[i, e] = ppow(args[i], e, p, self.one_poly)
            return cache[i, e]

        out = []
        for poly in universal:
            total = {}
            for exps, coeff in poly.items():
                term = {(0,) * self.nvars: coeff}
                for i, e in enumerate(exps):
                    if e:
                        term = pmul(term, power(i, e), p)
                        if not term:
                            break
                total = padd(total, term, p)
            out.append(total)
        return out

    def mul(self, a, b):
        return self._evaluate(self.prods, a, b)

    def add(self, a, b):
        return self._evaluate(self.sums, a, b)

    def generic_u(self):
        return [self.var(i) for i in range(self.m + 1)]

    def generic_w(self):
        return [self.var(self.m + 1 + i) for i in range(self.m + 1)]

    def one(self):
        return [dict(self.one_poly)] + [{} for _ in range(self.m)]

    def inverse_u(self):
        """The inverse of the generic vector u, with u_0 inverted."""
        p, m = self.p, self.m
        u = self.generic_u()
        inv = [{tuple(-1 if i == 0 else 0 for i in range(self.nvars)): 1}]
        for n in range(1, m + 1):
            # P_n(u, y) = u_0^(p^n) y_n + (terms in y_0..y_(n-1)) must vanish.
            partial = self._evaluate([self.prods[n]], u, inv + [{}] * (m + 1 - n))[0]
            shift = p ** n
            inv.append({(e[0] - shift,) + e[1:]: (-c) % p for e, c in partial.items()})
        return inv

    def power_u(self, k):
        """u^k for an integer k, with u generic."""
        base = self.generic_u() if k >= 0 else self.inverse_u()
        out = self.one()
        for _ in range(abs(k)):
            out = self.mul(out, base)
        return out


# --------------------------------------------------------------------------
# Linear algebra over F_p.
# --------------------------------------------------------------------------

def echelon(rows, ncols, p):
    """Row echelon basis of the row space; rows are lists of length ncols."""
    pivots = {}
    for row in rows:
        row = [c % p for c in row]
        for col in sorted(pivots):
            f = row[col]
            if f:
                piv = pivots[col]
                row = [(a - f * b) % p for a, b in zip(row, piv)]
        lead = next((i for i, c in enumerate(row) if c), None)
        if lead is None:
            continue
        inv = pow(row[lead], -1, p)
        row = [(c * inv) % p for c in row]
        pivots[lead] = row
    return pivots


def nullspace(pivots, ncols, p):
    """Basis of the common kernel of the functionals in an echelon basis."""
    # Reduce upwards so that each pivot column has a single nonzero entry.
    cols = sorted(pivots)
    reduced = {}
    for col in reversed(cols):
        row = pivots[col][:]
        for other in cols:
            if other > col and row[other]:
                f = row[other]
                row = [(a - f * b) % p for a, b in zip(row, reduced[other])]
        reduced[col] = row
    free = [c for c in range(ncols) if c not in reduced]
    basis = []
    for f in free:
        vec = [0] * ncols
        vec[f] = 1
        for col, row in reduced.items():
            vec[col] = (-row[f]) % p
        basis.append(vec)
    return basis


FIELD_BITS = 32
FIELD_MASK = (1 << FIELD_BITS) - 1


def pack(values):
    return int.from_bytes(array("I", values).tobytes(), sys.byteorder)


def unpack(number, ncols, p):
    raw = array("I")
    raw.frombytes(number.to_bytes(4 * ncols, sys.byteorder))
    return [v % p for v in raw]


def packed_rank(rows, ncols, p, want_kernel=False):
    """Rank of a list of rows (lists of residues) by elimination on packed integers.

    Each row is one Python integer with a 32-bit field per column.  A working
    row receives at most one multiple of each pivot row, so a field stays
    below len(rows) * p^2 < 2^32 and is reduced only when read.

    With want_kernel, also return a basis of the left kernel (the combinations
    of rows that vanish), as lists over the row indices.
    """
    check(ncols == 0 or len(rows) * p * p < 2 ** FIELD_BITS, "field width")
    width = ncols + (len(rows) if want_kernel else 0)
    pivots = {}
    order = []
    kernel = []
    for index, values in enumerate(rows):
        values = list(values)
        if want_kernel:
            tag = [0] * len(rows)
            tag[index] = 1
            values += tag
        row = pack(values)
        for col in order:
            f = ((row >> (FIELD_BITS * col)) & FIELD_MASK) % p
            if f:
                row += (p - f) * pivots[col]
        values = unpack(row, width, p)
        lead = next((i for i in range(ncols) if values[i]), None)
        if lead is None:
            if want_kernel:
                kernel.append(values[ncols:])
            continue
        inv = pow(values[lead], -1, p)
        pivots[lead] = pack([(v * inv) % p for v in values])
        order.append(lead)
        order.sort()
    return (len(pivots), kernel) if want_kernel else len(pivots)


# --------------------------------------------------------------------------
# General route.
# --------------------------------------------------------------------------

def monomials_of_weight(p, m, weight):
    """Exponent tuples (a_0..a_m) with sum a_j p^j equal to weight."""
    out = []

    def rec(j, remaining, acc):
        if j == 0:
            out.append((remaining,) + tuple(acc))
            return
        for a in range(remaining // p ** j + 1):
            rec(j - 1, remaining - a * p ** j, [a] + acc)

    rec(m, weight, [])
    return out


def weight_of(alpha, p):
    return sum(a * p ** j for j, a in enumerate(alpha))


class Substitution:
    """The coordinates of u^k w for generic u, w, and powers of them."""

    def __init__(self, ring, k):
        self.ring, self.k = ring, k
        self.coords = ring.mul(ring.power_u(k), ring.generic_w())
        self.powers = [{0: dict(ring.one_poly)} for _ in self.coords]

    def power(self, j, e):
        table = self.powers[j]
        if e not in table:
            table[e] = pmul(self.power(j, e - 1), self.coords[j], self.ring.p)
        return table[e]

    def image(self, alpha):
        out = None
        for j, e in enumerate(alpha):
            factor = self.power(j, e)
            out = factor if out is None else pmul(out, factor, self.ring.p)
        return out


_SUBSTITUTIONS = {}


def substitution(p, m, k):
    if (p, m, k) not in _SUBSTITUTIONS:
        ring = _SUBSTITUTIONS.get(("ring", p, m))
        if ring is None:
            ring = _SUBSTITUTIONS["ring", p, m] = WittRing(p, m)
        _SUBSTITUTIONS[p, m, k] = Substitution(ring, k)
    return _SUBSTITUTIONS[p, m, k]


def is_bad(exponent_u0, p, m, D, M, k):
    """Whether a term with this exponent of u_0 breaks the pole bound."""
    a = D - D * k if k > 0 else D + M * (-k)
    return exponent_u0 + a * p ** m < 0


def centre0_space(p, m, D, M):
    """The solutions of the conditions at the centre 0, weight by weight.

    Returns a list of (monomials, functionals, kernel) for each weight up to
    M p^m: the functionals form an echelon basis of the conditions, the kernel
    is a basis of the polynomials of that weight which satisfy them.
    """
    out = []
    for weight in range(M * p ** m + 1):
        monos = monomials_of_weight(p, m, weight)
        index = {}
        rows = []
        for k in list(range(1, p)) + list(range(-1, -p, -1)):
            sub = substitution(p, m, k)
            for col, alpha in enumerate(monos):
                for e, c in sub.image(alpha).items():
                    if is_bad(e[0], p, m, D, M, k):
                        key = (k, e)
                        if key not in index:
                            index[key] = len(rows)
                            rows.append([0] * len(monos))
                        rows[index[key]][col] = c
        pivots = echelon(rows, len(monos), p)
        out.append((monos, [pivots[c] for c in sorted(pivots)],
                    nullspace(pivots, len(monos), p)))
    return out


def translation_coordinates(p, m):
    """The coordinates of (1, 0, .., 0) + x as polynomials in x_0..x_m."""
    sums, _ = witt_polynomials(p, m)
    coords = []
    for j in range(m + 1):
        poly = {}
        for e, c in sums[j].items():
            # Keep the terms of S_j without x_1..x_m on the first argument,
            # and put x_0 = 1 there.
            if any(e[1:m + 1]):
                continue
            key = e[m + 1:]
            poly[key] = (poly.get(key, 0) + c) % p
        coords.append({e: c for e, c in poly.items() if c})
    return coords


def translation_images(p, m, max_weight, wanted=None):
    """Yield (alpha, tau(x^alpha)) with tau(x^alpha) = (1 + x)^alpha.

    Runs over the alpha of weight at most max_weight, or over those in the
    set `wanted`.  Only the images along one chain in x_0 are kept in memory.
    """
    coords = translation_coordinates(p, m)
    nvars = m + 1
    one = {(0,) * nvars: 1}
    check(coords[0] == {(0,) * nvars: 1, (1,) + (0,) * m: 1}, "(1 + x)_0 = 1 + x_0")

    def higher(j, alpha, poly):
        """All extensions of alpha in the coordinates j, j - 1, .., 1."""
        if j == 0:
            yield alpha, poly
            return
        while weight_of(alpha, p) <= max_weight:
            yield from higher(j - 1, alpha, poly)
            alpha = alpha[:j] + (alpha[j] + 1,) + alpha[j + 1:]
            poly = pmul(poly, coords[j], p)

    for base, poly in higher(m, (0,) * nvars, one):
        room = max_weight - weight_of(base, p)
        if wanted is not None:
            needed = [a for a in range(room + 1) if (a,) + base[1:] in wanted]
            if not needed:
                continue
            room = needed[-1]
        for a in range(room + 1):
            alpha = (a,) + base[1:]
            if wanted is None or alpha in wanted:
                check(all(weight_of(e, p) <= weight_of(alpha, p) for e in poly),
                      f"translation keeps the weight filtration, p={p}, alpha={alpha}")
                yield alpha, poly
            if a < room:
                # Multiply by 1 + x_0.
                shifted = {(e[0] + 1,) + e[1:]: c for e, c in poly.items()}
                poly = padd(poly, shifted, p)


def general_solution_space(p, m, D, M, want_kernel=False):
    """Dimension data of the solution space, by the general route.

    Returns (unknowns, dim_centre0, nullity, conditions[, solutions]), where
    `conditions` counts the conditions of the centre 0 that the translates of
    its solutions can violate at all.
    """
    space = centre0_space(p, m, D, M)
    unknowns = sum(len(monos) for monos, _, _ in space)
    # For each monomial, the functionals of the centre 0 that read it.
    readers = {}
    count = 0
    for monos, funcs, _ in space:
        for func in funcs:
            for i, c in enumerate(func):
                if c:
                    readers.setdefault(monos[i], []).append((count, c))
            count += 1
    basis = []
    for monos, _, kernel in space:
        for vec in kernel:
            basis.append({monos[i]: c for i, c in enumerate(vec) if c})
    support = {alpha for q in basis for alpha in q}
    values = {}
    for alpha, poly in translation_images(p, m, M * p ** m, support):
        row = {}
        for beta, c in poly.items():
            for col, coeff in readers.get(beta, ()):
                row[col] = (row.get(col, 0) + c * coeff) % p
        values[alpha] = {col: v for col, v in row.items() if v}
    check(set(values) == support, "every monomial of the centre-0 space was translated")
    used = sorted({col for row in values.values() for col in row})
    position = {col: i for i, col in enumerate(used)}
    rows = []
    for q in basis:
        row = [0] * len(used)
        for alpha, c in q.items():
            for col, v in values[alpha].items():
                row[position[col]] = (row[position[col]] + c * v) % p
        rows.append(row)
    if not want_kernel:
        rank = packed_rank(rows, len(used), p) if rows else 0
        return unknowns, len(basis), len(basis) - rank, len(used)
    rank, kernel = packed_rank(rows, len(used), p, want_kernel=True)
    solutions = []
    for combo in kernel:
        poly = {}
        for coeff, q in zip(combo, basis):
            if coeff:
                poly = padd(poly, q, p, coeff)
        solutions.append(poly)
    return unknowns, len(basis), len(basis) - rank, len(used), solutions


def direct_system(p, m, D, M):
    """The full system at both centres, without the translation shortcut.

    Returns (unknowns, nonzero_rows, rank, matrix_rows, monomials).
    """
    ring = _SUBSTITUTIONS.get(("ring", p, m)) or WittRing(p, m)
    monos = [alpha for weight in range(M * p ** m + 1)
             for alpha in monomials_of_weight(p, m, weight)]
    index = {}
    rows = []
    for centre in (0, 1):
        for k in list(range(1, p)) + list(range(-1, -p, -1)):
            coords = substitution(p, m, k).coords
            if centre:
                coords = ring.add(ring.one(), coords)
            powers = [{0: dict(ring.one_poly)} for _ in coords]

            def power(j, e):
                if e not in powers[j]:
                    powers[j][e] = pmul(power(j, e - 1), coords[j], p)
                return powers[j][e]

            for col, alpha in enumerate(monos):
                image = None
                for j, e in enumerate(alpha):
                    image = power(j, e) if image is None else pmul(image, power(j, e), p)
                for e, c in image.items():
                    if is_bad(e[0], p, m, D, M, k):
                        key = (centre, k, e)
                        if key not in index:
                            index[key] = len(rows)
                            rows.append([0] * len(monos))
                        rows[index[key]][col] = c
    pivots = echelon(rows, len(monos), p)
    return len(monos), len(rows), len(pivots), rows, monos


# --------------------------------------------------------------------------
# Fast route for m = 1.
# --------------------------------------------------------------------------

def allowed_m1(p, D, M, a, b):
    """The monomial description of the conditions at the centre 0 for m = 1."""
    if a + p * b > M * p:
        return False
    if any(k * a + p * (k - 1) * (b - D) < 0 for k in range(1, p)):
        return False
    return a + 2 * p * b <= (M + D) * p


def lower_bound_m1(p, D, b):
    """Least a with x_0^a x_1^b allowed by the conditions for k > 0."""
    if b >= D:
        return 0
    return max(-(-(p * (k - 1) * (D - b)) // k) for k in range(1, p))


def carry_polynomial(p):
    """c(y) = ((1 + y)^p - 1 - y^p) / p modulo p, as a coefficient list."""
    return [0] + [(comb(p, i) // p) % p for i in range(1, p)]


@lru_cache(maxsize=None)
def fast_nullity_m1(p, D, M):
    """(unknowns, dim_centre0, nullity) for m = 1 by the monomial description.

    tau(x_0^a x_1^b) = (1 + x_0)^a (x_1 - c(x_0))^b.  Its coefficient of
    x_1^i x_0^e must vanish for i < D and e below the bound of the centre 0.
    """
    bounds = [lower_bound_m1(p, D, i) for i in range(D)]
    offsets = [0]
    for i in range(D):
        offsets.append(offsets[-1] + bounds[i])
    ncols = offsets[-1]
    top = max(bounds, default=0)
    carry = carry_polynomial(p)

    def truncated_mul(f, g, size):
        out = [0] * size
        for i, a in enumerate(f[:size]):
            if a:
                for j, b in enumerate(g[:size - i]):
                    if b:
                        out[i + j] += a * b
        return [c % p for c in out]

    neg_carry = [(-c) % p for c in carry]
    carry_powers = [[1] + [0] * (top - 1) if top else []]
    for _ in range(M):
        carry_powers.append(truncated_mul(carry_powers[-1], neg_carry, top))

    unknowns = sum(p * (M - b) + 1 for b in range(M + 1))
    rows = []
    allowed = 0
    for b in range(M + 1):
        low = lower_bound_m1(p, D, b)
        high = min(p * (M - b), (M + D) * p - 2 * p * b)
        if high < low:
            continue
        # series[i] = C(b, i) (-c)^(b - i) (1 + x_0)^a, truncated at bounds[i].
        series = {}
        for i in range(min(b, D - 1) + 1):
            base = carry_powers[b - i][:bounds[i]]
            scale = comb(b, i) % p
            series[i] = [(scale * c) % p for c in base]
        for a in range(high + 1):
            if a >= low:
                check(allowed_m1(p, D, M, a, b), "range of allowed monomials")
                row = [0] * ncols
                for i, coeffs in series.items():
                    row[offsets[i]:offsets[i] + len(coeffs)] = coeffs
                rows.append(row)
                allowed += 1
            for i, coeffs in series.items():
                # Multiply by 1 + x_0, truncated.
                series[i] = [(coeffs[e] + (coeffs[e - 1] if e else 0)) % p
                             for e in range(len(coeffs))]
    check(allowed == sum(allowed_m1(p, D, M, a, b)
                         for b in range(M + 1) for a in range(p * (M - b) + 1)),
          "count of allowed monomials")
    rank = packed_rank(rows, ncols, p) if rows else 0
    return unknowns, allowed, allowed - rank


def least_degree(nullity_at, D, limit):
    """Least M >= D with a nonzero solution, and the dimension data there."""
    for M in range(D, limit + 1):
        data = nullity_at(M)
        if data[2] > 0:
            return M, data
    return None, None


# --------------------------------------------------------------------------
# Checks and tables.
# --------------------------------------------------------------------------

def check_witt_arithmetic():
    """The Witt arithmetic against identities stated in the source."""
    for p, m in ((3, 1), (5, 1), (3, 2)):
        ring = WittRing(p, m)
        u = ring.generic_u()
        inv = ring.inverse_u()
        check(ring.mul(u, inv) == ring.one(), f"u * u^(-1) = 1, p={p}, m={m}")
        check(ring.mul(ring.power_u(2), inv) == u, f"u^2 * u^(-1) = u, p={p}, m={m}")
        check(ring.mul(ring.power_u(-2), ring.power_u(3)) == u,
              f"u^(-2) * u^3 = u, p={p}, m={m}")
        # Poles.lean: for x = u^k w, x_1 = k u_0^(p (k - 1)) u_1 w_0^p + u_0^(p k) w_1.
        for k in range(1, p):
            x1 = substitution(p, m, k).coords[1]
            n = ring.nvars
            first = tuple({0: p * (k - 1), 1: 1, m + 1: p}.get(i, 0) for i in range(n))
            second = tuple({0: p * k, m + 2: 1}.get(i, 0) for i in range(n))
            check(x1 == {first: k % p, second: 1}, f"x_1 along u^{k} w, p={p}, m={m}")


def check_routes_agree():
    """General route against the direct system and the fast route."""
    for p, D, M in ((3, 1, 1), (3, 1, 2), (3, 2, 2), (3, 2, 3), (5, 1, 1),
                    (5, 1, 2), (5, 2, 2), (5, 2, 3)):
        unknowns, dim0, nullity, _, solutions = general_solution_space(p, 1, D, M, True)
        n_direct, _, rank_direct, rows, monos = direct_system(p, 1, D, M)
        check(n_direct == unknowns and unknowns - rank_direct == nullity,
              f"direct system, p={p}, D={D}, M={M}")
        position = {alpha: i for i, alpha in enumerate(monos)}
        for poly in solutions:
            vec = [0] * len(monos)
            for alpha, c in poly.items():
                vec[position[alpha]] = c
            check(all(sum(a * b for a, b in zip(row, vec)) % p == 0 for row in rows),
                  f"a solution satisfies every condition, p={p}, D={D}, M={M}")
        check(fast_nullity_m1(p, D, M) == (unknowns, dim0, nullity),
              f"fast route, p={p}, D={D}, M={M}")
    for p, D, M in ((3, 3, 4), (5, 3, 4), (7, 1, 2), (7, 2, 3), (7, 3, 4)):
        space = centre0_space(p, 1, D, M)
        for monos, _, kernel in space:
            support = sorted(alpha for alpha in monos if allowed_m1(p, D, M, *alpha))
            found = sorted(monos[i] for vec in kernel for i, c in enumerate(vec) if c)
            check(all(sum(1 for c in vec if c) == 1 for vec in kernel) and support == found,
                  f"centre 0 is cut out by monomials, p={p}, D={D}, M={M}")
        check(fast_nullity_m1(p, D, M) == general_solution_space(p, 1, D, M)[:3],
              f"fast route, p={p}, D={D}, M={M}")


def check_p3_example():
    """p = 3, m = 1, D = M = 1: the solution 2 x_1 + x_0^2 - x_0^3, and its cube."""
    _, _, nullity, _, solutions = general_solution_space(3, 1, 1, 1, True)
    check(nullity == 1, "p=3, D=M=1 has a line of solutions")
    poly = solutions[0]
    scale = pow(poly[(0, 1)], -1, 3) * 2
    normal = {e: (c * scale) % 3 for e, c in poly.items()}
    check(normal == {(0, 1): 2, (2, 0): 1, (3, 0): 2}, "the solution at p=3, D=M=1")
    # A solution for m gives one for m + 1 with the same D and M: its p-th power.
    cube = {(3 * e[0], 3 * e[1], 0): c for e, c in normal.items()}
    unknowns, _, rank, rows, monos = direct_system(3, 2, 1, 1)
    position = {alpha: i for i, alpha in enumerate(monos)}
    vec = [0] * len(monos)
    for alpha, c in cube.items():
        vec[position[alpha]] = c
    check(all(sum(a * b for a, b in zip(row, vec)) % 3 == 0 for row in rows),
          "the cube of the solution solves the system for m = 2")
    check(unknowns - rank == general_solution_space(3, 2, 1, 1)[2] == 2,
          "direct system for m = 2, p=3, D=M=1")


def check_m2_not_monomial():
    """m = 2: the solutions at the centre 0 are not spanned by monomials."""
    p, m, D, M = 5, 2, 2, 3
    dim = single = 0
    for monos, funcs, kernel in centre0_space(p, m, D, M):
        dim += len(kernel)
        single += sum(all(func[i] == 0 for func in funcs) for i in range(len(monos)))
    check((dim, single) == (441, 431), "centre 0 for m = 2, p = 5, D = 2, M = 3")


def count_m1(p, D, M):
    """(allowed, conditions) for m = 1 from the monomial description.

    `allowed` is the dimension of the solutions at the centre 0; `conditions`
    is the number of conditions that their translates can violate.
    """
    allowed = 0
    for b in range(M + 1):
        low = lower_bound_m1(p, D, b)
        high = min(p * (M - b), (M + D) * p - 2 * p * b)
        allowed += max(0, high - low + 1)
    return allowed, sum(lower_bound_m1(p, D, i) for i in range(D))


def count_threshold_m1(p, D):
    """Least M >= D at which the allowed monomials outnumber the conditions."""
    M = D
    while True:
        allowed, conditions = count_m1(p, D, M)
        if allowed > conditions:
            return M
        M += 1


# The table posted on ahrazzle/definiton#4 on 2026-12-21: M_min for D = 1, 2, ...
POSTED = {
    (1, 3): [1, 2, 3, 4, 5], (1, 5): [2, 3, 4, 5, 6], (1, 7): [2, 3, 4, 6, 7],
    (2, 3): [1, 2, 3, 4], (2, 5): [2, 3, 4], (2, 7): [2, 3],
}
# M_min - D for m = 1 and D = 1..12, computed by this script.
EXTENSION = {
    5: [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3],
    7: [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4],
    11: [1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5],
    13: [1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5],
    17: [1, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5],
}
# Larger cases for m = 2 (minutes): (p, D) -> M_min, equal to the value for m = 1.
EXTENDED_M2 = {(5, 4): 5, (5, 5): 6, (5, 6): 8, (7, 3): 4, (7, 4): 6}


def replicate_posted_table():
    print("Posted table, recomputed (M_min for D = 1, 2, ...):")
    for (m, p), posted in sorted(POSTED.items()):
        found = []
        for D in range(1, len(posted) + 1):
            if m == 1:
                M, data = least_degree(lambda M: fast_nullity_m1(p, D, M), D, 3 * D + 3)
                check(general_solution_space(p, 1, D, M)[:3] == data,
                      f"general route at the least degree, p={p}, D={D}")
            else:
                M, data = least_degree(lambda M: general_solution_space(p, m, D, M),
                                       D, 3 * D + 3)
            found.append(M)
        check(found == posted, f"posted table, m={m}, p={p}")
        print(f"  m={m} p={p}: {found}  agrees")
    for D, M, posted_rank in ((1, 2, 9), (5, 6, 111)):
        unknowns, nonzero, rank, _, _ = direct_system(5, 1, D, M)
        _, dim0, nullity = fast_nullity_m1(5, D, M)
        check(rank == posted_rank and unknowns - rank == nullity,
              f"posted rank, p=5, D={D}, M={M}")
        print(f"  m=1 p=5 D={D} M={M}: {unknowns} unknowns, rank {rank} "
              f"= {unknowns - dim0} at the centre 0 + {dim0 - nullity} at the centre 1, "
              f"{nonzero} nonzero rows")


def extend_m1():
    print("m = 1, M_min - D for D = 1..12, against the count "
          "(* marks the cases where the count needs one more):")
    cases = late = 0
    excess = 0
    for p, expected in sorted(EXTENSION.items()):
        cells = []
        for D, want in enumerate(expected, start=1):
            threshold = count_threshold_m1(p, D)
            M, data = least_degree(lambda M: fast_nullity_m1(p, D, M), D, threshold)
            check(M - D == want, f"m=1 extension, p={p}, D={D}")
            check(threshold - M in (0, 1), f"count threshold within one, p={p}, D={D}")
            for degree in range(D, threshold + 1):
                _, allowed, nullity = fast_nullity_m1(p, D, degree)
                conditions = count_m1(p, D, degree)[1]
                check(count_m1(p, D, degree)[0] == allowed, "closed count of allowed monomials")
                check(nullity >= allowed - conditions, "the count is a lower bound")
                excess = max(excess, nullity - max(0, allowed - conditions))
            cases += 1
            late += threshold != M
            cells.append(f"{M - D}{'*' if threshold != M else ''}")
        print(f"  p={p:2d}: " + " ".join(f"{c:>2s}" for c in cells))
    print(f"  {cases} cases: M_min is the count threshold in {cases - late}, one below it in "
          f"{late}; the solution space exceeds the count by at most {excess}")
    print("m = 1, count threshold minus D at D = 600 (no elimination):")
    print("  " + ", ".join(f"p={p}: {count_threshold_m1(p, 600) - 600}"
                           for p in (3, 5, 7, 11, 17, 101, 1009)))


def count_slope_m1(D, j):
    """Twice the coefficient of p in the count for m = 1, M = D + j, p > D + 1.

    allowed - conditions = p * count_slope / 2 + (D + 1)^2 + j // 2, so the
    count is positive for every prime p > D + 1 exactly when this is >= 0.
    """
    h = j // 2
    return 2 * (D + 1) * j + 2 * h * (j - h - 1) - D * (D + 1)


def uniform_count_m1():
    for p in (23, 101, 1009):
        for D in range(1, 22):
            for j in range(D + 1):
                allowed, conditions = count_m1(p, D, D + j)
                check(2 * (allowed - conditions)
                      == p * count_slope_m1(D, j) + 2 * ((D + 1) ** 2 + j // 2),
                      f"closed form of the count, p={p}, D={D}, j={j}")
    print("m = 1, pairs (D, M - D) with a positive count for every prime p > D + 1 "
          "and D > 2 (M - D):")
    pairs = []
    for D in range(1, 41):
        j = next(j for j in range(D + 1) if count_slope_m1(D, j) >= 0)
        if D > 2 * j:
            pairs.append((D, j))
    print("  " + " ".join(f"({D},{j})" for D, j in pairs))
    # The hypotheses of AbcImproved.Tuned.sharp_rat_of_certificate at t = 0,
    # read with m = 1 in place of 2^l.  lean/AbcImproved/PlainCount.lean
    # proves the existence of the auxiliary polynomial from a slightly cruder
    # count with the same leading term (`plain_count_certificates` below) and
    # the inequality with this exponent.
    D, j, r, n, e = 24, 11, 1682, 17, 59
    check(count_slope_m1(D, j) >= 0 and D > 2 * j, "count for the certificate")
    check((r * j + 48 * (D + j) + 2) * 2 <= r * D, "slope at t = 0")
    check(64 * (r + 1 + (D + j)) <= 2 ** n, "bound")
    product = n * (2 * 1 + 7) * 211815584 * ((2 + 3) ** 2 * (160 * r) * (1 + 1))
    check(2 ** (e - 1) < product <= 2 ** e, "threshold exponent")
    print(f"  certificate with m = 1 (proved in AbcImproved.PlainCount): "
          f"(D, j, r, n) = ({D}, {j}, {r}, {n}) gives the inner exponent {e}; "
          f"the table of AbcImproved.Tuned has 75")


def extended_m2():
    print("m = 2, larger cases (M_min equals the value for m = 1):")
    for (p, D), want in sorted(EXTENDED_M2.items()):
        below = general_solution_space(p, 2, D, want - 1)
        check(below[2] == 0, f"m=2, p={p}, D={D}: no solution at M={want - 1}")
        M1, data = least_degree(lambda M: fast_nullity_m1(p, D, M), D, want)
        check(M1 == want, f"m=1 value, p={p}, D={D}")
        # The p-th power of a solution for m = 1 is a solution for m = 2.
        print(f"  p={p} D={D}: no solution at M={want - 1} among {below[0]} unknowns; "
              f"M_min={want} as for m=1")


def level0_conditions(p, m, D):
    """L0 = ceil(D p^m (p - 2) / (p - 1)), as on ahrazzle/definiton#7.

    For m = 1 and p >= 3 this is the number of conditions on the coefficients
    of x_1^0 x_0^e, that is `lower_bound_m1(p, D, 0)`.
    """
    return -(-(D * p ** m * (p - 2)) // (p - 1))


def grid_laws():
    """The laws posted on ahrazzle/definiton#7 (2026-12-21), on a wider grid.

    ker0 is the dimension of the solutions at the centre 0 and kerJ that of
    the solutions at both centres.  For m = 1, kerJ = ker0 - rank(T), where T
    sends a solution at the centre 0 to the E coefficients of its translate
    that the conditions for k > 0 require to vanish.
    """
    for p in (2, 3):
        for D in range(1, 5):
            for M in range(D, D + 3):
                general = general_solution_space(p, 1, D, M)
                check(general[:3] == fast_nullity_m1(p, D, M),
                      f"fast route against the general one, p={p}, D={D}, M={M}")
        check(level0_conditions(p, 1, 3) == lower_bound_m1(p, 3, 0) or p == 2,
              "L0 is the number of conditions at level 0")
    # Any n consecutive powers of 1 + x are a basis of F_p[x] / (x^n).  Hence
    # the monomials x_0^a with L0 <= a < 2 L0, which are solutions at the
    # centre 0 when 2 L0 <= p M + 1, have independent translates at level 0,
    # and kerJ <= ker0 - L0 in that range.
    for p in (3, 5, 7, 11):
        for n in (1, 2, 5, 9, 14):
            for start in (0, 3, n, 2 * n + 1):
                rows = []
                for a in range(start, start + n):
                    row = [1] + [0] * (n - 1)
                    for _ in range(a):
                        row = [(row[e] + (row[e - 1] if e else 0)) % p for e in range(n)]
                    rows.append(row)
                check(packed_rank(rows, n, p) == n,
                      f"powers of 1 + x from {start}, modulo x^{n}, p={p}")
    cases = proved = exact = 0
    largest = 0
    for p in (2, 3, 5, 7, 11, 13, 17):
        for D in range(1, 13):
            for M in range(D, 2 * D + 1):
                if p >= 11 and M > D + 6:
                    continue
                unknowns, ker0, kerJ = fast_nullity_m1(p, D, M)
                allowed, conditions = count_m1(p, D, M)
                L0 = level0_conditions(p, 1, D)
                j = M - D
                label = f"p={p}, D={D}, M={M}"
                cases += 1
                check(allowed == ker0, f"count of solutions at the centre 0, {label}")
                check(kerJ <= max(0, ker0 - L0), f"kerJ <= max(0, ker0 - L0), {label}")
                proved += 2 * L0 <= p * M + 1
                excess = kerJ - max(ker0 - conditions, 0)
                check(0 <= excess <= 4, f"kerJ against the count, {label}")
                exact += excess == 0
                largest = max(largest, excess)
                if p == 2:
                    check(kerJ == ker0, f"p = 2: kerJ = ker0, {label}")
                if p == 3:
                    check(kerJ == ker0 - conditions, f"p = 3: the count is exact, {label}")
                    posted = 2 * ker0 - unknowns + j
                    check(kerJ == posted + (3 * j * j) // 4 - j // 2,
                          f"p = 3: corrected formula, {label}")
                    check((kerJ == posted) == (j <= 1), f"p = 3: posted formula, {label}")
    check((cases, proved, exact, largest) == (567, 285, 549, 4), "totals for m = 1")
    print(f"grid laws, m = 1: {cases} systems (p <= 17, D <= 12, D <= M <= 2D, "
          f"M <= D + 6 for p >= 11)")
    print(f"  kerJ <= max(0, ker0 - L0) in all; {proved} of them have 2 L0 <= p M + 1, "
          f"where it follows from the powers of 1 + x_0")
    print(f"  kerJ = max(ker0 - E, 0) in {exact}; larger by at most {largest} in the rest")
    print("  p = 2: kerJ = ker0.  p = 3: kerJ = ker0 - E; the posted formula "
          "2 ker0 - N + (M - D) holds exactly for M <= D + 1,")
    print("    and kerJ = 2 ker0 - N + j + floor(3 j^2 / 4) - floor(j / 2) "
          "for j = M - D up to D")
    count = 0
    for p, degrees in ((2, (1, 2, 3, 4)), (3, (1, 2, 3, 4)), (5, (1, 2, 3)), (7, (1, 2))):
        for D in degrees:
            for M in (D, D + 1, D + 2):
                if (p == 7 or (p, D) == (5, 3)) and M > D + 1:
                    continue
                unknowns, ker0, kerJ, _ = general_solution_space(p, 2, D, M)
                check(kerJ <= max(0, ker0 - level0_conditions(p, 2, D)),
                      f"m=2: kerJ <= max(0, ker0 - L0), p={p}, D={D}, M={M}")
                if p == 2:
                    check(kerJ == ker0, f"m=2, p=2: kerJ = ker0, D={D}, M={M}")
                count += 1
    check(count == 36, "number of systems for m = 2")
    check(general_solution_space(5, 2, 2, 3)[1:3] == (441, 164), "m=2, p=5, D=2, M=3")
    check(general_solution_space(7, 2, 2, 3)[1:3] == (1105, 316), "m=2, p=7, D=2, M=3")
    print(f"grid laws, m = 2: kerJ <= max(0, ker0 - L0) in {count} systems "
          f"(p <= 7); far from equality, e.g. p=5, D=2, M=3: ker0=441, L0=38, kerJ=164")


def plain_count(p, D, j):
    """(unknowns, conditions at one centre) of AbcImproved.PlainCount, by enumeration."""
    M = D + j
    unknowns = sum(1 for b in range(M + 1) for a in range(p * M + 1)
                   if a + p * b <= M * p and a + 2 * p * b <= (M + D) * p)
    conditions = sum(1 for b in range(D) for a in range(p * D) if a + p * b < D * p)
    return unknowns, conditions


def plain_count_certificate(D, j):
    """Least (r, n, e) for the form dx^D x^j with m = 1, e = 1 and t = 0.

    The side conditions are those of Abc.PlainCount.sharp_rat_two_of_certificate
    with (24, 11) replaced by (D, j): slope (r j + 48 (D + j) + 2) 2 <= r D,
    bound 64 (r + 1 + D + j) <= 2^n, and n * 9 * 211815584 * 8000 r <= 2^e.
    """
    r = -(-(96 * (D + j) + 4) // (D - 2 * j))
    check((r * j + 48 * (D + j) + 2) * 2 <= r * D, "slope at the least r")
    check(((r - 1) * j + 48 * (D + j) + 2) * 2 > (r - 1) * D, "r is least")
    n = (64 * (r + 1 + D + j) - 1).bit_length()
    product = n * (2 * 1 + 7) * 211815584 * ((2 + 3) ** 2 * (160 * r) * (1 + 1))
    return r, n, (product - 1).bit_length()


def plain_count_certificates():
    for p in (2, 3, 5, 7, 11):
        for D in range(1, 13):
            for j in range(D + 1):
                unknowns, conditions = plain_count(p, D, j)
                check(2 * (unknowns - 2 * conditions)
                      == p * count_slope_m1(D, j) + 2 * ((D + 1) + j // 2),
                      f"count of PlainCount, p={p}, D={D}, j={j}")
    for p in (2, 3, 5, 7, 11, 13):
        check(plain_count(p, 24, 11) == (600 * p + 30, 300 * p),
              f"count of PlainCount at (24, 11), p={p}")
    found = {}
    for D in range(1, 400):
        for j in range((D + 1) // 2):
            if count_slope_m1(D, j) >= 0:
                found[(D, j)] = plain_count_certificate(D, j)
    least = min(e for _, _, e in found.values())
    check(least == 59, "no pair with D < 400 gives less than 59")
    check(min(pair for pair, (_, _, e) in found.items() if e == 59) == (24, 11),
          "(24, 11) has the least D that gives 59")
    check(found[(24, 11)] == (1682, 17, 59), "certificate at (24, 11)")
    check(min(found) == (15, 7) and found[(15, 7)] == (2116, 18, 60),
          "(15, 7) is the first pair with a solution for every prime")
    print("plain count of AbcImproved.PlainCount: 600 p + 30 unknowns against 2 * 300 p "
          "conditions at (D, j) = (24, 11);")
    print(f"  {len(found)} pairs with D < 400 and 2 j < D have a positive count for every "
          f"prime; none gives an inner exponent below {least}")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--extended", action="store_true",
                        help="also run the larger m = 2 cases (several minutes, about 1 GB)")
    parser.add_argument("--grid-laws", action="store_true",
                        help="also test the laws posted on ahrazzle/definiton#7 "
                             "(about a minute)")
    args = parser.parse_args()

    check_witt_arithmetic()
    check_routes_agree()
    check_p3_example()
    check_m2_not_monomial()
    print("checks: Witt arithmetic, the three routes agree, explicit solution at p = 3")
    replicate_posted_table()
    extend_m1()
    uniform_count_m1()
    plain_count_certificates()
    if args.extended:
        extended_m2()
    if args.grid_laws:
        grid_laws()
    print("PASS")


if __name__ == "__main__":
    main()
