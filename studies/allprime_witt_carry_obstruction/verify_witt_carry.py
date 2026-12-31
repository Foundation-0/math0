#!/usr/bin/env python3
"""Reconstruct the witnesses and replay the finite checks in the manuscript.

All arithmetic uses integers. T is the image of the differential of the
ordered sum map. K is an integer-lift representative reduced modulo p.
The obstruction is the class [K] in the quotient by T.
"""

import argparse
import io
import json
import sys
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path

CERTIFICATE = Path(__file__).with_name("witt_carry_certificates.json")
ODD_PRIMES = (3, 5, 7, 11, 13, 17)


class VerificationFailure(Exception):
    """A failed mathematical or certificate check with a stable identifier."""

    def __init__(self, check_id, detail):
        super().__init__(f"{check_id}: {detail}")
        self.check_id = check_id


def require(condition, check_id, detail=""):
    if not condition:
        raise VerificationFailure(check_id, detail)


def dot_mod(a, b, p):
    """Dot product modulo p, exact integer arithmetic."""
    return sum(x * y for x, y in zip(a, b)) % p


def dot_int(a, b):
    """Exact integer dot product (no modulus)."""
    return sum(x * y for x, y in zip(a, b))


# ---------------------------------------------------------------------------
# Finite-field Gaussian elimination
# ---------------------------------------------------------------------------


def basis_fp_list(rows, p):
    """Return normalized sparse echelon rows for dense input over F_p."""
    basis = {}
    for row in rows:
        nonzero = {i: value % p for i, value in enumerate(row) if value % p}
        while nonzero:
            pivot = min(nonzero)
            if pivot not in basis:
                inverse = pow(nonzero[pivot], -1, p)
                basis[pivot] = {i: value * inverse % p
                                for i, value in nonzero.items()}
                break
            factor = nonzero[pivot]
            for i, value in basis[pivot].items():
                updated = (nonzero.get(i, 0) - factor * value) % p
                if updated:
                    nonzero[i] = updated
                else:
                    nonzero.pop(i, None)
    return [basis[c] for c in sorted(basis)]


def in_span_fp(vector, basis, p):
    remainder = [value % p for value in vector]
    for row in basis:
        factor = remainder[min(row)]
        for i, value in row.items():
            remainder[i] = (remainder[i] - factor * value) % p
    return not any(remainder)


def pack_bits(vec):
    """Pack a binary vector (list of 0/1) into a single integer."""
    x = 0
    for j, v in enumerate(vec):
        if v & 1:
            x |= 1 << j
    return x


def basis_bitpacked(rows):
    """Return bit-packed basis over F_2 as dict {pivot: vector}."""
    basis = {}
    for x in rows:
        v = x
        while v:
            c = v.bit_length() - 1
            if c in basis:
                v ^= basis[c]
            else:
                basis[c] = v
                break
    return basis


def in_span_bitpacked(x, basis):
    """Check whether bit-packed x is in the span of bit-packed basis."""
    v = x
    while v:
        c = v.bit_length() - 1
        if c in basis:
            v ^= basis[c]
        else:
            return False
    return True


# ---------------------------------------------------------------------------
# Outer products and flattening
# ---------------------------------------------------------------------------


def outer3_flat(a, b, c):
    """Flatten a⊗b⊗c (a in F^3, b in F^m, c in F^m) to length 3*m*m.

    Index convention: (i, j, k) -> i*m*m + j*m + k.
    """
    m = len(b)
    out = [0] * (3 * m * m)
    for i in range(3):
        ai = a[i]
        if ai:
            for j in range(m):
                bj = b[j]
                if bj:
                    base = (i * m + j) * m
                    aibj = ai * bj
                    for k in range(m):
                        ck = c[k]
                        if ck:
                            out[base + k] = aibj * ck
    return out


def outer2_flat(a, b):
    """Flatten a⊗b to length len(a)*len(b). Index: (i,j) -> i*len(b)+j."""
    n1, n2 = len(a), len(b)
    out = [0] * (n1 * n2)
    for i in range(n1):
        ai = a[i]
        if ai:
            base = i * n2
            for j in range(n2):
                out[base + j] = ai * b[j]
    return out


# ---------------------------------------------------------------------------
# Binary Fano incidence witness (p = 2, shape 3x7x7, length 28)
# ---------------------------------------------------------------------------


def build_binary_fano():
    """Construct the 28-term Fano incidence witness over F_2.

    Points and normals both range over the seven nonzero binary triples.
    For each point x, the row coefficient a_j = 1 exactly when the normal
    l_j is incident to x (dot product 0 mod 2). Each row (x, a) contributes
    the term (x, y, a) with y = supp(a), plus (x, e_j, -a + a_j e_j) for
    each j in supp(a). Total: 7 rows x 4 terms = 28 terms.

    Returns (terms, normals, rows, lam) where:
      terms   -- list of (x, y, z) with integer entries
      normals -- list of 7 normal vectors in F_2^3
      rows    -- list of (x, a) row data
      lam     -- dual trilinear form flattened to length 3*7*7
    """
    p = 2
    normals = [list(x) for x in product(range(2), repeat=3) if any(x)]
    require(len(normals) == 7, "binary.normal_count")
    m = len(normals)

    rows = []
    for x in normals:
        a = [1 if dot_mod(x, l, p) == 0 else 0 for l in normals]
        rows.append((list(x), a))

    terms = []
    for x, a in rows:
        y = [1 if t != 0 else 0 for t in a]
        terms.append((list(x), y, list(a)))
        for j in range(m):
            if y[j]:
                e_j = [1 if k == j else 0 for k in range(m)]
                z = [(-a[k] % p) * (1 if k != j else 0) for k in range(m)]
                terms.append((list(x), e_j, z))

    require(len(terms) == 28, "binary.length")

    # Dual form Lambda(x,y,z) = sum_j (l_j . x) y_j z_j.
    # Flattened: lam[i*m*m + j*m + k] = normals[j][i] if j == k else 0.
    lam = [0] * (3 * m * m)
    for i in range(3):
        for j in range(m):
            lam[i * m * m + j * m + j] = normals[j][i]

    return terms, normals, rows, lam


def standard_vectors(size):
    return [[int(i == j) for i in range(size)] for j in range(size)]


def elementary_variations(terms, m):
    """Generate the elementary images under the differential of the sum map."""
    bases = [standard_vectors(size) for size in (3, m, m)]
    for term in terms:
        for mode, basis in enumerate(bases):
            for unit in basis:
                varied = list(term)
                varied[mode] = unit
                yield outer3_flat(*varied)


def carry_representative(terms, m, p, cancellation_id):
    """Compute K for these integer lifts. Changes of lifts add elements of T."""
    total = [0] * (3 * m * m)
    for term in terms:
        for i, value in enumerate(outer3_flat(*term)):
            total[i] += value
    require(all(t % p == 0 for t in total), cancellation_id)
    return [(t // p) % p for t in total]


def verify_full_global_loci(m, p, budget):
    """Check C_* = ((e_i, e_j, 0)) as a witness for both global loci."""
    n = 3 * m * m
    terms = [(e_i, e_j, [0] * m)
             for e_i in standard_vectors(3) for e_j in standard_vectors(m)]
    require(len(terms) == 3 * m <= budget, "global.budget")
    carry = carry_representative(terms, m, p, "global.cancellation")
    weight = sum(value != 0 for value in carry)
    require(weight == 0, "global.zero_carry")

    # The zero first- and second-factor columns and the coordinate
    # third-factor columns form the full differential at C_*.
    coordinates = []
    variation_count = 0
    for column in elementary_variations(terms, m):
        support = [i for i, value in enumerate(column) if value % p]
        if support:
            require(len(support) == 1 and column[support[0]] == 1,
                    "global.coordinate_column")
            coordinates.extend(support)
        variation_count += 1
    rank = len(set(coordinates))
    require(variation_count == len(terms) * (3 + 2 * m), "global.variations")
    require(len(coordinates) == rank == n, "global.full_rank")
    return {"terms": len(terms), "carry_weight": weight, "tangent_rank": rank}


def verify_binary_fano():
    """Check the Fano witness and its two affine fibers."""
    p, m = 2, 7
    n = 3 * m * m
    terms, normals, rows, lam = build_binary_fano()
    require(all(sum(a) == 3 for _, a in rows), "binary.row_incidence")
    for j in range(m):
        require(sum(a[j] for _, a in rows) == 3, "binary.column_incidence")
        require(all(sum(a[j] * x[i] for x, a in rows) % p == 0
                    for i in range(3)), "binary.column_sum")
    for _, a in rows:
        require(all(sum(coeff * normal[i] for coeff, normal in zip(a, normals))
                    % p == 0 for i in range(3)), "binary.row_sum")
    dots = [dot_int(x, normal) for x, a in rows
            for coeff, normal in zip(a, normals) if coeff]
    require(sorted(dots) == [0] * 12 + [2] * 9, "binary.incident_dots")

    K = carry_representative(terms, m, p, "binary.cancellation")
    carry_weight = sum(K)
    require(carry_weight == 90, "binary.carry_weight")
    pairing_int = dot_int(lam, K)
    pairing = pairing_int % p
    require(pairing_int == sum(dots) // p == 9 and pairing == 1,
            "binary.pairing")

    tangent = [pack_bits(column) for column in elementary_variations(terms, m)]
    require(len(tangent) == len(terms) * (3 + 2 * m), "binary.variations")
    lam_packed = pack_bits(lam)
    require(lam_packed != 0, "binary.nonzero_dual")
    require(all(bin(column & lam_packed).count("1") % 2 == 0
                for column in tangent), "binary.annihilation")
    tangent_basis = basis_bitpacked(tangent)
    tangent_rank = len(tangent_basis)
    require(tangent_rank == n - 1 == 146, "binary.rank")

    K_packed = pack_bits(K)
    outside = not in_span_bitpacked(K_packed, tangent_basis)
    require(outside, "binary.nonzero_class")

    # The annihilation and rank identify T with ker Lambda. Check the
    # coordinate membership counts for T and K+T as well.
    fibers = [0, 0]
    for a, coefficient in enumerate(lam):
        e = 1 << a
        in_T = in_span_bitpacked(e, tangent_basis)
        in_KT = in_span_bitpacked(e ^ K_packed, tangent_basis)
        label = coefficient % p
        require((in_T, in_KT) == (label == 0, label == 1), "binary.fiber")
        fibers[label] += 1
    require(fibers == [135, 12], "binary.fiber_counts")
    global_witness = verify_full_global_loci(m, p, len(terms))

    print(f"binary Fano: rank {tangent_rank}/{n}, pairing {pairing_int},"
          f" carry weight {carry_weight}, fibers {fibers},"
          f" global witness rank {global_witness['tangent_rank']}")
    return {
        "prime": p,
        "shape": [3, m, m],
        "length": len(terms),
        "tangent_rank": tangent_rank,
        "tangent_codimension": n - tangent_rank,
        "ambient_dimension": n,
        "dual_pairing_mod_p": pairing,
        "dual_pairing_integer": pairing_int,
        "carry_weight": carry_weight,
        "tangent_variations": len(tangent),
        "carry_outside_tangent_span": outside,
        "tangent_equals_ker_lambda": tangent_rank == n - 1 and bool(lam_packed),
        "complementary_fibers_verified": outside and p == 2 and tangent_rank == n - 1,
        "fiber_0_coordinate_count": fibers[0],
        "fiber_1_coordinate_count": fibers[1],
        "budget_delta": len(terms),
        "coordinate_expansion_bound": global_witness["terms"],
        "global_union_full": global_witness["tangent_rank"] == n
        and global_witness["carry_weight"] == 0,
        "global_witness": global_witness,
    }


def build_odd_prime(p):
    """Construct the (10p+2)-term witness over F_p for odd prime p.

    Normals: v_i = (1,0,-i), d_i = (1,-1,-i) for i = 0..p-1,
    plus h_0 = (0,1,0), h_1 = (0,1,-1). Total 2p+2 normals.

    Rows (x, a):
      x = (i,0,1):  a = v_i - d_i - h_0
      x = (i,1,1):  a = -v_i + d_{i-1} + h_1
      x = (0,1,0):  a = sum_i v_i
      x = (1,1,0):  a = -sum_i d_i

    Each row contributes (x, y, a) with y = supp(a), plus
    (x, e_j, -a + a_j e_j) for each j in supp(a).

    Returns (terms, normals, rows, lam).
    """
    normals = (
        [(1, 0, -i) for i in range(p)]
        + [(1, -1, -i) for i in range(p)]
        + [(0, 1, 0), (0, 1, -1)]
    )
    m = len(normals)
    require(m == 2 * p + 2, "odd.normal_count")

    rows = []
    for i in range(p):
        a = [0] * m
        a[i] = 1            # v_i
        a[p + i] = -1       # d_i
        a[2 * p] = -1       # h_0
        rows.append(((i, 0, 1), a))
        b = [0] * m
        b[i] = -1                       # v_i
        b[p + (i - 1) % p] = 1          # d_{i-1}
        b[2 * p + 1] = 1                # h_1
        rows.append(((i, 1, 1), b))
    a = [0] * m
    for i in range(p):
        a[i] = 1
    rows.append(((0, 1, 0), a))
    b = [0] * m
    for i in range(p):
        b[p + i] = -1
    rows.append(((1, 1, 0), b))

    terms = []
    for x, a in rows:
        y = [1 if t != 0 else 0 for t in a]
        terms.append((list(x), y, list(a)))
        for j in range(m):
            if y[j]:
                e_j = [1 if k == j else 0 for k in range(m)]
                z = [(-a[k] % p) * (1 if k != j else 0) for k in range(m)]
                terms.append((list(x), e_j, z))

    require(len(terms) == 10 * p + 2, "odd.length", f"p={p}")

    # Dual form Lambda(x,y,z) = sum_j (l_j . x) y_j z_j.
    lam = [0] * (3 * m * m)
    for i in range(3):
        for j in range(m):
            lam[i * m * m + j * m + j] = normals[j][i]

    return terms, normals, rows, lam


def structured_tangent_vectors(terms, m, p):
    """Build tangent vectors via the structured decomposition.

    T = T_A + T_B + T_C where:
      T_A = F^3 ⊗ A,  A = span{y_t ⊗ z_t}          (in F^m ⊗ F^m)
      T_B = F^m ⊗ B,  B = span{x_t ⊗ z_t}          (in F^3 ⊗ F^m)
      T_C = F^m ⊗ C,  C = span{x_t ⊗ y_t}          (in F^3 ⊗ F^m)

    with appropriate groupings of F^3 ⊗ F^m ⊗ F^m.
    Returns (vectors, dim_A, dim_B, dim_C).
    """
    A_rows = [outer2_flat(y, z) for (x, y, z) in terms]
    B_rows = [outer2_flat(x, z) for (x, y, z) in terms]
    C_rows = [outer2_flat(x, y) for (x, y, z) in terms]

    A_basis = basis_fp_list(A_rows, p)
    B_basis = basis_fp_list(B_rows, p)
    C_basis = basis_fp_list(C_rows, p)

    vecs = []
    for i in range(3):
        for a in A_basis:
            row = [0] * (3 * m * m)
            for jk, value in a.items():
                row[i * m * m + jk] = value
            vecs.append(row)
    for j in range(m):
        for b in B_basis:
            row = [0] * (3 * m * m)
            for ik, value in b.items():
                i, k = divmod(ik, m)
                row[(i * m + j) * m + k] = value
            vecs.append(row)
    for k in range(m):
        for c in C_basis:
            row = [0] * (3 * m * m)
            for ij, value in c.items():
                row[ij * m + k] = value
            vecs.append(row)

    return vecs, len(A_basis), len(B_basis), len(C_basis)


def verify_odd_prime(p):
    """Check one instance of the odd-prime construction."""
    m = 2 * p + 2
    n = 3 * m * m
    terms, normals, rows, lam = build_odd_prime(p)
    require(len(rows) == 2 * p + 2, "odd.row_count", f"p={p}")

    incident_dots = []
    for x, a in rows:
        for j, coeff in enumerate(a):
            if coeff:
                dot = dot_int(x, normals[j])
                require(dot % p == 0, "odd.incidence", f"p={p}, row={x}, j={j}")
                incident_dots.append((x, j, coeff, dot))
        require(all(sum(coeff * ell[i] for coeff, ell in zip(a, normals))
                    % p == 0 for i in range(3)), "odd.row_sum", f"p={p}")
    require(len(incident_dots) == 8 * p, "odd.incidence_count", f"p={p}")
    exceptional = [entry for entry in incident_dots if entry[-1]]
    require(exceptional == [((0, 1, 1), 2 * p - 1, 1, -p)],
            "odd.signed_incidence", f"p={p}, exceptional={exceptional}")
    for j in range(m):
        require(all(sum(a[j] * x[i] for x, a in rows) % p == 0
                    for i in range(3)), "odd.column_sum", f"p={p}, j={j}")

    K = carry_representative(terms, m, p, "odd.cancellation")
    pairing = dot_mod(lam, K, p)
    signed_sum = sum(coeff * dot for _, _, coeff, dot in incident_dots)
    require(pairing == (signed_sum // p) % p == p - 1, "odd.pairing", f"p={p}")

    dual_support = [(i, value) for i, value in enumerate(lam) if value % p]
    count = 0
    for column in elementary_variations(terms, m):
        require(sum(column[i] * coefficient for i, coefficient in dual_support)
                % p == 0, "odd.annihilation", f"p={p}")
        count += 1
    require(count == len(terms) * (3 + 2 * m), "odd.variations", f"p={p}")

    structured, dim_a, dim_b, dim_c = structured_tangent_vectors(terms, m, p)
    require(len(structured) == 3 * dim_a + m * (dim_b + dim_c),
            "odd.structured_count", f"p={p}")
    require(all(sum(row[i] * coefficient for i, coefficient in dual_support)
                % p == 0 for row in structured), "odd.structured_annihilation",
            f"p={p}")
    tangent_basis = basis_fp_list(structured, p)
    tangent_rank = len(tangent_basis)
    require(tangent_rank == n - 1, "odd.rank", f"p={p}, rank={tangent_rank}")
    outside = not in_span_fp(K, tangent_basis, p)
    require(outside, "odd.nonzero_class", f"p={p}")
    global_witness = verify_full_global_loci(m, p, len(terms))

    print(f"odd prime p={p}: length {len(terms)}, rank {tangent_rank}/{n},"
          f" pairing {pairing}, signed incident dot {exceptional[0][-1]},"
          f" global witness rank {global_witness['tangent_rank']}")
    return {
        "prime": p,
        "shape": [3, m, m],
        "length": len(terms),
        "ambient_dimension": n,
        "tangent_rank": tangent_rank,
        "tangent_codimension": n - tangent_rank,
        "tangent_variations": count,
        "dual_pairing_mod_p": pairing,
        "carry_outside_tangent_span": outside,
        "dim_A": dim_a,
        "dim_B": dim_b,
        "dim_C": dim_c,
        "structured_vector_count": len(structured),
        "supported_incidences": len(incident_dots),
        "nonzero_incident_dot": exceptional[0][3],
        "exceptional_incidence": {"point": list(exceptional[0][0]),
                                  "normal_index": exceptional[0][1],
                                  "coefficient": exceptional[0][2],
                                  "dot": exceptional[0][3]},
        "budget_delta": len(terms),
        "coordinate_expansion_bound": global_witness["terms"],
        "global_union_full": global_witness["tangent_rank"] == n
        and global_witness["carry_weight"] == 0,
        "global_witness": global_witness,
    }


def verify_length_7_vanishing():
    """Check the support-pattern lemma used in the length-seven proof."""
    cases = []
    proportional_exclusions = 0
    tested_supports = 0
    counts = [0, 0, 0]
    for r in (3, 4):
        masks = [v for v in range(1 << r) if bin(v).count("1") >= 2]
        choices = [0] + masks if r == 4 else [0]
        for a, b in product(choices, repeat=2):
            if a == b and bin(a).count("1") == 2:
                proportional_exclusions += 1
                continue
            allowed = []
            for support in masks:
                size = bin(support).count("1")
                deps = sum(bool(d) and (d & support) == d for d in (a, b))
                tested_supports += 1
                if size <= 1 + deps:
                    allowed.append(support)
                    counts[size - 2] += 1
            component = 1
            previous = 0
            while component != previous:
                previous = component
                for support in allowed:
                    if component & support:
                        component |= support
            require(component != (1 << r) - 1, "length.connected",
                    f"r={r}, a={a}, b={b}")
            cases.append((r, a, b))
    require(len(cases) == len(set(cases)) == 139 and proportional_exclusions == 6,
            "length.pattern_coverage")
    require(tested_supports == 4 + 138 * 11 and counts == [132, 52, 0],
            "length.support_coverage")
    print(f"length seven: {len(cases)} disconnected patterns,"
          f" {counts[0]} pair and {counts[1]} triple supports")
    return {"cases_checked": len(cases), "proportional_exclusions": proportional_exclusions,
            "support_tests": tested_supports, "admissible_by_size": counts}


def pencil_solution(equations):
    """Solve for the correction bits, taking unused coordinates to be zero."""
    basis = basis_bitpacked(equations)
    if 0 in basis:
        return None  # The constant bit alone represents 0 = 1.
    solution = 0
    for pivot, equation in sorted(basis.items()):
        if ((equation & 1) + bin((equation >> 1) & solution).count("1")) % 2:
            solution |= 1 << (pivot - 1)
    return solution


def verify_thin_mode_vanishing():
    """Replay the first-order dual equations for normalized binary pencils."""
    # The second control needs elimination to expose a contradiction.
    controls = ([1], [0b110, 0b100, 0b011])
    require(all(pencil_solution(rows) is None for rows in controls)
            and pencil_solution([0b110, 0b100, 0b010]) == 0, "pencil.control")

    vectors = list(product(range(2), repeat=3))[1:]
    parameters = ((1, 0), (0, 1), (1, 1))
    expected_equations = ([25088, 784, 784], [4608, 784, 784],
                          [512, 784, 784], [0, 784, 784])
    expected_carry = ([0, 6, 6], [0, 6, 186], [0, 6, 330], [0, 6, 438])
    expected_corrections = (6, 96, 166, 219)
    coverage = []
    for r in range(4):
        A = [int(i == j and i < r) for i in range(3) for j in range(3)]
        seen = set()
        visits = [0, 0, 0]
        counts = [0, 0, 0]
        carries = [0, 0, 0]
        corrections = 0
        for B in product(range(2), repeat=9):
            seen.add(B)
            AB = A + list(B)
            equations = []
            unpacked = []
            needs_correction = False
            for param_index, x in enumerate(parameters):
                visits[param_index] += 1
                M = [(x[0] * a + x[1] * b) % 2 for a, b in zip(A, B)]
                left = [v for v in vectors
                        if all(sum(v[i] * M[3 * i + j] for i in range(3)) % 2 == 0
                               for j in range(3))]
                right = [v for v in vectors
                         if all(sum(M[3 * i + j] * v[j] for j in range(3)) % 2 == 0
                                for i in range(3))]
                for y, z in product(left, right):
                    u = [a * b * c for a, b, c in product(x, y, z)]
                    integer_pairing = dot_int(AB, u)
                    require(integer_pairing % 2 == 0, "pencil.even_pairing",
                            f"rank={r}, parameter={x}")
                    carry_bit = integer_pairing // 2 % 2
                    equations.append(carry_bit | (pack_bits(u) << 1))
                    unpacked.append((u, carry_bit))
                    counts[param_index] += 1
                    carries[param_index] += carry_bit
                    needs_correction |= bool(carry_bit)
            solution = pencil_solution(equations)
            require(solution is not None, "pencil.consistency", f"rank={r}")
            adjustments = [(solution >> i) & 1 for i in range(18)]
            require(all(dot_mod(adjustments, u, 2) == carry for u, carry in unpacked),
                    "pencil.solution", f"rank={r}")
            corrections += needs_correction
        require(len(seen) == 512 and visits == [512] * 3,
                "pencil.parameter_coverage", f"rank={r}")
        require(counts == expected_equations[r], "pencil.equation_coverage", f"rank={r}")
        require(carries == expected_carry[r] and corrections == expected_corrections[r],
                "pencil.carry_coverage", f"rank={r}")
        coverage.append({"first_slice_rank": r, "pencils": len(seen),
                         "parameter_visits": visits, "equations": counts,
                         "nonzero_carry_bits": carries, "needs_correction": corrections})
    pencils = sum(row["pencils"] for row in coverage)
    equations = sum(sum(row["equations"]) for row in coverage)
    bits = sum(sum(row["nonzero_carry_bits"]) for row in coverage)
    corrected = sum(row["needs_correction"] for row in coverage)
    require((pencils, equations, bits, corrected) == (2048, 36480, 984, 487),
            "pencil.total_coverage")
    print(f"thin mode: {pencils} consistent pencils, {equations} equations,"
          f" {bits} nonzero carry bits, {corrected} pencils needing correction")
    return {"pencils_checked": pencils, "equations": equations, "nonzero_carry_bits": bits,
            "needs_correction": corrected, "by_rank_and_parameter": coverage}


def build_certificates():
    """Compute every witness field before serialization."""
    return {
        "binary_fano": verify_binary_fano(),
        "odd_primes": [verify_odd_prime(p) for p in ODD_PRIMES],
        "length_7_vanishing": verify_length_7_vanishing(),
        "thin_mode_vanishing": verify_thin_mode_vanishing(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true",
                      help="compare with the recorded certificate without writing (default)")
    mode.add_argument("--emit-certificate", action="store_true",
                      help="print the recomputed certificate as JSON")
    args = parser.parse_args()
    if args.emit_certificate:
        with redirect_stdout(io.StringIO()):
            data = build_certificates()
    else:
        data = build_certificates()
    serialized = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if args.emit_certificate:
        sys.stdout.write(serialized)
    else:
        require(CERTIFICATE.read_bytes() == serialized.encode("utf-8"),
                "certificate.bytes", CERTIFICATE.name)
        print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
