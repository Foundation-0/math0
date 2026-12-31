#!/usr/bin/env python3
"""Reconstruct the finite evidence without importing the primary verifier.

Reduce the full differential lists using sparse modular cross-multiplication.
Check coordinate membership in the binary fibers, signed odd-prime incidences,
and a basis for the global loci. Test the short support patterns by cuts, and
search directly for right-kernel lifts over Z/4 for the normalized pencils.
"""

import sys
from itertools import combinations, product as iproduct


# ------------------------------------------------------------------
# Sparse vector arithmetic over F_p using dict[int, int]
# ------------------------------------------------------------------


def fail(msg):
    raise ArithmeticError(msg)


def check(cond, msg):
    if not cond:
        fail(msg)


def sparse_add_mod(u, v, prime):
    """Sparse addition modulo prime."""
    result = dict(u)
    for key, val in v.items():
        nv = (result.get(key, 0) + val) % prime
        if nv:
            result[key] = nv
        elif key in result:
            del result[key]
    return result


def sparse_scale_mod(u, coeff, prime):
    """Sparse scalar multiplication modulo prime."""
    c = coeff % prime
    if c == 0:
        return {}
    out = {}
    for key, val in u.items():
        nv = (val * c) % prime
        if nv:
            out[key] = nv
    return out


def sparse_dot_mod(u, v, prime):
    """Sparse dot product modulo prime."""
    if len(u) > len(v):
        u, v = v, u
    total = 0
    for key, val in u.items():
        total += val * v.get(key, 0)
    return total % prime


def sparse_dot_raw(u, v):
    """Sparse integer dot product without modulus."""
    if len(u) > len(v):
        u, v = v, u
    total = 0
    for key, val in u.items():
        total += val * v.get(key, 0)
    return total


def sparse_echelon_basis(rows, prime):
    """Build echelon rows over F_p using sparse cross-multiplication."""
    pivots = {}
    for row in rows:
        remainder = {key: val % prime for key, val in row.items() if val % prime}
        while remainder:
            first = min(remainder)
            if first not in pivots:
                pivots[first] = remainder
                break
            pivot = pivots[first]
            exclude = remainder[first]
            scale = pivot[first]
            remainder = {
                key: value for key in remainder.keys() | pivot.keys()
                if (value := (scale * remainder.get(key, 0)
                              - exclude * pivot.get(key, 0)) % prime)
            }
    return [pivots[key] for key in sorted(pivots)]


def sparse_membership(vector, echelon, prime):
    """Reduce a sparse vector by the ordered echelon rows."""
    remainder = {key: val % prime for key, val in vector.items() if val % prime}
    for row in echelon:
        if not remainder:
            return True
        first = min(row)
        if first in remainder:
            remainder = sparse_add_mod(
                sparse_scale_mod(remainder, row[first], prime),
                sparse_scale_mod(row, -remainder[first], prime), prime)
    return not remainder


# ------------------------------------------------------------------
# Tensor construction helpers (sparse representation)
# ------------------------------------------------------------------


def kron3_sparse(a, b, c, dims):
    """Sparse Kronecker product a⊗b⊗c with given dimensions.

    Index convention: (i, j, k) -> (i * dims[1] + j) * dims[2] + k.
    """
    d0, d1, d2 = dims
    out = {}
    for i, ai in enumerate(a):
        if not ai:
            continue
        for j, bj in enumerate(b):
            if not bj:
                continue
            aibj = ai * bj
            base = (i * d1 + j) * d2
            for k, ck in enumerate(c):
                if ck:
                    out[base + k] = aibj * ck
    return out


# ------------------------------------------------------------------
# Fano plane incidence witness (independent reconstruction)
# ------------------------------------------------------------------


def fano_plane_incidence():
    """Build the 7x7 incidence matrix of the Fano plane.

    Points and lines are both the 7 nonzero vectors of F_2^3.
    Incidence: point x lies on line l iff x . l = 0 (mod 2).
    Returns (points, incidence_rows).
    """
    pts = [v for v in iproduct((0, 1), repeat=3) if any(v)]
    inc_rows = []
    for x in pts:
        row_bits = []
        for ell in pts:
            d = sum(a * b for a, b in zip(x, ell)) % 2
            row_bits.append(1 if d == 0 else 0)
        inc_rows.append(row_bits)
    return pts, inc_rows


def reconstruct_fano_sparse():
    """Reconstruct the 28-term binary witness using sparse arithmetic.

    Returns (term_list, point_list, dual_form_sparse) where each term is
    a triple of dense lists (x in F^3, y in F^7, z in F^7) and the dual
    form is a sparse dict over 3*7*7 = 147 coordinates.
    """
    pts, inc = fano_plane_incidence()
    width = 7
    all_terms = []
    for ri, x in enumerate(pts):
        coeff = inc[ri]
        support = [1 if v else 0 for v in coeff]
        all_terms.append((list(x), support, list(coeff)))
        for j in range(width):
            if coeff[j]:
                basis_vec = [0] * width
                basis_vec[j] = 1
                z_part = [0] * width
                for k in range(width):
                    if k != j:
                        z_part[k] = (-coeff[k]) % 2
                all_terms.append((list(x), basis_vec, z_part))
    check(len(all_terms) == 28,
          "independent Fano reconstruction: 28 terms")

    dual_form = {}
    for i in range(3):
        for j in range(width):
            val = pts[j][i]
            if val:
                dual_form[(i * width + j) * width + j] = val
    return all_terms, pts, dual_form


# ------------------------------------------------------------------
# Odd-prime family (independent reconstruction)
# ------------------------------------------------------------------


def reconstruct_odd_sparse(prime):
    """Reconstruct the (10p+2)-term odd-prime witness sparsely."""
    norm_list = [(1, 0, -i) for i in range(prime)]
    norm_list.extend((1, -1, -i) for i in range(prime))
    norm_list.extend((0, 1, -t) for t in (0, 1))
    width = len(norm_list)
    check(width == 2 * prime + 2,
          f"independent odd p={prime}: 2p+2 normals")

    row_specs = []
    for i in range(prime):
        avec = [0] * width
        avec[i] = 1
        avec[prime + i] = prime - 1
        avec[2 * prime] = prime - 1
        row_specs.append(((i % prime, 0, 1), avec))
        bvec = [0] * width
        bvec[i] = prime - 1
        bvec[prime + (i - 1) % prime] = 1
        bvec[2 * prime + 1] = 1
        row_specs.append(((i % prime, 1, 1), bvec))
    cavec = [0] * width
    for i in range(prime):
        cavec[i] = 1
    row_specs.append(((0, 1, 0), cavec))
    cbvec = [0] * width
    for i in range(prime):
        cbvec[prime + i] = prime - 1
    row_specs.append(((1, 1, 0), cbvec))

    all_terms = []
    for x, avec in row_specs:
        support = [1 if v % prime else 0 for v in avec]
        all_terms.append((list(x), support,
                          [v % prime for v in avec]))
        for j in range(width):
            if support[j]:
                basis_vec = [0] * width
                basis_vec[j] = 1
                z_part = [0] * width
                for k in range(width):
                    if k != j:
                        z_part[k] = (-avec[k]) % prime
                all_terms.append((list(x), basis_vec, z_part))
    check(len(all_terms) == 10 * prime + 2,
          f"independent odd p={prime}: 10p+2 terms")

    dual_form = {}
    for i in range(3):
        for j in range(width):
            val = norm_list[j][i] % prime
            if val:
                dual_form[(i * width + j) * width + j] = val
    return all_terms, norm_list, dual_form, row_specs


def sparse_carry(terms, width, prime):
    """Return the representative from the supplied integer lifts."""
    summed = {}
    for x, y, z in terms:
        for index, entry in kron3_sparse(x, y, z, (3, width, width)).items():
            summed[index] = summed.get(index, 0) + entry
    check(all(value % prime == 0 for value in summed.values()),
          f"independent p={prime}: integer cancellation")
    return {index: residue for index, value in summed.items()
            if (residue := value // prime % prime)}


def elementary_sparse_columns(terms, width):
    """List the images of the factor coordinates under the differential."""
    for x, y, z in terms:
        for i in range(3):
            yield kron3_sparse([int(i == a) for a in range(3)], y, z,
                               (3, width, width))
        for j in range(width):
            ej = [int(j == b) for b in range(width)]
            yield kron3_sparse(x, ej, z, (3, width, width))
            yield kron3_sparse(x, y, ej, (3, width, width))


def cross_check_global_loci(width, prime, budget):
    """Compute the carry of C_* and verify its third-factor basis directly."""
    block_basis = [tuple(int(pos == j) for pos in range(width)) for j in range(width)]
    xyz_shape = (3, width, width)
    zero = (0,) * width
    cancelling = [(x, y, zero)
                  for x in ((1, 0, 0), (0, 1, 0), (0, 0, 1)) for y in block_basis]
    check(len(cancelling) == 3 * width and len(cancelling) <= budget,
          f"independent p={prime}: global tuple budget")
    check(not sparse_carry(cancelling, width, prime),
          f"independent p={prime}: zero global carry")

    columns = [kron3_sparse(left, middle, right, xyz_shape)
               for left, middle, _ in cancelling for right in block_basis]
    ambient = 3 * width * width
    check(columns == [{i: 1} for i in range(ambient)],
          f"independent p={prime}: global coordinate basis")
    return len(columns)


def check_differential(terms, width, dual, carry, prime):
    """Check every elementary column and rank before and after adjoining K."""
    ambient = 3 * width * width
    columns = list(elementary_sparse_columns(terms, width))
    check(len(columns) == len(terms) * (3 + 2 * width),
          f"independent p={prime}: elementary column coverage")
    check(all(sparse_dot_mod(dual, column, prime) == 0 for column in columns),
          f"independent p={prime}: dual annihilation")
    echelon = sparse_echelon_basis(columns, prime)
    check(len(echelon) == ambient - 1, f"independent p={prime}: codimension one")
    check(not sparse_membership(carry, echelon, prime),
          f"independent p={prime}: adjoining carry increases rank to {ambient}")
    return echelon


def cross_check_binary():
    """Check rank, representative, and binary coordinate membership."""
    prime, width = 2, 7
    ambient = 3 * width * width
    all_terms, points, dual_form = reconstruct_fano_sparse()
    carry = sparse_carry(all_terms, width, prime)
    pairing = sparse_dot_raw(dual_form, carry)
    check(len(carry) == 90 and pairing == 9 and pairing % prime == 1,
          "independent binary: canonical representative")
    _, incidences = fano_plane_incidence()
    check(all(sum(row) == 3 for row in incidences)
          and all(sum(col) == 3 for col in zip(*incidences)),
          "independent binary: incidence degree three")
    dots = [sum(a * b for a, b in zip(x, ell))
            for x, row in zip(points, incidences)
            for present, ell in zip(row, points) if present]
    check(dots.count(0) == 12 and dots.count(2) == 9 and len(dots) == 21,
          "independent binary: integer incident dots")

    echelon = check_differential(all_terms, width, dual_form, carry, prime)
    fibers = [0, 0]
    for coord in range(ambient):
        unit = {coord: 1}
        value = dual_form.get(coord, 0)
        in_linear = sparse_membership(unit, echelon, prime)
        translated = sparse_add_mod(unit, carry, prime)
        in_affine = sparse_membership(translated, echelon, prime)
        check(in_linear == (value == 0) and in_affine == (value == 1),
              "independent binary: coordinate fiber membership")
        fibers[value] += 1
    check(fibers == [135, 12], "independent binary: coordinate fiber counts")
    global_rank = cross_check_global_loci(width, prime, len(all_terms))
    print(f"independent binary: rank {len(echelon)}/{ambient}, pairing {pairing},"
          f" weight {len(carry)}, fibers {fibers}, global witness rank {global_rank}")


def cross_check_odd(prime):
    """Check the signed incidences separately from the modular reconstruction."""
    width = 2 * prime + 2
    ambient = 3 * width * width
    terms, normals, dual, rows = reconstruct_odd_sparse(prime)
    carry = sparse_carry(terms, width, prime)
    pairing = sparse_dot_mod(dual, carry, prime)
    check(pairing == prime - 1, f"independent p={prime}: carry pairing")

    exceptions = []
    weighted_sum = 0
    incidences = 0
    column_totals = [[0, 0, 0] for _ in normals]
    for point, coefficients in rows:
        row_total = [0, 0, 0]
        for j, residue in enumerate(coefficients):
            if not residue:
                continue
            sign = residue if residue == 1 else residue - prime
            normal = normals[j]
            dot = sum(a * b for a, b in zip(point, normal))
            check(dot % prime == 0, f"independent p={prime}: supported incidence")
            if dot:
                exceptions.append((point, j, sign, dot))
            incidences += 1
            weighted_sum += sign * dot
            for i in range(3):
                row_total[i] += sign * normal[i]
                column_totals[j][i] += sign * point[i]
        check(not any(v % prime for v in row_total), f"independent p={prime}: row sum")
    check(len(rows) == width and incidences == 8 * prime,
          f"independent p={prime}: incidence coverage")
    check(exceptions == [((0, 1, 1), prime + prime - 1, 1, -prime)]
          and weighted_sum == -prime,
          f"independent p={prime}: signed exceptional incidence")
    check(all(not any(v % prime for v in col) for col in column_totals),
          f"independent p={prime}: column sums")

    echelon = check_differential(terms, width, dual, carry, prime)
    global_rank = cross_check_global_loci(width, prime, len(terms))
    print(f"independent p={prime}: rank {len(echelon)}/{ambient}, pairing {pairing},"
          f" signed incident dot {exceptions[0][-1]}, global witness rank {global_rank}")


def cross_check_length7():
    """Build admissible supports from dependence sets and test cuts."""
    totals = [0, 0, 0]
    patterns = set()
    excluded = set()
    tested = 0
    for rank in (3, 4):
        vertices = frozenset(range(rank))
        supports = [frozenset(c) for size in range(2, rank + 1)
                    for c in combinations(vertices, size)]
        dependences = [frozenset()] + (supports if rank == 4 else [])
        for left, right in iproduct(dependences, repeat=2):
            if left == right and len(left) == 2:
                excluded.add(left)
                continue
            pattern = (rank, left, right)
            check(pattern not in patterns, "independent length seven: duplicate pattern")
            patterns.add(pattern)
            edges = []
            for support in supports:
                tested += 1
                pair = len(support) == 2 and support in (left, right)
                triple = (len(support) == 3 and left and right
                          and left | right <= support)
                if pair or triple:
                    edges.append(support)
                    totals[len(support) - 2] += 1
            cuts = (frozenset(c) for size in range(1, rank)
                    for c in combinations(vertices, size) if 0 in c)
            check(any(all(edge <= cut or edge.isdisjoint(cut) for edge in edges)
                      for cut in cuts), f"independent length seven: no cut for {pattern}")
    check(len(patterns) == 139 and len(excluded) == 6,
          "independent length seven: pattern coverage")
    check(tested == 1522 and totals == [132, 52, 0],
          "independent length seven: support coverage")
    print(f"independent length seven: {len(patterns)} patterns,"
          f" {totals[0]} pair and {totals[1]} triple supports")


def apply_matrix(matrix, vector):
    """Multiply using integer entries in three rows of length three."""
    return tuple(sum(a * b for a, b in zip(row, vector))
                 for row in matrix)


def kernel_data(matrix, vectors):
    """Return the integer products and the right kernel of the residue matrix."""
    images = [(v, apply_matrix(matrix, v)) for v in vectors]
    kernels = [(v, image) for v, image in images if all(c % 2 == 0 for c in image)]
    residues = {tuple(c % 2 for c in image) for _, image in images}
    return kernels, residues


def lifted_kernel_exists(kernel, image, correction):
    """Test the mod-4 equation M_hat(z+2w)=0 for every binary kernel z.

    The even residual of M_hat z must be canceled by twice an image of
    the residue matrix. The image set comes from trying all binary w.
    """
    for z, base_product in kernel:
        changed = apply_matrix(correction, z)
        half_residual = tuple((base // 2 + delta) % 2
                              for base, delta in zip(base_product, changed))
        if half_residual not in image:
            return False
    return True


def matrix_sum(left, right):
    return tuple(tuple(a + b for a, b in zip(row_l, row_r))
                 for row_l, row_r in zip(left, right))


def cross_check_thin_mode():
    """Find one simultaneous mod-4 right-kernel lift for every pencil.

    Fix the lift of A to its normalized diagonal. A lift admitting all
    right kernels at A has zero lower-right correction block. Invertible
    row and column changes reducing to the identity remove the other
    correction blocks, simultaneously changing B. Thus varying B alone
    suffices. Verify the equation at A, B, and A+B.
    """
    vectors = tuple(iproduct(range(2), repeat=3))
    binary_matrices = tuple(iproduct(vectors, repeat=3))
    zero = binary_matrices[0]
    pivot = ((1, 0, 0), (0, 0, 0), (0, 0, 0))

    # Both slices individually lift with zero correction, but their
    # integer sum 2*pivot cannot lift its full right kernel. Replacing
    # B's lift by 3*pivot repairs precisely that failed parameter.
    base = kernel_data(pivot, vectors)
    bad_sum = kernel_data(matrix_sum(pivot, pivot), vectors)
    check(lifted_kernel_exists(*base, zero)
          and not lifted_kernel_exists(*bad_sum, zero)
          and lifted_kernel_exists(*base, pivot)
          and lifted_kernel_exists(*bad_sum, pivot),
          "independent pencils: inconsistent fixed lift and repaired control")

    tally = 0
    total_counts = [0, 0, 0]
    for rank in range(4):
        diagonal = tuple(tuple(int(i == j and i < rank) for j in range(3))
                         for i in range(3))
        first = kernel_data(diagonal, vectors)
        visited = set()
        by_parameter = [[0, 0, 0] for _ in range(3)]
        corrected = 0
        for second in binary_matrices:
            check(second not in visited, "independent pencils: duplicate pencil")
            visited.add(second)
            added = matrix_sum(diagonal, second)
            next_slice = kernel_data(second, vectors)
            sum_slice = kernel_data(added, vectors)

            # Count the null pairs, and their integer carry bits, directly
            # on all three slices. The direct lift search below uses only
            # right kernels and the sets of possible corrections.
            for matrix, (right, _), bucket in zip(
                    (diagonal, second, added), (first, next_slice, sum_slice), by_parameter):
                left, _ = kernel_data(tuple(zip(*matrix)), vectors)
                bucket[0] += 1
                nonzero_left = [y for y, _ in left if any(y)]
                for z, output in right:
                    if any(z):
                        for y in nonzero_left:
                            bucket[1] += 1
                            bucket[2] += sum(a * b for a, b in zip(y, output)) % 4 == 2

            check(lifted_kernel_exists(*first, zero),
                  "independent pencils: fixed normalized A lift")
            zero_works = (lifted_kernel_exists(*next_slice, zero)
                          and lifted_kernel_exists(*sum_slice, zero))
            if not zero_works:
                corrected += 1
                check(any(lifted_kernel_exists(*next_slice, correction)
                          and lifted_kernel_exists(*sum_slice, correction)
                          for correction in binary_matrices[1:]),
                      f"independent pencils: no joint mod-4 lift at rank {rank}")
        expected = ((25088, 0, 6, 6), (4608, 0, 186, 96),
                    (512, 0, 330, 166), (0, 0, 438, 219))
        first_count, first_bits, sum_bits, needs = expected[rank]
        check(len(visited) == 512 and corrected == needs
              and by_parameter == [[512, first_count, first_bits], [512, 784, 6],
                                   [512, 784, sum_bits]],
              f"independent pencils: coverage at normalized rank {rank}")
        tally += len(visited)
        total_counts[0] += sum(row[1] for row in by_parameter)
        total_counts[1] += sum(row[2] for row in by_parameter)
        total_counts[2] += corrected
    check(tally == 2048 and total_counts == [36480, 984, 487],
          "independent pencils: totals")
    print(f"independent thin mode: {tally} mod-4 lifts,"
          f" {total_counts[0]} equations, {total_counts[1]} nonzero carry bits,"
          f" {total_counts[2]} pencils needing correction")


def run_all_independent():
    cross_check_binary()
    for prime in (3, 5, 7, 11, 13, 17):
        cross_check_odd(prime)
    cross_check_length7()
    cross_check_thin_mode()
    print("INDEPENDENT PASS")
    return 0


if __name__ == "__main__":
    sys.exit(run_all_independent())
