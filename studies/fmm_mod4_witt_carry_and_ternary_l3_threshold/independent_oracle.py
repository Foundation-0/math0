#!/usr/bin/env python3
"""Independent integer checks from raw factor tables and finite geometries."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
import multiprocessing as mp
import os
from pathlib import Path
import stat
import sys


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def reject_float(_):
    raise ValueError("noninteger JSON token")


def checked(path, kind):
    raw = os.fspath(path)
    if not raw.startswith("/"):
        raw = os.getcwd() + "/" + raw
    traversed = ""
    for name in raw.split("/"):
        if name:
            traversed += "/" + name
            if stat.S_ISLNK(os.lstat(traversed).st_mode):
                raise ValueError("symlink")
    result = Path(os.path.normpath(traversed or "/"))
    if not kind(os.lstat(result).st_mode):
        raise ValueError("wrong file kind")
    return result


def support(vector):
    while vector:
        bit = vector & -vector
        yield bit.bit_length() - 1
        vector -= bit


def xor_all(sequence):
    result = 0
    for value in sequence:
        result ^= value
    return result


class BinaryRows:
    def __init__(self, vectors=()):
        self.pivots = {}
        for vector in vectors:
            self.add(vector)

    def remainder(self, vector):
        while vector:
            pivot = vector & -vector
            if pivot not in self.pivots:
                break
            vector ^= self.pivots[pivot]
        return vector

    def add(self, vector):
        reduced = self.remainder(vector)
        if reduced:
            self.pivots[reduced & -reduced] = reduced

    def clone(self):
        out = BinaryRows()
        out.pivots = self.pivots.copy()
        return out

    def dimension(self):
        return len(self.pivots)

    def functional(self, vector):
        reduced = self.remainder(vector)
        if not reduced:
            return 0
        result = reduced & -reduced
        for pivot in sorted(self.pivots, reverse=True):
            if (self.pivots[pivot] & result).bit_count() & 1:
                result ^= pivot
        return result


def coordinates(dimensions):
    return product(*(range(d) for d in dimensions))


@cache
def rectangular_bits(left, right, stride):
    return sum(right << (stride * j) for j in support(left))


@cache
def tensor(d, term):
    a, b, c = term
    return rectangular_bits(a, rectangular_bits(b, c, d[2]), d[1] * d[2])


def tensor_columns(d, terms):
    return [tensor(d, t) for t in terms]


def gradients(d, terms):
    for t in terms:
        for axis in reversed(range(3)):
            for j in reversed(range(d[axis])):
                yield tensor(d, t[:axis] + (1 << j,) + t[axis + 1:])


def bit_target(n):
    return tuple((1 << (i * n + j), 1 << (j * n + k), 1 << (k * n + i))
                 for k, j, i in coordinates((n, n, n)))


def bit_sum(d, terms, target):
    columns = tensor_columns(d, terms)
    require(xor_all(columns) == target, "tensor contraction")
    return xor_all(a & b for a, b in combinations(columns, 2))


def check_dual(form, carry, directions):
    require(form and (carry & form).bit_count() & 1, "divide and pair")
    require(all((form & direction).bit_count() % 2 == 0 for direction in directions),
            "nonzero partial")


def square(n, data):
    d = (n * n,) * 3
    school = bit_target(n)
    target_columns = tensor_columns(d, school)
    terms = [tuple(t) for t in data[f"A{n}"]]
    carry = bit_sum(d, terms, xor_all(target_columns))
    partials = list(gradients(d, terms))
    J = BinaryRows(partials)
    fixed = J.functional(carry)
    check_dual(fixed, carry, partials)
    fixed_rank = J.dimension()
    for unit in target_columns:
        J.add(unit)
    signed = J.functional(carry)
    check_dual(signed, carry, partials + target_columns)
    signed_rank = J.dimension()
    for col in gradients(d, school):
        J.add(col)
    require(not J.remainder(carry), "free standard terms")
    return dict(dimensions=d, length=len(terms), carry=carry, tangent_rank=fixed_rank,
                fixed_pairing=(fixed & carry).bit_count() % 2, fixed_dual=fixed,
                sign_rank=signed_rank, sign_dual=signed,
                sign_pairing=(signed & carry).bit_count() % 2,
                free_rank=J.dimension(), free_lifts=int(not J.remainder(carry)))


def neighbors(vertex):
    # Group by the shared coordinates. The two oriented shears use opposite source occurrences.
    for axis in range(3):
        part = defaultdict(list)
        for i, term in enumerate(vertex):
            part[term[axis]].append(i)
        b, c = [j for j in range(3) if j != axis]
        for group in part.values():
            for i, j in permutations(group, 2):
                left, right = list(vertex[i]), list(vertex[j])
                left[b] ^= right[b]
                right[c] ^= left[c]
                if left[b] and right[c]:
                    candidate = list(vertex)
                    candidate[i], candidate[j] = tuple(left), tuple(right)
                    yield tuple(sorted(candidate))


def flip_atlas(data):
    d = (9, 9, 9)
    school = bit_target(3)
    digits = {"-": -1, "0": 0, "+": 1}
    columns = [tuple(digits[c] for c in v) for v in data["LAD"].split()]
    lad = list(zip(columns[::3], columns[1::3], columns[2::3]))
    school_entries = set((i * 3 + j, j * 3 + k, k * 3 + i)
                         for i, j, k in coordinates((3, 3, 3)))
    for i, j, k in coordinates(d):
        require(sum(z[k] * x[i] * y[j] for x, y, z in lad) ==
                int((i, j, k) in school_entries), "signed seed identity")
    lad_bits = tuple(tuple(sum(1 << j for j, x in enumerate(v) if x) for v in t) for t in lad)
    goal = xor_all(tensor_columns(d, school))
    output = []
    for seed in (lad_bits, data["A3"]):
        vertex = tuple(sorted(map(tuple, seed)))
        seen = {vertex}
        stack = [vertex]
        frequencies = Counter()
        arcs = 0
        while stack:
            vertex = stack.pop()
            require(all(all(t) for t in vertex), "zero product in flip component")
            tangent = BinaryRows(gradients(d, vertex))
            require(not tangent.remainder(bit_sum(d, vertex, goal)), "flip class")
            frequencies[tangent.dimension()] += 1
            adjacent = set(neighbors(vertex))
            arcs += len(adjacent)
            stack.extend(adjacent - seen)
            seen.update(adjacent)
        output.append(dict(vertices=len(seen), incidences=arcs, histogram=sorted(frequencies.items())))
    return output


def matrix_multiply(left, right):
    return sum((sum(((left >> (2 * i + z)) & (right >> (2 * z + j)) & 1)
                       for z in range(2)) % 2) << (2 * i + j) for i, j in coordinates((2, 2)))


def internal_orbit(seed):
    inverse = {x: y for x, y in coordinates((16, 16)) if matrix_multiply(x, y) == 9}
    vertices = set()
    for triple in product(inverse, repeat=3):
        vertex = tuple(sorted(tuple(matrix_multiply(matrix_multiply(triple[j], v),
                                                     inverse[triple[(j + 1) % 3]])
                                    for j, v in enumerate(t)) for t in seed))
        vertices.add(vertex)
    return vertices


def rank_seven(data):
    h = [xor_all(rectangular_bits(y, z, 4) for a, y, z in bit_target(2) if a == 1 << i)
         for i in range(4)]
    null = BinaryRows(h)

    def residue(value):
        for pivot, row in sorted(null.pivots.items()):
            if value & pivot:
                value ^= row
        return value

    classes = defaultdict(list)
    for a, b in product(range(15, 0, -1), repeat=2):
        flat = rectangular_bits(a, b, 4)
        classes[residue(flat)].append(flat)
    require(0 not in classes and null.dimension() == 4, "slice quotient")
    keys = tuple(sorted(classes, reverse=True))
    planes = set()
    spaces = set()
    for x, y in combinations(keys, 2):
        plane = frozenset((x, y, x ^ y))
        if plane not in planes:
            planes.add(plane)
            require(BinaryRows(v for t in plane for v in classes.get(t, ())).dimension() < 6,
                    "length six")
        for z in keys:
            if z >= y or z in plane:
                continue
            shifted = (z, x ^ z, y ^ z, x ^ y ^ z)
            if sum(len(classes.get(t, ())) for t in (*plane, *shifted)) >= 7:
                spaces.add(frozenset((*plane, *shifted)))
    count = 0
    for space in spaces:
        columns = [v for t in sorted(space) for v in classes.get(t, ())]
        if BinaryRows(columns).dimension() < 7:
            continue
        for sample in combinations(columns, 7):
            matrix = BinaryRows(sample)
            if matrix.dimension() == 7 and not any(matrix.remainder(t) for t in h):
                count += 1
    orbit = internal_orbit(data["A2"])
    d = (4, 4, 4)
    goal = xor_all(tensor_columns(d, bit_target(2)))
    require(len(orbit) == count, "orbit exhausts seven-term schemes")
    for vertex in orbit:
        bit_sum(d, vertex, goal)
    return dict(cosets=len(classes), spaces=len(spaces), schemes=count, orbit_size=len(orbit))


def minimal():
    one, two, three, four = (1 << i for i in range(4))
    cross = [(one, one | two, one | two), (one | two, one, two | three)]
    cases = {
        "arbitrary": ((1, 2, 2), [(one, one, one)], 1 << 3),
        "matrix": ((1, 3, 3), [(one, one | two, one | two), (one, two | three, two | three)], 0),
        "rectangular": ((2, 2, 3), cross, 0),
        "concise": ((4, 4, 4), cross + [(j, j, j) for j in (three, four)], 0),
    }
    result = {}
    for name, (d, terms, displacement) in cases.items():
        total = xor_all(tensor_columns(d, terms))
        carry = bit_sum(d, terms, total) ^ displacement
        directions = list(gradients(d, terms))
        tangent = BinaryRows(directions)
        mask = tangent.functional(carry)
        check_dual(mask, carry, directions)
        if name == "concise":
            require(all(BinaryRows(mode).dimension() == len(terms) for mode in zip(*terms)), "full spans")
        result[name] = dict(dimensions=d, length=len(terms), carry=carry,
                            tangent_rank=tangent.dimension(), fixed_dual=mask,
                            fixed_pairing=(mask & carry).bit_count() % 2)
    return result


def small_schemes(data):
    d = (4, 4, 4)
    school = sorted(bit_target(2))
    first = (1, 1, 1)
    school.remove(first)
    a, b, c = first
    u = 1 << a.bit_length()
    goal = xor_all(tensor_columns(d, [first, *school]))
    samples = [tuple(map(tuple, data["A2"])), [first, *school],
               [(u, b, c), (a ^ u, b, c), *school]]
    out = []
    for terms in samples:
        carry = bit_sum(d, terms, goal)
        rows = BinaryRows(gradients(d, terms))
        require(not rows.remainder(carry), "small multiplication scheme")
        out.append(dict(length=len(terms), dimensions=d, carry=carry, fixed_dual=0,
                        fixed_pairing=int(bool(rows.remainder(carry))), tangent_rank=rows.dimension()))
    return out


def binary_cube():
    d = (2, 2, 2)
    examined = 0
    for a, b in combinations(coordinates((3, 3, 3)), 2):
        left, right = tuple(x + 1 for x in a), tuple(x + 1 for x in b)
        local = BinaryRows(gradients(d, (left, right)))
        require(not local.remainder(tensor(d, left) & tensor(d, right)), "binary pair")
        examined += 1
    return examined


def detector_orbits():
    # Enumerate the orbits of multisets of three 3-by-3 binary matrices.
    shuffles = []
    for rows, cols in product(permutations(range(3)), repeat=2):
        moves = {1 << (i * 3 + j): 1 << (rows[i] * 3 + cols[j])
                 for i, j in coordinates((3, 3))}
        images = [0]
        for m in range(1, 1 << 9):
            b = m & -m
            images.append(images[m - b] | moves[b])
        shuffles.append(images)
    n = len(shuffles[0])
    # Multiset (a,b,c) maps to the combination (a,b+1,c+2) in colex order.
    second = [b * (b + 1) // 2 for b in range(n)]
    third = [c * (c + 1) * (c + 2) // 6 for c in range(n + 1)]
    visited = bytearray(third[-1])
    for c in reversed(range(n)):
        for b in reversed(range(c + 1)):
            offset = second[b] + third[c]
            for a in reversed(range(b + 1)):
                if visited[offset + a]:
                    continue
                for g in shuffles:
                    i, j, k = sorted((g[a], g[b], g[c]))
                    visited[i + second[j] + third[k]] = 1
                yield a, b, c


def universal():
    d = (4, 4, 4)
    goal = xor_all(tensor_columns(d, bit_target(2)))
    # Form a link basis by nilpotents u v^t with v^t u = 0.
    link = sorted(rectangular_bits(u, v, 2) for u, v in product(range(1, 4), repeat=2)
                  if (u & v).bit_count() % 2 == 0)
    slots = [[] for _ in range(3)]
    for a, b, c in product(*[range(len(link))] * 3):
        value = 0
        for i, j, k in coordinates(d):
            ix, iy = divmod(i, 2)
            jy, jz = divmod(j, 2)
            kz, kx = divmod(k, 2)
            if (link[a] >> (2 * ix + kx) & link[b] >> (2 * iy + jy)
                    & link[c] >> (2 * jz + kz) & 1):
                value |= 1 << (16 * i + 4 * j + k)
        slots[a].append(value)
    forms = []
    for space in slots:
        table = [0]
        for value in space:
            table += [value ^ x for x in table]
        forms.append(table)

    # Compute left and right kernels directly from each 4-by-4 matrix.
    product_list = [(y, z) for y, z in product(range(1, 16), repeat=2)]
    pair_columns = [rectangular_bits(y, z, 4) for y, z in product_list]
    basis_masks = [sum(1 << j for j, p in enumerate(pair_columns) if p >> i & 1)
                   for i in range(16)]
    errors = [0]
    for row in basis_masks:
        errors += [row ^ x for x in errors]
    complete = (1 << len(pair_columns)) - 1
    row_errors = [0] * 65536
    by_left = [sum(1 << j for j, (y, z) in enumerate(product_list) if y == i) for i in range(16)]
    by_right = [sum(1 << j for j, (y, z) in enumerate(product_list) if z == i) for i in range(16)]
    left = [0] * 65536
    right = [0] * 65536
    for matrix in range(65536):
        # The four row or column equations are enforced by subset intersections.
        row = matrix & 15
        tail = matrix >> 4
        mask_z = sum(by_right[z] for z in range(1, 16) if not (z & row).bit_count() % 2)
        right[matrix] = mask_z & (right[tail] if tail else complete)
        for j in range(4):
            col = (matrix >> j) & 4369
            compact = (col & 1) | (col >> 3 & 2) | (col >> 6 & 4) | (col >> 9 & 8)
            left[matrix] |= sum(by_left[y] for y in range(1, 16) if (y & compact).bit_count() % 2)
        row_errors[matrix] = right[matrix] & ~left[matrix]

    tensor_table = [[rectangular_bits(x, p, 16) for p in pair_columns] for x in range(16)]
    count = spanning = possible = 0
    for a, b, c in detector_orbits():
        count += 1
        phi = forms[0][a] ^ forms[1][b] ^ forms[2][c]
        if not phi:
            continue
        slices = [(phi >> (16 * i)) & 65535 for i in range(4)]
        off = errors[slices[0]] | errors[slices[1]] | errors[slices[2]] | errors[slices[3]]
        live = complete ^ off
        layer = [0]
        for s in slices:
            layer += [x ^ s for x in layer]
        active = [(x, live & row_errors[layer[x]]) for x in range(1, 16)
                  if live & row_errors[layer[x]]]
        if BinaryRows(x for x, mask in active).dimension() < 4:
            continue
        spanning += 1
        # Put the divided evaluation above all 64 tensor coordinates.
        equations = BinaryRows()
        for x, mask in active:
            columns = tensor_table[x]
            for j in support(mask):
                value = columns[j]
                equations.add(value | (((value & phi).bit_count() & 2) << 63))
        half = (goal & phi).bit_count() & 2
        require(equations.remainder(goal | ((half ^ 2) << 63)), "nonlifting two-by-two scheme")
        possible += int(not equations.remainder(goal | (half << 63)))
    return dict(orbits=count, spanning=spanning, target_present=possible)


class TernaryRows:
    def __init__(self, vectors=()):
        self.pivots = {}
        for vector in vectors:
            self.add(vector)

    def reduce(self, vector):
        row = {i: v for i, x in enumerate(vector) if (v := x % 3)}
        while row:
            pivot = min(row)
            if pivot not in self.pivots:
                break
            multiplier = row[pivot]
            for j, v in self.pivots[pivot].items():
                x = (row.get(j, 0) - multiplier * v) % 3
                if x:
                    row[j] = x
                else:
                    row.pop(j, None)
        return row

    def add(self, vector):
        row = self.reduce(vector)
        if row:
            pivot = min(row)
            self.pivots[pivot] = {j: row[pivot] * x % 3 for j, x in row.items()}


def contractions(d, terms):
    for i, j, k in coordinates(d):
        yield sum(x[i] * y[j] * z[k] for x, y, z in terms)


def evec(n, i):
    return tuple(int(j == i) for j in range(n))


def integer_witness(p, d, terms, detector):
    partials = []
    for term in terms:
        for axis in range(3):
            for j in range(d[axis]):
                vec = tuple(contractions(d, [term[:axis] + (evec(d[axis], j),) + term[axis + 1:]]))
                require(not sum(a * b for a, b in zip(vec, detector)) % p, "witness singularity")
                partials.append(vec)
    total = tuple(contractions(d, terms))
    require(not any(t % p for t in total), "witness cancels")
    divided = tuple(t // p % p for t in total)
    product_sum = sum(a * b for a, b in zip(detector, divided)) % p
    require(product_sum, "witness pairing")
    if p == 2:
        rows = BinaryRows(sum((t % p) << i for i, t in enumerate(row)) for row in partials)
        tangent_rank = rows.dimension()
    else:
        rows = TernaryRows(partials)
        require(rows.reduce(divided), "ternary witness class")
        tangent_rank = len(rows.pivots)
    return dict(length=len(terms), tangent_rank=tangent_rank, pairing=product_sum)


def binary_endpoint():
    labels = list(product(range(2), repeat=3))[1:]

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    terms = []
    for x in labels:
        neighbors = {i for i, v in enumerate(labels) if dot(x, v) % 2 == 0}
        v = tuple(int(i in neighbors) for i in range(len(labels)))
        terms.append((x, v, v))
        for j in sorted(neighbors):
            terms.append((x, evec(len(labels), j), tuple(t * (1 - int(i == j)) for i, t in enumerate(v))))
    d = (len(labels[0]), len(labels), len(labels))
    phi = [labels[j][i] if j == k else 0 for i, j, k in coordinates(d)]
    return integer_witness(2, d, terms, phi)


def ternary_endpoint():
    v = [(1, 0, -i) for i in range(3)]
    d = [(1, -1, -i) for i in range(3)]
    h = [(0, 1, 0), (0, 1, -1)]
    normals = v + d + h
    incidences = [((i, 0, 1), (v[i], d[i], h[0]), (1, -1, -1)) for i in range(3)]
    incidences += [((i, 1, 1), (v[i], d[(i + 2) % 3], h[1]), (-1, 1, 1)) for i in range(3)]
    incidences += [((0, 1, 0), v, (1,) * len(v)), ((1, 1, 0), d, (-1,) * len(d))]
    terms = []
    n = len(normals)
    for x, block, signs in incidences:
        weights = dict(zip(block, signs))
        a = tuple(weights.get(p, 0) for p in normals)
        terms.append((x, tuple(int(t != 0) for t in a), a))
        terms.extend((x, evec(n, j), tuple(0 if i == j else -a[i] for i in range(n)))
                     for j, value in enumerate(a) if value)
    format_ = (3, n, n)
    phi = [normals[j][i] if j == k else 0 for i, j, k in coordinates(format_)]
    found = integer_witness(3, format_, terms, phi)
    return [found["length"], found["tangent_rank"], found["pairing"]]


def ternary_shapes():
    result = set()
    for length in range(1, 13):
        for a, b, c in combinations_with_replacement(range(3, length), 3):
            if a + b + c > length + 1:
                continue
            for defect in range(c, a * b + 1):
                r = a * b - defect
                if a + b <= r + 1 and r + c <= length:
                    result.add((a, b, c, r))
    return sorted(result)


@cache
def projective(n):
    return tuple(v for v in product(range(3), repeat=n)
                 if next((x for x in v if x), 0) == 1)


def ternary_plane():
    labels = projective(3)
    local = []
    for x in labels:
        values = [sum(a * b for a, b in zip(x, y)) for y in labels]
        incident = [i for i, v in enumerate(values) if v % 3 == 0]
        equations = []
        for relation in projective(len(incident)):
            if any(sum(c * labels[i][j] for i, c in zip(incident, relation)) % 3 for j in range(3)):
                continue
            row = [0] * (3 * len(labels) + 1)
            for i, c in zip(incident, relation):
                row[3 * i:3 * i + 3] = [c * t for t in x]
                row[-1] += c * (values[i] // 3)
            equations.append(row)
        local.append(equations)
    rhs_bit = evec(3 * len(labels) + 1, 3 * len(labels))
    count = 0
    for block in combinations(local, 7):
        rows = TernaryRows(v for group in block for v in group)
        require(rows.reduce(rhs_bit), "projective plane stress")
        count += 1
    return count


def field(a, b):
    v = 0
    for j in support(b):
        v ^= a << j
    for j in reversed(range(3, 5)):
        if v >> j & 1:
            v ^= 11 << (j - 3)
    return v


def power(a, n):
    result = 1
    for _ in range(n):
        result = field(result, a)
    return result


def c7_patterns():
    # A block is described by its support and a flag for the two-dimensional block.
    kinds = [0] + [mask for mask in range(1, 8) if mask.bit_count() >= 2] + [8]
    nonzero_pairs = [(u, v) for u, v in product(kinds, repeat=2) if u or v]
    for modes in combinations_with_replacement(nonzero_pairs, 3):
        if modes > tuple(sorted((v, u) for u, v in modes)):
            continue
        for blocks in product(*modes):
            common = 7
            for block in blocks:
                common &= 7 if block == 8 else block
            planes = blocks.count(8)
            if common.bit_count() == 1 or planes > 1 and common or planes and common.bit_count() == 2:
                break
        else:
            yield modes


def phase_options(kind, forest):
    # Each parameter records the ratio between a displayed column and its unit pivot.
    linked = set(support(min(7, kind)))
    if not linked:
        return [()]
    if kind == 8:
        edges = [(0, 2), (1, 2)]
    else:
        start = min(linked)
        edges = [(start, j) for j in sorted(linked - {start})]
    choices = []
    for i, j in edges:
        if forest[i] != forest[j]:
            a, b = forest[i], forest[j]
            forest[:] = [a if x == b else x for x in forest]
            choices.append((1,))
        else:
            choices.append(tuple(range(1, 8)))
    if kind == 8:
        return [((1, 0, u), (0, 1, v)) for u, v in product(*choices)]
    out = []
    for values in product(*choices):
        positions = dict(zip(sorted(linked), (1, *values)))
        out.append((tuple(positions.get(i, 0) for i in range(3)),))
    return out


@cache
def triple_equations(signs):
    return tuple(p for p in product((1, 2, 4), repeat=3)
                 if p[0] == 1 and sum(a * b for a, b in zip(p, signs)) % 7 == 0)


@cache
def satisfied(blocks, signs):
    for powers in triple_equations(signs):
        for rows in product(*blocks):
            value = 0
            for xyz in zip(*rows):
                value ^= field(field(power(xyz[0], powers[0]), power(xyz[1], powers[1])),
                               power(xyz[2], powers[2]))
            if value:
                return False
    return True


def phase_models(modes):
    blocks = sum(modes, ())
    constraints = []
    for indices in product(range(2), repeat=3):
        ids = tuple(2 * j + i for j, i in enumerate(indices))
        if all(blocks[i] for i in ids):
            constraints.append((ids, tuple(1 - 2 * i for i in indices)))
    order = []
    left = set(range(len(blocks)))
    while left:
        chosen = max(left, key=lambda i: (int(not order and blocks[i] >= 7),
                    sum(i in ids and set(ids).issubset([*order, i]) for ids, _ in constraints),
                    sum(i in ids for ids, _ in constraints), -i))
        left.remove(chosen)
        order.append(chosen)
    tests = defaultdict(list)
    for ids, signs in constraints:
        tests[max(ids, key=order.index)].append((ids, signs))
    forest = list(range(3))
    options = {i: phase_options(blocks[i], forest) for i in order}
    assigned = [()] * len(blocks)

    def descend(k):
        if k == len(order):
            yield tuple(assigned)
            return
        i = order[k]
        for row in options[i]:
            assigned[i] = row
            if all(satisfied(tuple(assigned[j] for j in ids), signs) for ids, signs in tests[i]):
                yield from descend(k + 1)
    yield from descend(0)


def cycle_rows(blocks, fixed_rows):
    result = []
    for i in range(3):
        plain = sum(int(row >> i & 1) << j for j, row in enumerate(fixed_rows))
        plus, minus = blocks
        for t in range(7):
            z = plain
            for j, row in enumerate(plus):
                z |= field(row[i], power(2, t)) << (len(fixed_rows) + 3 * j)
            for j, row in enumerate(minus):
                z |= field(row[i], power(2, (7 - t) % 7)) << (len(fixed_rows) + 3 * (len(plus) + j))
            result.append(z)
    return result


def perpendicular(list_a, list_b):
    evaluations = []
    for plus, minus in ((0, 1), (1, 0)):
        evaluations.extend(tuple(field(x, y) for x, y in zip(a, b))
                           for a, b in product(list_a[plus], list_b[minus]))
    valid = [s for s in range(8) if all(not xor_all(row[i] for i in support(s)) for row in evaluations)]
    independent = BinaryRows()
    result = []
    for s in reversed(valid):
        if independent.remainder(s):
            independent.add(s)
            result.append(s)
    return result


def check_moving(blocks):
    pairs = [blocks[i:i + 2] for i in range(0, 6, 2)]
    fixed = [perpendicular(pairs[(j + 1) % 3], pairs[(j + 2) % 3]) for j in range(3)]
    columns = [cycle_rows(p, f) for p, f in zip(pairs, fixed)]
    d = tuple(len(f) + 3 * sum(map(len, p)) for p, f in zip(pairs, fixed))
    terms = tuple(zip(*columns))
    fshape = tuple(len(f) for f in fixed)
    fixed_columns = tuple(tuple(1 << j for j in range(n)) for n in fshape)
    projected = [tuple(value & ((1 << n) - 1) for value, n in zip(t, fshape)) for t in terms]
    low = xor_all(tensor_columns(d, projected))
    high = bit_sum(d, terms, low)
    corrections = BinaryRows(tensor(d, indices) for indices in product(*fixed_columns))
    for term in terms:
        for axis in range(3):
            first, second = map(len, pairs[axis])
            blocks = (fshape[axis], 3 * first, 3 * second)
            start = 0
            for size in blocks:
                if term[axis] >> start & ((1 << size) - 1):
                    for j in range(start, start + size):
                        corrections.add(tensor(d, term[:axis] + (1 << j,) + term[axis + 1:]))
                start += size
    require(not corrections.remainder(high), "moving carry in projected space")


@cache
def binary_spaces(n):
    spaces = set()
    for length in range(n + 1):
        for generators in combinations(range(1, 1 << n), length):
            space = {0}
            for g in generators:
                space |= {x ^ g for x in space}
            spaces.add(tuple(sorted(space)))
    return tuple(sorted(spaces))


def shortest_rows(space):
    basis = BinaryRows()
    coordinates = {0: 0}
    result = []
    for v in space:
        if basis.remainder(v):
            basis.add(v)
            coordinates.update({old ^ v: label | (1 << len(result)) for old, label in coordinates.items()})
            result.append(v)
    return result, coordinates


def reduce_fixed(terms):
    terms = [t for t in terms if all(t)]
    for i, axis in enumerate(zip(*terms)):
        if len(set(axis)) != 1 or len(terms) == 1:
            continue
        j, k = (i + 1) % 3, (i + 2) % 3
        if BinaryRows(t[j] for t in terms).dimension() > BinaryRows(t[k] for t in terms).dimension():
            j, k = k, j
        values = sorted({0, *(t[j] for t in terms)})
        directions, position = shortest_rows(values)
        compressed = []
        for p, v in enumerate(directions):
            word = xor_all(t[k] for t in terms if position[t[j]] >> p & 1)
            if word:
                triple = list(terms[0])
                triple[j], triple[k] = v, word
                compressed.append(tuple(triple))
        if len(compressed) < len(terms):
            return reduce_fixed(compressed)
    for i, j in combinations(range(len(terms)), 2):
        diff = tuple(x ^ y for x, y in zip(terms[i], terms[j]))
        axes = [a for a, x in enumerate(diff) if x]
        if len(axes) <= 1:
            remainder = [t for k, t in enumerate(terms) if k not in (i, j)]
            if axes:
                a = axes[0]
                remainder.append(terms[i][:a] + (diff[a],) + terms[i][a + 1:])
            return reduce_fixed(remainder)
    return terms


def fixed_model_atlas():
    counted = 0
    for spaces in product(binary_spaces(3), repeat=3):
        bases = [shortest_rows(s)[0] for s in spaces]
        d = tuple(map(len, bases))
        local = [tuple(sum(1 << j for j, row in enumerate(base) if row >> slot & 1) for base in bases)
                 for slot in range(3)]
        target = reduce_fixed(local)
        goal = xor_all(tensor_columns(d, local))
        difference = bit_sum(d, local, goal) ^ bit_sum(d, target, goal)
        correction = BinaryRows()
        for term in local:
            if all(term):
                for axis in (1, 2):
                    for j in range(d[axis]):
                        correction.add(tensor(d, term[:axis] + (1 << j,) + term[axis + 1:]))
        require(not correction.remainder(difference)
                and all(not correction.remainder(v) for v in tensor_columns(d, target)),
                "fixed-mode lift atlas")
        counted += 1
    return counted


def c7():
    patterns = tuple(c7_patterns())
    models = 0
    tested = 0
    for pattern in patterns:
        for model in phase_models(pattern):
            models += 1
            check_moving(model)
            tested += 1
    return dict(patterns=len(patterns), moving_models=models, moving_base_tests=tested,
                fixed_models=fixed_model_atlas())


def ternary_pair_lift(left, right):
    # Primal system with independent slack variables, one group for each pure sum.
    a, b, r = len(left[0]), len(right[0]), len(left)
    length = a * b
    basis_cols = [tuple(x * y for x in u for y in v) for u, v in zip(left, right)]
    derivatives = []
    for u, v in zip(left, right):
        derivatives.append([tuple(x * y for x in evec(a, i) for y in v) for i in range(a)]
                           + [tuple(x * y for x in u for y in evec(b, j)) for j in range(b)])
    shared = r * (a + b)
    constraints = []
    extras = 0
    zero = True
    for s in projective(r):
        if sum(c != 0 for c in s) < 2:
            continue
        lifted = tuple(sum(c * v for c, v in zip(s, col)) for col in zip(*basis_cols))
        matrix = tuple(u % 3 for u in lifted)
        require(any(matrix), "pair basis independent")
        start = next(i for i in range(a) if any(matrix[i * b:i * b + b]))
        y = matrix[start * b:start * b + b]
        j = next(i for i, yj in enumerate(y) if yj)
        x = tuple(matrix[i * b + j] * y[j] % 3 for i in range(a))
        pure = tuple(u * v for u in x for v in y)
        if any((u - v) % 3 for u, v in zip(lifted, pure)):
            continue
        local = basis_cols + [tuple(u * v for u in evec(a, i) for v in y) for i in range(a)]
        local += [tuple(u * v for u in x for v in evec(b, j)) for j in range(b)]
        rhs = tuple((v - u) // 3 for u, v in zip(lifted, pure))
        zero &= not TernaryRows(local).reduce(rhs)
        for pos in range(length):
            row = [0] * shared + [0] * (extras * len(local))
            row[:shared] = [s[i] * v[pos] for i, g in enumerate(derivatives) for v in g]
            row.extend(v[pos] for v in local)
            constraints.append((row, rhs[pos]))
        extras += 1
    width = shared + extras * (r + a + b)
    system = TernaryRows(v + [0] * (width - len(v)) + [target] for v, target in constraints)
    return extras, int(zero), int(bool(system.reduce(evec(width + 1, width))))


def normalized_ternary(v):
    scale = next((x % 3 for x in v if x % 3), 1)
    return tuple(x * scale % 3 for x in v)


@cache
def coordinates_in(basis):
    a = len(basis)
    return {tuple(sum(c * v for c, v in zip(s, column)) % 3 for column in zip(*basis)): s
            for s in coordinates((3,) * a)}


def canonical_left(vectors, a):
    # Enumerate coordinate systems coming from bases contained in the list.
    best = None
    for chosen in permutations(sorted(set(vectors)), a):
        trans = coordinates_in(chosen)
        if len(trans) != len(tuple(coordinates((3,) * a))):
            continue
        for signs in product((1, 2), repeat=a - 1):
            normalized = [normalized_ternary(tuple(x * y for x, y in zip(trans[v], (1, *signs))))
                          for v in vectors]
            key = tuple(sorted(v[::-1] for v in normalized))
            if best is None or key < best:
                best = key
    return best


@cache
def left_key(vectors, a):
    return canonical_left(vectors, a)


def right_representatives(b, r):
    # The signs left free by previous vectors form the connected components of their supports.
    def generate(columns, d, components):
        if len(columns) == r:
            if d == b:
                yield columns
            return
        if d < b:
            yield from generate(columns + (evec(b, d),), d + 1, components + ({d},))
        if r - len(columns) <= b - d:
            return
        for v in projective(d):
            touched = [group for group in components if any(v[i] for i in group)]
            if any(v[min(i for i in group if v[i])] == 2 for group in touched):
                continue
            joined = set().union(*touched)
            next_parts = tuple(group for group in components if group not in touched) + (joined,)
            yield from generate(columns + (v + (0,) * (b - d),), d, next_parts)
    yield from generate((), 0, ())


def pure_combinations(Y, Z):
    a, b, r = len(Y[0]), len(Z[0]), len(Y)
    pieces = tuple(tuple(y * z for y in u for z in v) for u, v in zip(Y, Z))
    columns = tuple(zip(*pieces))
    for coefficients in projective(r):
        used = [i for i, t in enumerate(coefficients) if t]
        if len(used) < 2:
            continue
        products = [tuple(sum(coefficients[i] * column[i] for i in used) % 3
                          for column in columns[j:j + b]) for j in range(0, a * b, b)]
        nonzero = [row for row in products if any(row)]
        if not nonzero:
            yield used, None
            return
        first = nonzero[0]
        j = next(j for j, t in enumerate(first) if t)
        weights = tuple(row[j] * first[j] % 3 for row in products)
        if all(x * y % 3 == v for x, row in zip(weights, products) for y, v in zip(first, row)):
            yield used, weights


def ternary_rank_five():
    a = b = 3
    r = 5
    lefts = set()
    for rest in combinations_with_replacement(projective(a), r - a):
        vectors = tuple(sorted(tuple(evec(a, i) for i in range(a)) + rest))
        if max(Counter(vectors).values()) < b:
            lefts.add(left_key(vectors, a))
    zero = adjusted = 0
    for key in sorted(lefts):
        left = tuple(v[::-1] for v in key)
        if max(Counter(left).values()) >= b:
            continue
        for right in right_representatives(b, r):
            connected = set()
            rels = 0
            edges = []
            for used, direction in pure_combinations(left, right):
                if direction is None:
                    break
                if any(direction != left[i] and left_key(
                    tuple(sorted(left[:i] + (direction,) + left[i + 1:])), a) < key
                       for i in used):
                    break
                rels += 1
                edges.append(set(used))
            else:
                if rels < 3:
                    continue
                connected.add(0)
                for _ in range(r):
                    for edge in edges:
                        if connected & edge:
                            connected |= edge
                if len(connected) == r:
                    total, trivial, consistency = ternary_pair_lift(left, right)
                    require(total == rels and consistency, "ternary rank-five primal system")
                    zero += trivial
                    adjusted += 1 - trivial
    return a, b, r, zero, adjusted



def ternary_examples():
    cases = []
    # Direct-sum and connected test inputs are generated from coordinate units.
    for a, b in ((3, 3), (3, 4), (4, 4)):
        units_a, units_b = [evec(a, i) for i in range(a)], [evec(b, i) for i in range(b)]
        diagonal = tuple(zip(units_a, units_b))
        bridge = tuple((units_a[i], units_b[(i + 1) % b]) for i in range(a))
        staircase = diagonal + bridge
        for n in (len(diagonal), len(staircase)):
            left, right = tuple(zip(*staircase[:n]))
            extras, zero, consistent = ternary_pair_lift(left, right)
            require(consistent, "independent primal system")
            cases.append((a, b, n, extras, zero, consistent))
    return cases


@cache
def linear_maps(n):
    return tuple(tuple(xor_all(columns[i] for i in support(v)) for v in range(1 << n))
                 for columns in permutations(range(1, 1 << n), n)
                 if BinaryRows(columns).dimension() == n)


def first_lists(n, a):
    for values in combinations_with_replacement(range(1, 1 << a), n):
        if BinaryRows(values).dimension() != a or a == 2 and len(set(values)) != 3:
            continue
        if any(tuple(sorted(g[x] for x in values)) < values for g in linear_maps(a)):
            continue
        multiplicities = Counter(values)
        yield tuple(sorted(values, key=lambda x: (-multiplicities[x], x)))


def paired_lists(x, b):
    n = len(x)
    row_space = BinaryRows()
    chosen = []

    def visit(rank):
        j = len(chosen)
        if j == n:
            if rank == b:
                yield tuple(chosen)
            return
        lower = chosen[-1] if j and x[j] == x[j - 1] else 1
        if b - rank == n - j:
            lower = 1 << rank
        for y in range(lower, (1 << rank) + int(rank < b)):
            residue = row_space.remainder(rectangular_bits(x[j], y, b))
            pivot = residue & -residue
            if residue:
                if row_space.dimension() == n - b:
                    continue
                row_space.pivots[pivot] = residue
            chosen.append(y)
            yield from visit(max(rank, y.bit_length()))
            chosen.pop()
            if residue:
                del row_space.pivots[pivot]
    yield from visit(0)


def relation_columns(columns, ambient):
    rows = BinaryRows(sum(1 << j for j, v in enumerate(columns) if v >> i & 1)
                      for i in range(ambient))
    kernel = []
    pivots = sorted(rows.pivots, reverse=True)
    for i in range(len(columns)):
        x = 1 << i
        if x in rows.pivots:
            continue
        for pivot in pivots:
            if (rows.pivots[pivot] & x).bit_count() % 2:
                x |= pivot
        kernel.append(x)
    transposed = tuple(sum(1 << j for j, row in enumerate(kernel) if row >> i & 1)
                       for i in range(len(columns)))
    return transposed, len(kernel)


def marks_for(vertex):
    size = len(vertex)
    restrictions = []
    for a, b in combinations(range(3), 2):
        fibers = defaultdict(list)
        for i, triple in enumerate(vertex):
            fibers[triple[a], triple[b]].append(1 << i)
        restrictions.extend(u | v for group in fibers.values() for u, v in zip(group, group[1:]))
    for size_marks in range(max(2, size - 6), 4):
        for inds in combinations(range(size), size_marks):
            mask = sum(1 << i for i in inds)
            if all((r & mask).bit_count() == 1 for r in restrictions):
                yield inds, mask


def marked_row(shape):
    n, a, b = shape
    count = 0
    for x in first_lists(n, a):
        for y in paired_lists(x, b):
            pair_columns = [rectangular_bits(f, g, b) for f, g in zip(x, y)]
            z, c = relation_columns(pair_columns, a * b)
            if 0 in z or BinaryRows(rectangular_bits(v, w, c)
                                    for v, w in zip(pair_columns, z)).dimension() != n - 1:
                continue
            vertex = tuple(zip(x, y, z))
            d = a, b, c
            cols = tensor_columns(d, vertex)
            low = xor_all(cols)
            res = xor_all(u & v for u, v in combinations(cols, 2))
            require(not low, "circuit relation")
            signs = BinaryRows(cols)
            for inds, mask in marks_for(vertex):
                high = res
                if len(inds) == 3:
                    left, mid, right = [vertex[i] for i in inds]
                    for j in range(3):
                        if left[j] ^ mid[j] == right[j]:
                            high ^= tensor(d, right[:j] + (left[j] & mid[j],) + right[j + 1:])
                if signs.remainder(high):
                    allowed = signs.clone()
                    for v in gradients(d, (term for i, term in enumerate(vertex) if not mask >> i & 1)):
                        allowed.add(v)
                    require(not allowed.remainder(high), "relative marked target")
                count += 1
    return (*shape, count)


def marked_circuits():
    dimensions = [(n, a, b) for n in range(5, 10) for a in (2, 3)
                  for b in range(a, (n + 1 - a) // 2 + 1)]
    with mp.get_context("fork").Pool(6) as pool:
        return pool.map(marked_row, dimensions)



def collect(data, group):
    if group == "universal":
        return universal()
    if group == "c7":
        return c7()
    if group == "ternary":
        return ternary_rank_five()
    if group == "marked":
        return marked_circuits()
    if group == "flips":
        return flip_atlas(data)
    if group == "square":
        return {str(n): square(n, data) for n in (4, 5)}
    with mp.get_context("fork").Pool(2) as pool:
        tasks = [pool.apply_async(function) for function in (universal, c7)]
        marked = marked_circuits()
        exact_row = ternary_rank_five()
        universal_result, order_seven = [job.get() for job in tasks]
    return dict(
        universal=universal_result, order_seven=order_seven, rank_seven=rank_seven(data),
        marked=marked, ternary_rank_five=exact_row,
        flip_components=flip_atlas(data), square_obstructions={str(n): square(n, data) for n in (4, 5)},
        minimal=minimal(), binary_endpoint=binary_endpoint(), ternary_endpoint=ternary_endpoint(),
        shapes=ternary_shapes(), plane=ternary_plane(), cube_pairs=binary_cube(),
        small_schemes=small_schemes(data), ternary_examples=ternary_examples()
    )


def main():
    sys.set_int_max_str_digits(10000)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    parser.add_argument("--group", choices=("universal", "c7", "flips", "square", "marked", "ternary"))
    args = parser.parse_args()
    try:
        own = checked(sys.argv[0], stat.S_ISREG)
        root = checked(own.parent if args.root is None else args.root, stat.S_ISDIR)
        for key in ("TMPDIR", "TEMP", "TMP"):
            if value := os.environ.get(key):
                if Path(os.path.abspath(value)).is_relative_to(root):
                    raise ValueError("temp inside bundle")
                if checked(value, stat.S_ISDIR).is_relative_to(root):
                    raise ValueError("temp inside bundle")
        deck = checked(root.joinpath("MANUSCRIPT.md"), stat.S_ISREG)
    except (ValueError, OSError):
        print("REJECT path")
        return 12
    raw_data = next(s.split("```", 1)[0] for s in deck.read_text(encoding="utf-8").split("```json\n")[1:])
    data = json.loads(raw_data, parse_float=reject_float, parse_constant=reject_float)
    print(json.dumps(collect(data, args.group), sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
