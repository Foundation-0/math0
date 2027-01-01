"""Independent symmetric-power checks modulo 1000003."""
from itertools import combinations_with_replacement, combinations
from math import comb
from hashlib import shake_256

FIELD = 1000003


def vectors(label, count, width):
    data = shake_256(str(label).encode()).digest(4*count*width)
    numbers = iter(int.from_bytes(data[i:i+4], 'big') % FIELD
                   for i in range(0, len(data), 4))
    return [[next(numbers) for _ in range(width)] for _ in range(count)]


def reduce_space(generators):
    # Store only the tail beginning with the first nonzero coordinate.
    base = {}
    for vector in generators:
        for i in range(len(vector)):
            if vector[i] == 0:
                continue
            if i not in base:
                inv = pow(vector[i], FIELD-2, FIELD)
                base[i] = [v*inv % FIELD for v in vector[i:]]
                break
            scale = vector[i]
            vector[i:] = [(a-scale*b) % FIELD for a, b in zip(vector[i:], base[i])]
    return base


def gale(dim, sizes, nullity, maximum):
    # Place the last d+1 vertices at the affine basis. Each earlier
    # point supplies its own affine dependence via barycentric coordinates.
    r = sum(sizes)-dim-1
    coords = vectors(sizes, r, dim)
    rows = [[int(i == j) for j in range(r)] for i in range(r)]
    rows.extend([(-x) % FIELD for x in axis] for axis in zip(*coords))
    rows.append([(sum(pt)-1) % FIELD for pt in coords])
    if any(sum(col) % FIELD for col in zip(*rows)):
        raise RuntimeError("Gale columns do not sum to zero")
    pairs = list(combinations_with_replacement(range(r), 2))
    equations = []
    start = 0
    for size in sizes:
        for u, v in combinations(rows[start:start+size], 2):
            equations.append([(u[i]*v[j]+u[j]*v[i]) % FIELD for i, j in pairs])
        start += size
    # Diagonal coordinates represent half the corresponding matrix entry.
    basis = reduce_space(equations)
    if len(pairs)-len(basis) != nullity:
        raise ValueError((sizes, dim, "Gale nullity"))
    ranks = []
    for entries in vectors((dim, sizes), 3, len(pairs)):
        for i in sorted(basis, reverse=True):
            entries[i] = -sum(a*b for a, b in zip(basis[i][1:], entries[i+1:])) % FIELD
        form = [[0]*r for _ in range(r)]
        for (i, j), value in zip(pairs, entries):
            form[i][j] = form[j][i] = (2*value if i == j else value) % FIELD
        ranks.append(len(reduce_space(form)))
    if max(ranks) != maximum:
        raise ValueError((sizes, dim, ranks, maximum))
    print("Gale", sizes, dim, nullity, ranks)


def product(factors):
    # Multiply three linear forms, collecting like monomials.
    terms = {(): 1}
    for linear in factors:
        result = {}
        for monomial, coeff in terms.items():
            for index, value in enumerate(linear):
                key = tuple(sorted((*monomial, index)))
                result[key] = result.get(key, 0)+value*coeff
        terms = result
    return [terms[k] % FIELD for k in sorted(terms)]


def cubic(m, sizes):
    generators = []
    for i, size in enumerate(sizes):
        space = vectors((m, sizes, i), size, m)
        generators.extend(product(triple)
                          for triple in combinations_with_replacement(space, 3))
    span = len(reduce_space(generators))
    ambient = comb(m+2, 3)
    relations = len(generators)-span
    terms = {}
    for length in range(1, 5):
        for indices in combinations(range(4), length):
            h = max(0, m-sum(m-sizes[i] for i in indices))
            terms[indices] = comb(h+2, 3)
    predicted = sum((-1)**(len(key)+1)*v for key, v in terms.items())
    if ambient-span != ambient-predicted:
        raise ValueError((m, sizes, "vanishing cubics", ambient-span, ambient-predicted))
    pair = {k: v for k, v in terms.items() if len(k) == 2}
    stars = [sum(v for k, v in pair.items() if i in k) for i in range(4)]
    faces = [sum(pair[k] for k in combinations(face, 2))-terms[face]
             for face in combinations(range(4), 3)]
    exceeds = relations > max(0, len(generators)-ambient, *stars, *faces)
    a, b, c, e = sizes
    if exceeds != (a < m and sum(sizes) <= 3*m-3 and a+e > m and b+c > m):
        raise ValueError((m, sizes, "strict excess"))
    return exceeds


if __name__ == "__main__":
    gale(3, (5, 5), 1, 2)
    gale(4, (5, 5, 1), 1, 2)
    gale(5, (5, 5, 1, 1), 1, 2)
    gale(7, (9, 6, 3), 1, 2)
    gale(13, (10, 10, 10), 1, 4)
    gale(13, (12, 9, 6, 2), 2, 4)
    gale(15, (16, 12, 9), 10, 8)
    gale(19, (16, 12, 9, 5), 21, 22)
    gale(20, (16, 12, 9, 5), 0, 0)
    gale(20, (21, 18, 12), 42, 18)
    outcomes = [cubic(m, sizes) for m in range(1, 7)
                for sizes in combinations_with_replacement(range(m, 0, -1), 4)]
    print("PASS", len(outcomes), "cubic tests,", sum(outcomes), "strict excesses")
