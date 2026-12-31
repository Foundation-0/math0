"""Construct exact quadratic and structured bilinear schemes in row-major order.

The packed products use independent columns, except for the three quadratic
families. For those families the two factors read the same scalar array.
Additional structured data are from Khoruzhii, Gelß and Pokutta, arXiv:2511.10786.
See sources/structured/LICENSE and the corresponding equations in that directory.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import re


def _unit(length, index, value=1):
    v = [0] * length
    v[index] = value
    return v


def _triangle(n):
    return list(combinations_with_replacement(range(n), 2))


def _full(n):
    return list(product(range(n), repeat=2))


def _edges(n):
    return list(combinations(range(n), 2))


def _square(n, symmetric):
    """Share the diagonal products and charge one or two products per triple.

    With x=Aij, y=Aik, z=Ajk and Z=Akj, (x+Z)(y+z)-Zz
    contributes yZ and xz after row corrections. In the symmetric case this
    same expression supplies xy as well. Alternating the orientation of y in
    the latter case keeps the accumulated output coefficients ternary.
    """
    out = {ij: j for j, ij in enumerate(_triangle(n))}
    src = out if symmetric else {ij: j for j, ij in enumerate(_full(n))}
    def atom(i, j):
        return _unit(len(src), src[i, j])
    def slot(i, j):
        return _unit(len(out), out[i, j])

    terms = [[atom(i, i), atom(i, i), slot(i, i)] for i in range(n)]
    diag, edge = {}, {}
    for i, j in _edges(n):
        w = slot(i, i)
        w[out[j, j]] = 1
        v = atom(i, i)
        v[src[j, j]] = 1
        diag[i, j] = w
        edge[i, j] = v
        terms.append([atom(i, j), atom(i, j) if symmetric else atom(j, i), w])
        terms.append([atom(i, j), v, slot(i, j)])
    for i, j, k in combinations(range(n), 3):
        x, y, z = src[i, j], src[i, k], src[j, k]
        back = z if symmetric else src[k, j]
        sign = -1 if symmetric and i % 2 else 1
        u, v = atom(i, j), atom(j, k)
        u[back], v[y] = 1, sign
        w = slot(i, k)
        w[out[i, j]] = sign
        edge[i, j][y] -= 1
        edge[i, j][z] -= sign
        edge[i, k][x] -= sign
        edge[i, k][back] -= sign
        if symmetric:
            w[out[j, k]] = sign
            edge[j, k][x] -= sign
            edge[j, k][y] -= 1
        else:
            terms.append([atom(j, i), atom(i, k), slot(j, k)])
        for col, coeff in enumerate(w):
            diag[j, k][col] -= coeff
        terms.append([u, v, w])
    return terms


def _gram(n):
    """Use p_i=x_i(x_i-y_i), q_i=y_i(x_i+y_i) in each column pair.

    The diagonal is p_i+q_i. For i<j compute
    (x_i-y_j)(x_i-y_i+x_j+y_j)-p_i+q_j with ternary factors throughout.
    """
    def atom(i, j):
        return _unit(n * n, i * n + j)
    pairs = _triangle(n)
    terms = []
    for col in range(0, n - 1, 2):
        for i in range(n):
            v, w = atom(i, col), atom(i, col)
            v[i * n + col + 1], w[i * n + col + 1] = -1, 1
            terms.append([atom(i, col), v, [int(a == i) * (1 if a == b else -1)
                                            for a, b in pairs]])
            terms.append([atom(i, col + 1), w, [int(b == i) for _, b in pairs]])
        for t, (i, j) in enumerate(pairs):
            if i == j:
                continue
            u, v = atom(i, col), atom(i, col)
            u[j * n + col + 1] = v[i * n + col + 1] = -1
            v[j * n + col] = v[j * n + col + 1] = 1
            terms.append([u, v, _unit(len(pairs), t)])
    if n % 2:
        for t, (i, j) in enumerate(pairs):
            terms.append([atom(i, n - 1), atom(j, n - 1), _unit(len(pairs), t)])
    return terms


def _complex():
    return [[[1, 0], [1, 0], [1, -1]], [[0, 1], [0, 1], [-1, -1]],
            [[1, 1], [1, 1], [0, 1]]]


def _quaternion():
    """Howell and Lafon. See also arXiv:2101.01025, Algorithm 41."""
    h = Fraction(1, 2)
    return [
        [[1, 1, 0, 0], [1, 1, 0, 0], [0, 1, 0, 0]],
        [[0, 0, -1, 1], [0, 0, 1, -1], [1, 0, 0, 0]],
        [[-1, 1, 0, 0], [0, 0, 1, 1], [0, 0, -1, 0]],
        [[0, 0, 1, 1], [-1, 1, 0, 0], [0, 0, 0, -1]],
        [[0, 1, 0, 1], [0, 1, 1, 0], [-h, -h, h, h]],
        [[0, 1, 0, -1], [0, 1, -1, 0], [-h, -h, -h, -h]],
        [[1, 0, 1, 0], [1, 0, 0, -1], [h, -h, h, -h]],
        [[1, 0, -1, 0], [1, 0, 0, 1], [h, -h, -h, h]],
    ]


def _tensor_product(matrix, scalar):
    return [[[a * b if a and b else 0 for a in u for b in v] for u, v in zip(left, right)]
            for left in matrix for right in scalar]


def _read(label, n):
    """Read a pinned table of linear forms. All indices there are one-based."""
    data = Path(__file__).resolve().parent / 'sources' / 'structured'
    file, = data.glob(f'{label}-{n}{n}{n}-*.txt')
    groups = {'u': _triangle(n), 'k': _edges(n), 'g': _full(n)}
    left, right = [len(groups[ch]) for ch in label]
    out = len(groups['u' if label == 'uu' else 'g'])
    def coefficients(row, length, symbol):
        v = [0] * length
        token = r'([+-]?)([0-9]+(?:/[0-9]+)?)?' + symbol + r'([0-9]+)'
        for sign, value, index in re.findall(token, row.replace(' ', '')):
            x = Fraction(value or '1') * (-1 if sign == '-' else 1)
            v[int(index) - 1] += int(x) if x.denominator == 1 else x
        return v

    terms = []
    for line in file.read_text(encoding='utf8').splitlines():
        if not line.strip():
            continue
        key, row = line.split('=')
        if key.startswith('m'):
            terms.append([coefficients(row, left, 'a'), coefficients(row, right, 'b'), [0] * out])
        elif key.startswith('c'):
            for term, x in zip(terms, coefficients(row, len(terms), 'm')):
                term[2][int(key[1:]) - 1] = x
    return terms


def _embed(terms, coords, destinations):
    """Scatter each factor from a small subproblem to ambient coordinates."""
    indices = [[big.index(pair) for pair in small] for small, big in zip(coords, destinations)]
    def scatter(v, ids, total):
        result = [0] * total
        for x, idx in zip(v, ids):
            result[idx] = x
        return result
    return [[scatter(v, ids, len(big)) for v, ids, big in zip(term, indices, destinations)]
            for term in terms]


def _tri(n, mm):
    tri = _triangle(n)
    def cell(i, j):
        return _unit(len(tri), tri.index((i, j)))
    if n == 5:
        return _optimized('uu', 5)
    if n == 6:
        # The upper-right 3 by 3 block has four middle coordinates
        # k=1..4 plus two fringe outer products. Transpose and reverse the
        # second input's column order to align the two structural zeros
        # with duplicated factors V[2,0] and W[2,3] of the 334 scheme.
        inner = []
        for u, v, w in mm['334']:
            a, b, c = [[0] * len(tri) for _ in range(3)]
            for i in range(3):
                for offset in range(4):
                    k = offset + 1
                    if i <= k:
                        a[tri.index((i, k))] = v[4*i + offset]
                    if k <= 5 - i:
                        b[tri.index((k, 5-i))] = w[4*i + offset]
                for j in range(3):
                    c[tri.index((i, 5-j))] = u[3*j + i]
            if any(a) and any(b):
                inner.append([a, b, c])
        for i, k, j in combinations_with_replacement(range(n), 3):
            if not (i < 3 <= j and 1 <= k <= 4):
                inner.append([cell(i, k), cell(k, j), cell(i, j)])
        return _optimized("uu", 6, inner)
    if n == 4:
        axes = [[(i, j) for i in range(a, a + 2) for j in range(b, b + 2)]
                for a, b in [(0, 1), (1, 2), (0, 2)]]
        terms = _embed(mm[2], axes, [tri] * 3)
    else:
        terms = []
    for i, k, j in combinations_with_replacement(range(n), 3):
        if n == 4 and i < 2 and k in (1, 2) and j >= 2:
            continue
        terms.append([cell(i, k), cell(k, j), cell(i, j)])
    return terms


def _skew(n):
    if n in (4, 5):
        return _optimized('kk', n)
    edges = _edges(n)
    terms = []
    if n == 6:
        terms = _embed(_skew(5), [_edges(5), _edges(5), _full(5)], [edges, edges, _full(n)])
    for a, x in enumerate(edges):
        for b, y in enumerate(edges):
            if n == 6 and 5 not in x + y:
                continue
            w = [0] * (n * n)
            for k in x:
                if k in y:
                    i, j = x[1 - x.index(k)], y[1 - y.index(k)]
                    w[i * n + j] = 1 if (i < k) == (k < j) else -1
            if any(w):
                terms.append([_unit(len(edges), a), _unit(len(edges), b), w])
    return terms


def _causal(n, mm):
    """Permute the modes of upper-triangular times general."""
    full = _full(n)
    lower = [(i, j) for i, j in full if i >= j]
    if n == 2:
        return [[_unit(n*n, i*n+k), _unit(n*n, j*n+k), _unit(len(lower), t)]
                for t, (i, j) in enumerate(lower) for k in range(n)]
    if n < 6:
        reorder = [_triangle(n).index((j, i)) for i, j in lower]
        return [[v, w, [u[s] for s in reorder]] for u, v, w in _optimized('ug', n)]

    diag = _causal(3, mm)
    out = [full, full, lower]
    result = []
    for d, c in product((0, 3), repeat=2):
        inputs = [(i + d, j + c) for i, j in _full(3)]
        outputs = [(i + d, j + d) for i, j in _full(3) if i >= j]
        result.extend(_embed(diag, [inputs, inputs, outputs], out))
    # For the lower-left 3 by 3 block permute <3,3,6> to <3,6,3>.
    result.extend(_embed([[v, w, u] for u, v, w in mm['336']],
                         [[(i + 3, k) for i in range(3) for k in range(6)],
                          [(j, k) for j in range(3) for k in range(6)],
                          [(i + 3, j) for j in range(3) for i in range(3)]], out))
    return result


def _change(terms, label, n, axis, i, j, sign):
    """Apply an elementary change of basis on one contracted index.

    For the skew product take G=I+sign E_ij, replace the inputs by
    G A G^t and G^-t B G^-1, then conjugate each output by G^-1.
    """
    entries = {'u': _triangle(n), 'g': _full(n), 'k': _edges(n)}
    spaces = [entries[q] for q in label + ('u' if label == 'uu' else 'g')]

    def add(mode, source, destination, scale, column=False):
        coords = spaces[mode]
        def lookup(p, q):
            if column:
                p, q = q, p
            if label == 'kk' and mode < 2 and p > q:
                return (q, p), -1
            return (p, q), 1
        for k in range(n):
            a, s = lookup(source, k)
            b, t = lookup(destination, k)
            if a in coords and b in coords:
                x, y = coords.index(a), coords.index(b)
                for term in terms:
                    term[mode][y] += scale * s * t * term[mode][x]

    if label == 'kk':
        add(0, i, j, sign)
        add(1, j, i, -sign)
        add(2, j, i, -sign)
        add(2, i, j, sign, True)
    elif axis == 0:
        add(0, i, j, sign)
        add(2, j, i, -sign)
    elif axis == 1:
        add(0, j, i, sign, True)
        add(1, i, j, -sign)
    else:
        add(1, j, i, sign, True)
        add(2, i, j, -sign, True)


def _optimized(label, n, terms=None):
    """Replay local sparsification moves on a structured decomposition."""
    if terms is None:
        terms = _read(label, n)
    path = Path(__file__).with_name('structured_moves.json')
    moves = json.loads(path.read_text(encoding='utf8'))[label + str(n)]
    for move in moves['basis']:
        _change(terms, label, n, *move)
    for axis, first, second, c, d in moves['flips']:
        a, b = terms[first], terms[second]
        if any(c*x + d*y for x, y in zip(a[axis], b[axis])):
            raise ValueError('incompatible common factors in structured flip')
        p, q = (axis+1) % 3, (axis+2) % 3
        a[p] = [x+c*y for x, y in zip(a[p], b[p])]
        b[q] = [y+d*x for x, y in zip(a[q], b[q])]
    if label == 'kk' and n == 4:
        for u, _, w in terms:
            if max(map(abs, w)) > 1 and max(map(abs, u)) <= Fraction(1, 2):
                u[:] = [int(2*x) for x in u]
                w[:] = [Fraction(x, 2) if x % 2 else x // 2 for x in w]
    return terms


def generate(mm):
    """Yield name, target, order and complete dense factor triples."""
    for n in range(2, 7):
        yield f'sym2{n}', 'sym2', n, _square(n, True)
        yield f'square{n}', 'square', n, _square(n, False)
        yield f'gram{n}', 'gram', n, _gram(n)
        yield f'tri{n}', 'tri', n, _tri(n, mm)
        yield f'skew{n}', 'skew', n, _skew(n)
        yield f'causal{n}', 'causal', n, _causal(n, mm)
        if n <= 4:
            yield f'complex{n}', 'complex', n, _tensor_product(mm[n], _complex())
            yield f'quaternion{n}', 'quaternion', n, _tensor_product(mm[n], _quaternion())
