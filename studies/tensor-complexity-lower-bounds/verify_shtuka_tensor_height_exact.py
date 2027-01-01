#!/usr/bin/env python3
"""Exact finite flags, specialization, and constrained integral CP rank.

Run with no arguments to verify the checked-in file, including negative tests.
Use --write to regenerate it deterministically. Basis lists contain columns.
Sparse minor matrices use [row,column,value] records.
"""
import json
import sys
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from pathlib import Path

DEST = Path(__file__).resolve().parent / "certificates" / "shtuka_height.json"


class Invalid(ValueError):
    pass


def check(condition, message):
    if not condition:
        raise Invalid(message)


def basis(n, i):
    return [int(j == i) for j in range(n)]


def lin(columns, coeff):
    return [sum(a * b for a, b in zip(row, coeff, strict=True)) for row in zip(*columns, strict=True)]


def scaled(k, v):
    return [k * x for x in v]


def power(columns, k):
    """Columns of a Kronecker power in lexicographic order."""
    return [[prod(entry) for entry in product(*factors)]
            for factors in product(columns, repeat=k)]


def rank(cols, p=0):
    pivots = {}
    for v in cols:
        y = [x % p if p else Q(x) for x in v]
        for i in sorted(pivots):
            if y[i]:
                y = [(a - y[i] * b) % p if p else a - y[i] * b
                     for a, b in zip(y, pivots[i], strict=True)]
        i = next((j for j, x in enumerate(y) if x), None)
        if i is not None:
            pivots[i] = ([a * pow(y[i], -1, p) % p for a in y] if p
                         else [a / y[i] for a in y])
    return len(pivots)


def det(a):
    """Fraction-free Gaussian elimination over Z."""
    a = [list(row) for row in a]
    n = len(a)
    denom = sign = 1
    for i in range(n - 1):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                x, rem = divmod(a[r][c] * a[i][i] - a[r][i] * a[i][c], denom)
                check(rem == 0, "non-integral Bareiss step")
                a[r][c] = x
        denom = a[i][i]
    return sign * a[-1][-1]


def unit_rows(cols):
    """A unit minor proves saturation. This data family admits one."""
    rows = []
    indices = []
    for i, row in enumerate(zip(*cols, strict=True)):
        if rank(rows + [row]) > len(rows):
            rows.append(row)
            indices.append(i)
            if len(rows) == len(cols):
                break
    check(len(rows) == len(cols) and abs(det(rows)) == 1, "saturation certificate")
    return indices


def profile(flag):
    check(sum(w for w, _ in flag) == 1, "flag normalization")
    height = Q(0)
    previous = None
    records = []
    for w, cols in flag:
        check(w > 0 and len(cols) > 0, "empty step")
        if previous is not None:
            check(rank(previous + cols) == len(previous), "non-nested flag")
        previous = cols
        gram = [[sum(a * b for a, b in zip(v, z, strict=True)) for v in cols] for z in cols]
        volume_sq = det(gram)
        check(volume_sq > 0, "Gram volume")
        exponent = (volume_sq - 1).bit_length()
        check(2 ** exponent == volume_sq, "test family has dyadic squared volumes")
        height += w * Q(exponent, 2)
        records.append(dict(width=str(w), gram_det=volume_sq, unit_rows=unit_rows(cols),
                            columns=cols))
    return height, records


def diagonalize(cols):
    """Integral row and column swaps and Euclidean operations, recording V.

    Produce U B V diagonal without imposing a divisibility order. Only the
    diagonal entries and V are needed for the common lifts.
    """
    a = [v[:] for v in cols]
    n, m = len(a[0]), len(a)
    v = [basis(m, i) for i in range(m)]

    def swap_rows(i, j):
        for col in a:
            col[i], col[j] = col[j], col[i]

    def swap_cols(i, j):
        for mat in (a, v):
            mat[i], mat[j] = mat[j], mat[i]

    for k in range(min(n, m)):
        pivot = next(((i, j) for j in range(k, m) for i in range(k, n) if a[j][i]), None)
        if pivot is None:
            break
        swap_rows(k, pivot[0])
        swap_cols(k, pivot[1])
        while True:
            i = next((i for i in range(k + 1, n) if a[k][i]), None)
            if i is not None:
                q = a[k][i] // a[k][k]
                for col in a:
                    col[i] -= q * col[k]
                if a[k][i]:
                    swap_rows(k, i)
                continue
            j = next((j for j in range(k + 1, m) if a[j][k]), None)
            if j is None:
                break
            q = a[j][k] // a[k][k]
            for mat in (a, v):
                mat[j] = [x - q * y for x, y in zip(mat[j], mat[k], strict=True)]
            if a[j][k]:
                swap_cols(k, j)
    check(all(x == 0 for j, col in enumerate(a) for i, x in enumerate(col) if i != j),
          "diagonalization")
    check(abs(det(v)) == 1, "kernel coordinates must be unimodular")
    return [abs(a[j][j]) if j < n else 0 for j in range(m)], v


def sparse(rows):
    return [[i, j, x] for i, row in enumerate(rows) for j, x in enumerate(row) if x]


def local_minor(outputs, p):
    """The selected columns are the diagonal input pairs (i,i)."""
    rows, indices = [], []
    for i, row in enumerate(zip(*outputs, strict=True)):
        if rank(rows + [row], p) > len(rows):
            rows.append(list(row))
            indices.append(i)
            if len(rows) == len(outputs):
                break
    n = len(outputs)
    check(len(rows) == n and det(rows) % p, "local output rank")
    a = [row + basis(n, i) for i, row in enumerate(rows)]
    for k in range(n):
        i = next(i for i in range(k, n) if a[i][k] % p)
        a[k], a[i] = a[i], a[k]
        factor = pow(a[k][k], -1, p)
        a[k] = [(x * factor) % p for x in a[k]]
        for j in range(n):
            if j != k:
                a[j] = [(x - a[j][k] * y) % p for x, y in zip(a[j], a[k], strict=True)]
    inv = [row[n:] for row in a]
    check(all(sum(rows[i][k] * inv[k][j] for k in range(n)) % p == int(i == j)
              for i in range(n) for j in range(n)), "M N = I")
    return dict(prime=p, rows=indices, order=n, matrix=sparse(rows), inverse=sparse(inv),
                det=det(rows) % p)


def analyze(outputs, atoms, xflag, yflag, depths):
    """Check reconstruction and recompute the bound from independent inputs."""
    check(all(2 <= p and not any(p % j == 0 for j in range(2, isqrt(p) + 1)) and a > 0
              for p, a in depths.items()), "bad place")
    xh, xs = profile(xflag)
    yh, ys = profile(yflag)
    h = xh + yh
    d = len(outputs)
    n = len(outputs[0])
    rebuilt = [[0] * n for _ in outputs]
    for j, c in atoms:
        check(0 <= j < d and len(c) == n and any(c), "invalid atom")
        rebuilt[j] = [x + y for x, y in zip(rebuilt[j], c, strict=True)]
    check(rebuilt == outputs, "integral CP reconstruction")
    minors = [local_minor(outputs, p) for p in depths]
    costs = [Q(0) for _ in atoms]
    demand = defect = Q(0)
    pairs = []
    for i, (u, x) in enumerate(xflag):
        for j, (w, y) in enumerate(yflag):
            b = x + [scaled(-1, v) for v in y]
            diag, v = diagonalize(b)
            g = len(b) - rank(b)
            check(g == diag.count(0), "generic intersection")
            index = prod(t for t in diag if t)
            check(index**2 <= xs[i]['gram_det'] * ys[j]['gram_det'], "covolume inequality")
            events = []
            factor = 1
            for p, depth in depths.items():
                for a in range(1, depth + 1):
                    modulus = p**a
                    lifts = []
                    for s, z in zip(diag, v, strict=True):
                        if s % modulus == 0:
                            check(all(t % modulus == 0 for t in lin(b, z)), "false common lift")
                            lifts.append(lin(x, z[:len(x)]))
                    local = rank(lifts, p)
                    check(local == len(lifts) and local >= g, "lost dimension of common lifts")
                    if a == 1:
                        check(local == len(b) - rank(b, p), "ordinary mod-p meet")
                    delta = local - g
                    factor *= p**delta
                    bad = [l for l, (_, c) in enumerate(atoms) if rank(lifts + [c], p) > local]
                    for l in bad:
                        costs[l] += u * w
                    check(max(d - g, 0) <= delta + len(bad), "local rank charge")
                    demand += u * w * max(d - g, 0)
                    defect += u * w * delta
                    events.append([p, a, local, bad])
            check(index % factor == 0, "valuation budget")
            pairs.append(dict(x=i, y=j, generic=g, diagonal=diag, index=index, events=events))
    r = len(atoms)
    check(defect <= h, "weighted Liouville bound")
    check(max(costs) <= 1, "per-term exception mass")
    check(demand <= defect + sum(costs) <= h + r, "height-rank bound")
    check(demand == defect + r, "exact constrained length should be attained")
    check(h.denominator == 1, "integral combined height in this table")
    m, s, big_u = 3, 1, max(1, (3 * int(h))**2)
    check((m * h)**2 <= s**2 * big_u, "height cap")
    check((m * max(demand - r, 0))**2 <= s**2 * big_u, "squared obstruction")
    if defect == h:
        check((m * max(demand - (r - 1), 0))**2 > s**2 * big_u, "one-short boundary")
    return dict(outputs=outputs, atoms=atoms, minors=minors, xflag=xs, yflag=ys, pairs=pairs,
                H=str(h), D=str(demand), total_excess=str(defect), costs=[str(c) for c in costs],
                restricted_rank=r, ordinary_rank=d, m=m, s=s, U=big_u, b=1)


def partition_unity(primes):
    """Integers summing to 1, each supported at exactly one listed residue field."""
    modulus = prod(primes)
    nums = [(modulus // p) * pow(modulus // p, -1, p) for p in primes]
    nums[0] -= ((sum(nums) - 1) // modulus) * modulus
    check(sum(nums) == 1 and all(x % p == int(i == j) for i, x in enumerate(nums)
                                  for j, p in enumerate(primes)), "CRT partition")
    return nums


def example(d, h, q, k=1, nested=False):
    """d diagonal coordinates, h tilted lattice directions, q odd places."""
    odd = [3, 5, 7, 11][:q]
    places = {p: 1 for p in [2] + odd}
    e = [basis(2 * d, i) for i in range(d)]
    f = [basis(2 * d, d + i) for i in range(d)]
    targets = [lin([a, b], [1, 1]) for a, b in zip(e, f, strict=True)]
    x = [lin([e[i], f[i]], [int(i < h), -1]) for i in range(d)]
    y = [lin([e[i], f[i]], [1, int(i < h)]) for i in range(d)]
    if nested:
        check((d, h, k) == (3, 1, 1), "nested flag family")
        widths = [Q(1, 2), Q(1, 3), Q(1, 6)]
        xf = [(w, x[:d-i]) for i, w in enumerate(widths)]
        yf = [(w, y[:d-i]) for i, w in enumerate(widths)]
    else:
        xf, yf = [(Q(1), power(x, k))], [(Q(1), power(y, k))]
    outputs = power(targets, k)
    atoms = []
    for j, idx in enumerate(product(range(d), repeat=k)):
        primes = odd if max(idx) < h else list(places)
        atoms.extend([[j, scaled(z, outputs[j])] for z in partition_unity(primes)])
    return outputs, atoms, xf, yf, places


def deep_example():
    z, e = [1, 1, 1, 1, 0], [0, 0, 0, 0, 1]
    x = [z, e]
    y = [lin([basis(5, j), basis(5, 3)], [1, -1]) for j in range(3)] + [e]
    outputs = [lin([z, e], [a, 1]) for a in (56, 15)]
    atoms = [[0, lin([z, e], [35, 1])], [0, scaled(21, z)], [1, outputs[1][:]]]
    return outputs, atoms, [(Q(1), x)], [(Q(1), y)], {2: 2, 3: 1, 5: 1, 7: 1}


def gaussian(weights):
    """Exact common-chart covariance coefficients in units of t*rank(M)*log(ell)."""
    d = len(weights)
    check(sum(weights) == 1 and min(weights) >= 0, "chart mass")
    v = [d * q for q in weights]
    rho = sum(v)
    energy = sum(a**2 for a in v)
    defect = sum((a - 1)**2 for a in v)
    active = sum(x != 0 for x in v)
    check(rho == d and energy == d + defect, "spread rank and opposite equation")
    check(active * energy >= d**2, "support rank lower bound")
    check((active * energy == d**2) == (len({a for a in v if a}) == 1), "sharp energy case")
    rows = [i for i, a in enumerate(v) if a]
    diagonal = [v[i] for i in rows]
    inverse = [Q(1, 1) / a for a in diagonal]
    check(all(a * b == 1 for a, b in zip(diagonal, inverse, strict=True)), "chart inverse")
    return dict(weights=list(map(str, weights)), rank_coefficient=str(rho), energy=str(energy),
                defect=str(defect), active_rank=active, sharp=active * energy == d**2,
                rows=rows, diagonal=list(map(str, diagonal)), inverse=list(map(str, inverse)),
                det=str(prod(diagonal)))


def image_length(rows, p, n):
    """log_p size of the image over Z/(p^n), by integral diagonalization."""
    diag, _ = diagonalize([list(v) for v in zip(*rows, strict=True)])
    return sum(sum(t % p**j != 0 for j in range(1, n + 1)) for t in diag)


def covector(p, n, t, exponents, copies, boundary):
    """Finite down-map rank comparison with a perturbed covector frame."""
    check(0 <= t <= n and min(exponents) >= 0, 'depth')
    d = len(exponents)
    size = d * copies
    # W is the image of the diagonal generator. At the boundary W meets the
    # down-map kernel in precisely the common kernel of the frame on it.
    def scale(e):
        return n - e if boundary and e < n - t else 0
    w = [scaled(p**scale(exponents[j // copies]), basis(size, j)) for j in range(size)]
    down = [scaled(p**(n-t), z) for z in w]
    phi = []
    for j in range(d):
        rows = []
        for u in range(copies):
            nxt = (j + 1) % d
            rows.append(lin([w[j * copies + u], w[nxt * copies + u]],
                            [p**exponents[j], p**(1 + exponents[nxt])]))
        phi.append(rows)
    rho = image_length(w, p, n)
    base = image_length(down, p, n)
    increments = [image_length(down + rows, p, n) - base for rows in phi]
    common = copies * sum(min(e, n - t) for e in exponents)
    joint = image_length(down + sum(phi, []), p, n)
    check(min(increments) >= 0 and rho - joint <= common, 'joint kernel')
    check(rho - base <= common + sum(increments), 'covector lower bound')
    if boundary:
        check(sum(increments) == 0 and rho == base + common, 'sharp covector boundary')
    if (p**n)**size <= 4096:
        for mat in [w, down, down + sum(phi, [])] + [down + rows for rows in phi]:
            vals = {tuple(sum(a*b for a, b in zip(row, z, strict=True)) % p**n for row in mat)
                    for z in product(range(p**n), repeat=size)}
            check(len(vals) == p**image_length(mat, p, n), 'finite cardinality replay')
    return dict(p=p, n=n, t=t, exponents=exponents, copies=copies, boundary=boundary,
                rho_id=rho, rho_down=base, rho_joint=joint, increments=increments,
                kernel_allowance=common)


def produce():
    cases = {}
    for d, q in ((1, 1), (2, 2), (3, 3), (4, 4)):
        for h in range(d + 1):
            for k in ([1, 2, 3] if d == 2 else [1, 2] if d == 3 else [1]):
                key = f'd{d}_h{h}_q{q}_power{k}'
                case = analyze(*example(d, h, q, k))
                check(case['restricted_rank'] == (q + 1) * d**k - h**k, "rank formula")
                check(Q(case['H']) == k * h * d**(k-1), "Gram tensor formula")
                check(Q(case['total_excess']) == h**k, "tensor meet formula")
                cases[key] = case
    cases['three_steps'] = analyze(*example(3, 1, 3, nested=True))
    cases['common_lift'] = analyze(*deep_example())
    charts = [gaussian([Q(1, a)] * a + [Q(0)] * (d - a)) for d in (2, 3, 4, 6)
              for a in range(1, d + 1)]
    charts.append(gaussian([Q(1, 2), Q(1, 3), Q(1, 6)]))
    frames = [covector(p, n, t, exponents, copies, b)
              for p, n, t, exponents, copies in [(2, 4, 2, [1, 2], 1), (3, 3, 1, [0, 2], 1),
                                               (2, 7, 4, [1, 3, 0], 2), (5, 8, 5, [2, 1, 4], 2)]
              for b in (False, True)]
    return dict(format="tensor_flags.1", cases=cases, gaussian=charts, frames=frames)


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False)


def verify(data, expected):
    # Check the supplied matrices before the complete deterministic replay.
    for chart in data['gaussian']:
        a = [Q(x) for x in chart['diagonal']]
        b = [Q(x) for x in chart['inverse']]
        check(len(a) == len(b) == chart['active_rank'] and prod(a) == Q(chart['det'])
              and all(x*y == 1 for x, y in zip(a, b, strict=True)), 'chart minor')
    for case in data['cases'].values():
        for rec in case['minors']:
            n, p = rec['order'], rec['prime']
            check(0 < n == len(case['outputs']) == len(rec['rows']) and p > 1, 'minor shape')
            mat = [[col[i] for col in case['outputs']] for i in rec['rows']]
            check(sparse(mat) == rec['matrix'] and det(mat) % p == rec['det'] != 0,
                  'minor mismatch')
            inv = [[0] * n for _ in mat]
            for i, j, x in rec['inverse']:
                check(0 <= i < n and 0 <= j < n and 0 < x < p and not inv[i][j],
                      'invalid inverse entry')
                inv[i][j] = x
            check(all(sum(mat[i][k] * inv[k][j] for k in range(n)) % p == int(i == j)
                      for i in range(n) for j in range(n)), 'supplied inverse failed')
    # Canonical arithmetic replay also rejects bool/int substitutions and untested extra keys.
    check(encode(data) == encode(expected), "certificate differs from arithmetic replay")


def mutations(expected):
    count = 0
    key = 'common_lift'
    for path in [
        ('cases', key, 'atoms', 0, 1, 0), ('cases', key, 'outputs', 0, 0),
        ('cases', key, 'xflag', 0, 'gram_det'), ('cases', key, 'yflag', 0, 'columns', 0, 0),
        ('cases', key, 'pairs', 0, 'index'), ('cases', key, 'pairs', 0, 'events', 1, 2),
        ('cases', key, 'minors', 0, 'inverse', 0, 2), ('cases', key, 'minors', 1, 'det'),
        ('cases', key, 'restricted_rank'), ('cases', key, 'U'), ('cases', key, 'b'),
        ('cases', 'three_steps', 'xflag', 0, 'width'), ('gaussian', 1, 'energy'),
        ('gaussian', 1, 'active_rank'), ('gaussian', 1, 'inverse', 0), ('frames', 2, 'rho_down'),
        ('frames', 3, 'kernel_allowance'), ('cases', key, 'minors', 0, 'matrix', 0, 2)
    ]:
        fake = deepcopy(expected)
        node = fake
        for part in path[:-1]:
            node = node[part]
        old = node[path[-1]]
        node[path[-1]] = old + 1 if type(old) is int else '99'
        try:
            verify(fake, expected)
        except Invalid:
            count += 1
        else:
            raise Invalid(f'mutation accepted at {path}')
    # Exercise arithmetic gates independently. A mathematically exact shorter
    # decomposition violates the per-atom budget.
    for fault, message in [('atom', 'integral CP reconstruction'),
                           ('short', 'per-term exception mass'),
                           ('composite', 'bad place'), ('volume', 'test family')]:
        out, atoms, xf, yf, depths = deep_example()
        if fault == 'atom':
            atoms[0][1][0] += 1
        if fault == 'short':
            atoms = [[0, out[0]], [1, out[1]]]
        if fault == 'composite':
            depths[9] = 1
        if fault == 'volume':
            yf[0][1][0][3] = -2
        try:
            analyze(out, atoms, xf, yf, depths)
        except Invalid as error:
            check(message in str(error), f'wrong failure for {fault}')
            count += 1
        else:
            raise Invalid(f'accepted arithmetic fault {fault}')
    return count


def main():
    check(sys.argv[1:] in ([], ['--write']), 'expected no arguments or --write')
    expected = produce()
    if sys.argv[1:]:
        DEST.parent.mkdir(exist_ok=True)
        DEST.write_text(encode(expected) + '\n', encoding='utf-8')
    raw = DEST.read_text(encoding='utf-8')
    data = json.loads(raw, parse_float=lambda _: None, parse_constant=lambda _: None)
    verify(data, expected)
    check(raw == encode(data) + '\n', 'noncanonical or duplicate JSON key')
    nmut = mutations(expected)
    nminor = sum(len(c['minors']) for c in data['cases'].values())
    print(f"PASS Shtuka finite model: {len(data['cases'])} exact constrained ranks, "
          f"{nminor} invertible output minors, {len(data['gaussian'])} common charts, "
          f"{len(data['frames'])} covector frames, {nmut} negative tests")


if __name__ == '__main__':
    main()
