"""Small experiment with exact LLL and upper-half primes forbidden."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, lcm


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def orthogonalize(basis):
    stars, sizes, mu = [], [], []
    for row in basis:
        coeff = [dot(row, s) / h for s, h in zip(stars, sizes)]
        v = [Q(x) - sum(c*s[j] for c, s in zip(coeff, stars))
             for j, x in enumerate(row)]
        sizes.append(dot(v, v))
        if sizes[-1] <= 0:
            raise ValueError('basis dependence')
        stars.append(v)
        mu.append(coeff)
    return mu, sizes


def reduce_basis(basis):
    mu, lengths = orthogonalize(basis)
    n = len(basis)
    k = 1
    while k < n:
        for j in reversed(range(k)):
            t = round(mu[k][j])
            if not t:
                continue
            basis[k] = [x-t*y for x, y in zip(basis[k], basis[j])]
            for i in range(j):
                mu[k][i] -= t*mu[j][i]
            mu[k][j] -= t
        h = k-1
        a = mu[k][h]
        z = lengths[k] + a*a*lengths[h]
        if 4*z >= 3*lengths[h]:
            k += 1
            continue
        basis[h], basis[k] = basis[k], basis[h]
        mu[h][:h], mu[k][:h] = mu[k][:h], mu[h][:h]
        mu[k][h] = a*lengths[h]/z
        lengths[h], lengths[k] = z, lengths[h]*lengths[k]/z
        for i in range(k+1, n):
            w = mu[i][k]
            mu[i][k] = mu[i][h] - a*w
            mu[i][h] = w + mu[k][h]*mu[i][k]
        k = max(1, k-1)
    if orthogonalize(basis) != (mu, lengths):
        raise ValueError('Gram-Schmidt update')
    for i in range(1, n):
        if any(2*abs(c)>1 for c in mu[i]) or (
                4*(lengths[i]+mu[i][-1]**2*lengths[i-1]) < 3*lengths[i-1]):
            raise ValueError('basis is not reduced')
    return basis


def experiment(n):
    ds = [j for j in range(2, n+1) if
          2*j <= n or any(j % t == 0 for t in range(2, isqrt(j)+1))]
    D = lcm(*ds)
    weights = [D//j for j in ds]
    basis = [[2*int(i == j) for j in ds]+[0, D//i] for i in ds]
    basis.append([1]*len(ds)+[1,D])
    rows = reduce_basis(basis)
    best = None
    zeros = 0
    # Inspect signed sums of up to three different rows, modulo overall sign.
    for count in range(1,4):
        for bb in combinations(rows, count):
            for tail in product((-1,1), repeat=count-1):
                signs = (1,)+tail
                t = dot(signs, [r[-2] for r in bb])
                if abs(t) != 1:
                    continue
                v = [-t*dot(signs, col) for col in zip(*bb)]
                if any(abs(x) != 1 for x in v[:-2]):
                    continue
                chosen = [j for j, x in zip(ds, v) if x == 1]
                err = sum(D//j for j in chosen)-D
                if err != v[-1]:
                    raise ValueError('embedding')
                if not err:
                    zeros += 1
                elif best is None or abs(err)<abs(best[0]):
                    best = err, chosen
    parts = []
    for half in (weights[::2], weights[1::2]):
        sums = {0}
        for w in half:
            sums |= {s+w for s in sums}
        parts.append(sums)
    true = next(m for m in range(1,D+1) if
                any(D-m-x in parts[1] or D+m-x in parts[1] for x in parts[0]))
    if best is not None and abs(best[0]) < true:
        raise ValueError('subset search')
    print(n, D, true, zeros, best)


if __name__ == '__main__':
    print('N restricted_LCM optimum_abs_numerator exact_hits_in_row_search best_signed_numerator_and_set')
    for height in (8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30):
        experiment(height)
