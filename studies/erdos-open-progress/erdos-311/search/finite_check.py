"""Integer check of the two finite products in FINITE.md. No local imports."""
from fractions import Fraction as Q
from itertools import product
from functools import cache

# Each column is the polynomial t^5 W_j(1/t), t=1/q, in ascending order.
KERNEL = [
    [3, 3,  2, 2,  0, 2],
    [6, 7,  4, 2,  2, 2],
    [6, 3, -2, 0, -2, 0],
    [6, 3,  4, 2,  2, 2],
    [3, 4,  0, 0,  0, 0],
    [4, 0,  0, 0,  0, 0],
]
# t^5 times the stationary phase savings S_{b,m}, from the main certificate.
PHASES = {
    (9, 14): [0, 5, 16, 17, 24, 28, 28, 28, 28, 23, 12, 15, 6, 4, 4, 0, 2],
    (9, 15): [0, 5, 16, 17, 24, 28, 28, 28, 28, 23, 12, 15, 6, 4, 6, 2, 2, 2],
    (10, 15): [0, 5, 16, 17, 24, 28, 28, 28, 28, 28, 23, 12, 15, 6, 4, 4, 0, 2],
    (10, 16): [0, 5, 16, 17, 24, 28, 28, 28, 28, 28, 23, 12, 15, 6, 4, 6, 2, 2, 2],
}
NUM = [-6, 6, -6, 6, 139, -45, 145, 91]
DEN = [0, 0, 0, 108, 12, 114, 114, 54, 18]
TL, TH = Q(1000, 1077), Q(40, 43)


def require(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def convolution(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def value(coeffs, t):
    res = 0
    for x in reversed(coeffs):
        res = res*t+x
    return res


@cache
def save(row):
    table = {}
    for x, y, z in product(range(4), repeat=3):
        labels = (x, x-y, x-z, x-y-z, x-y+z, x+y-z)
        table[x, y, z] = sum(a for a, b in zip(row, labels) if not b)
    return table


@cache
def local_min(binary, window):
    ways = {(0, 0): 0}
    for i, row in enumerate(window):
        nxt = {}
        zero_weight = save(row)
        for (y, z), val in ways.items():
            for x in ((0, 2) if i < binary else range(4)):
                total = val + zero_weight[x, y, z]
                if (x, y) not in nxt or total < nxt[x, y]:
                    nxt[x, y] = total
        ways = nxt
    return min(ways.values())


def run(K, L, target, err):
    # w[r] comprises all exponents of forms with newest argument at age r.
    ramp = [min(1 << i, L) for i in range(K)]
    weights = list(zip(*(convolution(ramp, col) for col in zip(*KERNEL))))
    width = len(weights)
    degree = sum(map(sum, weights))
    require(width == K+5 and degree == 70*sum(ramp), 'dimensions')
    require(min(map(min, weights)) >= 0, 'negative exponent')
    require(sum(weights[-1][1:]) == sum(weights[-2][2:]) == 0, 'age overflow')

    def get(i):
        return weights[i] if 0 <= i < width else (0,)*6

    for (b, m), ideal in PHASES.items():
        expected = convolution(ramp, ideal)
        for s in range(width+m-1):
            window = tuple(get(s-i) for i in range(m))
            loss = int(s == b)
            if m == b+6 and s-b-K in (1, 3, 4, 6):
                loss += 2*L
            reference = expected[s] if s < len(expected) else 0
            require(local_min(b, window) == reference-loss,
                    f'phase mismatch at b={b} m={m} age={s}')
        require(len(expected) <= width+m-1, 'untested coefficient')

    # Uniform upper bound for the finite penalty on [TL,TH].
    # t times the stationary archimedean term after normalization by t^5.
    arch = [0]*8
    for k, row in enumerate(KERNEL):
        for d, v in enumerate([row[0], row[1], sum(row[2:])]):
            arch[k+d] += v
    require(arch == [3, 9, 19, 19, 2, 18, 0, 0], 'archimedean term')
    top = (1-TL)/2 + L*TH**(K-4)*(TH**5-Q(2, 3))*(1+TH**2)*(1+TH**3)
    bottom = value(ramp, TL)*value(arch, TL)/TH
    require(0 < top < err*bottom, 'finite penalty')
    # For q above the threshold the pair bound suffices. At or below
    # this threshold use monotonicity of C from the main certificate.
    cutoff = Q(5, 2)/target-2
    require(1/TH < cutoff < 1/TL, 'cutoff range')
    require(value(NUM, cutoff) < (target-err)*value(DEN, cutoff), 'target')
    print(f'PASS K={K} L={L} rows={width} degree={degree} '
          f'penalty<{err} target={target}')


if __name__ == '__main__':
    run(64, 32, Q(8127235, 10**7), Q(4, 10**6))
    run(650, 2**64, Q(81272134509199892, 10**17), Q(2, 10**20))
