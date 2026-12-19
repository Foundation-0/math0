"""Integer enclosures for an Ingham witness. See docs/ingham.md for the bounds."""

from functools import cache
from hashlib import sha256
from math import comb, factorial, isqrt
from pathlib import Path

BITS = 416
Q = 1 << BITS
T = 600
START = 900
ORDER = 320
END = START + ORDER - 1
PHASE = 833302319983707248427802666253491478409415470467909397491443372469090340013127147824845033
SCALE = 10**6
DECIMALS = 100
FILE = Path(__file__).resolve().parent.joinpath('data', 'ordinates.txt')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def atan_inverse(d):
    return sum((-1)**j * (Q // ((2*j + 1) * d**(2*j + 1))) for j in range(100))


PI = 16 * atan_inverse(5) - 4 * atan_inverse(239)


def log_ratio(a, b):
    """Scaled log(a/b) for 1 <= a/b <= 2, using 2 atanh((a-b)/(a+b))."""
    require(b <= a <= 2*b, 'logarithm range')
    x = Q * (a - b) // (a + b)
    square = x * x >> BITS
    total = 0
    for j in range(140):
        total += x // (2*j + 1)
        x = x * square >> BITS
    return 2 * total


LOG2 = log_ratio(2, 1)


def log_integer(n):
    k = n.bit_length() - 1
    return k * LOG2 + log_ratio(n, 1 << k)


def cis(angle):
    """Scaled cosine and sine by reduction, Taylor expansion and doubling."""
    x = ((angle + PI) % (2*PI) - PI) >> 12
    square = x * x >> BITS
    term = y = x
    for j in range(2, 40, 2):
        term = -(term * square >> BITS) // (j * (j+1))
        y += term
    x = isqrt(Q*Q - y*y)
    for _ in range(12):
        x, y = Q - (y*y >> (BITS-1)), x*y >> (BITS-1)
    return x, y


@cache
def plan(limit):
    # Compute n^(-s) at primes and obtain composite terms by multiplication.
    divisors = [0] * (limit + 1)
    rows = []
    for n in range(1, limit + 1):
        p = divisors[n]
        if n > 1 and p == 0:
            for m in range(n*n, limit + 1, n):
                divisors[m] = n
        rows.append((p, n // p if p else 0, log_integer(n), isqrt(Q*Q // n)))
    return tuple(rows)


def powers(t, limit):
    values = [(0, 0)]
    for p, q, log_n, invroot in plan(limit):
        if p:
            a, b = values[p]
            c, d = values[q]
            x, y = (a*c - b*d) >> BITS, (a*d + b*c) >> BITS
        else:
            a, b = cis((-t * log_n) >> BITS)
            x, y = (a * invroot) >> BITS, (b * invroot) >> BITS
        values.append((x, y))
        yield x, y, log_n


@cache
def weights():
    tail = 1 << ORDER
    coeffs = []
    for n in range(1, END + 1):
        if n >= START:
            tail -= comb(ORDER, n - START)
        coeffs.append(tail if n % 2 else -tail)
    return tuple(coeffs)


def eta(t):
    """Centres for eta(1/2+it), its complex derivative and 1-2^(1-s)."""
    a = b = u = v = 0
    for n, ((x, y, log_n), w) in enumerate(zip(powers(t, END), weights(), strict=True), 1):
        if n == 2:
            factor = Q - 2*x, -2*y
        a += w*x
        b += w*y
        u -= w*x*log_n
        v -= w*y*log_n
    residual = (abs(a) + abs(b)) >> ORDER
    return residual, u >> (ORDER+BITS), v >> (ORDER+BITS), factor


def count_zeros():
    total = 0
    for a, _, _ in powers(T*Q, 8191):
        total += a
        require(5*total > 2*Q, 'horizontal zeta bound')
    # Riemann-von Mangoldt main term, evaluated at height 600.
    r = (T * Q * Q) // (2*PI)
    log_r = 6*LOG2 + log_ratio(r, 64*Q)
    main = (r * (log_r - Q) >> BITS) + 7*Q//8
    count = (main + Q//2) // Q
    require(3*abs(main - count*Q) < Q, 'zero count rounding')
    return count


def contribution(t, phase):
    residual, u, v, (a, b) = eta(t)
    require(10**97 * residual < Q, 'eta residual')
    require(100 * (u*u + v*v) > Q*Q, 'small eta derivative')
    # At a zero, 1/(rho zeta'(rho)) = (1-2^(1-rho))/(rho eta'(rho)).
    d = u//2 - (v*t >> BITS)
    e = v//2 + (u*t >> BITS)
    x, y = cis(phase*t // SCALE)
    real = ((x*a-y*b)*d + (x*b+y*a)*e) // (d*d + e*e)
    c, s = cis(PI*t // (T*Q))
    w = (T*Q - t)*c // (T*Q) + s*Q // PI
    return 2*w*real >> BITS


@cache
def evaluate(raw, phase):
    require(abs(phase) < 10**84 * SCALE, 'phase out of range')
    require(4 * 2**ORDER * 10**120 < 5**ORDER, 'Euler transform tail')
    require(4**41 * Q < 4096**41 * factorial(41), 'sine remainder')
    require(Q < 3**280 and Q < 5**201, 'log and pi remainders')
    roots = tuple(int(row) for row in raw.splitlines())
    require(len(roots) == count_zeros(), 'incomplete zero list')
    total = 0
    previous = 10*Q
    for centre in roots:
        t = centre * Q // 10**DECIMALS
        require(previous + Q//1000 < t < T*Q - Q//1000, 'zero separation')
        total += contribution(t, phase)
        previous = t
    # Each conjugate pair costs less than one millionth in absolute error.
    floor = total * SCALE // Q
    lower = floor - len(roots)
    upper = floor + len(roots) + 1
    require(lower > SCALE, 'Ingham inequality not contradicted')
    return len(roots), lower, upper


def generate():
    raw = FILE.read_bytes()
    count, lower, upper = evaluate(raw, PHASE)
    return {
        'height': T, 'positive_zeros': count, 'ordinate_scale': 10**DECIMALS,
        'ordinates_sha256': sha256(raw).hexdigest(), 'phase': [PHASE, SCALE],
        'lower': [lower, SCALE], 'upper': [upper, SCALE],
    }


def verify(data):
    raw = FILE.read_bytes()
    require(set(data) == {'height', 'positive_zeros', 'ordinate_scale', 'ordinates_sha256',
                          'phase', 'lower', 'upper'}, 'Ingham fields')
    require(data['height'] == 600 and data['ordinate_scale'] == 10**100, 'zero domain')
    require(data['ordinates_sha256'] == sha256(raw).hexdigest(), 'ordinate digest')
    require(data['phase'] == [PHASE, SCALE], 'phase')
    n, lo, hi = evaluate(raw, PHASE)
    require(data['positive_zeros'] == n, 'zero count')
    require(data['lower'] == [lo, SCALE] and data['upper'] == [hi, SCALE]
            and SCALE < lo < hi, 'invalid Ingham interval')


def mutations(data):
    for key in ('height', 'positive_zeros', 'ordinate_scale', 'ordinates_sha256'):
        yield 'altered ' + key, {**data, key: 0}
    for key in ('phase', 'lower', 'upper'):
        yield 'altered ' + key, {**data, key: [data[key][0]+1, SCALE]}
