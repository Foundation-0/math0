"""Lower bound on the additional smooth-divisor credit. Uses integer floors."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json
import sys

SOURCE = '5d5b71771a6b115f152cc7798a1fefd3faf9951d9c733213e4e5c11049bfe707'
L = 10**10
H = 10**13
S = 10**32


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def parameters(file, k):
    raw = Path(file).read_bytes()
    check(sha256(raw).hexdigest() == SOURCE, "wrong parent certificate")
    c = json.loads(raw)
    check(13090 <= k <= 13100 and c['N_lim'] == L, "unsupported cutoff")
    return c


def prices(k, base):
    """Compute Q via the largest prime in each mask. Then telescope the weights."""
    size = 1 << len(base)
    w = [F()] + [F(1, prod(q-1 for i, q in enumerate(base) if b >> i & 1))
                  for b in range(1, size)]
    for n in range(2, k):
        mask, m = 0, n
        for i, q in enumerate(base):
            if m % q == 0:
                mask |= 1 << i
                while m % q == 0:
                    m //= q
        if m == 1:
            w[mask] -= F(1, n)
    check(min(w) >= 0, "negative activity")
    Q = [F(1)]
    for b in range(1, size):
        rest = b ^ (1 << (b.bit_length() - 1))
        v = Q[rest]
        r = rest
        while True:
            v -= w[b ^ r] * Q[r]
            if not r:
                break
            r = (r - 1) & rest
        Q.append(v)
    check(min(Q) > 0, "Shearer fails")
    density = prod(F(q-1, q) for q in base)
    mass = F()
    scaled = []
    law = []
    for t in range(size):
        b = size - 1 - t
        v = Q[b]
        prefix = F(1)
        for i, q in enumerate(base):
            if t >> i & 1:
                break
            prefix *= F(q-1, q)
            v -= (Q[b ^ (1 << i)] - Q[b]) / (prefix * q)
        law.append(v * w_support(t, base) * density)
        mass += law[-1]
        scaled.append(int(v * density * S))
    check(min(scaled) > 0 and mass == Q[-1], "invalid effective measure")
    return scaled, Q[-1], law


def w_support(t, base):
    return F(1, prod(q-1 for i, q in enumerate(base) if t >> i & 1))


def tables(c, k):
    """For each tau threshold store the credit of each possible small divisor."""
    primes = [p for p in range(37, k//16+1)
              if all(p % j for j in range(2, isqrt(p)+1))]
    scale = c['delta_scale']
    order = []
    for p, a in zip(primes, c['deltas_num'], strict=False):
        check(0 < a < scale and p*(scale-a) > scale, "invalid distortion")
        order.append(((2*(p-1)*a+scale-1)//scale, p, scale-a))
    check(len(order) == len(primes), "missing primes")
    tab = [[0] * ((k-1)//37 + 1)]
    for threshold, p, den in sorted(order):
        while len(tab) <= threshold:
            tab.append(tab[-1].copy())
        for d in range(1, (k-1)//p + 1):
            tab[-1][d] += (p + (d*p*p < k))*scale*S // (den*p*p)
    return tab


def compute(k, file):
    c = parameters(file, k)
    base = c['P0']
    price, q, _ = prices(k, base)
    tab = tables(c, k)
    end = len(tab) - 1
    cap = len(tab[0]) - 1
    check(cap**2 < L, "invalid pairing threshold")

    def descend(upper, n, support, tau, divisors):
        # Each call adds only primes smaller than all those already present.
        count = gain = 0
        if n > L:
            row = tab[min(tau, end)]
            gain = (price[support] // n) * sum(map(row.__getitem__, divisors))
            count = 1
        for i in range(upper):
            p = base[i]
            if p*n > H:
                break
            x = p
            e = 1
            ds = divisors
            while x*n <= H:
                if x <= cap:
                    ds = ds + [x*d for d in divisors if x*d <= cap]
                a, b = descend(i, n*x, support | (1 << i), tau*(e+1), ds)
                count += a
                gain += b
                e += 1
                x *= p
        return count, gain

    rows, gain = descend(len(base), 1, 0, 1, [1])
    print("K", k, "Q", q, "rows", rows, "credit_floor_1e18", gain * 10**18 // S**2)
    return F(gain, S**2)


if __name__ == "__main__":
    compute(int(sys.argv[1]), Path(__file__).with_name('cert_90a_ub.json'))
