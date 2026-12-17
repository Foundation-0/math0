"""Exact checks for the height and step laws. Python standard library only."""

import json
import sys
from fractions import Fraction
from hashlib import sha256
from math import comb, gcd, isqrt
from pathlib import Path

CERT = Path(__file__).with_name("CERT.json")
LIMIT = 1000
EXTENDED = 5000


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def primes(end):
    for p in range(3, end + 1, 2):
        if all(p % i for i in range(3, isqrt(p) + 1, 2)):
            yield p


def vp(n, p):
    require(n, "valuation of zero")
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def direct(p, s, h, choose=comb):
    x = p**h
    return (
        4
        - 2 * choose(x - 1 + s, s)
        + sum(
            (-4) ** (p - j)
            * comb(p, j)
            * comb(2 * j, j)
            * choose(p * (x - 1) + s * j, s * j)
            for j in range(p + 1)
        )
    )


def oracle(p, depth):
    # Independent factorial stripping. No harmonic or step formulas.
    m = p**depth
    tab = [1]
    for i in range(1, m):
        tab.append(tab[-1] * (i if i % p else 1) % m)
    require(tab[-1] == m - 1, "unit block")

    def fact(n):
        v, u = 0, 1
        while n:
            q, r = divmod(n, m)
            u = u * tab[r] * (-1 if q % 2 else 1) % m
            n //= p
            v += n
        return v, u

    def choose(n, k):
        a, u = fact(n)
        b, v = fact(k)
        c, w = fact(n - k)
        return p ** (a - b - c) * u * pow(v * w, -1, m) % m

    return choose


class Tables:
    def __init__(self, p):
        self.p = p
        m = p**3
        self.q = (pow(2, p - 1, p**4) - 1) // p
        self.base = (-8 * self.q - 4 * p * self.q**2) % m
        self.inv = inv = [0] + [pow(i, -1, m) for i in range(1, p)]
        self.H, self.J, self.P = [0], [0], [1]
        self.w, self.W = [0], [0]
        w = 2
        for j in range(1, p):
            t = inv[j]
            if j > 1:
                w = w * (2 * j - 1) * (j - 1) * inv[2] * t * t % m
            self.w.append(w)
            self.W.append(w * (1 + p * self.q) ** 2 * self.P[-1] % m)
            self.H.append((self.H[-1] + t) % m)
            self.J.append((self.J[-1] + t * t) % m)
            self.P.append(self.P[-1] * (1 - p * t) % m)
        require((sum(self.w) - 8 * self.q) % p == 0, "complete sum")
        self.central = comb(2 * p, p)
        self.end = (self.central - 2) // p % m
        require((self.central - 2) % (p ** (2 if p == 3 else 3)) == 0, "endpoint")


def rising(p, h, b, tab):
    # T_b at X=p^h, through three digits, also at p=3.
    x = p**h
    n, t = divmod(b, x)
    if not t:
        return 1 if p > 3 else (1 + 9 * n * (n + 1) // 2) % 27
    v = vp(t, p)
    if h - v >= 3:
        return 0
    digit = (t - 1) // (x // p)
    return (
        p ** (h - v) * (n + 1) * pow(b // p**v, -1, p**3) * (1 + p * tab.H[digit])
    ) % p**3


def evaluate(tab, s, h):
    # Delta/p modulo p^3. Works also on empty first supports.
    p = tab.p
    m = p**h - 1
    total = tab.base
    for j in range(1, p):
        b, u = divmod(s * j, p)
        H, J = tab.H[u], tab.J[u]
        E = (H * H - J) * tab.inv[2]
        unit = 1 + p * m * H + p * p * (m * m * E - m * b * J)
        if p == 3:
            unit *= 1 + 9 * m * (b + m) * b * tab.inv[2]
        total += tab.W[j] * rising(p, h, b, tab) * unit
    endpoint = tab.end
    if p == 3:
        endpoint += 3 * tab.central * m * s * (s + m) * tab.inv[2]
    return (total + endpoint * rising(p, h, s, tab)) % p**3


def supports(tab):
    # Group the multiples by the length of the initial segment.
    p, half = tab.p, tab.p // 2
    require(tab.q % p, "empty support requires separate analysis")
    for d in range(1, half + 1):
        val = -8 * tab.q
        last = half // d
        for k in range(1, last + 1):
            val += tab.w[k * d]
            if val % p == 0:
                lo = 0 if k == last else (p - 1) // (k + 1) + 1
                for r in range(lo, (p - 1) // k + 1):
                    if gcd(d, r) == 1:
                        yield d, r


def origin(p, h, d, r):
    return -r * pow(p ** (h + 1), -1, d) % d


def step(p, h, d, r, z):
    return (origin(p, h, d, r) * p ** (h + 1) + r) // d + z * p ** (h + 1)


def polynomial(tab, d, r):
    # At a first hit return Delta/p^2 mod p^2 as polynomials for h=1,2,>=3.
    p = tab.p
    if p == 3:
        out = []
        for h in (1, 2, 3):
            vals = [evaluate(tab, step(p, h, d, r, z), h) // p for z in range(3)]
            c = (vals[2] - 2 * vals[1] + vals[0]) * 5 % 9
            out.extend((vals[0], (vals[1] - vals[0] - c) % 9, c))
        return out
    a, e = (origin(p, h, d, r) for h in (1, 2))
    G = tab.base + (tab.end if not r else 0)
    offset = linear = quad = second = 0
    invd = tab.inv[d]
    for j in range(1, p):
        u = r * j * invd % p
        c = (r * j - d * u) // p
        W = tab.W[j]
        if not c:
            G += W * tab.P[u]
            offset += p * W * tab.H[u]
        else:
            v = c * invd % p
            n = a * j // d + 1
            f = W * tab.inv[v] % (p * p)
            g = 1 + p * (tab.H[v - 1] - tab.H[u] - (n - 1) * tab.inv[v])
            offset += f * n * g
            linear += f * j * (g - p * n * tab.inv[v])
            quad -= f * j * j * tab.inv[v]
            second += f * (e * j // d + 1)
    require(G % p == 0, "bad support")
    G //= p
    return [
        x % (p * p)
        for x in (G + offset, linear, p * quad, G + p * second, p * linear, 0, G, 0, 0)
    ]


def value(poly, h, z):
    k = 3 * (min(h, 3) - 1)
    a, b, c = poly[k : k + 3]
    return a + z * (b + z * c)


def roots(p, abc):
    # Number of roots mod p and p^2, respectively.
    a, b, c = abc
    require(c % p == 0, "nonlinear first digit")
    if b % p:
        return 1, 1
    if a % p:
        return 0, 0
    a, b, c = a // p, b // p, c // p
    if c:
        disc = (b * b - 4 * a * c) % p
        n = 1 if not disc else 2 if pow(disc, (p - 1) // 2, p) == 1 else 0
    else:
        n = 1 if b else 0 if a else p
    return p, p * n


def census():
    counts = [0] * 6
    rows, distribution, small = [], [], []
    for p in primes(LIMIT):
        tab = Tables(p)
        byprime = [0] * 6
        start = len(rows)
        for d, r in supports(tab):
            pol = polynomial(tab, d, r)
            rows.append([p, d, r] + pol)
            for k in (0, 3, 6):
                n, m = roots(p, pol[k : k + 3])
                byprime[2 * k // 3] += n
                byprime[2 * k // 3 + 1] += m
            s = step(p, 1, d, r, 0)
            if s >= p and pol[0] % p == 0:
                small.append([p, s, pol[0]])
        distribution.append([p, len(rows) - start] + byprime)
        counts = [a + b for a, b in zip(counts, byprime)]
    return {
        "counts": counts,
        "classes": rows,
        "by_prime": distribution,
        "square_lifts": small,
    }


def prefix():
    out, pairs = [], 0
    for p in primes(EXTENDED):
        pairs += p - 2
        if p == 3:
            require(direct(3, 3, 1) % 9 != 0, "ternary empty prefix")
            continue
        tab = Tables(p)
        inv2 = [i % (p * p) for i in tab.inv]
        W2 = [w % (p * p) for w in tab.W]
        H1 = [h % p for h in tab.H]
        q, H, J = tab.q, tab.H, tab.J
        partial = [0]
        for j in range(1, p // 2 + 1):
            partial.append((partial[-1] + tab.w[j]) % p**3)
        for s in range(3, p + 1):
            k = (p - 1) // s
            S = partial[k]
            if (S - 8 * q) % p:
                continue
            L = U = 0
            for j in range(1, k + 1):
                l = H[j - 1] + H[s * j]
                L += tab.w[j] * l
                U += tab.w[j] * (l * l - J[j - 1] - J[s * j]) * tab.inv[2]
            target = (S - 8 * q) // p + 2 * q * S - 4 * q * q
            D = target - L
            third = q * q * S - 2 * q * L + U
            G = (D + p * third) % (p * p)
            B = (
                sum(tab.w[j] * tab.inv[s * j // p] for j in range(k + 1, p // 2 + 1))
                % p
            )
            correction = p * sum(tab.w[j] * H1[s * j] for j in range(1, k + 1))
            for j in range(k + 1, p):
                b, u = divmod(s * j, p)
                correction += W2[j] * inv2[b] * (1 + p * (H1[b - 1] - H1[u]))
            v1 = (p * (G + correction) + (s == p) * tab.end) % p**3
            v2 = p * ((G + p * B) % (p * p))
            require(v1 % (p * p) == p * ((D + B) % p), "height one")
            if p <= 1100 or s in (3, p, 2152) or v1 % (p * p) == 0 or not D % p:
                require(
                    [evaluate(tab, s, h) for h in (1, 2, 3)] == [v1, v2, p * G],
                    "unrestricted law",
                )
            if p <= LIMIT and s < p:
                pp = polynomial(tab, 1, s)
                require([v1, v2, p * G] == [p * pp[i] for i in (0, 3, 6)], "two laws")
            if G:
                a = 2 + vp(G, p)
            else:
                A = 4 + sum(
                    (-4) ** (p - j)
                    * comb(p, j)
                    * comb(2 * j, j)
                    * (-1) ** (s * j)
                    * comb(p - 1, s * j)
                    for j in range(k + 1)
                )
                a = vp(A, p)
                require(a == 4, "extend constant precision")
            vals = []
            for h, V in enumerate((v1, v2, p * G), 1):
                if V:
                    vals.append(1 + vp(V, p))
                else:
                    require(p <= 29, "increase oracle range")
                    y = direct(p, s, h, oracle(p, 5)) % p**5
                    require(y and y % p**4 == 0, "extend height precision")
                    vals.append(vp(y, p))
            first = 1 + max([0] + [i for i, v in enumerate(vals, 1) if v != a])
            out.append(
                [p, s, k, target % p, L % p, D % p, B, v1 // p, v2 // p, G, a, first]
                + vals
            )
    legacy = [r for r in out if r[0] <= 1000]
    gap = [r for r in legacy if r[0] > 29]
    require(
        len(legacy) == 49
        and len(gap) == 36
        and all(r[5] and (r[5] + r[6]) % r[0] for r in gap),
        "historical gap",
    )
    return {"primes": len(list(primes(EXTENDED))), "pairs": pairs, "hits": out}


def block_oracle(p):
    # Unrelated reconstruction of binomial coefficients modulo p^4.
    # Interpolate each incomplete factorial block in its block number.
    mod = p**4
    rows = [[1] for _ in range(4)]
    for t, row in enumerate(rows):
        for r in range(1, p):
            row.append(row[-1] * (t * p + r) % mod)
    base = rows[0][-1]
    diffs = []
    for f, g, h, i in zip(*rows):
        diffs.append((f, g - f, h - 2 * g + f, i - 3 * h + 3 * g - f))
    _, a, b, c = diffs[-1]
    require(a % p**2 == b % p**2 == c % p**2 == 0, "factorial blocks")
    invbase = pow(base, -1, mod)

    def fact(n):
        v, u = 0, 1
        while n:
            q, r = divmod(n, p)
            f, g, h, i = diffs[r]
            partial = f + q * g + comb(q, 2) * h + comb(q, 3) * i
            adjustment = a * comb(q, 2) + b * comb(q, 3) + c * comb(q, 4)
            u = u * partial * pow(base, q, mod) * (1 + invbase * adjustment) % mod
            n = q
            v += n
        return v, u

    def choose(n, k):
        v, x = fact(n)
        w, y = fact(k)
        t, z = fact(n - k)
        return p ** (v - w - t) * x * pow(y * z, -1, mod) % mod

    return choose


def replay(p, s, heights):
    mod = p**4
    choose = block_oracle(p)
    sums = [4 - 2 * choose(p**h - 1 + s, s) for h in heights]
    # Exact ordinary coefficients, including both endpoints.
    central = binom = 1
    for j in range(p + 1):
        weight = pow(-4, p - j, mod) * central * binom % mod
        for i, h in enumerate(heights):
            sums[i] += weight * choose(p * (p**h - 1) + s * j, s * j)
        binom = binom * (p - j) // (j + 1)
        central = central * 2 * (2 * j + 1) // (j + 1)
    return [z % mod for z in sums]


def constant(p, s):
    return 4 + sum(
        (-4) ** (p - j)
        * comb(p, j)
        * comb(2 * j, j)
        * (-1) ** (s * j)
        * comb(p - 1, s * j)
        for j in range((p - 1) // s + 1)
    )


def stable_cases():
    data = []
    for p, s in [
        (7, 4),
        (17, 10),
        (29, 8),
        (3, 10),
        (7, 347),
        (13, 424),
        (5, 25),
        (5, 5**80 + 1),
        (7, 7**56 + 4),
        (1093, 1093),
        (1093, 1093**8 + 1),
    ]:
        t = max([0] + [vp(s * j // p, p) for j in range(1, p) if s * j >= p])
        a = vp(constant(p, s), p)
        hmax = t + a - 1
        # At most one representative of the middle interval.
        candidates = set(range(1, a)) | set(range(max(1, t - a + 1), hmax + 1))
        tab = Tables(p)
        choose = oracle(p, a + 1) if p <= 17 else None

        def order(h, a=a, p=p, s=s, tab=tab, choose=choose):
            if a <= 3:
                v = evaluate(tab, s, h) % p**a
            else:
                v = (direct(p, s, h, choose) % p ** (a + 1)) // p
            return 1 + vp(v, p) if v else a + 1

        first = 1 + max([0] + [h for h in candidates if order(h) != a])
        if s >= p and tab.q % p:
            require(first == (1 if evaluate(tab, s, 1) % p else t + 1), "single jump")
        if choose is not None:
            observed = []
            for h in range(1, hmax + 4):
                y = direct(p, s, h, choose) % p ** (a + 1)
                observed.append(vp(y, p) if y else a + 1)
            require(
                first
                == 1 + max([0] + [h for h, v in enumerate(observed, 1) if v != a]),
                "first stable valuation",
            )
        data.append([p, s, t, a, first])
    return data


def check_classes(polynomial=polynomial, evaluate=evaluate):
    checked = 0
    for p in primes(23):
        tab = Tables(p)
        ref = oracle(p, 4)
        for j in range(1, p):
            w = Fraction(comb(2 * j, j), j * 4 ** (j - 1))
            require(
                (tab.w[j] * w.denominator - w.numerator) % p**3 == 0, "rational weights"
            )
        hit = list(supports(tab))
        for h in (1, 2, 3, 7):
            if h <= 2:
                observed = {
                    s
                    for s in range(p ** (h + 1))
                    if (
                        sum(
                            tab.w[j]
                            for j in range(1, p // 2 + 1)
                            if s * j % p ** (h + 1) < p
                        )
                        - 8 * tab.q
                    )
                    % p
                    == 0
                }
                predicted = {step(p, h, d, r, 0) for d, r in hit}
                require(
                    observed == predicted and len(hit) == len(predicted),
                    "first supports",
                )
            for d, r in hit:
                pol = polynomial(tab, d, r)
                k = 3 * (min(h, 3) - 1)
                require(
                    roots(p, pol[k : k + 3])
                    == tuple(
                        sum(value(pol, h, z) % q == 0 for z in range(q))
                        for q in (p, p * p)
                    ),
                    "root counts",
                )
                for z in (0, 1, 2, p - 1, p, p + 1, p * p + 1):
                    s = step(p, h, d, r, z)
                    expected = direct(p, s, h, ref) % p**4
                    require(
                        expected
                        == p * evaluate(tab, s, h)
                        == (p * p * value(pol, h, z)) % p**4,
                        "step polynomial",
                    )
                    checked += 1
        for s in range(3, min(2 * p * p + 3, 180)):
            for h in (1, 2, 4, 9):
                actual = direct(p, s, h, ref) % p**4
                require(actual == p * evaluate(tab, s, h), "empty and nonempty")
                if h == 1 and p <= 13:
                    require(actual == direct(p, s, h) % p**4, "ordinary binomial")
                checked += 1
        if p <= 7:
            for s in range(p**4):
                require(
                    direct(p, s, 1, ref) % p**4 == p * evaluate(tab, s, 1),
                    "full period",
                )
                checked += 1
    return checked


def bridges():
    tab = Tables(3109)
    p = tab.p
    high = sum(tab.w[j] for j in range(1, p // 2 + 1) if 3 * j >= p)
    require(high % p == 0, "vanishing bucket")
    # Recompute the second digit as a polynomial in m at four points.
    vals = []
    for m in (0, 1, 2, -1):
        y = tab.base
        for j in range(1, p):
            b, u = divmod(3 * j, p)
            R = comb(m + b, b) if m >= 0 else int(b == 0)
            y += tab.W[j] * R * (1 + p * m * tab.H[u])
        require(y % p == 0, "uniform first lift")
        vals.append(y // p % p)
        require(vals[-1] == (2256 * m * m + 2131 * m) % p, "quadratic")
    require(vals[-1] == 125 and evaluate(tab, 3, 1) // p % p == 125, "specialisation")
    # The depth-one sequence as h varies has a surviving constant.
    # Apply the two raw lag polynomials to this sequence, never truncating.
    raw = [direct(5, 3, h, oracle(5, 3)) % 125 for h in range(1, 7)]

    def lag(seq, a, b):
        return [
            (seq[i] - a * seq[i - 1] + b * seq[i - 2]) % 125 for i in range(2, len(seq))
        ]

    filt = lag(lag(raw, 0, 5**3), 0, 5**5)
    linear = [(raw[i] - 5**3 * raw[i - 1]) % 125 for i in range(1, len(raw))]
    linear = [(linear[i] - 5**4 * linear[i - 1]) % 125 for i in range(1, len(linear))]
    require(all(x % 25 == 15 for x in linear + filt), "constant survives shifts")
    # Legendre's valuation is shared. The leading step test can still vary.
    require(vp(comb(12, 6), 7) == 1 and vp(comb(6, 3), 7) == 0, "central carries")
    return {
        "bucket": high % p,
        "quadratic_at": [0, 1, 2, -1],
        "values": vals,
        "height_sequence": raw,
        "linear": linear,
        "quadratic_filters": filt,
    }


def mutations():
    records = {}

    def kill(name, wrong, truth, mod):
        require(wrong % mod != truth % mod, name)
        records[name] = [mod, wrong % mod, truth % mod]

    p = 17
    truth = direct(p, 10, 1)
    kill("omit height one", 0, truth, p**3)
    kill("reverse height one", -5 * p * p, truth, p**3)
    kill("shift second quotient digit", (5 - 8) * p * p, truth, p**3)
    kill("premature fourth lift", 0, direct(7, 4, 1), 7**4)
    kill("omit height two", 0, direct(17, 10, 2, oracle(17, 4)), 17**4)
    kill("generic minimum at seven", 2, vp(direct(7, 4, 1), 7), 7)
    kill("empty prefix for every large step", -8 * 3 * 5, direct(5, 25, 1), 25)
    kill(
        "discard endpoint at five",
        5 * (evaluate(Tables(5), 25, 1) - Tables(5).end),
        direct(5, 25, 1),
        5**4,
    )
    kill("central endpoint has positive order", 0, comb(14, 7), 7)
    kill("forget ternary correction", 1, comb(5, 3), 27)
    kill("force fourth lift impossible", 1, direct(13, 424, 1), 13**4)
    poly = polynomial(Tables(13), 2, 3)
    z = (424 - step(13, 1, 2, 3, 0)) // 169
    kill(
        "drop quadratic step coefficient",
        169 * (poly[0] + z * poly[1]),
        direct(13, 424, 1),
        13**4,
    )
    kill("ignore propagated carries", 1, vp(comb(7**2 - 1 + 7**3 - 7, 7**3 - 7), 7), 7)
    kill("transfer a cubic bound", 0, direct(5, 3, 3, oracle(5, 3)), 25)
    kill(
        "stable second digit decides height one",
        1409,
        replay(3967, 2152, [1])[0] // 3967**2,
        3967,
    )

    def perturbed(index, delta):
        def poly(tab, d, r):
            out = list(polynomial(tab, d, r))
            out[index] = (out[index] + delta * tab.p ** (index % 3 == 2)) % tab.p**2
            return out

        return poly

    def survive(name, **override):
        # Alter the code under test, not the expected value. The checks must reject it.
        try:
            check_classes(**override)
        except ArithmeticError as error:
            records[name] = ["rejected", str(error)]
            return
        raise ArithmeticError("verifier accepted " + name)

    survive("perturb constant term of step polynomial", polynomial=perturbed(0, 1))
    survive("perturb linear term at stable heights", polynomial=perturbed(7, 1))
    survive("perturb quadratic term of step polynomial", polynomial=perturbed(2, 1))
    survive(
        "perturb evaluate by one",
        evaluate=lambda tab, s, h: (evaluate(tab, s, h) + 1) % tab.p**3,
    )
    return records


def main():
    # Independent checks before writing or comparing the census.
    examples = []
    for p, s in [
        (3967, 2152),
        (3109, 3),
        (1093, 1093),
        (3511, 3511),
        (17, 10),
        (13, 424),
        (3, 10),
        (17, 219),
        (7, 347),
        (29, 8),
        (7, 4),
    ]:
        y = replay(p, s, [1, 2, 3])
        tab = Tables(p)
        require(
            y == [p * evaluate(tab, s, h) for h in range(1, 4)], "factorial comparison"
        )
        examples.append([p, s] + y)
    require(examples[0][2] == 493 * 3967**3, "transient lift")
    require(
        vp(direct(13, 424, 1), 13) == 4 and vp(direct(3, 10, 1), 3) == 4, "order four"
    )
    data = {
        "replay": examples,
        "stable": stable_cases(),
        "checks": check_classes(),
        "transfer": bridges(),
        "mutations": mutations(),
        "prefix": prefix(),
        "steps": census(),
    }
    old, full = data["prefix"], data["steps"]
    require((old["pairs"], len(old["hits"])) == (1546798, 2119), "prefix count")
    require(
        [r[:2] for r in old["hits"] if max(r[-3:]) >= 3]
        == [[7, 4], [17, 10], [29, 8], [3967, 2152]],
        "complete prefix list",
    )
    require(
        len(full["classes"]) == 23274
        and full["counts"] == [252027, 62515, 251440, 23415, 251440, 633],
        "class census",
    )
    require(
        len(full["square_lifts"]) == 47 and all(r[2] for r in full["square_lifts"]),
        "square census",
    )
    for p, s, digit in full["square_lifts"]:
        require(replay(p, s, [1]) == [p * p * digit], "square witness")
    require(sum(p * p - p for p in primes(LIMIT)) == 49269250, "square size")
    require(sum(p - 2 for p in primes(LIMIT)) == 75791, "original size")
    require(sum(row[1] > 1 for row in full["classes"]) == 22724, "non-prefix count")
    raw = (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()
    if sys.argv[1:] == ["--write"]:
        CERT.write_bytes(raw)
    else:
        require(len(sys.argv) == 1 and raw == CERT.read_bytes(), "certificate mismatch")
    print("PASS", data["checks"], "comparisons,", len(data["mutations"]), "mutations")
    print(
        "prefix",
        old["pairs"],
        len(old["hits"]),
        "classes",
        len(full["classes"]),
        full["counts"],
    )
    print("sha256", sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
