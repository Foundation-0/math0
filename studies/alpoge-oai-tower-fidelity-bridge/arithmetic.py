"""Finite abc witnesses, matched controls and local invariants of ordered curves."""

from fractions import Fraction
from hashlib import sha256
from math import gcd, prod


# Nitaj, Table I, rows 1, 2, 5 and 9.
HITS = (
    ("Reyssat", 2, 3**10 * 109, 23**5),
    ("de Weger", 11**2, 3**2 * 5**6 * 7**3, 2**21 * 23),
    ("de Weger (unit)", 1, 2 * 3**7, 5**4 * 7),
    ("Nitaj", 13 * 19**6, 2**30 * 5, 3**13 * 11**2 * 31),
)
CUTS = (Fraction(1, 2), Fraction(2, 3), Fraction(4, 5), Fraction(1),
        Fraction(3, 2), Fraction(8, 5))


def primes(n):
    if n < 1:
        raise ValueError("positive inputs only")
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p = p + 2 if p > 2 else 3
    if n > 1:
        yield n


def radical(a, b):
    if min(a, b) < 1 or gcd(a, b) != 1:
        raise ValueError("expected a positive coprime pair")
    return prod(p for n in (a, b, a + b) for p in primes(n))


def band(x, y, d):
    """Return adjacent numerators bounding log_y x on the 1/d grid."""
    if min(x, y) <= 1:
        raise ValueError("invalid logarithm")
    target = x**d
    lo, hi = 0, target.bit_length()
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if y**mid <= target:
            lo = mid
        else:
            hi = mid
    hi = lo if y**lo == target else hi
    if not y**lo <= target <= y**hi or (lo != hi and target in (y**lo, y**hi)):
        raise ValueError("quality endpoints")
    return [lo, hi, d]


def frey(a, b):
    """Use the local conductor table for y^2 = x(x-a)(x+b), including wild 2."""
    c = a + b
    r = radical(a, b)
    if a % 2 == 0:
        even, other = a, b
    elif b % 2 == 0:
        even, other = -b, -a
    else:
        even, other = c, -b
    k = (even & -even).bit_length() - 1
    scales = k >= 4 and other % 4 == 1
    if k == 1:
        f = 5
    elif other % 4 == 3:
        f = 4
    elif k < 4:
        f = 3
    else:
        f = int(k > 4)
    raw = 16 * (a * b * c)**2
    # Cross-check using b2,b4,b6,b8 of the integral Weierstrass equation.
    b2, b4, b8 = 4 * (b - a), -2 * a * b, -(a * b)**2
    if raw != -(b2**2) * b8 - 8 * b4**3:
        raise ValueError("discriminant")
    minimal = raw >> (12 * scales)
    conductor = (r // 2) << f
    # ab <= c^2/4 gives a direct transfer to any abc multiplier.
    if (minimal << (12 * scales)) != raw or raw > c**6 or r > 2 * conductor:
        raise ValueError("transfer")
    return r, k, f, raw, minimal, conductor


def controls(a, c):
    """64 distinct primitive decompositions of exactly the same c, no hit reuse."""
    seen = {min(a, c - a)}
    i = 0
    while len(seen) < 65:
        digest = sha256(f"split:{c}:{i}".encode()).digest()
        i += 1
        x = 1 + int.from_bytes(digest, "big") % (c // 2)
        if x not in seen and gcd(x, c) == 1:
            seen.add(x)
            yield x, c - x


def observations():
    for name, a, b, c in HITS:
        if a + b != c:
            raise ValueError(name)
        yield name, a, b, c, radical(a, b)
        for x, y in controls(a, c):
            yield None, x, y, c, radical(x, y)


def verify():
    hist = {key: [0] * (len(CUTS) + 1) for key in ("selected", "matched")}
    rows = []
    for name, a, b, c, r in observations():
        index = sum(c**cut.denominator > r**cut.numerator for cut in CUTS)
        hist["selected" if name else "matched"][index] += 1
        if name:
            rad, k, f, raw, minimal, n = frey(a, b)
            if r != rad or not c**2 > r**3:
                raise ValueError(name)
            rows.append(dict(name=name, a=a, b=b, c=c, radical=r,
                             quality=band(c, r, 10000), v2_abc=k, conductor_exp_2=f,
                             delta=raw, delta_min=minimal, conductor=n,
                             szpiro=band(minimal, n, 1000),
                             ratio=str(Fraction(minimal, n**6))))
    if not (rows[0]["radical"] == 15042 and 6436343**10 > 15042**16 and
            frey(1, 3)[-1] == 24 and frey(3, 1)[-1] == 48 and
            frey(3, 16)[-1] == 57 and frey(3, 32)[-1] == 210):
        raise ValueError("curve anchors")
    return {"cuts_inclusive_upper": list(map(str, CUTS)), "histogram": hist, "rows": rows}


def check_pari():
    """Optional independent local reduction check. No PARI input comes from users."""
    from subprocess import run

    pairs = [(a, b) for a in range(1, 65) for b in range(1, 65) if gcd(a, b) == 1]
    pairs.extend((a, b) for _, a, b, _ in HITS)
    program = "".join(
        f'E=ellinit([0,{b-a},0,{-a*b},0]);print(ellglobalred(E)[1]," ",ellminimalmodel(E).disc)\n'
        for a, b in pairs)
    gp = run(["gp", "-fq"], text=True, capture_output=True, input=program, check=True)
    if gp.stderr:
        raise RuntimeError(gp.stderr)
    for pair, line in zip(pairs, gp.stdout.splitlines(), strict=True):
        n, d = map(int, line.split())
        if frey(*pair)[-2:] != (d, n):
            raise ArithmeticError(pair)
    return len(pairs)


if __name__ == "__main__":
    print(check_pari(), "conductors and minimal discriminants agree with PARI/GP")
