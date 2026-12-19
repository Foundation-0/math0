"""Independent Legendre symbol computations and exact prime certificates.

The arithmetic routines assume an odd prime modulus. Both row checkers
prove primality by trial division before invoking any of them.
"""

from itertools import combinations
from math import isqrt


def euler(a, p):
    """Euler's criterion, including zero for multiples of p."""
    r = pow(a, (p - 1) // 2, p)
    if r == p - 1:
        return -1
    if r in (0, 1):
        return r
    raise ValueError("Euler residue outside 0, 1, -1")


def gauss(a, p):
    """Return the Gauss sign and upper-half count using repeated addition."""
    step = a % p
    if step == 0:
        raise ValueError("Gauss count needs a unit")
    half = p // 2
    residue = mu = 0
    for _ in range(half):
        residue += step
        if residue >= p:
            residue -= p
        if residue > half:
            mu += 1
    return (-1) ** mu, mu


def zolotarev(a, p):
    """Compute the permutation sign from all cycles, including the fixed zero."""
    multiplier = a % p
    seen = bytearray(p)
    cycles = 0
    for start in range(p):
        if seen[start]:
            continue
        x = start
        while not seen[x]:
            seen[x] = 1
            x = multiplier * x % p
        if x != start:
            raise ValueError("multiplication does not permute the residues")
        cycles += 1
    return (1 if (p - cycles) % 2 == 0 else -1), cycles


def reciprocity(a, p):
    """Descend by the laws for -1, 2 and interchange of odd arguments."""
    sign = 1
    if a < 0:
        a = -a
        if p % 4 == 3:
            sign = -1
    while a:
        twos = (a & -a).bit_length() - 1
        if twos % 2 and p % 8 in (3, 5):
            sign = -sign
        a >>= twos
        if a % 4 == p % 4 == 3:
            sign = -sign
        a, p = p % a, a
    return sign if p == 1 else 0


def square_root(a, p):
    """Return the smaller root modulo p, by the 3 mod 4 formula or Tonelli–Shanks."""
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        x = pow(a, (p + 1) // 4, p)
    else:
        q = p - 1
        m = 0
        while q % 2 == 0:
            q //= 2
            m += 1
        z = 2
        while z < p and pow(z, p // 2, p) != p - 1:
            z += 1
        if z == p:
            raise ValueError("no quadratic nonresidue")
        c = pow(z, q, p)
        t = pow(a, q, p)
        x = pow(a, (q + 1) // 2, p)
        # x^2 = a*t. The order of t divides 2^(m-1) for a square.
        while t != 1:
            y, i = t, 0
            while y != 1 and i < m:
                y = y * y % p
                i += 1
            if i == m:
                raise ValueError("no square root")
            b = pow(c, 1 << (m - i - 1), p)
            x = x * b % p
            c = b * b % p
            t = t * c % p
            m = i
    if x * x % p != a:
        raise ValueError("no square root")
    return min(x, p - x)


def _odd_prime(p):
    return p >= 3 and p % 2 == 1 and all(p % d for d in range(3, isqrt(p) + 1, 2))


_SMALL = tuple(p for p in range(3, 200, 2) if _odd_prime(p))
_LARGE = (257, 1009, 4093, 8191, 65537)


def _inputs():
    for p in _SMALL:
        for a in range(1, p):
            if p <= 19:
                for b in range(1, p):
                    yield p, a, b
            else:
                yield p, a, 1 + (a + p // 3) % (p - 1)
    for p in _LARGE:
        for a in (1, 2, 3, 5, 11, 17, p // 2, p - 1):
            yield p, a, 1 + a // 2
    for p in _SMALL + _LARGE:
        yield p, -1, 2
        yield p, -(1 << 521), (1 << 257) * p + 1
        yield p, (1 << 1024) * p + p // 2, -((1 << 129) * p + 2)


def prime_rows():
    for p, a, b in _inputs():
        e = euler(a, p)
        g, mu = gauss(a, p)
        z, cycles = zolotarev(a, p)
        sb = euler(b, p)
        sab = euler(a * b, p)
        yield {
            "p": p, "a": a, "b": b, "ab": a * b,
            "euler": e, "mu": mu, "gauss": g,
            "cycles": cycles, "zolotarev": z, "reciprocity": reciprocity(a, p),
            "root": square_root(a, p) if e == 1 else None,
            "b_symbol": sb, "ab_symbol": sab,
            "b_root": square_root(b, p) if sb == 1 else None,
            "ab_root": square_root(a * b, p) if sab == 1 else None,
        }


def _schema(row, integers, roots):
    if type(row) is not dict or row.keys() != integers | roots:
        raise ValueError("incorrect certificate fields")
    if any(type(row[k]) is not int for k in integers):
        raise ValueError("integer field required")
    if any(row[k] is not None and type(row[k]) is not int for k in roots):
        raise ValueError("root must be an integer or null")


def _check_root(a, p, sign, x):
    if sign == 1:
        if x is None or not 1 <= x <= p // 2 or (x * x - a) % p:
            raise ValueError("missing or incorrect least positive root")
    elif sign != -1 or x is not None:
        raise ValueError("unexpected sign or root")


def check_prime(row):
    _schema(row, {"p", "a", "b", "ab", "euler", "mu", "gauss", "cycles",
                  "zolotarev", "reciprocity", "b_symbol", "ab_symbol"},
            {"root", "b_root", "ab_root"})
    p, a, b, ab = row["p"], row["a"], row["b"], row["ab"]
    if not _odd_prime(p) or ab != a * b or ab % p == 0:
        raise ValueError("expected an odd prime and a product of units")
    s = euler(a, p)
    if not (s == row["euler"] == row["gauss"] == row["zolotarev"]
            == row["reciprocity"] == reciprocity(a, p)):
        raise ValueError("Legendre signs disagree")
    if gauss(a, p) != (s, row["mu"]):
        raise ValueError("incorrect Gauss count or sign")
    if zolotarev(a, p) != (s, row["cycles"]):
        raise ValueError("incorrect cycle count or sign")
    if a == -1 and s != (-1) ** ((p - 1) // 2):
        raise ValueError("supplement for -1 failed")
    if a == 2 and s != (-1) ** ((p * p - 1) // 8):
        raise ValueError("supplement for 2 failed")
    sb, sab = row["b_symbol"], row["ab_symbol"]
    if not (sb == euler(b, p) == reciprocity(b, p)
            and sab == euler(ab, p) == reciprocity(ab, p) == s * sb):
        raise ValueError("incorrect Legendre product")
    for value, sign in ((b, sb), (ab, sab)):
        if gauss(value, p)[0] != sign or zolotarev(value, p)[0] != sign:
            raise ValueError("combinatorial product check failed")
    _check_root(a, p, s, row["root"])
    _check_root(b, p, sb, row["b_root"])
    _check_root(ab, p, sab, row["ab_root"])


def lattice_rows():
    for p, q in combinations(_SMALL + _LARGE, 2):
        qp = sum(k * q // p for k in range(1, p // 2 + 1))
        pq = sum(k * p // q for k in range(1, q // 2 + 1))
        yield {
            "p": p, "q": q, "q_sum": qp, "p_sum": pq, "area": (p // 2) * (q // 2),
            "q_over_p": (-1) ** qp, "p_over_q": (-1) ** pq,
            "q_root_mod_p": square_root(q, p) if qp % 2 == 0 else None,
            "p_root_mod_q": square_root(p, q) if pq % 2 == 0 else None,
        }


def check_lattice(row):
    _schema(row, {"p", "q", "q_sum", "p_sum", "area", "q_over_p", "p_over_q"},
            {"q_root_mod_p", "p_root_mod_q"})
    p, q = row["p"], row["q"]
    if not (p < q and _odd_prime(p) and _odd_prime(q)):
        raise ValueError("expected distinct increasing odd primes")
    area = (p - 1) * (q - 1) // 4
    if area != row["area"] or row["q_sum"] + row["p_sum"] != area:
        raise ValueError("incorrect lattice partition")
    for x, y, count, sign, root in (
        (q, p, row["q_sum"], row["q_over_p"], row["q_root_mod_p"]),
        (p, q, row["p_sum"], row["p_over_q"], row["p_root_mod_q"]),
    ):
        if sum(kx // y for kx in range(x, x * (y // 2 + 1), x)) != count:
            raise ValueError("incorrect Eisenstein floor sum")
        if not (sign == (-1) ** count == euler(x, y) == gauss(x, y)[0]):
            raise ValueError("Eisenstein parity disagrees with Euler or Gauss")
        _check_root(x, y, sign, root)
    if row["q_over_p"] * row["p_over_q"] != (-1) ** area:
        raise ValueError("quadratic reciprocity failed")
