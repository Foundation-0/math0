"""Exact carry polynomials and prime-power witnesses. Ahraz Arifuddin."""
import hashlib
import json
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path

checks = 0


def check(condition, evidence):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(evidence)


def primes(limit):
    return [p for p in range(5, limit + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def residue(x, q):
    return x.numerator * pow(x.denominator, -1, q) % q


def exact(n, s, m):
    return sum(comb(n, k) * (-4)**(n-k) * comb(2*k, k) * comb(m*n+s*k, s*k)
               for k in range(n+1))


def polynomial(s, p, weights):
    # Multiply the polynomial by (X+i)/i at each step.
    c = [0] * ((s-1)//2 + 1)
    for k, w in enumerate(weights, 1):
        row = [Fraction(1)]
        for i in range(1, s*k//p + 1):
            row = [x + Fraction(y, i) for x, y in zip(row + [0], [0] + row)]
        for j in range(1, len(row)):
            c[j] = (c[j] + residue(w * row[j], p)) % p
    return c


def stirling_coeffs(s, p, weights):
    buckets = [Fraction(0) for _ in range((s-1)//2 + 1)]
    for k, w in enumerate(weights, 1):
        buckets[s*k//p] += w
    row, fac = [1], 1
    result = [0]*len(buckets)
    for v, b in enumerate(buckets):
        row = [v*x+y for x, y in zip(row+[0], [0]+row)]
        fac *= max(1, v)
        for j in range(1, v+1):
            result[j] = (result[j]+residue(b*row[j+1]/fac, p)) % p
    return result


def grids():
    tables, uniform, hits, zeros = [], [], {}, []
    for p in primes(97):
        weights = [Fraction(comb(2*k, k), k * 4**(k-1)) for k in range(1, p//2+1)]
        for s in range(1, p):
            check(all((p-s)*k//p + s*k//p == k-1 for k in range(1, p//2+1)), (s, p))
        for s in range(3, 25):
            w = -sum((s*k//p)*x for k, x in enumerate(weights, 1)) / 4
            check(residue(w, p*p) != 0, (s, p, w))
            if residue(w, p) == 0:
                zeros.append([s, p])
            if s > 12 or p > 61:
                continue
            c = polynomial(s, p, weights)
            check(c == stirling_coeffs(s, p, weights), (s, p, c))
            roots = []
            for m in range(p):
                y = sum(x*m**j for j, x in enumerate(c)) % p
                d = exact(p, s, m) - exact(1, s, m)
                check(d % (p*p) == p*y, (s, p, m, d, y))
                if m and not y:
                    roots.append(m)
            check(sum(c) % p == residue(-4*w, p), (s, p, c))
            if 1 in roots:
                hits[f"{s},{p}"] = roots
            if not any(c):
                uniform.append([s, p])
            tables.append([s, p, c, roots])
    check(len(tables) == 160 and uniform == [[4, 7]], uniform)
    check(hits == {"4,7": list(range(1, 7)), "5,23": [1], "6,13": [1],
                   "9,11": [1, 7], "10,11": [1, 7], "12,19": [1, 5]}, hits)
    check(22*len(primes(97)) == 506 and zeros, zeros)
    return dict(polynomials=tables, uniform=uniform, simple_W_zeros=zeros,
                W_pairs=506, max_valuation=1)


def scan():
    ps = primes(15000)
    check(len(ps) == 1752, len(ps))
    hits = []
    for p in ps:
        inv = [0, 1]
        for i in range(2, p):
            inv.append(- (p//i) * inv[p % i] % p)
        u, total = 1, 0
        prefixes = {}
        for k in range(1, p//2+1):
            u = u*(2*k-1)*inv[2*k] % p
            total = (total + 4*u*inv[k]) % p
            if k in (p//3, p//4):
                prefixes[k] = total
        check(total == 8*((pow(2, p-1, p*p)-1)//p) % p, p)
        for s in (3, 4):
            if total == prefixes[p//s]:
                q = p*p
                b = sum(comb(2*k, k)*pow(k*4**(k-1), -1, q)
                        for k in range(p//s+1, p//2+1)) % q
                hits.append([s, p, b])
    check(hits == [[4, 7, 42], [3, 3109, 3805416]], hits)
    return dict(primes=len(ps), limit=15000, hits_mod_square=hits)


def value(n, s, m, p, depth):
    """Track unit and valuation separately through the adjacent-term ratio."""
    q = p**depth
    unit, v = pow(-4, n, q), 0
    total = unit
    for k in range(1, n+1):
        num = (n-k+1)*2*(2*k-1)
        den = -4*k*k
        for i in range(s*k-s+1, s*k+1):
            num *= m*n+i
            den *= i
        if not num:
            break
        while num % p == 0:
            num //= p
            v += 1
        while den % p == 0:
            den //= p
            v -= 1
        check(v >= 0, (n, s, m, k))
        unit = unit*num*pow(den, -1, q) % q
        total = (total + unit*p**v) % q
    return total


def order(x, p, cap):
    return sum(x % p**i == 0 for i in range(1, cap+1))


def predictions():
    rows = []
    for p in (3089, 3109, 3119):
        for m in (-2, -1, 0, 1, 2, 7, 137, 2026):
            d = (value(p, 3, m, p, 3) - value(1, 3, m, p, 3)) % p**3
            v = order(d, p, 3)
            check(v == (3 if not m else 2 if p == 3109 else 1), (p, m, d))
            rows.append([p, m, d, v])
    return rows


def cancellation():
    # The trace of y² = x³+1 over F5 vanishes, so B=A.
    p, depth = 5, 16
    q = p**depth
    check(sum(1 for x in range(p) for y in range(p)
              if (y*y-x**3-1) % p == 0) == p, "trace")
    vals = [value(p**r, 3, 1, p, depth) for r in range(7)]
    d = [0] + [(y-x) % q for x, y in zip(vals, vals[1:])]
    check([order(x, p, depth) for x in d[1:]] == [1, 3, 4, 6, 7, 9], d)
    a = [0]*3 + [(d[r]+p**3*d[r-2]) % q for r in range(3, 7)]
    rows = []
    for r in (5, 6):
        tail = p**5*a[r-2] % q
        out = (a[r]+tail) % q
        orders = [order(x, p, depth) for x in (a[r], tail, out)]
        check(orders == [5*r//2-2]*2 + [3*r-4], (r, orders))
        rows.append([r, a[r], tail, out, orders])
    return dict(modulus=q, differences=d[1:], stages=rows)


def main():
    result = dict(grid=grids(), scan=scan(), delta_mod_cube=predictions(),
                  Q21=cancellation())
    result.update(checks=checks, failures=0)
    path = Path(__file__).with_name("BALA_CARRY_HARMONIC_UNIQUENESS_CERT.json")
    data = (json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n").encode()
    path.write_bytes(data)
    print(checks, "checks, 0 failures", hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
