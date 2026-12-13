"""Build the four certificate tables with exact arithmetic."""

import argparse
import json
from fractions import Fraction
from math import gcd, prod
from pathlib import Path


DATA = Path(__file__).resolve().parent / "data"


def factor(n):
    """Return prime exponents by trial division."""
    powers = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            powers[p] = powers.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        powers[n] = 1
    return powers


def mobius(powers):
    return 0 if any(e > 1 for e in powers.values()) else (-1) ** len(powers)


def divisors(n):
    return (d for d in range(1, n + 1) if n % d == 0)


def arithmetic():
    mu, phi = [0], [0]
    mertens = tau_sum = 0
    for n in range(1, 1025):
        powers = factor(n)
        mu.append(mobius(powers))
        phi.append(prod((p - 1) * p ** (e - 1) for p, e in powers.items()))
        tau = prod(e + 1 for e in powers.values())
        big_omega = sum(powers.values())
        mertens += mu[n]
        tau_sum += tau
        yield {
            "n": n,
            "epsilon": int(n == 1),
            "one": 1,
            "mu": mu[n],
            "id": n,
            "id2": n * n,
            "phi": phi[n],
            "tau": tau,
            "sigma": prod((p ** (e + 1) - 1) // (p - 1) for p, e in powers.items()),
            "sigma2": prod((p ** (2 * e + 2) - 1) // (p * p - 1) for p, e in powers.items()),
            "liouville": (-1) ** big_omega,
            "mangoldt": next(iter(powers)) if len(powers) == 1 else 1,
            "omega": len(powers),
            "big_omega": big_omega,
            "mertens": mertens,
            "mu_floor": sum(mu[k] * (n // k) for k in range(1, n + 1)),
            "phi_floor": sum(phi[k] * (n // k) for k in range(1, n + 1)),
            "tau_sum": tau_sum,
        }


def times_binomial(poly, d):
    """Multiply by x^d - 1, storing the constant coefficient first."""
    result = [0] * (len(poly) + d)
    for i, c in enumerate(poly):
        result[i + d] += c
        result[i] -= c
    return result


def exact_quotient(numerator, denominator):
    if denominator[-1] != 1 or len(numerator) < len(denominator):
        raise ValueError("expected a monic divisor of at most the dividend degree")
    remainder = numerator.copy()
    quotient = [0] * (len(numerator) - len(denominator) + 1)
    for shift in reversed(range(len(quotient))):
        leading = remainder[shift + len(denominator) - 1]
        quotient[shift] = leading
        for i, c in enumerate(denominator):
            remainder[shift + i] -= leading * c
    if any(remainder):
        raise ArithmeticError("nonzero polynomial remainder")
    return quotient


def cyclotomic():
    for n in range(1, 121):
        numerator, denominator = [1], [1]
        for d in divisors(n):
            sign = mobius(factor(n // d))
            if sign == 1:
                numerator = times_binomial(numerator, d)
            elif sign == -1:
                denominator = times_binomial(denominator, d)
        yield {"n": n, "coeffs": exact_quotient(numerator, denominator)}


def ramanujan():
    for q in range(1, 49):
        values = [
            sum(d * mobius(factor(q // d)) for d in divisors(gcd(q, n)))
            for n in range(1, q + 1)
        ]
        yield {"q": q, "values": values}


def inverse(f, limit):
    """Solve f * g = epsilon in increasing order of n."""
    g = [Fraction(0), Fraction(1) / f(1)]
    for n in range(2, limit + 1):
        rest = sum(f(d) * g[n // d] for d in divisors(n) if d > 1)
        g.append(-rest / f(1))
    return g


def inverses():
    limit = 128
    columns = {
        "unit": inverse(lambda n: n, limit),
        "negative": inverse(lambda n: n - 2, limit),
        "double": inverse(lambda n: n + 1, limit),
        "minus_three": inverse(lambda n: n - 4, limit),
        "rational": inverse(lambda n: Fraction(n, 2), limit),
    }
    for n in range(1, limit + 1):
        row = {"n": n}
        for name, g in columns.items():
            row[name] = [g[n].numerator, g[n].denominator]
        yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare bytes without writing")
    args = parser.parse_args()
    if not args.check:
        DATA.mkdir(exist_ok=True)
    for table in (arithmetic, cyclotomic, ramanujan, inverses):
        path = DATA / (table.__name__ + ".jsonl")
        payload = "".join(
            json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
            for row in table()
        ).encode("ascii")
        if args.check:
            if not path.is_file() or path.read_bytes() != payload:
                raise SystemExit(f"missing or different data/{path.name}")
        else:
            path.write_bytes(payload)
        print(f"data/{path.name} rows={len(payload.splitlines())}")


if __name__ == "__main__":
    main()
