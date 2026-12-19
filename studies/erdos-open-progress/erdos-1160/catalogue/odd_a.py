"""Certify mixed odd orders by recursively growing feasible multiplicity shapes."""
import json
from math import factorial, prod
from pathlib import Path


def audit():
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    if prod(primes) <= 2**60:
        raise ValueError("insufficient prime list")
    supply = json.loads(Path(__file__).with_name("certificate.json").read_bytes())["orbit_supply"]
    budget = {k: supply[k-2]**6 if k <= 26 else 1 << (12*k*k*(k-6)//27)
              for k in range(13, 61)}
    stats = {k: [0, None, None] for k in budget}

    def visit(e, minimum):
        if len(e) > 1:
            s = sum(e)
            words = factorial(s) // prod(factorial(j) for j in e)
            label6 = (words << (s-len(e)))**6
            coeff = [j*j-1 + 3*(s-j) for j in e]
            c = max(coeff)
            w = sorted((j*(c-h) for j, h in zip(e, coeff)), reverse=True)
            divisor = prod(p**v for p, v in zip(primes, w))
            for k in range(max(13, minimum.bit_length()), 61):
                left, right = label6 << (k*c), budget[k] * divisor
                if right < left:
                    raise ArithmeticError((e, k))
                bits = right.bit_length() - left.bit_length()
                bits -= int((left << bits) > right)
                rec = stats[k]
                rec[0] += 1
                if rec[1] is None or (bits, e) < (rec[1], rec[2]):
                    rec[1:] = bits, e
        p = primes[len(e)]
        for j in range(1, (e[-1] if e else 38) + 1):
            value = minimum*p**j
            if value >= 1 << 60:
                break
            visit(e + (j,), value)

    visit((), 1)
    return [[k, *record] for k, record in stats.items()]


if __name__ == "__main__":
    print(json.dumps(audit(), separators=(",", ":")))
