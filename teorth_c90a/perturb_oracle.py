"""Bound the change over eighteen moduli by summing a lower bound on the deficit."""

import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

PIN = "5d5b71771a6b115f152cc7798a1fefd3faf9951d9c733213e4e5c11049bfe707"
UNIT = 1 << 128


def require(condition, message):
    if not condition:
        raise ValueError(message)


def all_primes(bound):
    table = bytearray([1]) * (bound + 1)
    for i in range(2, isqrt(bound) + 1):
        if table[i]:
            table[i * i :: i] = bytes((bound - i * i) // i + 1)
    return [i for i in range(2, bound + 1) if table[i]]


def costs(source):
    primes = all_primes(source["P_1"])
    require(len(primes) == source["pi_P1"] == 664579, "prime count")
    initial = source["P0"]
    require(primes[: len(initial)] == initial, "initial prime support")
    finite = [p for p in primes if 31 < p <= source["P_R"]]
    delta = {
        p: Fraction(d, source["delta_scale"])
        for p, d in zip(finite, source["deltas_num"], strict=True)
    }
    c = {p: 1 / (1 - d) for p, d in delta.items()}

    # Pass backwards from the tail. At prime p the state already bounds
    # future stages strictly after p. Round up once per prime.
    tail = Fraction(source["delta_tail_num"], source["delta_tail_den"])
    alpha = Fraction(3001, 15000) / (1 - tail)
    require(alpha < 1, "divergent second moment")
    upper = 1 / (4 * tail * (1 - tail) * 225 * len(primes) * (1 - alpha))
    require(upper <= Fraction(1, 50_000_000), "tail factor")
    state = -(-UNIT // 50_000_000)
    future = {}
    band = 3
    for p in reversed(primes):
        if p < 37:
            break
        if p <= source["P_R"]:
            if p < 13100:
                future[p] = Fraction(state, UNIT)
            d, b = delta[p].as_integer_ratio()
        else:
            while band and p <= source["mid_breaks"][band - 1]:
                band -= 1
            d, b = source["mid_deltas_num"][band], source["mid_deltas_den"]
        require(0 < d < b, "bad delta")
        amount = UNIT * b * b + state * 4 * d * b * (3 * p - 1)
        state -= (-amount) // (4 * d * (b - d) * (p - 1) ** 2)
    return primes, delta, c, future


def lower_deficit(primes, delta, c, future, m, p):
    """Only h with positive deficit need to appear in the distribution."""
    a = Fraction(3 * p - 1, (p - 1) ** 2) + Fraction(1, p)
    num, den = (c[p] * a * future[p]).as_integer_ratio()
    proper = sum(1 for d in range(1, m) if m % d == 0)
    boundary = (delta[p] + Fraction(proper, p)) * (p - 1)
    cut = min(isqrt((den - 1) // num), (boundary.numerator - 1) // boundary.denominator)
    require(cut >= 1, "empty deficit range")
    pmf = [0] * (cut + 1)
    pmf[1] = UNIT
    for r in primes:
        if r >= p:
            break
        shift = 0
        while m % r == 0:
            shift += 1
            m //= r
        # Given T_r >= v_r(m) > 0, the excess exponent is ordinary
        # geometric even at r = 37. Its factor c_r was charged outside.
        u, v = (1 if shift else c.get(r, 1)).as_integer_ratio()
        mass = (UNIT * (v * r - u)) // (v * r)
        nxt = [0] * (cut + 1)
        for d in range(1 + shift, cut + 1):
            if mass == 0:
                break
            for h in range(1, cut // d + 1):
                if pmf[h]:
                    nxt[h * d] += (pmf[h] * mass) // UNIT
            if d == 1 + shift:
                mass = (UNIT * u * (r - 1)) // (v * r * r)
            else:
                mass //= r
        pmf = nxt
    require(m == 1 and sum(pmf) <= UNIT, "conditioned law")
    return Fraction(sum(w * (den - num * h * h) for h, w in enumerate(pmf)), UNIT * den)


def evaluate(path):
    payload = Path(path).read_bytes()
    require(hashlib.sha256(payload).hexdigest() == PIN, "source hash")
    source = json.loads(payload)
    primes, delta, c, future = costs(source)
    result = {13090: Fraction(1, 13090)}
    print(13090, "ceil(cost * 10^30)", -(-(10**30) // 13090))
    for n in range(13082, 13100):
        if n == 13090:
            continue
        p = max(r for r in future if n % r == 0)
        m = n // p
        require(m % p != 0, "largest prime not simple")
        discount = lower_deficit(primes, delta, c, future, m, p)
        value = c[p] * (1 - discount) / n
        for r in c:
            if m % r == 0:
                value *= c[r]
        result[n] = value
        print(n, "ceil(cost * 10^30)", -(-value * 10**30 // 1), flush=True)
    total = sum(result.values())
    require(total < Fraction("0.000335173962"), "cost exceeds target")
    print("ceil(sum * 10^30)", -(-total * 10**30 // 1))
    return total


if __name__ == "__main__":
    evaluate(sys.argv[1])
