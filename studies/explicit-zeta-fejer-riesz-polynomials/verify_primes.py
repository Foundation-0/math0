"""Independent proof checks for the finite integer range. No generated code import."""

from fractions import Fraction
from itertools import accumulate
from math import isqrt

BOUND = 100_000_000
NEXT = 100_000_007
Q = 10**27
ERR = 2_000_000
D = 10**9
U = 10**6


def check(ok, where):
    if not ok:
        raise ValueError("finite-range certificate failed at " + where)


def integer_tree(obj):
    if type(obj) is int:
        return True
    if type(obj) is list:
        return all(map(integer_tree, obj))
    if type(obj) is dict:
        return all(map(integer_tree, obj.values()))
    return False


def shape(data):
    check(type(data) is dict and integer_tree(data), "schema")
    check(
        {k: v for k, v in data.items() if k != "bins"}
        == {"limit": BOUND, "next": NEXT, "norm_scale": D, "value_scale": U, "R": [5558691, U]},
        "header",
    )
    rows = data.get("bins")
    check(type(rows) is list and len(rows) == 8, "bins")
    fields = {
        "end",
        "pi",
        "M",
        "gap",
        "theta",
        "psi",
        "window",
        "theta_min",
        "theta_max",
        "psi_min",
        "psi_max",
        "M_abs_min",
        "M_abs_max",
        "exp_upper",
        "C_upper",
    }
    for j, row in enumerate(rows):
        check(type(row) is dict and set(row) == fields, "keys")
        check(row["end"] == 10 ** (j + 1), "endpoint")
        for name in fields:
            value = row[name]
            if name in {"M", "pi", "exp_upper", "C_upper", "end"}:
                check(type(value) is int, name)
            elif name in {"theta_min", "psi_min", "theta_max", "psi_max"}:
                check(
                    type(value) is list and len(value) == 3 and all(type(x) is int for x in value),
                    name,
                )
                check(0 <= value[2] - value[1] <= 1, name)
            else:
                check(
                    type(value) is list and len(value) == 2 and all(type(x) is int for x in value),
                    name,
                )
    check(
        rows[-1]["gap"] == [47326693, 47326913]
        and max(r["gap"][1] - r["gap"][0] for r in rows[:-1]) < 220,
        "Lander and Parkin, Table I",
    )
    return rows


def prime_flags():
    # The flag at k describes 2k+1. Mark composites starting at p^2.
    size = (NEXT + 1) // 2
    f = bytearray(b"\1") * size
    f[0] = 0
    for p in range(3, isqrt(NEXT) + 1, 2):
        if f[p // 2]:
            first = p * p // 2
            f[first::p] = bytes((size - 1 - first) // p + 1)
    check(2 * f.find(1, BOUND // 2) + 1 == NEXT, "next prime")
    return f


def mobius(f):
    # For odd n store sum floor(log2 p), plus a parity bit and a square flag.
    # Missing a factor > 10000 leaves a deficit >= 13 bits. With no missing
    # factor the deficit is <= 7 by the bound on the number of prime factors.
    odd = bytearray(BOUND // 2)
    for p in range(3, isqrt(BOUND) + 1, 2):
        if not f[p // 2]:
            continue
        increment = p.bit_length() - 1
        step = bytes(255 if x >= 64 else ((x ^ 32) + increment) for x in range(256))
        odd[p // 2 :: p] = odd[p // 2 :: p].translate(step)
        square = p * p
        odd[square // 2 :: square] = b"\xff" * ((BOUND // square + 1) // 2)
    for k in range(BOUND.bit_length()):
        first = (1 << k) // 2
        last = 1 << k
        signs = bytes(
            0 if x >= 64 else 255 if (x >= 32) != (k - x % 32 >= 13) else 1 for x in range(256)
        )
        odd[first:last] = odd[first:last].translate(signs)
    mu = bytearray(BOUND + 1)
    mu[1::2] = odd
    mu[2::4] = odd[: BOUND // 4].translate(bytes((-k) % 256 for k in range(256)))
    return mu


def check_mertens(f, rows):
    mu = mobius(f)
    seq = memoryview(mu).cast("b")
    start, m = 1, 0
    for row in rows:
        stop = row["end"] + 1
        best, value = row["M_abs_max"]
        check(start <= best < stop, "M maximizer domain")
        num = value * value
        first_zero, found = None, False
        for k in range(start, stop, 512):
            end = min(k + 512, stop)
            up = mu.count(1, k, end)
            down = mu.count(255, k, end)
            # Every running sum is in [m-down, m+up]. Check points separately
            # if the whole block does not certify a strict inequality.
            cap = max(up + m, down - m)
            if first_zero is not None and cap * cap * best < k * num:
                m += up - down
                continue
            partial = accumulate(seq[k:end], initial=m)
            for n, m in enumerate(partial, k - 1):
                if n < k:
                    continue
                if not m and first_zero is None:
                    first_zero = n
                lhs, rhs = m * m * best, n * num
                if n == best:
                    check(m == value, "M maximizer value")
                    found = True
                elif lhs > rhs or (lhs == rhs and n < best):
                    raise ValueError("M bound or tie rule")
        check(found and m == row["M"], "M endpoint")
        check(row["M_abs_min"] == [first_zero, 0], "M minimum")
        start = stop


def logarithms():
    # Tabulate log m by telescoping log(m/(m-1)).
    table = [0, 0]
    for m in range(2, 32768):
        y = 2 * m - 1
        den = y
        total = table[-1]
        for j in range(1, 67, 2):
            increment = 2 * Q // (j * den)
            total += increment
            if not increment:
                # Tail from this term is < 9/8 units.
                break
            den *= y * y
        table.append(total)
    check(table[10] + ERR < 2302586 * Q // U, "log(10) bound")
    return table


def log_prime(p, table):
    s = p.bit_length() - 15
    if s <= 0:
        return table[p]
    m = p >> s
    base = m << s
    u, v = p - base, p + base
    # 2 atanh(u/v) to order five. The remainder is smaller than 1/Q.
    a, b = u * u, v * v
    return (
        table[m]
        + s * table[2]
        + (2 * Q * u * (15 * b * b + 5 * a * b + 3 * a * a)) // (15 * b * b * v)
    )


def exp_check(row, j):
    r = 5558691
    if j:
        z = isqrt((j * 2302586 * U * U - 1) // r) + 1
    else:
        z = (U * U + 2 * r - 1) // (2 * r)
    check(0 < z < 2 * U, "exponential domain")
    t = Fraction(z, U)
    term = total = Fraction(1)
    for i in range(1, 21):
        term *= t / i
        total += term
    upper = total + term * t / 21 / (1 - t / 22)
    e = row["exp_upper"]
    check(e - 1 < total * U <= upper * U <= e, "exponential")
    amp = max(-row["psi_min"][1], row["psi_max"][2])
    c = row["C_upper"]
    scale = D**2 * 10**j
    check((c - 1) ** 2 * scale < (amp * e) ** 2 <= c * c * scale, "finite envelope")


def signed_square(v):
    return v * abs(v)


def bracket(total, terms):
    return [total * U // Q, -(-(total + terms * ERR) * U // Q)]


class Record:
    def __init__(self, row, key, minimum):
        self.x, self.low, self.high = row[key]
        self.minimum = minimum
        self.cut = signed_square(self.high if minimum else self.low) * (Q // D) ** 2
        self.found = False

    def visit(self, n, total, terms):
        error = total - n * Q
        if n == self.x:
            scale = n * (Q // D) ** 2
            check(signed_square(self.low) * scale <= signed_square(error), "lower endpoint")
            check(
                signed_square(error + terms * ERR) <= signed_square(self.high) * scale,
                "upper endpoint",
            )
            check(self.high - self.low == int(terms > 0), "exact value")
            self.found = True
        elif self.minimum:
            if error * abs(error) <= n * self.cut:
                raise ValueError("uncertified minimum")
        else:
            error += terms * ERR
            if error * abs(error) >= n * self.cut:
                raise ValueError("uncertified maximum")


def check_chebyshev(f, rows):
    logs = logarithms()
    powers = {}
    for p in range(2, isqrt(BOUND) + 1):
        if p == 2 or (p % 2 and f[p // 2]):
            n = p * p
            while n <= BOUND:
                powers[n] = log_prime(p, logs)
                n *= p
    pending = sorted(powers, reverse=True)
    pending.insert(0, NEXT + 1)
    power = pending.pop()
    p = 2
    count = jumps = theta = psi = 0
    a = 1
    for j, row in enumerate(rows):
        b = row["end"]
        exp_check(row, j)
        tmin = Record(row, "theta_min", True)
        tmax = Record(row, "theta_max", False)
        pmin = Record(row, "psi_min", True)
        pmax = Record(row, "psi_max", False)
        largest = left = right = window = width = 0
        n = a
        edge = b - b // 10
        while True:
            if n > a:
                tmin.visit(n - 1, theta, count)
                pmin.visit(n - 1, psi, jumps)
            if n > b:
                break
            if n == p:
                delta = log_prime(n, logs)
                theta += delta
                count += 1
                p = 2 * f.find(1, (n + 1) // 2) + 1
                if p - n > largest:
                    largest, left, right = p - n, n, p
            elif n == power:
                delta = powers[n]
                power = pending.pop()
            else:
                check(n == a, "jump order")
                delta = 0
            if delta:
                jumps += 1
                psi += delta
                if n > edge:
                    window += delta
                    width += 1
            tmax.visit(n, theta, count)
            pmax.visit(n, psi, jumps)
            n = min(p, power, b + 1)
        check(tmin.found and tmax.found and pmin.found and pmax.found, "extremizers")
        check(row["pi"] == count and row["gap"] == [left, right], "primes and gaps")
        check(row["theta"] == bracket(theta, count), "theta")
        check(row["psi"] == bracket(psi, jumps), "psi")
        check(row["window"] == bracket(window, width), "window")
        a = b + 1


def verify(data):
    rows = shape(data)
    flags = prime_flags()
    check_chebyshev(flags, rows)
    check_mertens(flags, rows)


if __name__ == "__main__":
    import json

    def invalid_number(_):
        raise ValueError("only integers accepted")

    def distinct_keys(pairs):
        obj = dict(pairs)
        check(len(obj) == len(pairs), "duplicate key")
        return obj

    with open("results/primes.json", encoding="utf-8") as stream:
        verify(
            json.load(
                stream,
                parse_float=invalid_number,
                parse_constant=invalid_number,
                object_pairs_hook=distinct_keys,
            )
        )
    print("Prime certificate passed through 100000000")
