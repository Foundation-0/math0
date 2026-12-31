"""Check the Smith and conductor formulae using exact integer coordinates."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
from math import gcd, isqrt


FILES = (
    "README.md", "MANUSCRIPT.md", "verify_quadratic_beta_laws.py",
    "independent_oracle.py", "mutate_quadratic_beta_laws.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)


class MathReject(Exception):
    pass


class GuardReject(Exception):
    pass


def require(condition, message):
    if not condition:
        raise MathReject(message)


def checked_path(raw, directory):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    current = Path(path.anchor)
    for piece in path.parts[1:]:
        if not stat.S_ISDIR(os.lstat(current).st_mode):
            raise GuardReject("nondirectory path component")
        candidate = current.joinpath(piece)
        try:
            mode = os.lstat(candidate).st_mode
        except OSError as error:
            raise GuardReject("missing path component") from error
        if stat.S_ISLNK(mode):
            raise GuardReject("linked path component")
        current = current.parent if piece == ".." else candidate
    mode = os.lstat(current).st_mode
    if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
        raise GuardReject("unexpected path type")
    return current


def guard(root):
    checked_path(__file__, False)
    root = checked_path(root, True)
    for name in FILES:
        checked_path(root.joinpath(name), False)
    try:
        entries = {path.name for path in root.iterdir()}
    except OSError as error:
        raise GuardReject("unreadable bundle directory") from error
    if entries != set(FILES):
        raise GuardReject("unexpected directory entries")
    return root


def sign(a, b, m):
    linear = 2 * a + m * b
    if linear * b >= 0:
        return (linear + b > 0) - (linear + b < 0)
    difference = linear * linear - (m * m + 4) * b * b
    return (1 if linear > 0 else -1) * ((difference > 0) - (difference < 0))


def in_rectangles(x, y, m, q):
    a, b = x
    u, v = y
    if sign(a, b, m) < 0 or sign(a - q, b, m) >= 0:
        return False
    high = sign(a + m * q, b - q, m) >= 0
    if sign(u - q, v, m) >= 0:
        return False
    if high:
        return sign(u - q, v + q, m) > 0
    return sign(u, v + q, m) > 0


def domain(a, b, m, q):
    return in_rectangles((a, b), (a + m * b, -b), m, q)


def floor_beta_multiple(b, m):
    if not b:
        return 0
    magnitude = isqrt(b * b * (m * m + 4))
    radical_floor = magnitude if b > 0 else -magnitude - 1
    return (m * b + radical_floor) // 2


def successors(a, b, m, q):
    u, v = b, a + m * b
    for digit in range(m, -1, -1):
        if sign(u - q * digit, v, m) >= 0:
            return u - q * digit, v
    raise MathReject("greedy digit outside alphabet")


def smith(a, b, m):
    content = gcd(a, b)
    determinant = abs(a * (a + m * b) - b * b)
    require(content > 0 and determinant % (content * content) == 0, "Smith divisibility")
    return content, determinant // content


def smith_counts(factors, q):
    first, second = factors
    rational = gcd(q, first)
    total = gcd(q, first) * gcd(q, second)
    return total, rational


def lattice_rows(m, q, limit):
    states = set()
    for b in range(-2 * q, 2 * q + 1):
        start = -floor_beta_multiple(b, m)
        states.update((a, b) for a in range(start, start + q) if domain(a, b, m, q))
    require(len(states) == len({(a % q, b % q) for a, b in states}) == q * q,
            "domain representatives")
    step = {(a, b): successors(a, b, m, q) for a, b in states}
    require(set(step.values()) == states, "domain permutation")
    require(all((u % q, v % q) == (b % q, (a + m * b) % q)
                for (a, b), (u, v) in step.items()), "quotient action")
    current = {point: point for point in states}
    a, b = 1, 0
    rows = []
    witness = None
    for n in range(1, limit + 1):
        a, b = b, a + m * b
        factors = smith(a - 1, b, m)
        total, rational = smith_counts(factors, q)
        current = {point: step[end] for point, end in current.items()}
        fixed = sorted(point for point, end in current.items() if point == end)
        require(total == len(fixed), "total fixed states")
        require(rational == sum(point[1] == 0 for point in fixed), "rational fixed states")
        rows.append([m, n, q, total, rational])
        if (m, n, q) == (1, 4, 5):
            witness = {"factors": list(factors), "states": [list(point) for point in fixed]}
            require(factors == (1, 5) and (total, rational) == (5, 1), "Smith witness")
    return rows, witness


def fibonacci(n, modulus=None):
    a, b = 0, 1
    for bit in bin(n)[2:]:
        even = a * (2 * b - a)
        odd = a * a + b * b
        a, b = (even, odd) if bit == "0" else (odd, even + odd)
        if modulus is not None:
            a, b = a % modulus, b % modulus
    return a, b


def ambient_return(a, b, q):
    return a % q == 1 and b % q == 0


def phi_order(q):
    a, b = 1, 0
    for d in range(1, q * q + 1):
        a, b = b, (a + b) % q
        if ambient_return(a, b, q):
            return d
    raise MathReject("ambient walk did not return")


def conductor_return(a, b, q, f):
    return a % q == 1 and b % (q * f) == 0


def proper_prime_divisors(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def conductor_row(h, q):
    require(h > 0 and h % 2 == 1 and q >= 2, "conductor parameters")
    f, _ = fibonacci(h)
    order = phi_order(q)
    d = order // gcd(order, h)
    modulus = q * f
    b, next_b = fibonacci(h * d, modulus)
    require(b % q == 0 and b % f == 0 and (next_b - b) % q == 1,
            "ambient coordinate hypotheses")
    cancellation = gcd(f, b // q)
    period = d * (f // cancellation)
    b, next_b = fibonacci(h * period, modulus)
    require(conductor_return(next_b - b, b, q, f), "claimed conductor return")
    for p in proper_prime_divisors(period):
        b, next_b = fibonacci(h * (period // p), modulus)
        require(not conductor_return(next_b - b, b, q, f), "conductor return is not minimal")
    return [h, q, f, d, cancellation, period]


def boundaries():
    m, q = 1, 2
    inside = lambda x, y: in_rectangles(x, y, m, q)
    require(inside((0, 0), (0, 0)), "zero endpoint")
    require(not inside((q, 0), (0, 0)), "unit endpoint")
    require(not inside((-q, q), (-q, 0)), "split belongs to upper band")
    require(not inside((0, 0), (0, -q)), "low lower endpoint")
    require(not inside((-q, q), (q, -q)), "high lower endpoint")
    require(not inside((0, 0), (q, 0)), "conjugate upper endpoint")
    require(not domain(-q, q, m, q), "conjugate of the split")
    require(successors(-q, q, m, q) == (0, 0), "greedy equality at split")
    require(phi_order(3) == 8, "ambient scalar and coefficient")


PROBE_CONDUCTORS = ((1, 3), (3, 2), (3, 4), (5, 5), (9, 2), (15, 5), (25, 5), (25, 25))


def mathematical_report(probe):
    boundaries()
    rows = []
    witness = None
    grid = ((1, 5, 4), (1, 4, 3)) if probe else (
        (m, q, 24) for m in range(1, 7) for q in range(1, 21)
    )
    for m, q, limit in grid:
        records, found = lattice_rows(m, q, limit)
        rows.extend(records)
        if found is not None:
            witness = found
    require(witness is not None, "missing Smith witness")
    grid = PROBE_CONDUCTORS if probe else (
        (h, q) for h in range(1, 26, 2) for q in range(2, 101)
    )
    conductors = [conductor_row(h, q) for h, q in grid]
    known = {(1, 3): (1, 8, 1, 8), (3, 2): (2, 1, 1, 2), (3, 4): (2, 2, 2, 2),
             (5, 5): (5, 4, 1, 20), (9, 2): (34, 1, 17, 2), (15, 5): (610, 4, 122, 20),
             (25, 5): (75025, 4, 15005, 20), (25, 25): (75025, 4, 3001, 100)}
    observed = {(h, q): (f, d, g, period) for h, q, f, d, g, period in conductors}
    require(all(observed[key] == value for key, value in known.items()), "conductor witnesses")
    return {"format": 1, "fixed": rows, "conductor": conductors, "witness": witness}


def encode(report):
    return (json.dumps(report, ensure_ascii=True, sort_keys=True, separators=(",", ":"))
            + "\n").encode("utf-8")


class CertificateReject(Exception):
    pass


def reject_float(token):
    raise ValueError("noninteger JSON number")


def read_certificate(root, expected):
    raw = (root.joinpath("CERTIFICATES.json")).read_bytes()
    try:
        decoded = json.loads(raw.decode("utf-8", errors="strict"), parse_float=reject_float,
                             parse_constant=reject_float)
    except ValueError as error:
        raise CertificateReject("invalid certificate JSON") from error
    if encode(decoded) != raw or raw != expected:
        raise CertificateReject("certificate differs from the exact report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).absolute().parent)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--math", action="store_true")
    modes.add_argument("--probe", action="store_true")
    modes.add_argument("--probe-certificate", action="store_true")
    modes.add_argument("--emit", action="store_true")
    modes.add_argument("--emit-probe", action="store_true")
    args = parser.parse_args()
    try:
        root = guard(args.root)
    except GuardReject as error:
        print(f"GUARD-REJECT: {error}")
        return 12
    try:
        report = mathematical_report(args.probe or args.probe_certificate or args.emit_probe)
    except MathReject as error:
        print(f"MATH-REJECT: {error}")
        return 10
    encoded = encode(report)
    if args.emit or args.emit_probe:
        sys.stdout.buffer.write(encoded)
        return 0
    if not (args.math or args.probe):
        try:
            read_certificate(root, encoded)
        except CertificateReject as error:
            print(f"CERT-REJECT: {error}")
            return 11
    print(json.dumps({"report_sha256": hashlib.sha256(encoded).hexdigest(),
                      "fixed_rows": len(report["fixed"]), "conductor_rows": len(report["conductor"])},
                     sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
