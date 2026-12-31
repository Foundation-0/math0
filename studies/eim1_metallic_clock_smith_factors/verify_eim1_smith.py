"""Enumerate periodic states with integer arithmetic and write their certificate."""

import argparse
import json
import os
import stat
import sys
from collections import Counter
from math import isqrt
from pathlib import Path


class MathRejection(Exception):
    """An exact mathematical check failed."""


class CertificateRejection(Exception):
    """The saved certificate differs from the computed result."""


class EnvironmentRefusal(Exception):
    """The script path or Python environment is not acceptable."""


def require(condition, check):
    if not condition:
        raise MathRejection(check)


def sign(a, b, m):
    """Sign of a + b beta from a signed comparison of integer squares."""
    u = 2 * a + m * b
    if u * b >= 0:
        return (u + b > 0) - (u + b < 0)
    comparison = u * u - (m * m + 4) * b * b
    return (1 if u > 0 else -1) * (1 if comparison > 0 else -1)


def floor_field(a, b, m, q):
    """Floor of (a + b beta)/q, including negative irrational terms."""
    radical_floor = isqrt(b * b * (m * m + 4))
    if b < 0:
        radical_floor = -radical_floor - 1
    return (2 * a + m * b + radical_floor) // (2 * q)


def conjugate(a, b, m):
    return a + m * b, -b


def in_domain(state, m, q):
    return domain_coordinates(state, conjugate(*state, m), m, q)


def domain_coordinates(real, twin, m, q):
    a, b = real
    if sign(a, b, m) < 0 or sign(a - q, b, m) >= 0:
        return False
    ya, yb = twin
    if sign(ya - q, yb, m) >= 0:
        return False
    if sign(a + m * q, b - q, m) >= 0:
        return sign(ya - q, yb + q, m) > 0
    return sign(ya, yb + q, m) > 0


def step(state, m, q):
    a, b = state
    u, v = b, a + m * b
    digit = floor_field(u, v, m, q)
    return u - q * digit, v


def predecessor(state, m, q):
    a, b = state
    ya, yb = conjugate(a, b, m)
    if sign(ya - m * q, yb + q, m) > 0:
        digit = 0
    else:
        digit = 1 + floor_field(m * q - ya, -q - yb, m, q)
    shifted = a + digit * q
    return b - m * shifted, shifted


def lattice_states(m, q):
    states = set()
    for b in range(-2 * q + 1, 2 * q):
        first = -floor_field(0, b, m, 1)
        for a in range(first, first + q):
            if in_domain((a, b), m, q):
                states.add((a, b))
    return states


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def smith_rows(m, max_n):
    # Iterate beta powers in the basis 1, beta.
    a, b = 1, 0
    for n in range(1, max_n + 1):
        a, b = b, a + m * b
        lower = a - 1
        upper = a + m * b - 1
        det = lower * upper - b * b
        trace = a + a + m * b
        require(det == (0 if n % 2 else 2) - trace, "trace and signed determinant")
        require(det < 0, "determinant sign")
        first = gcd(b, lower)
        require(first > 0 and (-det) % (first * first) == 0, "Smith divisibility")
        second = (-det) // first
        yield n, lower, b, upper, det, first, second


def kernel_size(q, first, second):
    return gcd(q, first) * gcd(q, second)


def rational_size(q, first):
    return gcd(q, first)


def residue(state, q):
    a, b = state
    return a % q, b % q


def kernel_contains(key, q, lower, middle, upper):
    a, b = key
    return (lower * a + middle * b) % q == 0 and (middle * a + upper * b) % q == 0


def boundary_checks(m, q):
    # Each vertical line fixes x, and each horizontal line fixes its conjugate.
    cases = [
        ((0, 0), True),                       # x = 0
        ((-m * q, q), False),                # x = c, y = -beta
        ((q, 0), False),                     # x = 1, y = 1
        (((1 - m) * q, q), False),           # y = 1 - beta
    ]
    cases.extend((((-j * q, q), False) for j in range(m + 1)))  # y = -c-j
    for state, expected in cases:
        require(in_domain(state, m, q) == expected, "lattice boundary")
    require(step((-m * q, q), m, q) == (0, 0), "step at c")
    require(in_domain((q - 1, 0), m, q), "rational upper edge")
    require(not in_domain((-1, 0), m, q), "negative real edge")
    wall = -2 * m * q, 2 * q
    left = -m * q, q
    zero, one = (0, 0), (2 * q, 0)
    bottom, shoulder, between = (0, -2 * q), (2 * q, -2 * q), (q, -2 * q)
    planar = [
        (zero, zero, True), (one, zero, False), ((-1, 0), zero, False),
        (left, bottom, False), (left, between, True), (left, shoulder, True),
        (wall, between, False), (wall, shoulder, False), (wall, (3 * q, -2 * q), True),
        (left, one, False), (wall, one, False), (wall, (2 * q - 1, 0), True),
    ]
    for real, twin, expected in planar:
        require(domain_coordinates(real, twin, m, 2 * q) == expected, "planar rectangle edge")
    return len(cases) + 3 + len(planar)


def transient_checks(m, q, states):
    count = 0
    for b in range(-5 * q, 5 * q + 1):
        first = -floor_field(0, b, m, 1)
        for a in range(first, first + q):
            state = a, b
            seen = set()
            while state not in states and state not in seen:
                seen.add(state)
                state = step(state, m, q)
            require(state in states, "entry from sampled strip")
            count += 1
    return count


def period_histogram(states, forward):
    remaining = set(states)
    histogram = Counter()
    while remaining:
        start = min(remaining)
        state = start
        length = 0
        while state in remaining:
            remaining.remove(state)
            length += 1
            state = forward[state]
        require(state == start, "orbit closes at its start")
        histogram[length] += length
    return sorted(histogram.items())


def period_one(m, q):
    # d/(beta-1) = d(1-m+beta)/m, with 0 <= d < m.
    return {(p * (1 - m), p) for digit in range(m) if (q * digit) % m == 0
            for p in (q * digit // m,)}


def check_domain(m, q, counts):
    states = lattice_states(m, q)
    require(len(states) == q * q, "domain cardinality")
    keys = {residue(state, q) for state in states}
    require(len(keys) == q * q, "one state per residue class")
    forward = {state: step(state, m, q) for state in states}
    require(set(forward.values()) == states, "forward permutation")
    for state, target in forward.items():
        require(predecessor(target, m, q) == state, "explicit inverse")
        a, b = state
        require(residue(target, q) == (b % q, (a + m * b) % q), "quotient action")
    counts["boundaries"] += boundary_checks(m, q)
    counts["domains"] += 1
    counts["states"] += len(states)
    if q <= 4:
        counts["transient_starts"] += transient_checks(m, q, states)
    return states, forward


def return_rows(m, q, states, forward, powers, counts):
    image = {state: state for state in states}
    rows = []
    for n, lower, middle, upper, det, first, second in powers:
        image = {state: forward[target] for state, target in image.items()}
        fixed = {state for state, target in image.items() if target == state}
        if n == 1:
            require(fixed == period_one(m, q), "period-one state set")
        classes = {residue(state, q) for state in fixed}
        brute = {(a, b) for a in range(q) for b in range(q)
                 if kernel_contains((a, b), q, lower, middle, upper)}
        require(classes == brute, "fixed classes equal the enumerated kernel")
        require(len(fixed) == kernel_size(q, first, second), "orbit vs Smith count")
        rational = {a for a, b in fixed if b == 0}
        require(rational == set(range(0, q, q // gcd(q, first))), "rational return grid")
        rows.append([m, n, q, det, first, second, len(fixed), len(rational)])
        counts["returns"] += 1
    return rows


def verify(quick=False):
    counts = dict.fromkeys(("boundaries", "domains", "states", "transient_starts",
                            "returns", "smith_matrices", "smith_probes"), 0)
    domains, returns, probes = [], [], []
    modulus_cases = range(1, 7) if quick else range(1, 13)
    m_cases = range(1, 4) if quick else range(1, 7)
    for m in m_cases:
        powers = list(smith_rows(m, 24))
        counts["smith_matrices"] += len(powers)
        moduli = list(modulus_cases)
        if m == 1:
            moduli += [16] if quick else [16, 18, 24, 48, 72, 144]
            require(powers[23][-2:] == (144, 720), "golden age 24")
            require(powers[3][-3:] == (-5, 1, 5), "golden age 4")
        for q in moduli:
            states, forward = check_domain(m, q, counts)
            histogram = period_histogram(states, forward)
            domains.append([m, q, [[length, size] for length, size in histogram]])
            rows = return_rows(m, q, states, forward, powers, counts)
            require(all(row[-2] == sum(size for length, size in histogram if row[1] % length == 0)
                        for row in rows), "cycle lengths vs iterated returns")
            returns.extend(rows)
        if m == 1:
            _, lower, middle, upper, det, first, second = powers[23]
            for q in (180, 240, 720, 1440):
                count = kernel_size(q, first, second)
                if not quick:
                    brute = 0
                    for a in range(q):
                        la, ma = lower * a, middle * a
                        for b in range(q):
                            if (la + middle * b) % q == 0 and (ma + upper * b) % q == 0:
                                brute += 1
                    require(brute == count, "large modulus kernel enumeration")
                probes.append([m, 24, q, det, first, second, count, rational_size(q, first)])
                counts["smith_probes"] += 1
    return {"counts": counts, "results": {"domains": domains, "returns": returns,
                                         "smith_probes": probes}}


def certificate_bytes(report):
    return (json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def check_certificate(data, report):
    if data != certificate_bytes(report):
        raise CertificateRejection("certificate bytes differ from the exact replay")


def bundle_directory():
    """Return the script directory, refusing any symlinked path component."""
    supplied = Path(__file__).absolute()
    for component in (supplied, *supplied.parents):
        if stat.S_ISLNK(os.lstat(component).st_mode):
            raise EnvironmentRefusal("symlinked script path: " + str(component))
    return supplied.resolve().parent


def main():
    if sys.version_info < (3, 10):
        print("Python 3.10 or newer is required", file=sys.stderr)
        return 4
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="replay and verify the saved certificate")
    mode.add_argument("--write", action="store_true", help="replace the saved certificate")
    args = parser.parse_args()
    try:
        path = bundle_directory().joinpath("CERTIFICATES.json")
        report = verify()
        if args.write:
            path.write_bytes(certificate_bytes(report))
        else:
            check_certificate(path.read_bytes(), report)
    except EnvironmentRefusal as error:
        print(error, file=sys.stderr)
        return 4
    except MathRejection as error:
        print(error, file=sys.stderr)
        return 2
    except CertificateRejection as error:
        print(error, file=sys.stderr)
        return 3
    print(json.dumps(report["counts"], sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
