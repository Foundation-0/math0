"""Count by orbit walking, residue enumeration, and a modular return walk."""

import argparse
from hashlib import sha256
import json
import os
import stat
import sys


PUBLIC = frozenset("""
README.md MANUSCRIPT.md verify_quadratic_beta_laws.py independent_oracle.py
mutate_quadratic_beta_laws.py verify_bundle.py CERTIFICATES.json
BUNDLE_RECEIPT.json SHA256SUMS.txt
""".split())


class FailedCheck(Exception):
    pass


class GuardReject(Exception):
    pass


def demand(test, reason):
    if not test:
        raise FailedCheck(reason)


def inspect_path(name, leaf_test):
    address = os.fspath(name)
    if not os.path.isabs(address):
        address = os.path.join(os.getcwd(), address)
    prefix = os.path.sep
    parts = [part for part in address.split(os.path.sep) if part and part != "."]
    mode = os.lstat(prefix).st_mode
    for index, part in enumerate(parts):
        candidate = os.path.join(prefix, part)
        try:
            mode = os.lstat(candidate).st_mode
        except OSError as error:
            raise GuardReject("missing path component") from error
        if stat.S_ISLNK(mode):
            raise GuardReject("symbolic link")
        if index < len(parts) - 1 and not stat.S_ISDIR(mode):
            raise GuardReject("intermediate component")
        prefix = os.path.dirname(prefix) if part == ".." else candidate
    if not leaf_test(mode):
        raise GuardReject("wrong file type")
    return prefix


def inspect_bundle(location):
    inspect_path(__file__, stat.S_ISREG)
    folder = inspect_path(location, stat.S_ISDIR)
    for name in sorted(PUBLIC):
        inspect_path(os.path.join(folder, name), stat.S_ISREG)
    try:
        entries = frozenset(os.listdir(folder))
    except OSError as error:
        raise GuardReject("unreadable bundle directory") from error
    if entries != PUBLIC:
        raise GuardReject("directory contents")
    return folder


def compare(a, b, m):
    # Opposite coefficient signs make the conjugate have the sign of a.
    value = a or b
    orientation = (value > 0) - (value < 0)
    if a * b >= 0:
        return orientation
    norm = a * a + m * a * b - b * b
    return orientation * ((norm > 0) - (norm < 0))


def rectangle(u, v, s, t, m, q):
    if compare(u, v, m) < 0:
        return False
    if compare(q - u, -v, m) <= 0:
        return False
    low_band = compare(-m * q - u, q - v, m) > 0
    if compare(q - s, -t, m) <= 0:
        return False
    if low_band:
        return compare(s, t + q, m) >= 1
    return compare(s - q, t + q, m) >= 1


def admissible(point, m, q):
    a, b = point
    return rectangle(a, b, a + m * b, -b, m, q)


def step(point, m, q):
    a, b = point
    constant, slope = b, m * b + a
    lower, upper = 0, m + 1
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if compare(constant - middle * q, slope, m) >= 0:
            lower = middle
        else:
            upper = middle
    return constant - lower * q, slope


def integer_ceiling(b, m):
    # Locate ceil(-b beta) between the two consecutive integer bounds for beta.
    ends = (-b * m, -b * (m + 1))
    lower, upper = min(ends) - 1, max(ends)
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if compare(middle, b, m) < 0:
            lower = middle
        else:
            upper = middle
    return upper


def cycles(m, q):
    visited = set()
    periodic = set()
    for b in range(q):
        threshold = integer_ceiling(b, m)
        for residue in range(q):
            point = (threshold + (residue - threshold) % q, b)
            track = {}
            while point not in track and point not in visited:
                demand(len(track) <= 32 * q * q, "walk left the bounded lattice")
                track[point] = len(track)
                point = step(point, m, q)
            if point in track:
                periodic.update(p for p, index in track.items() if index >= track[point])
            visited.update(track)
    return periodic


def orbit_rows(m, q, limit):
    periodic = cycles(m, q)
    region = set()
    for b in range(-2 * q, 2 * q + 1):
        low = integer_ceiling(b, m)
        region.update((a, b) for a in range(low, low + q) if admissible((a, b), m, q))
    demand(periodic == region, "rectangles and periodic points differ")
    demand(len({(a % q, b % q) for a, b in periodic}) == len(periodic) == q * q,
           "residue classes are not represented once")
    following = {point: step(point, m, q) for point in periodic}
    demand(set(following.values()) == periodic, "the periodic points do not permute")
    endpoints = following.copy()
    residues = [(a, b) for b in range(q) for a in range(q)]
    image = [(b, (a + m * b) % q) for a, b in residues]
    rows = []
    witness = None
    for n in range(1, limit + 1):
        kernel = {point for point, end in zip(residues, image) if point == end}
        fixed = sorted(point for point, end in endpoints.items() if point == end)
        demand({(a % q, b % q) for a, b in fixed} == kernel, "orbit and kernel residues differ")
        total = len(kernel)
        rational = sum(b == 0 for a, b in kernel)
        demand(total == len(fixed) and rational == sum(b == 0 for a, b in fixed),
               "fixed counts disagree")
        rows.append([m, n, q, total, rational])
        if (m, n, q) == (1, 4, 5):
            a, b = 1, 0
            for _ in range(n):
                a, b = b, a + b
            pivot = a - 1
            demand(pivot == 1, "unit pivot in witness matrix")
            # Subtract b times the first row and then b times the first column.
            diagonal = abs(a - 1 + b - b * b)
            demand((total, rational, diagonal) == (5, 1, 5), "fixed point witness")
            witness = {"factors": [pivot, diagonal], "states": [list(p) for p in fixed]}
        image = [(b, (a + m * b) % q) for a, b in image]
        endpoints = {point: following[end] for point, end in endpoints.items()}
    return rows, witness


def ambient_hit(a, b, q):
    return b % q == 0 and (a - 1) % q == 0


def suborder_hit(a, b, q, f):
    return b % (f * q) == 0 and (a - 1) % q == 0


def return_times(h, q):
    s, f = 1, 0
    for _ in range(h):
        s, f = f, s + f
    modulus = f * q
    u, v, w = s % modulus, f % modulus, (s + f) % modulus
    x, y = 1, 0
    ambient = None
    for index in range(1, modulus * modulus + 1):
        x, y = (u * x + v * y) % modulus, (v * x + w * y) % modulus
        if ambient is None and ambient_hit(x, y, q):
            ambient = index
        if suborder_hit(x, y, q, f):
            demand(ambient is not None and index % ambient == 0, "inconsistent return times")
            multiplier = index // ambient
            demand(f % multiplier == 0, "return multiplier does not divide the conductor")
            return [h, q, f, ambient, f // multiplier, index]
    raise FailedCheck("modular walk exhausted")


def edge_tests():
    demand(rectangle(0, 0, 0, 0, 1, 2), "zero must be included")
    demand(not rectangle(2, 0, 0, 0, 1, 2), "one must be excluded")
    demand(not rectangle(-2, 2, -2, 0, 1, 2), "split lies in the high rectangle")
    demand(not rectangle(0, 0, 0, -2, 1, 2), "open low bottom")
    demand(not rectangle(-2, 2, 2, -2, 1, 2), "open high bottom")
    demand(not rectangle(0, 0, 2, 0, 1, 2), "open top")
    demand(not admissible((-2, 2), 1, 2), "the split is transient")
    demand(step((-2, 2), 1, 2) == (0, 0), "digit at the split")


def report(probe):
    edge_tests()
    fixed = []
    witness = None
    cases = ((1, 5, 4), (1, 4, 3)) if probe else (
        (m, q, 24) for m in range(1, 7) for q in range(1, 21)
    )
    for m, q, limit in cases:
        rows, test = orbit_rows(m, q, limit)
        fixed += rows
        if test is not None:
            witness = test
    demand(witness is not None, "fixed point witness absent")
    checks = {(1, 3): [1, 8, 1, 8], (3, 2): [2, 1, 1, 2], (3, 4): [2, 2, 2, 2],
              (5, 5): [5, 4, 1, 20], (9, 2): [34, 1, 17, 2], (15, 5): [610, 4, 122, 20],
              (25, 5): [75025, 4, 15005, 20], (25, 25): [75025, 4, 3001, 100]}
    lattice = sorted(checks) if probe else (
        (h, q) for h in range(1, 26, 2) for q in range(2, 101)
    )
    orders = []
    for h, q in lattice:
        result = return_times(h, q)
        if (h, q) in checks:
            demand(result[2:] == checks[h, q], "return witness disagrees")
        orders.append(result)
    return dict(conductor=orders, fixed=fixed, format=1, witness=witness)


class InvalidCertificate(Exception):
    pass


def reject_float(token):
    raise ValueError("decimal or nonfinite number in certificate")


def serial(data):
    return (json.dumps(data, separators=(",", ":"), sort_keys=True) + "\n").encode()


def read_certificate(folder, expected):
    with open(os.path.join(folder, "CERTIFICATES.json"), "rb") as stream:
        payload = stream.read()
    try:
        document = json.loads(payload.decode("utf-8", errors="strict"),
                              parse_constant=reject_float, parse_float=reject_float)
    except ValueError as problem:
        raise InvalidCertificate("invalid certificate JSON") from problem
    if serial(document) != payload or payload != expected:
        raise InvalidCertificate("certificate content does not agree with enumeration")


def main():
    arguments = argparse.ArgumentParser(description=__doc__)
    arguments.add_argument("--root", default=os.path.dirname(__file__) or ".")
    switches = arguments.add_mutually_exclusive_group()
    for name in ("--check", "--math", "--probe", "--probe-certificate", "--emit", "--emit-probe"):
        switches.add_argument(name, action="store_true")
    options = arguments.parse_args()
    try:
        folder = inspect_bundle(options.root)
    except GuardReject as problem:
        print("GUARD-REJECT:", problem)
        return 12
    try:
        result = report(options.probe or options.emit_probe or options.probe_certificate)
    except FailedCheck as problem:
        print("MATH-REJECT:", problem)
        return 10
    blob = serial(result)
    if options.emit or options.emit_probe:
        sys.stdout.buffer.write(blob)
        return 0
    if not (options.math or options.probe):
        try:
            read_certificate(folder, blob)
        except InvalidCertificate as problem:
            print("CERT-REJECT:", problem)
            return 11
    print(json.dumps(dict(report_sha256=sha256(blob).hexdigest(), fixed_rows=len(result["fixed"]),
                          conductor_rows=len(result["conductor"])), sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
