"""Compare Bareiss with Leibniz and replay custom resultants through the CLIs."""

import hashlib
import itertools
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
from core import Reader, check, const, parse, ring, var
from elimination import bareiss, resultant_certificate, sylvester, verify


def leibniz(matrix):
    total = const(0)
    for perm in itertools.permutations(range(len(matrix))):
        if any(not row[j] for row, j in zip(matrix, perm)):
            continue
        inversions = sum(a > b for a, b in itertools.combinations(perm, 2))
        term = const((-1)**inversions)
        for row, j in zip(matrix, perm):
            term *= row[j]
        total += term
    return total


def check_matrices():
    count = 0
    for prime in (0, 2, 3, 5):
        ring(2, prime)
        x, y, zero = var(0), var(1), const(0)
        matrices = [
            [], [[x]], [[zero, y], [x, y]], [[x, y], [x, y]],
            [[x, y, y], [x, y, x], [zero, x, y]],
            [[x, y, x+y], [x**2, x*y, y], [y, x, x*y]],
        ]
        for matrix in matrices:
            check(bareiss(matrix) == leibniz(matrix), "determinant disagreement")
            count += 1
    return count


def custom_records():
    ring(3)
    x, y, z = map(var, range(3))
    cases = [
        ((y+1)*x + Fraction(2, 3), (z-1)*x + Fraction(1, 2)),
        (x**2 + y*x + z, x - 1),
        (x**2 + y**2, x**2 - z),
        ((x-y)*(x+z), (x-y)*(x**2+z)),
        ((x**2+1)*(x+z), (x**2+1)*(x+y)),
        (x**4 - y, x**3 - z),
    ]
    lines = ["CERT1"]
    for size, (f, g) in enumerate(cases, 2):
        body = resultant_certificate(f, g)
        result = parse(body[1].split()[1])
        check(result == leibniz(sylvester(f, g)), "Sylvester disagreement")
        lines.extend([f"@ res custom_sylvester_{size} 3 0", *body, "end"])
    data = ("\n".join(lines) + "\n").encode("ascii")
    reader = Reader(data)
    for kind, name in reader.records():
        verify(kind, name, reader)
    return data, len(cases)


def main(executables):
    matrices = check_matrices()
    data, count = custom_records()
    expected = f"verified {count} {hashlib.sha256(data).hexdigest()}\n".encode("ascii")
    if executables:
        (ROOT / "build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            path = Path(directory) / "custom.cert"
            path.write_bytes(data)
            for exe in executables:
                p = subprocess.run([exe, path], capture_output=True)
                check(p.returncode == 0 and p.stdout == expected and not p.stderr,
                      f"custom resultant verification failed for {exe} {p.stderr!r}")
    print(f"passed {matrices} matrices and {count} custom resultants")


if __name__ == "__main__":
    main(sys.argv[1:])
