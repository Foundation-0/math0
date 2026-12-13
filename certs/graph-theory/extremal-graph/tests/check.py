"""Full parity, arithmetic and byte-level boundary tests."""

import ast
from collections import Counter
import hashlib
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import C_VERIFY, CORPUS, DATA, DIGEST, PYTHON, ROOT, run
from densities import check_densities

sys.path.insert(0, str(ROOT / "python"))
from verify import decimal


def check_sources():
    for source in (*Path("python").glob("*.py"), *Path("tests").glob("*.py")):
        for node in ast.walk(ast.parse(source.read_bytes())):
            if isinstance(node, ast.Assert):
                raise ValueError(f"{source} uses an optimization-sensitive assertion")
            if isinstance(node, ast.Constant) and type(node.value) not in (int, bool, str, bytes, type(None)):
                raise ValueError(f"{source} contains an inexact numeric literal")


def parity():
    run([*PYTHON, "python/verify.py", "--emit"], expected=DATA)
    modes = (["-B"], ["-O", "-B"], ["-B", "-W", "error"], ["-O", "-B", "-W", "error"])
    for mode in modes:
        run([sys.executable, "-I", *mode, "python/verify.py", CORPUS],
            expected=DIGEST)
    for executable in C_VERIFY:
        run([executable, CORPUS], expected=DIGEST)
    print(f"regeneration=1 parity={len(modes) + len(C_VERIFY)} "
          f"sha256={DIGEST.decode('ascii').strip()}")


def boundaries():
    low, high = -(1 << 127), (1 << 127) - 1
    tests = 0
    for number in (low, -1, 0, 1, high):
        if decimal(str(number).encode("ascii")) != number:
            raise ValueError("decimal boundary")
        tests += 1
    bad = (b"", b"-", b"+0", b"01", b"-0", b" 1", b"1 ", b"1_0", b"\xff",
           str(low - 1).encode(), str(high + 1).encode(), b"1" * 129)
    for token in bad:
        try:
            decimal(token)
        except ValueError:
            tests += 1
        else:
            raise ValueError("invalid decimal accepted")
    limits = f"limits {low} {high} 0\n".encode("ascii")
    for binary in ("build/boundary", "build/boundary-san"):
        for length in (0, 1, 3, 55, 56, 63, 64, 65, 119, 120, 128, 4096):
            data = (bytes(range(256)) * 16)[:length]
            run([binary, "hash"], data=data, expected=hashlib.sha256(data).hexdigest().encode() + b"\n")
            tests += 1
        run([binary, "limits"], data=limits, expected=hashlib.sha256(limits).hexdigest().encode() + b"\n")
        tests += 1
        for token in bad:
            run([binary, "token"], data=b"token " + token + b"\n", reject=True)
            tests += 1
        for name in ("add", "sub", "mul", "neg", "gcd"):
            run([binary, name], reject=True)
            tests += 1
    print(f"boundary tests={tests}")


def inventory():
    tags = Counter(row.split()[0].decode("ascii") for row in DATA.splitlines())
    if tags != {
        "format": 1, "ramsey": 4, "ramsey-flip": 12, "paley-map": 1,
        "ramsey-extend": 1, "ramsey-base": 3, "ramsey-step": 4,
        "turan-degree": 1, "turan-difference": 1, "turan": 40,
        "gram": 4, "ldl": 4, "psd-control": 3, "flag3": 4, "flag4": 11,
        "goodman": 40, "moore-identity": 1, "moore-divisors": 1,
        "moore-degree": 5, "srg-graph": 5, "srg-proof": 5, "srg-flip": 4,
        "friendship-identity": 1, "windmill": 8, "end": 1,
    }:
        raise ValueError(f"unexpected certificate inventory {tags}")
    print(f"records={sum(tags.values())} tags={len(tags)} bytes={len(DATA)}")


if __name__ == "__main__":
    inventory()
    check_sources()
    parity()
    boundaries()
    check_densities(DATA)
