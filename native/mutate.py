"""Exercise the native parser's failure paths with isolated single faults."""

import argparse
import subprocess
import tempfile
from pathlib import Path

CONTROL = (b"M 2047 2 2046 1 1\n"
           b"M 18446744073709551615 18446744073709551615 0 1 0\n"
           b"P 31 10 3 1\n"
           b"K 561 11 1\n"
           b"END 4\n")


def mutants():
    mismatch = "fixture disagrees with independent arithmetic"
    for before, after, reason in (
        (b"M 2047", b"X 2047", "bad row tag or missing footer"),
        (b"M 2047", b"M -2047", "expected unsigned decimal"),
        (b"M 2047", b"M 2048", "invalid modulus"),
        (b"M 2047", b"M 1", "invalid modulus"),
        (b"18446744073709551615", b"18446744073709551616", "decimal overflow"),
        (b"2046 1 1", b"2046 1", "missing delimiter"),
        (b"2046 1 1", b"2046 0 1", mismatch),
        (b"2046 1 1", b"2046 1 0", mismatch),
        (b"P 31 10 3 1", b"P 31 10 3 0", mismatch),
        (b"K 561 11 1", b"K 561 11 0", mismatch),
        (b"K 561 11 1", b"P 31 10 3 1", "missing fixture coverage"),
        (b"END 4\n", b"", "bad row tag or missing footer"),
        (b"END 4\n", b"END 5\n", "bad count or trailing data"),
        (b"END 4\n", b"END 4\n\x00", "bad count or trailing data"),
    ):
        yield CONTROL.replace(before, after, 1), reason


def check(binary):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input"
        path.write_bytes(CONTROL)
        subprocess.run([binary, path], stdout=subprocess.DEVNULL, check=True)
        cases = list(mutants())
        for number, (payload, reason) in enumerate(cases, 1):
            path.write_bytes(payload)
            result = subprocess.run([binary, path], capture_output=True, text=True)
            if result.returncode != 1 or result.stderr != f"native check failed ({reason})\n":
                raise RuntimeError(f"unexpected result on mutation {number} {result!r}")
    print(f"native fixture mutations rejected={len(cases)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    check(parser.parse_args().binary.resolve())
