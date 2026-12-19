"""Inject faults after serialization to exercise the native verifier end to end."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def corruptions(lines):
    # The first order is B2. The final family is the full power set in B6.
    if lines[1] != b"4 2 3" or lines[-1] != b"6 18446744073709551615 420 0":
        raise ValueError("unexpected test fixture")
    yield "truncation", lines[:-1]
    yield "trailing input", lines + [b"0"]
    for name, i, value in (
            ("negative", 0, b"-1"),
            ("overflow", 0, b"18446744073709551616"),
            ("junk", 0, b"62x"),
            ("order size", 1, b"65 2 3"),
            ("product", 1, b"4 1 3"),
            ("high bit", 2, b"16 10 12 8"),
            ("diagonal", 2, b"14 10 12 8"),
            ("antisymmetry", 2, b"15 11 12 8"),
            ("transitivity", 2, b"7 10 12 8"),
            ("redundant cover", 3, b"14 8 8 0"),
            ("missing cover", 3, b"2 8 8 0"),
            ("width gap", 4, b"2 11 4"),
            ("comparable pair", 4, b"3 11 4"),
            ("chain conflict", 4, b"6 7 8"),
            ("overlap", 4, b"6 11 12"),
            ("omission", 4, b"6 3 4"),
            ("height gap", 5, b"3 1 6 8"),
            ("incomparable pair", 5, b"7 1 6 8"),
            ("level conflict", 5, b"11 3 4 8"),
            ("distributivity", 7, b"0"),
            ("meet index", 8, b"0 0 0 4"),
            ("meet value", 9, b"0 1 1 1"),
            ("join value", 13, b"1 1 2 3"),
            ("irreducible count", 16, b"1"),
            ("predecessors", 17, b"3"),
            ("ideal list", 19, b"4 0 1 1 3"),
            ("LYM numerator", -1, b"6 18446744073709551615 419 0"),
            ("LYM verdict", -1, b"6 18446744073709551615 420 1")):
        trial = lines.copy()
        trial[i] = value
        yield name, trial


def run(executable, stream):
    lines = stream.read_bytes().splitlines()
    killed = 0
    with TemporaryDirectory(dir=stream.parent) as folder:
        trial = Path(folder) / "bad"
        for name, replacement in corruptions(lines):
            trial.write_bytes(b"\n".join(replacement) + b"\n")
            proc = subprocess.run([executable, trial], capture_output=True, timeout=10)
            if (proc.returncode != 1 or not proc.stderr.startswith(b"native error: ")
                    or len(proc.stderr.splitlines()) != 1):
                raise RuntimeError(f"{name} did not trigger a clean rejection {proc!r}")
            killed += 1
    print(f"Native stream corruptions rejected={killed}")


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]))
