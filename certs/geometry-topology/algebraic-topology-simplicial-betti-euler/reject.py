"""Check the native input boundary in fresh processes on a single triangle."""

from pathlib import Path
import subprocess
import sys


TRIANGLE = b"""1
3
3 0 1 3 3 3 0
3 2 0 3 3 3 0
1 1 0 1 1 1 0
1 1 1 1
3 3 3
3 3 3
3
2 -1
3 -1
3 -2
3 -2 1
"""


def faults():
    yield b""
    yield TRIANGLE[:-3]
    yield TRIANGLE + b"1\n"
    yield TRIANGLE + b"\x00"
    yield b"x" + TRIANGLE
    yield b"9"*30 + TRIANGLE
    for old, new in (
        (b"1\n3\n", b"0\n3\n"),                  # no cases
        (b"1\n3\n", b"2\n3\n"),                  # missing case
        (b"1\n3\n", b"1\n7\n"),                  # too many levels
        (b"3 0 1", b"2049 0 1"),                 # too many vertices
        (b"3 0 1", b"-3 0 1"),
        (b"3 0 1", b"3 0 0"),                    # Betti
        (b"3 0 1 3 3 3 0", b"3 0 1 3 3 3 1"),    # connecting rank
        (b"3 2 0", b"3 1 0"),                    # rank
        (b"1 1 0 1", b"1 1 0 0"),                # counts
        (b"\n1 1 1 1\n", b"\n0 1 1 1\n"),        # Euler
        (b"\n3 3 3\n", b"\n0 3 3\n"),            # empty membership
        (b"\n3 3 3\n", b"\n4 3 3\n"),
        (b"2 -1\n", b"2 -2\n"),                  # repeated vertex
        (b"2 -1\n", b"4 -1\n"),                  # missing vertex
        (b"3 -2 1\n", b"3 2 1\n"),               # sign
        (b"3 -2 1\n", b"3 -1 1\n"),              # repeated edge
        (b"3 -2 1\n", b"3 -2 0\n"),              # zero index
        (b"3 -2 1\n", b"1 -3 2\n"),              # nonzero product
        (b"3 -2 1\n", b"3 -2 1x\n"),             # malformed token
    ):
        yield TRIANGLE.replace(old, new, 1)
    # Correct totals at every level but a missing vertex in the right part.
    yield TRIANGLE.replace(b"3 0 1 3 3 3", b"3 0 1 3 2 2").replace(
        b"\n3 3 3\n", b"\n1 3 3\n", 1).replace(b"\n1 1 1 1\n", b"\n1 1 0 0\n")


def main():
    program = Path(sys.argv[1]).resolve()

    def run(raw):
        return subprocess.run([program], input=raw, capture_output=True, timeout=15, check=False)

    control = run(TRIANGLE)
    if control.returncode or control.stderr:
        raise RuntimeError(f"native positive control failed: {control.stderr!r}")
    samples = list(faults())
    if len(set(samples)) != len(samples) or TRIANGLE in samples:
        raise RuntimeError("ineffective stream mutation")
    for i, raw in enumerate(samples, 1):
        result = run(raw)
        if (result.returncode != 1 or b"case " not in result.stderr
                or b"Sanitizer" in result.stderr or b"runtime error" in result.stderr):
            raise RuntimeError(f"expected clean rejection of stream {i}: {result.stderr!r}")
    print(f"Native stream mutations {len(samples)}/{len(samples)} rejected")


if __name__ == "__main__":
    main()
