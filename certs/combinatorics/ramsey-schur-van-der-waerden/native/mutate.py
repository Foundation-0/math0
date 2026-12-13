"""Compile single-site defects and require a precise oracle failure for each."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory


EDITS = (
    ("triangle", "BOTH(present(up[i], j), common)", "common"),
    ("clique", "BOTH(present(tri, k), BOTH(tri, up[k]))", "BOTH(tri, up[k])"),
    ("clique", "BOTH(tri, up[k])", "tri"),
    ("3-AP", "SHR(bits, 2 * d)", "SHR(bits, d)"),
    ("4-AP", "SHR(bits, 3 * d)", "SHR(bits, 2 * d)"),
    ("Schur", "from(x - 1)", "from(x)"),
    ("Schur", "present(bits, x - 1)", "present(bits, x)"),
)
FLAGS = {"scalar": [], "avx2": ["-mavx2"], "avx512f": ["-mavx512f"]}
BUILD = Path("build")
FIXTURES = (BUILD / "fixtures.txt").read_bytes()
SOURCE = Path("native/detect.c").read_text(encoding="ascii")


def test_kernel(job):
    path, (kind, before, after) = job
    if SOURCE.count(before) != 1:
        raise ValueError(f"ambiguous edit {before}")
    others = [BUILD / f"{p}.o" for p in FLAGS if p != path]
    with TemporaryDirectory(dir=BUILD) as work:
        code, binary = Path(work) / "mutant.c", Path(work) / "mutant"
        code.write_text(SOURCE.replace(before, after), encoding="ascii")
        run([*sys.argv[1:], *FLAGS[path], "-I", "native", code, BUILD / "verify.o",
             *others, "-o", binary], check=True)
        result = run([binary], input=FIXTURES, capture_output=True, timeout=15)
        prefix = f"bit mismatch {path} {kind} ".encode("ascii")
        if result.returncode != 2 or not result.stderr.startswith(prefix):
            raise ValueError(f"wrong result for {path} {before} -> {after}: {result!r}")


def test_parser():
    records = FIXTURES.splitlines(keepends=True)
    graph = next(row for row in records if row.startswith(b"G 5 "))
    mask = next(row for row in records if row.startswith(b"A 1 "))
    tests = [
        b"", b"".join(records[:-1]), FIXTURES + graph, FIXTURES[:-1],
        FIXTURES.replace(graph, b"G 5 1 0 0 0 0 0 0 0 0\n"),  # loop
        FIXTURES.replace(graph, b"G 5 2 0 0 0 0 0 0 0 0\n"),  # asymmetric
    ]
    for row in (b"A 1 2 0 0 0", b"A 1 1 0 1 0", b"A 1 1 0 0 0 1",
                b"A 1 -1 0 0 0", b"A 1 18446744073709551616 0 0 0",
                b"A 65 0 0 0 0", b"X 1 1 0 0 0"):
        tests.append(FIXTURES.replace(mask, row + b"\n"))
    for binary in ("verify", "sanitised"):
        for index, bad in enumerate(tests):
            result = run([BUILD / binary], input=bad, capture_output=True, timeout=15)
            if result.returncode != 1 or result.stderr != b"Invalid or inconsistent certificate fixture\n":
                raise ValueError(f"fixture test {index} failed in {binary}: {result!r}")
    print(f"Invalid native streams rejected in each build: {len(tests)}/{len(tests)}")


if __name__ == "__main__":
    test_parser()
    jobs = [(path, edit) for path in FLAGS for edit in EDITS]
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(test_kernel, jobs))
    print(f"Native kernel mutations killed: {len(jobs)}/{len(jobs)}")
