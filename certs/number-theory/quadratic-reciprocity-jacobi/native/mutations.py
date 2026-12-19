"""External negative tests for the native verifier and compiled arithmetic."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

VECTORS = Path("data/native.jsonl")
BINARY = Path("build/verify")


def expect_failure(binary, path, reason):
    run = subprocess.run([binary, path], capture_output=True, timeout=15)
    if run.returncode != 1 or reason not in run.stderr:
        raise ValueError(f"expected {reason!r}, got {run.returncode}, {run.stderr!r}")


def corrupt_file(folder):
    raw = VECTORS.read_bytes().splitlines(keepends=True)[0]
    row = json.loads(raw)
    path = folder / "broken.jsonl"
    bad = [b"", raw[:-1], raw + b"\0", raw.replace(b'{"a":', b'{"a":0,"a":'),
           raw.replace(b'"j":1', b'"j":01'), raw.replace(b'"j":1', b'"j":true')]
    for key, value in (("a", 2**63), ("a", -(2**63) - 1), ("base", 2**64),
                       ("other", -1), ("n", 0), ("n", 1), ("n", 46)):
        bad.append((json.dumps({**row, key: value}, separators=(",", ":")) + "\n").encode())
    for record in bad:
        path.write_bytes(record)
        expect_failure(BINARY, path, b"FAIL ")
    for key in row:
        changed = {**row, key: row[key] ^ (2 if key == "n" else 1)}
        path.write_text(json.dumps(changed, separators=(",", ":")) + "\n", encoding="ascii")
        expect_failure(BINARY, path, b"FAIL output mismatch")
    return len(bad) + len(row)


def substitute(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"stale fault site {old!r}")
    return text.replace(old, new)


def test_mutant(folder, name, source, link, backend):
    src = folder / name
    src.write_text(source, encoding="ascii")
    exe = folder / "mutant"
    subprocess.run([*sys.argv[1:], "-Inative", src, link, "build/verify.o", "-o", exe],
                   check=True, timeout=30)
    expect_failure(exe, VECTORS, backend + b" row ")


def corrupt_code(folder):
    scalar = Path("native/scalar.c").read_text(encoding="ascii")
    changes = [
        ("u & n & 2", "u & n & 1"),
        ("& 3) == 3", "& 3) == 1"),
        ("(__uint128_t)a * b", "a * b"),
        ("pass |= (y == m - 1)", "pass |= (y == 1)"),
    ]
    for old, new in changes:
        test_mutant(folder, "scalar.c", substitute(scalar, old, new), "build/simd.o", b"scalar")
    detected = len(changes)
    available = subprocess.check_output([BINARY, VECTORS], timeout=15)
    simd = Path("native/simd.c").read_text(encoding="ascii")
    template = Path("native/lanes.inc").read_text(encoding="ascii")
    for backend, lanes in ((b"avx2", 4), (b"avx512f", 8)):
        if backend + b" rows=" not in available:
            continue
        for old, new in (("KEEP(swap, AND(x, y))", "KEEP(swap, XOR(x, y))"),
                         ("KEEP(FN(less)(hi, correction), n)", "ZERO()")):
            # Corrupt only the named backend, so a different failure cannot mask it.
            altered = substitute(template, old, new)
            text = f'#if LANES == {lanes}\n{altered}\n#else\n#include "original.inc"\n#endif\n'
            (folder / "lanes.inc").write_text(text, encoding="ascii")
            (folder / "original.inc").write_text(template, encoding="ascii")
            test_mutant(folder, "simd.c", simd, "build/scalar.o", backend)
            detected += 1
    return detected


if __name__ == "__main__":
    with TemporaryDirectory(dir="build") as tmp:
        inputs = corrupt_file(Path(tmp))
        code = corrupt_code(Path(tmp))
        print(f"Native negative tests PASS file_faults={inputs} compiled_mutants={code}")
