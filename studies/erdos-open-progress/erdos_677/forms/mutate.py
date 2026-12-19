"""Run after compiling check.cpp to ./check. All mutations use fresh copies."""
from pathlib import Path
import sys
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
program = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else root / "check"
data = (root / "cert" / "17.hex").read_bytes()
row, tail = data.split(b"\n", 1)

with TemporaryDirectory(dir=root) as folder:
    work = Path(folder)
    (work / "bounds").write_bytes((root / "bounds").read_bytes())
    (work / "cert").mkdir()
    path = work / "cert" / "17.hex"

    def check(body, reason=None):
        path.write_bytes(body)
        result = run([program, "17"], cwd=work, capture_output=True)
        if reason is None:
            if result.returncode != 0 or not result.stdout.endswith(b" PASS\n"):
                raise RuntimeError("unmodified certificate failed", result)
        elif result.returncode != 1 or reason not in result.stderr:
            raise RuntimeError("expected rejection", reason, result)

    check(data)
    print("Unmodified k=17 accepted")
    count = 0
    for field in (6, 7, 8):
        for delta in (-1024, -5, -3, -2, -1, 1, 2, 3, 5, 1024):
            f = row.split()
            f[field] = format(int(f[field], 16) + delta, "x").encode()
            check(b" ".join(f) + b"\n" + tail, b"strict separation failed")
            count += 1
    print(f"Coefficient perturbations rejected {count}/{count}")

    mutations = [
        (data.replace(b" 64 80 ", b" 65 80 ", 1), b"gap or overlap"),
        (row + b"\n" + data, b"gap or overlap"),
        (tail, b"gap or overlap"),
        (data.replace(b"17 2 1 ", b"17 1 1 ", 1), b"unexpected or repeated ratio"),
        (data.replace(b"17 2 1 ", b"17 4 2 ", 1), b"unexpected or repeated ratio"),
        (data.replace(b"17 2 1 ", b"18 2 1 ", 1), b"wrong length"),
    ]
    for modified, reason in mutations:
        check(modified, reason)
    print(f"Structural mutations rejected {len(mutations)}/{len(mutations)}")
    count += len(mutations)
    print(f"Overall {count}/{count} PASS")
