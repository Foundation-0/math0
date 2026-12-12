"""Compile and run single-fault source variants in a disposable directory."""
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent

# Each substitution must compile, run and fail at the specified check.
PYTHON = (
    ("codes.py", "q ** dim) * table", "q ** dim + 1) * table", "MacWilliams identity"),
    ("codes.py", "coset = words.copy()", "coset = set()", "rank deficiency"),
    ("krawtchouk.py", "table = [[1]", "table = [[-1]", "independent table disagreement"),
    ("delsarte.py", 'row["floor"] != num // den', 'row["floor"] != (num+den-1) // den', "wrong integer obstruction"),
    ("delsarte.py", "max(values[d:]) > 0", "max(values[d:]) >= 0", "dual sign violation"),
    ("classical.py", "return [d-i for", "return [d+i for", "polynomial has wrong shape"),
    ("nonlinear.py", "abs(walsh) != 4", "abs(walsh) != 8", "non-bent difference"),
    ("drift.py", "a + int(2*b > unit", "a + int(2*b < unit", "no false positive"),
)
NATIVE = (
    ("engine.c", "budget = INT64_MAX", "budget = UINT64_MAX", "unsafe accumulation"),
    ("engine.c", "a[j] += factor", "a[j] -= factor", "matrix output differs"),
    ("engine.c", "y[i] = sum;", "y[i] = sum ^ 1;", "matrix output differs"),
    ("engine.c", "valid &= y[i] <= 0", "valid &= y[i] < 0", "witness signs"),
    ("engine.c", "valid &= p->x[j] >= 0", "valid &= p->x[0] >= 0", "negative coefficient"),
    ("engine.c", "out->words[i] ^ code", "out->words[i] | code", "binary word order"),
)
VECTOR = {
    "avx2": ("simd.h", "_mm256_xor_si256", "_mm256_or_si256", "binary output differs"),
    "avx512f": ("simd.h", "_mm512_xor_si512", "_mm512_or_si512", "binary output differs"),
}


def probe(directory):
    # Read the published inputs directly. No hash or byte comparison can
    # accidentally kill a mutant before its mathematical check runs.
    sys.path.insert(0, str(directory))
    import classical
    import codes
    import delsarte
    import drift
    import krawtchouk
    import nonlinear
    import json

    def read(stem):
        return [json.loads(line) for line in
                (ROOT / "data" / (stem + ".jsonl")).read_bytes().splitlines()]

    matrix = krawtchouk.recurrence
    if matrix(7, 2) != krawtchouk.binomial(7, 2):
        raise ValueError("independent table disagreement")
    lp = read("delsarte")
    codes.verify(read("codes"), matrix)
    delsarte.verify(lp, matrix)
    classical.verify(read("classical"), lp, matrix)
    nonlinear.verify(read("nonlinear"), lp)
    drift.verify(read("drift"), matrix)


def trial(directory, case, command, compiler=None):
    name, old, new, expected = case
    path = directory / name
    text = path.read_text(encoding="utf-8")
    if text.count(old) != 1 or old == new:
        raise ValueError(f"stale mutation in {name}: {old}")
    path.write_text(text.replace(old, new), encoding="utf-8")
    try:
        if compiler:
            subprocess.run(compiler, cwd=directory, check=True, timeout=60)
        result = subprocess.run(command, cwd=directory, text=True,
                                capture_output=True, timeout=30)
        if result.returncode != 1 or expected not in result.stderr.strip().split("\n")[-1]:
            raise ValueError(f"unexpected outcome in {name}: {old}\n{result.stderr}")
    finally:
        path.write_text(text, encoding="utf-8")


def test(directory, cc):
    for src in [*ROOT.glob("*.py"), *(ROOT / "native").glob("*.h"), ROOT / "native/engine.c"]:
        shutil.copyfile(src, directory / src.name)
    command = [sys.executable, "-I", "-B", "-W", "error", str(Path(__file__).resolve()),
               "--probe", str(directory)]
    subprocess.run(command, check=True)
    for case in PYTHON:
        trial(directory, case, command)

    compiler = shlex.split(cc) + ["-std=c11", "-O1", "-Wall", "-Wextra", "-Wpedantic",
                                  "-Werror", "engine.c", "-o", "test-engine"]
    subprocess.run(compiler, cwd=directory, check=True)
    engine = ["./test-engine"]
    baseline = subprocess.run(engine, cwd=directory, check=True, capture_output=True, text=True)
    simd = [case for isa, case in VECTOR.items() if f"native {isa} PASS" in baseline.stdout]
    for case in [*NATIVE, *simd]:
        trial(directory, case, engine, compiler)
    print(f"source mutations PASS python={len(PYTHON)} native={len(NATIVE)+len(simd)} "
          f"unavailable={len(VECTOR)-len(simd)}")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--probe"]:
        probe(Path(sys.argv[2]))
    else:
        with TemporaryDirectory() as tmp:
            test(Path(tmp), sys.argv[1] if len(sys.argv) > 1 else "cc")
