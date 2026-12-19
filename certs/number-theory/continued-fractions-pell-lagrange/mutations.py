"""Change one arithmetic rule at a time and require a specific rejection."""

import os
import shlex
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"
NATIVE = ROOT / "native"
PYTHON = [sys.executable, "-I", "-O", "-B", "-W", "error"]

# Original fragment, replacement and expected verifier diagnostic.
PY_MUTANTS = [
    ('"block": block', '"block": block[:-1] + [root]', "palindrome"),
    ('"states": states', '"states": states + states', "period length"),
    ("a * p + r", "a * p + r + 1", "matrix step"),
    ("a * q + s", "a * q + s + 1", "matrix step"),
    ("p * s - r * q", "p * s + r * q", "determinant"),
    ("p * p - d * q * q", "p * p + d * q * q", "norm"),
    ("2 if minus else 1", "1 if minus else 1", "fundamental solution"),
    ('"negative": minus', '"negative": minus or (1, 0)', "even period"),
    ("p % 4 == 3", "p % 4 == 1", "obstruction list"),
    ("x * v + y * u", "x * v - y * u", "binomial power"),
    ("p * p - p * q - q * q", "p * p + p * q - q * q", "Cassini"),
    ("t + 1, t", "t + 2, t", "golden enclosure"),
]

SCALAR = [
    ("a * p1 + p2", "a * p1 - p2"),
    ("a * q1 + q2", "a * q1 - q2"),
    ("p * q1 - (uint128)p1", "p * q1 + (uint128)p1"),
    ("p * p - (uint128)(d * q)", "p * p + (uint128)(d * q)"),
]

SIMD = [
    ("upper(bottom)", "lower(bottom)"),
    ("upper(left), upper(right)", "upper(left), upper(left)"),
    ("vmul32(a, upper(prev))", "vmul32(a, lower(prev))"),
    ("small_product(dq, q)", "small_product(q, q)"),
]
BORROW = {
    "avx2": ("vadd(high, mask)", "vsub(high, mask)"),
    "avx512": ("_mm512_cmplt_epu64_mask(x, y)", "_mm512_cmplt_epu64_mask(y, x)"),
}


def change(source, old, new):
    if source.count(old) != 1 or old == new:
        raise ValueError(f"mutation site is not unique: {old}")
    return source.replace(old, new)


def python_tests(temp):
    original = (ROOT / "generate.py").read_text()
    shutil.copy(ROOT / "verify.py", temp)
    for old, new, reason in PY_MUTANTS:
        (temp / "generate.py").write_text(change(original, old, new))
        subprocess.run([*PYTHON, "generate.py", "--write"], cwd=temp,
                       stdout=subprocess.DEVNULL, check=True)
        test = subprocess.run([*PYTHON, "verify.py"], cwd=temp, capture_output=True, text=True)
        if test.returncode != 1 or test.stderr.strip() != f"rejected: {reason}":
            raise RuntimeError(f"expected rejection for {old}: {test.stderr}")
    return len(PY_MUTANTS)


def native_tests(temp, mode):
    compiler = shlex.split(os.environ["CC"])
    strict = shlex.split(os.environ["STRICT"])
    flags = shlex.split(os.environ["SAN"]) if mode == "san" else ["-O3"]
    linker = [*flags, "-no-pie"] if mode == "san" else []
    objects = ["check", "scalar", "avx2", "avx512"]
    killed = 0
    for target, name in [("scalar", "scalar"), ("avx2", "AVX2"), ("avx512", "AVX-512F")]:
        arch = shlex.split(os.environ["ARCH_" + target])
        # Keep the included header beside its source so a header fault is local
        # to the one translation unit being rebuilt.
        source = (NATIVE / f"{target}.c").read_text()
        header = (NATIVE / "simd.h").read_text()
        sites = SCALAR if target == "scalar" else [*SIMD, BORROW[target]]
        for old, new in sites:
            code = change(source, old, new) if old in source else source
            arithmetic = header if old in source else change(header, old, new)
            (temp / "simd.h").write_text(arithmetic)
            (temp / "fault.c").write_text(code)
            subprocess.run([*compiler, *strict, *flags, *arch, "-I", NATIVE, "-c",
                            "fault.c", "-o", "fault.o"], cwd=temp, check=True)
            others = [BUILD / mode / f"{key}.o" for key in objects if key != target]
            subprocess.run([*compiler, *linker, "fault.o", *others, "-o", "test"], cwd=temp, check=True)
            test = subprocess.run([temp / "test", BUILD / "vectors.bin"],
                                  capture_output=True, text=True)
            if test.returncode != 1 or not test.stderr.startswith(f"mismatch {name} row="):
                raise RuntimeError(f"expected {name} mismatch for {old}: {test.stderr}")
            killed += 1
    return killed


if __name__ == "__main__":
    with TemporaryDirectory(dir=BUILD) as directory:
        workspace = Path(directory)
        py = python_tests(workspace)
        print(f"Python mutations killed: {py}/{len(PY_MUTANTS)}", flush=True)
        total = len(SCALAR) + len(BORROW) * (len(SIMD) + 1)
        for variant in ("opt", "san"):
            native = native_tests(workspace, variant)
            print(f"native mutations killed ({variant}): {native}/{total}", flush=True)
