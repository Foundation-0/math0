"""Reject single-site kernel faults and corrupt reflection streams."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


# Original expression, replacement and first failing length or batch size.
FAULTS = {
    "scalar": [
        ("below += h < up", "below += h <= up", "path length at 1"),
        ("k <= n; ++k)\n        segner", "k < n; ++k)\n        segner", "sequence prefix at 1"),
        ("motzkin += c[k]", "motzkin += c[0]", "sequence prefix at 5"),
    ],
    "avx2": [
        ("_mm256_andnot_si256(up, prev)", "_mm256_and_si256(up, prev)", "path length at 2"),
        ("_mm256_slli_epi64(cross, 32)", "_mm256_slli_epi64(cross, 31)", "sequence prefix at 24"),
        ("_mm256_add_epi64(m,", "_mm256_sub_epi64(m,", "sequence prefix at 4"),
    ],
    "avx512f": [
        ("_mm512_min_epi64(h, next)", "_mm512_max_epi64(h, next)", "path length at 3"),
        ("_mm512_slli_epi64(cross, 32)", "_mm512_slli_epi64(cross, 31)", "sequence prefix at 24"),
        ("_mm512_add_epi64(m,", "_mm512_sub_epi64(m,", "sequence prefix at 8"),
    ],
}


def reject(command, diagnostic, data=None):
    run = subprocess.run(command, input=data, capture_output=True, timeout=30)
    if run.returncode != 1 or run.stderr != f"FAIL {diagnostic}\n".encode():
        raise RuntimeError(f"expected {diagnostic}, got status {run.returncode}, {run.stderr!r}")


def check_streams(binary):
    pairs = Path("data/reflection.jsonl").read_bytes()
    cmd = [binary, "--reflection"]
    clean = subprocess.run(cmd, input=pairs, stdout=subprocess.PIPE, check=True, timeout=30)
    rows = pairs.count(b"\n")
    if f"PASS packed reflections={rows}" not in clean.stdout.decode().splitlines():
        raise RuntimeError("missing reflection baseline")
    last_word = json.loads(pairs.rstrip().rsplit(b"\n", 1)[1])[1]
    reject(cmd, "reflection dataset at 2", pairs.replace(b"[1,2,1,0]", b"[1,2,1,1]", 1))
    reject(cmd, f"reflection dataset at {last_word}", pairs[:-1])
    reject(cmd, f"reflection trailing data at {rows}", pairs + b"[]\n")
    print("PASS corrupt reflection streams=3")
    return {line.split()[1] for line in clean.stdout.decode().splitlines()
            if line.startswith("PASS ") and "differing_bits=0" in line}


def check_kernels(engines, compiler, tmp):
    if "scalar" not in engines or engines - FAULTS.keys():
        raise RuntimeError(f"unexpected native baseline {engines}")
    source = Path("native/kernels.c").read_text(encoding="utf-8")
    obj, src, exe = tmp / "verify.o", tmp / "kernels.c", tmp / "verify"
    subprocess.run([*compiler, "-c", "native/verify.c", "-o", obj], check=True)
    for name, cases in FAULTS.items():
        if name not in engines:
            print(f"SKIP {name} source mutations (unsupported)")
            continue
        for before, after, failure in cases:
            if source.count(before) != 1:
                raise RuntimeError(f"expected one site for {before!r}")
            src.write_text(source.replace(before, after), encoding="utf-8")
            subprocess.run([*compiler, "-Inative", src, obj, "-o", exe], check=True)
            reject([exe], f"{name} {failure}")
        print(f"PASS {name} source mutations={len(cases)} (path, Segner, Motzkin)")


if __name__ == "__main__":
    if len(sys.argv) < 3:
        raise SystemExit("usage: mutate.py BINARY COMPILER [FLAGS ...]")
    with TemporaryDirectory() as directory:
        check_kernels(check_streams(sys.argv[1]), sys.argv[2:], Path(directory))
