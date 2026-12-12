"""R5 fault injection. Only a clean semantic discrepancy counts as a kill."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import runpy
import shlex
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

CERT = Path("certificates")
BATCH = Path("build/batch.bin")
BINARIES = (Path("build/verify"), Path("build/sanitised"))

PYTHON_FAULTS = [
    ("p % 4 == 1]", "p % 4 == 1 and p > 5]"),
    ("u % a", "(u % a) // 2"),
    ("power *= p * p", "power *= p"),
    ("e += 2", "e += 1"),
    ("n //= 4", "n //= 2"),
    ("m % 8 == 7", "m % 8 == 3"),
    ("k % 4 == 0", "k % 4 == 1"),
    ("if d % 4:", "if d % 2:"),
    ("// row.count(t)", "// 1"),
    ("return x*u - y*v", "return x*u + y*v"),
    ("2*x + d", "2*x + d - 1"),
    ("w*u + x*s + y*t - z*v", "w*u + x*s + y*t + z*v"),
    ("error(half) < error(integral)", "error(half) <= error(integral)"),
    ("hamilton(corner, b)", "hamilton(corner, a)"),
    ("norm((x, 1))", "norm((x, 2))"),
    ("norm(difference(ab, ba))", "norm(difference(ab, ab))"),
]

# A named fixture tests a weakened verifier that still accepts the original.
# Every other mutant must reject the unchanged, correct input.
C_FAULTS = [
    ("theorems", "(t * t + 1) % p != 0", "(t * t - 1) % p != 0", None),
    ("theorems", "int r = s % t;", "int r = (s % t) / 2;", None),
    ("theorems", "e % 2 == 1", "e % 2 == 0", None),
    ("theorems", "m /= 4;", "m /= 2;", None),
    ("theorems", "other != d", "other == d", None),
    ("theorems", "int x = -ROOT;", "int x = 0;", None),
    ("theorems", "n % 8 == 7", "n % 8 == 6", None),
    ("theorems", "row[4] == e", "row[4] >= e", "exponent"),
    ("theorems", "row[13] == a", "row[13] <= a", "descent"),
    ("algebra", "-d <= x && x < d", "-d < x && x < d", None),
    ("algebra", "x < d && -d", "x <= d && -d", "gaussian-tie"),
    ("algebra", "a[j]*b[k] - a[k]*b[j]", "a[j]*b[k] + a[k]*b[j]", None),
    ("algebra", "own < alt ||", "own <= alt ||", "hurwitz-tie"),
    ("algebra", "a[15] == -2", "a[15] == 2", None),
    ("algebra", "squared_length(delta, 4) !=", "squared_length(delta, 4) >=", None),
    ("algebra", "high = low + 1", "high = low + 2", None),
    ("kernels", "w*W - x*X", "w*W + x*X", None),
    ("kernels", "sub(mul(y,Z), mul(z,Y))", "add(mul(y,Z), mul(z,Y))", None),
    ("kernels", "_mm256_srli_epi32(a, 2)", "_mm256_srli_epi32(a, 1)", None),
    ("kernels", "_mm512_mask_srli_epi32(a, take, a, 2)",
     "_mm512_mask_srli_epi32(a, take, a, 1)", None),
    ("kernels", "if (i < n)", "if (i + 1 < n)", None, 0),
    ("kernels", "if (i < n)", "if (i + 1 < n)", None, 1),
    ("counts", "_mm256_slli_epi32(a, 1)", "_mm256_slli_epi32(a, 2)", None),
    ("counts", "_mm512_slli_epi32(a, 1)", "_mm512_slli_epi32(a, 2)", None),
    ("counts", "1u << (n - i)", "1u << (n - i - 1)", None),
    ("check", "if (!value || value >", "if (value >", "leading-zero"),
    ("batch", "row[k] > 64", "row[k] >= 64", None),
]


def edited(source, old, new):
    if source.count(old) != 1:
        raise RuntimeError(f"mutation site changed: {old}")
    return source.replace(old, new)


def run(cmd, reject=False):
    p = subprocess.run(cmd, capture_output=True, timeout=30)
    if reject:
        if (p.returncode == 1 and b"rejected" in p.stderr
                and b"Sanitizer" not in p.stderr and b"runtime error:" not in p.stderr
                and b"Traceback" not in p.stderr):
            return
    elif p.returncode == 0 and b"PASS" in p.stdout and not p.stderr:
        return
    raise RuntimeError(f"unexpected verdict for {cmd} ({p.returncode}): {p.stdout!r} {p.stderr!r}")


def python_mutant(tmp, index):
    path = tmp / f"oracle-{index}.py"
    source = edited(Path("oracle.py").read_text(), *PYTHON_FAULTS[index])
    compile(source, str(path), "exec")
    path.write_text(source)
    run([sys.executable, "-I", "-O", "-B", path], reject=True)


def fixtures(tables):
    # Zero-based record and field indices. Some changes preserve the norm
    # while breaking the required quotient, ordering or obstruction.
    edits = [
        ("prime", "primes", 0, 0, [9]),
        ("root", "primes", 1, 1, [8]),
        ("split", "primes", 2, 2, [3]),
        ("row-order", "squares", 2, 0, [3]),
        ("two", "squares", 5, 1, [0]),
        ("inert-prime", "squares", 3, 3, [7]),
        ("exponent", "squares", 27, 4, [5]),
        ("three", "squares", 6, 6, [3]),
        ("false-three", "squares", 7, 5, [2, 1, 1]),
        ("descent", "squares", 28, 13, [0]),
        ("residue", "squares", 60, 14, [0]),
        ("four", "squares", 4096, 8, [65]),
        ("zero-count", "squares", 0, 12, [0]),
        ("jacobi", "squares", 25, 12, [8]),
        ("signed-pairs", "squares", 5, 15, [4]),
        ("signed-triples", "squares", 6, 16, [3]),
        ("huge", "squares", 17, 8, [2**63 - 1]),
        ("gaussian-tie", "gaussian", 0, 6, [0, 1, 1, -1]),
        ("gaussian-zero", "gaussian", 1, 2, [0, 0]),
        ("gaussian-sign", "gaussian", 0, 4, [-2]),
        ("gaussian-remainder", "gaussian", 0, 8, [2]),
        ("gaussian-bound", "gaussian", 0, 6, [-1, 1, 3, -1]),
        ("hurwitz-tie", "hurwitz", 2, 16, [1, 1, 1, 1, 0, 0, -2, -2]),
        ("mixed-parity", "hurwitz", 1, 1, [2]),
        ("reverse", "hurwitz", 0, 15, [2]),
        ("commute", "hurwitz", 0, 11, [-2]),
        ("hurwitz-zero", "hurwitz", 1, 4, [0, 0, 0, 0]),
        ("centre", "hurwitz", 1, 16, [0, 0, 0, 0, 1, 1, 1, 1]),
        ("hurwitz-remainder", "hurwitz", 3, 20, [2]),
        ("collision", "collision", 0, 2, [9007199326062756]),
        ("rounding", "collision", 0, 3, [4845873199086314579]),
    ]
    for label, stem, idx, start, changes in edits:
        name = stem + ".txt"
        lines = tables[name].splitlines()
        fields = lines[idx].split()
        fields[start:start + len(changes)] = [str(v).encode() for v in changes]
        lines[idx] = b" ".join(fields)
        yield label, name, b"\n".join(lines) + b"\n"
    raw = tables["primes.txt"]
    for label, changed in [
        ("leading-zero", b"0" + raw), ("truncated", raw[:-1]),
        ("nul", raw + b"\x00"), ("overflow", b"9"*64 + raw), ("blank", b""),
        ("negative-zero", b"-0" + raw[1:]), ("duplicate", raw + raw[:8]),
        ("extra-column", raw.replace(b"\n", b" 0\n", 1)),
    ]:
        yield label, "primes.txt", changed
    yield "metadata", "summary.json", b"{}\n"
    yield "manifest", "SHA256SUMS", tables["SHA256SUMS"][1:]


def invalid_inputs(tmp):
    oracle = runpy.run_path("oracle.py")
    tables, batch = oracle["construct"]()
    check = oracle["check_tables"]
    check(str(CERT), tables)
    saved = {}
    count = 0
    for label, name, data in fixtures(tables):
        root = tmp / label
        root.mkdir()
        test = dict(tables)
        test[name] = data
        if name != "SHA256SUMS":
            # Repair the digest too. The oracle must still catch the change.
            old = hashlib.sha256(tables[name]).hexdigest().encode()
            new = hashlib.sha256(data).hexdigest().encode()
            test["SHA256SUMS"] = test["SHA256SUMS"].replace(old, new)
        for fname, content in test.items():
            (root / fname).write_bytes(content)
        try:
            check(str(root), tables)
        except ValueError as error:
            if str(error) != "certificate mismatch in " + name:
                raise
        else:
            raise RuntimeError(f"surviving certificate mutation: {label}")
        count += 1
        if name.endswith(".txt"):
            saved[label] = root
            for binary in BINARIES:
                run([binary, root, BATCH], reject=True)
    print(f"PASS certificates {count}/{count}, native text fixtures {len(saved)}/{len(saved)} per build")

    target = tmp / "damaged.bin"
    cases = [batch[:-1], batch + b"\0", struct.pack("<i", 65) + batch[4:]]
    for data in cases:
        target.write_bytes(data)
        for binary in BINARIES:
            run([binary, CERT, target], reject=True)
    target.write_bytes(batch)
    for k in range(16):
        # Corrupt a different bit of each output in the final partial vector.
        pos = len(batch) - (16-k)*4
        with target.open("r+b") as f:
            f.seek(pos)
            f.write(bytes([batch[pos] ^ (1 << (k % 8))]))
        for binary in BINARIES:
            run([binary, CERT, target], reject=True)
        with target.open("r+b") as f:
            f.seek(pos)
            f.write(batch[pos:pos+1])
    total = len(cases) + 16
    print(f"PASS invalid batches {total}/{total} per build")
    return saved


def native_mutants(tmp, pool, saved, cc, flags, label):
    work = tmp / label
    work.mkdir()
    sources = {path.stem: path for path in Path("native").glob("*.c")}
    objects = {stem: work / (stem + ".o") for stem in sources}
    for stem, path in sources.items():
        subprocess.run([*cc, *flags, "-c", path, "-o", objects[stem]], check=True)

    def test(index):
        stem, old, new, fixture, *site = C_FAULTS[index]
        path = work / f"mutant-{index}.c"
        binary = path.with_suffix("")
        source = sources[stem].read_text()
        if site:
            before, middle, after = source.split(old)
            source = (before + new + middle + old + after if site[0] == 0 else
                      before + old + middle + new + after)
        else:
            source = edited(source, old, new)
        path.write_text(source)
        other = [obj for key, obj in objects.items() if key != stem]
        subprocess.run([*cc, *flags, "-Inative", path, *other, "-o", binary], check=True)
        run([binary, CERT, BATCH], reject=fixture is None)
        if fixture:
            run([binary, saved[fixture], BATCH])

    list(pool.map(test, range(len(C_FAULTS))))
    print(f"PASS native {label} {len(C_FAULTS)}/{len(C_FAULTS)} killed")


def main():
    cc, fast, san = map(shlex.split, sys.argv[1:])
    for binary in BINARIES:
        run([binary, CERT, BATCH])
    with TemporaryDirectory(dir="build") as directory, ThreadPoolExecutor(4) as pool:
        tmp = Path(directory)
        saved = invalid_inputs(tmp)
        list(pool.map(lambda i: python_mutant(tmp, i), range(len(PYTHON_FAULTS))))
        print(f"PASS Python source {len(PYTHON_FAULTS)}/{len(PYTHON_FAULTS)} killed")
        native_mutants(tmp, pool, saved, cc, fast, "optimised")
        native_mutants(tmp, pool, saved, cc, san, "sanitised")


if __name__ == "__main__":
    main()
