"""Recompute every certificate, then verify or regenerate its canonical bytes."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
# Isolated mode omits the script directory. Import only from this checkout.
sys.path.insert(0, str(ROOT))
from certs import maps, ranks, series
from certs.checks import expect_rejection, require


def line(row):
    text = json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return (text + "\n").encode("ascii")


def encode(data):
    return {f"data/{name}.jsonl": b"".join(map(line, rows))
            for name, rows in data.items()}


def manifest(files):
    return "".join(f"{hashlib.sha256(files[key]).hexdigest()}  {key}\n"
                   for key in sorted(files)).encode("ascii")


def compare(files, supplied, sums):
    require(files.keys() == supplied.keys(), "dataset inventory mismatch")
    for name, content in files.items():
        require(content == supplied[name], f"certificate mismatch in {name}")
    require(sums == manifest(files), "SHA256SUMS mismatch")


def check_disk(files):
    supplied = {f"data/{path.name}": path.read_bytes()
                for path in (ROOT / "data").iterdir()}
    compare(files, supplied, (ROOT / "SHA256SUMS").read_bytes())


def native_block(counts, histograms):
    lines = []
    for m in (0, 5, 7, 11):
        for n in range(601 if m else 401):
            value = counts[n] % m if m else counts[n]
            lines.append(f"p {n} {m} {value}\n")
    for row in histograms:
        n, m = row["n"], row["modulus"]
        if n <= ranks.ENUM_LIMIT:
            for i, (a, b) in enumerate(zip(row["rank"], row["crank"])):
                lines.append(f"h {n} {m} {i} {a} {b}\n")
    require(len(lines) == 2204 + 667, "native reference coverage")
    return "".join(lines).encode("ascii")


def check_native(reference, report):
    modes = []
    for name in ("scalar", "avx2", "avx512f"):
        header = f"backend {name}\n".encode("ascii")
        skip = f"skip {name}\n".encode("ascii")
        if name != "scalar" and report.startswith(skip):
            report = report[len(skip):]
            continue
        require(report.startswith(header + reference), f"native mismatch ({name})")
        report = report[len(header) + len(reference):]
        modes.append(name)
    require(not report, "trailing data in native report")
    return modes


def mutation_tests(files, block):
    tests = 0
    for key, blob in files.items():
        # Keep the JSON parseable and update the hash to match the forgery.
        tampered = files.copy()
        first, rest = blob.split(b"\n", 1)
        row = json.loads(first)
        row["n"] += 1
        tampered[key] = line(row) + rest
        require(tampered[key] != blob, f"no mutation site in {key}")
        tests += expect_rejection(compare, files, tampered, manifest(tampered))
    tests += expect_rejection(compare, files, {}, manifest(files))
    tests += expect_rejection(compare, files, files, manifest(files)[:-1])
    scalar = b"backend scalar\n" + block
    clean = scalar + b"skip avx2\nskip avx512f\n"
    require(check_native(block, clean) == ["scalar"], "scalar fallback")
    for corrupted in (b"", clean[:-1], clean + clean, scalar, scalar + b"backend avx2\n" + block,
                      clean.replace(b"p 0 0 1", b"p 0 0 2"),
                      clean.replace(b"h 0 5 0 1 1", b"h 0 5 0 2 1")):
        tests += expect_rejection(check_native, block, corrupted)
    return tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="write data and SHA256SUMS")
    parser.add_argument("--native", type=Path, help="check a native --report output")
    args = parser.parse_args()
    counts, data = series.certificates()
    data.update(ranks.certificates(counts))
    data.update(maps.check_maps(ranks.partitions, counts))
    for row in data["franklin"]:
        require(row["signed"] == data["series"][row["n"]]["euler"],
                "Franklin differs from product")
    files = encode(data)
    block = native_block(counts, data["histograms"])
    faults = (series.mutation_tests(counts) + ranks.mutation_tests()
              + maps.mutation_tests() + mutation_tests(files, block))
    if args.native:
        modes = check_native(block, args.native.read_bytes())
        print(f"native comparison {','.join(modes)} records_per_backend=2871")
    if args.generate:
        (ROOT / "data").mkdir(exist_ok=True)
        for key, content in files.items():
            (ROOT / key).write_bytes(content)
        (ROOT / "SHA256SUMS").write_bytes(manifest(files))
    check_disk(files)
    print(f"p(28)={counts[28]} p(200)={counts[200]} inverse_residuals_nonzero=0 "
          f"congruences={len(data['ramanujan'])} partitions={sum(counts[:29])}")
    print(f"PASS datasets={len(files)} rows={sum(map(len, data.values()))} "
          f"python_mutations_rejected={faults}")


if __name__ == "__main__":
    main()
