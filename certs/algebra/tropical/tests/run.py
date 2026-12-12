"""Offline verification, mutation and timing gates. Run from the project root."""

from collections import Counter
from hashlib import sha256
from io import StringIO
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter_ns
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]

from corpus import changes, controls, malformed
from gallery import proofs
from mutations import sites, source_gate
from tropical.io import LIMIT


MODES = ([], ["-O"], ["-W", "error"], ["-O", "-W", "error"])
FAST, SAN = "build/tropical_cert", "build/tropical_cert_san"


def python(mode):
    return [sys.executable, "-I", "-B", *mode]


def engines():
    return [python(mode) + ["cert.py", "verify"] for mode in MODES] + [[FAST], [SAN]]


def execute(command, data=b"", status=0, cwd=ROOT):
    p = subprocess.run(command, input=data, cwd=cwd, capture_output=True)
    if p.returncode != status or p.stderr:
        raise RuntimeError(f"{command} returned {p.returncode}, expected {status}\n"
                           + p.stderr.decode(errors="replace"))
    return p.stdout


def snapshot(name, data):
    target = ROOT / "build"
    target.mkdir(exist_ok=True)
    (target / f"{name}.bin").write_bytes(data)


def compare(positive, negative, cwd=ROOT, label=None):
    records = positive + negative
    raw = "".join(records).encode("ascii")
    expected = b"OK\n" * len(positive) + b"REJECT\n" * len(negative)
    for engine in engines():
        out = execute([*engine, "--batch"], raw, int(bool(negative)), cwd)
        if out != expected:
            for i, (x, y) in enumerate(zip(out.splitlines(), expected.splitlines())):
                if x != y:
                    raise RuntimeError(f"{engine} record {i} gave {x} instead of {y}\n"
                                       + records[i][:320])
            raise RuntimeError(f"{engine} output length or framing mismatch")
    if label:
        snapshot(label, raw + out)
    return sha256(raw).hexdigest()


def inner():
    tests = unittest.defaultTestLoader.discover("tests", pattern="test_*.py")
    log = StringIO()
    result = unittest.TextTestRunner(stream=log).run(tests)
    if not result.wasSuccessful() or result.skipped or result.testsRun < 26:
        raise RuntimeError(log.getvalue())
    generated = proofs()
    files = {p.stem: p.read_bytes() for p in Path("examples").glob("*.cert")}
    if {k: v.encode("ascii") for k, v in generated.items()} != files:
        raise RuntimeError("examples differ from freshly certified instances")
    print(result.testsRun)
    for text in generated.values():
        print(text, end="")


def unit():
    runs = [execute(python(mode) + ["tests/run.py", "inner"]) for mode in MODES]
    if len(set(runs)) != 1:
        raise RuntimeError("interpreter modes disagree")
    snapshot("examples", runs[0])
    head, data = runs[0].split(b"\n", 1)
    print(f"unit {int(head)} passed, 0 skipped, {len(MODES)} identical modes")
    print(f"examples {len(data.splitlines())} sha256 {sha256(data).hexdigest()}")


def parity():
    cases = proofs()
    positive = [*cases.values(), *controls()]
    negative = list(dict.fromkeys(malformed(cases)))
    digest = compare(positive, negative, label="parity")
    print(f"parity {len(positive)} accepted, {len(negative)} rejected, {len(engines())} engines")
    print(f"corpus sha256 {digest}")

    line = cases["unique"].encode()
    for cmd in engines():
        for data in (b"", line[:-1], line * 2, b"\xff\n", b"x" * LIMIT + b"\n"):
            if execute(cmd, data, 1) != b"REJECT\n":
                raise RuntimeError(f"{cmd} framing")
        if execute(cmd + ["--batch"], b"z" * LIMIT + b"\n" + line, 1) != b"REJECT\nOK\n":
            raise RuntimeError(f"{cmd} batch recovery")
    for mode in MODES:
        for name, separator in (("negative", "MEAN"), ("unique", "BEST"),
                                ("mixed", "CELLS"), ("concurrent", "F")):
            proof = cases[name]
            prefix = proof.split(f" {separator} ")[0] + "\n"
            out = execute(python(mode) + ["cert.py", "prove"], prefix.encode())
            if out != proof.encode():
                raise RuntimeError(f"producer mismatch {name}")
    print("framing, stream recovery and proof CLI passed")


def mutations():
    cases = proofs()
    pairs = list(changes(cases))
    bad = [proof for _, proof in pairs]
    counts = Counter(k for k, _ in pairs)
    if len(set(bad)) != len(bad) or min(counts["instance"], counts["evidence"]) < 120:
        raise RuntimeError("insufficient distinct mutations")
    digest = compare(list(cases.values()), bad, label="mutations")
    print(f"data mutations {len(bad)}/{len(bad)} per verifier "
          f"({counts['instance']} instance, {counts['evidence']} evidence)")
    print(f"mutation corpus sha256 {digest}")
    source_gate(cases, compare)
    import faults_c
    py_counts = [int(execute(python(mode) + ["tests/run.py", "pyfaults"])) for mode in MODES]
    c_count = faults_c.run(cases)
    if set(py_counts) != {c_count} or c_count + len(list(sites(cases))) < 120:
        raise RuntimeError("inconsistent source fault counts")
    total = c_count + len(list(sites(cases)))
    print(f"source mutations including arithmetic and algorithms {total}/{total} per build")
    if set(bad).intersection(proof for proof, _, _ in sites(cases)):
        raise RuntimeError("overlapping probes")


def pyfaults():
    import faults_py
    print(faults_py.run(proofs()))


def bench():
    # Include process startup, ASCII parsing and output in both timings.
    batch = "".join(proofs().values()).encode() * 12
    expected = b"OK\n" * len(batch.splitlines())
    times = []
    for cmd in (engines()[0], [FAST]):
        samples = []
        for _ in range(5):
            start = perf_counter_ns()
            out = execute(cmd + ["--batch"], batch)
            elapsed = perf_counter_ns() - start
            if out != expected:
                raise RuntimeError("benchmark verification failure")
            samples.append(elapsed)
        times.append(median(samples))
    print(f"batch {len(batch.splitlines())}, median of 5 wall ns "
          f"Python {times[0]}, C {times[1]}, ratio {times[0] * 100 // times[1]}/100")


if __name__ == "__main__":
    {"inner": inner, "unit": unit, "parity": parity, "mutations": mutations,
     "bench": bench, "pyfaults": pyfaults}[sys.argv[1]]()
