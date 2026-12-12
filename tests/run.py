"""Corpus parity, independent boundary oracle and targeted mutation audit."""

import hashlib
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import binary_games
import coalitions_cases
import edges
import games_cases
import markets_cases

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify import verify

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
CORPUS = Path("corpus/examples.cert")
DATA = CORPUS.read_bytes()
EXPECTED = hashlib.sha256(DATA).hexdigest().encode() + b"\n"
MODES = [["python3", "-I", *opt, "-B", *warnings]
         for warnings in ([], ["-W", "error"]) for opt in ([], ["-O"])]
BINARIES = ["build/verify", "build/verify-san"]
FAMILIES = (games_cases, coalitions_cases, markets_cases, edges)


def ensure(ok, message):
    if not ok:
        raise ValueError(message)


def execute(command, data=None, may_reject=False):
    proc = subprocess.run(command, input=data, capture_output=True)
    err = proc.stderr
    if proc.returncode == 1 and may_reject:
        ensure(not proc.stdout and err.startswith(b"reject: ") and err.count(b"\n") == 1,
               f"abnormal rejection {command} {err!r}")
    else:
        ensure(proc.returncode == 0 and not err, f"failed {command} {err!r}")
    return proc


def verdict(command, path):
    proc = execute([*command, path], may_reject=True)
    if proc.returncode == 1:
        return False
    ensure(proc.stdout == hashlib.sha256(path.read_bytes()).hexdigest().encode() + b"\n",
           f"bad digest from {command}")
    return True


def parity():
    generated = execute([*MODES[-1], "python/generate.py"]).stdout
    ensure(generated == DATA, "regeneration differs")
    for cmd in [*[m + ["python/verify.py"] for m in MODES], *[[b] for b in BINARIES]]:
        ensure(execute(cmd + [CORPUS]).stdout == EXPECTED, f"parity failed {cmd}")
        print("pass", *cmd)
    print(len(DATA.splitlines()), "records", len(DATA), "bytes", EXPECTED.decode().strip())


def oracle():
    operations = list(edges.operations())
    execute(["build/arithmetic"], ("\n".join(operations) + "\n").encode())
    rejected = list(edges.rejected_operations())
    for line, why in rejected:
        result = execute(["build/arithmetic"], (line + "\n").encode(), may_reject=True)
        ensure(result.stderr == f"reject: {why}\n".encode(), f"wrong failure for {line}")
    print(f"arithmetic {len(operations)} exact results, {len(rejected)} guarded exits")


def valid_boundaries(tmp):
    samples = list(edges.boundary())
    ensure(len({len(data) % 64 for data in samples}) == 64, "incomplete hash boundaries")
    path = tmp / "edge.cert"
    for data in samples:
        path.write_bytes(data)
        with path.open("rb") as file:
            ensure(verify(file) == hashlib.sha256(data).hexdigest(), "Python boundary")
        for binary in BINARIES:
            ensure(verdict([binary], path), f"failed boundary {path}")
    print(f"{len(samples)} valid boundary inputs, all SHA-256 padding lengths")


def finite_sets(tmp):
    path = tmp / "binary.cert"
    counts = [0, 0]
    for finite, data in binary_games.cases():
        counts[finite] += 1
        path.write_bytes(data)
        with path.open("rb") as file:
            try:
                verify(file)
            except ValueError as error:
                ensure(not finite and "infinite equilibrium set" in str(error), data)
            else:
                ensure(finite, data)
        for binary in BINARIES:
            result = execute([binary, path], may_reject=True)
            if finite:
                ensure(result.stdout == hashlib.sha256(data).hexdigest().encode() + b"\n", data)
            else:
                ensure(b"infinite equilibrium set" in result.stderr, data)
    ensure(sum(counts) == 256, "binary game count")
    print(f"binary games {counts[1]} finite sets, {counts[0]} continua")


def probe(mode, directory, bad):
    result = execute([*mode, "tests/probe.py", directory, bad])
    return result.stdout.decode().strip()


def record_mutants(bad):
    lines = {row.split()[1]: row for row in DATA.decode("ascii").splitlines()}
    names, samples = set(), set()
    for family in FAMILIES:
        count = 0
        for name, raw in family.cases(lines):
            data = raw if isinstance(raw, bytes) else (raw + "\n").encode()
            ensure(data not in samples and name not in names, f"duplicate mutant {name}")
            names.add(name)
            samples.add(data)
            (bad / f"{name}.cert").write_bytes(data)
            count += 1
        print(f"{family.__name__} {count} mutants")
    for mode in MODES:
        accepted = probe(mode, "python", bad)
        ensure(not accepted, f"Python {mode} accepted {accepted}")
    for binary in BINARIES:
        for path in sorted(bad.iterdir()):
            ensure(not verdict([binary], path), f"{binary} accepted {path}")
    print(f"record mutations killed {len(names)}/{len(names)} across all six modes", flush=True)
    return len(names)


def source_mutants(tmp, bad):
    valid = [CORPUS]
    for i, data in enumerate(edges.boundary()):
        path = tmp / f"boundary-{i}.cert"
        path.write_bytes(data)
        valid.append(path)
    counts = {"python": 0, "c": 0}
    results = []
    for family in FAMILIES:
        for src, old, new in family.mutations():
            original = Path(src).read_text()
            ensure(original.count(old) == 1 and old != new, f"ambiguous edit {src} {old}")
            language = Path(src).parts[0]
            directory = tmp / language
            shutil.copytree(language, directory, dirs_exist_ok=True)
            (tmp / src).write_text(original.replace(old, new))
            if language == "python":
                cmd = MODES[-1] + [directory / "verify.py"]
            else:
                compiler = shlex.split(os.environ["CC"]) + shlex.split(os.environ["CFLAGS"])
                cmd = [tmp / "mutant"]
                execute([*compiler, directory / "verify.c", "-o", *cmd])
            positives = valid if src == "c/checked.h" else [CORPUS]
            rejected = next((p for p in positives if not verdict(cmd, p)), None)
            if rejected:
                witness = f"rejected {rejected.name}"
            else:
                if language == "python":
                    accepted = probe(MODES[-1], directory, bad)
                else:
                    accepted = next((p.name for p in sorted(bad.iterdir()) if verdict(cmd, p)), "")
                ensure(accepted, f"source mutation survived {src} {old!r} -> {new!r}")
                witness = f"accepted {accepted}"
            results.append(f"{src}  {old!r} -> {new!r}  {witness}")
            print(results[-1], flush=True)
            counts[language] += 1
    ensure(len(results) == len(set(results)), "duplicate source edits")
    for language, count in counts.items():
        print(f"{language} source mutations killed {count}/{count}")
    return len(results)


def audit():
    oracle()
    with TemporaryDirectory(dir="build") as work:
        tmp = Path(work)
        valid_boundaries(tmp)
        finite_sets(tmp)
        bad = tmp / "invalid"
        bad.mkdir()
        n = record_mutants(bad)
        n += source_mutants(tmp, bad)
        print(f"killed {n}/{n} mutants, no crashes or sanitizer diagnostics")


if __name__ == "__main__":
    {"parity": parity, "audit": audit}[sys.argv[1]]()
