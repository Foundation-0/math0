"""Run the exact replays, negative controls, kernel audits and timing checks."""

import ast
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

NAMES = ("dittert", "conway", "golay")
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def ensure(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def python_checks(tmp):
    for source in Path(".").glob("*.py"):
        tree = ast.parse(source.read_text(encoding="utf-8"))
        ensure(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)), source)
    files = [Path(name + ".json") for name in NAMES]
    reference = b"".join(path.read_bytes() for path in files)
    for mode in MODES:
        command = [sys.executable, *mode]
        data = []
        for name, path in zip(NAMES, files):
            part = subprocess.check_output(command + [name + ".py"])
            ensure(part == path.read_bytes(), f"{path} differs in {mode}")
            data.append(part)
        print(*mode, digest(b"".join(data)))
        readers = [["replay_dittert.py", files[0]], ["replay_discrete.py", *files[1:]]]
        for reader in readers:
            subprocess.run(command + reader, check=True)
        for index, path in enumerate(files):
            obj = json.loads(data[index])
            if index == 0:
                obj[-1]["blocks"][0][1] += 1
            elif index == 1:
                obj["dyadic"][-1] -= 1
            else:
                obj["gram"]["binary64_pass"] = 1
            bad = tmp / path
            bad.write_text(json.dumps(obj, separators=(",", ":")) + "\n", encoding="ascii")
            reader = [bad if x == path else x for x in readers[int(index > 0)]]
            failure = subprocess.run(command + reader, capture_output=True)
            ensure(failure.returncode == 1 and b"Certificate mismatch" in failure.stderr,
                   f"Failed negative control for {path}")
    return reference


def sample():
    """Use all 120 permutation terms and direct sign products on the timed inputs."""
    unit, word = 2**30, 1
    perms = list(itertools.permutations(range(5)))
    lines = []
    for z, y, x in itertools.product(range(15), repeat=3):
        word ^= (word << 13) % 2**64
        word ^= word >> 7
        word ^= (word << 17) % 2**64
        a, b, c, d = [(word >> i) % 2048 - 1024 for i in (0, 11, 22, 33)]
        matrix = [[unit]*5 for _ in range(5)]
        for i, row in enumerate(((a, b), (c, d), (-a-c, -b-d))):
            for j, v in enumerate((*row, -sum(row))):
                matrix[i][j] += 5*v
        perm = sum(math.prod(row[j] for row, j in zip(matrix, p)) for p in perms)
        gap, rem = divmod(perm - 120*unit**5, 25*unit**2)
        ensure(not rem and gap >= 0, "Incorrect scaling of the order-five gap")
        rows = [[1 - 2*((word >> (s+i)) & 1) for i in range(18)] for s in (0, 32)]
        energy = sum(sum(u*v for r in rows for u, v in zip(r, r[k:]))**2
                     for k in range(1, 18))
        lines.append(f"{gap} {int(x == y == z == 6)} {energy}\n")
    return "".join(lines).encode("ascii")


def engine_checks(tmp, certificates):
    fast, checked = tmp / "fast", tmp / "checked"
    flags = ["-Wall", "-Wextra", "-Werror", "-std=c11"]
    sanitise = ["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"]
    sources = ["engine.c", *(name + ".c" for name in NAMES)]
    expected = sample()
    for exe, options in ((fast, ["-O3"]), (checked, sanitise)):
        subprocess.run([os.environ.get("CC", "cc"), *options, *flags, *sources, "-o", exe],
                       check=True)
        ensure(subprocess.check_output([exe]) == certificates, f"JSON mismatch in {exe.name}")
        ensure(subprocess.check_output([exe, "sample"]) == expected, "Kernel sample mismatch")
    print("C certificates", digest(certificates), "sample", digest(expected))
    for name in NAMES:
        start = time.monotonic_ns()
        result = subprocess.check_output([fast, name])
        elapsed = time.monotonic_ns() - start
        ensure(result == subprocess.check_output([checked, name]), "Timing checksum mismatch")
        count, total = map(int, result.split())
        ensure(count == 3375*2048, "Unexpected benchmark size")
        rate = count * 10**9 // elapsed
        print(f"{name} {count} checks in {elapsed} ns, {rate} checks/s, checksum {total}")
        if rate < 5_000_000:
            print(f"note: {name} throughput {rate} checks/s is below the 5,000,000 checks/s reference (informational only)")


def measured(command):
    # wait4 reports this child's own peak resident set in bytes on macOS and KiB on Linux.
    with tempfile.TemporaryFile() as log:
        actions = [(os.POSIX_SPAWN_DUP2, log.fileno(), 1)]
        pid = os.posix_spawnp(command[0], command, os.environ, file_actions=actions)
        _, status, usage = os.wait4(pid, 0)
        log.seek(0)
        output = log.read().decode()
    ensure(status == 0, f"{command} failed with wait status {status}\n{output}")
    rss_kib = (usage.ru_maxrss + 1023) // 1024 if sys.platform == "darwin" else usage.ru_maxrss
    ensure(rss_kib < 250*1024, f"RSS limit exceeded by {command}")
    return output, rss_kib


def kernel_checks(tmp):
    os.environ["LEAN_PATH"] = str(tmp)
    for name in NAMES:
        module = name.title()
        source = Path(module + ".lean")
        text = source.read_text(encoding="utf-8")
        ensure(text.startswith("prelude\n") and
               all(m.startswith("Init.") for m in re.findall(r"^import (\S+)", text, re.M)),
               f"Unexpected imports in {module}")
        ensure(not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text), module)
        names = re.findall(r"^(?:private )?theorem (\w+)", text, re.M)
        log, compiler = measured(["lean", "-j1", "-o", str(tmp / (module + ".olean")),
                                  str(source)])
        audited = re.findall(r"^'[^']+\.(\w+)' does not depend on any axioms$", log, re.M)
        ensure(names and sorted(audited) == sorted(names) and len(log.splitlines()) == len(names),
               f"Incomplete audit of {module}\n{log}")
        replay, checker = measured(["leanchecker", "--fresh", "-v", module])
        ensure(f"replaying {module} with --fresh" in replay, replay)
        print(f"{module} {len(names)} theorems, [] throughout, "
              f"lean {compiler} KiB, leanchecker --fresh {checker} KiB")


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parent)
    os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
                      PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="1",
                      ASAN_OPTIONS="halt_on_error=1", UBSAN_OPTIONS="halt_on_error=1")
    with tempfile.TemporaryDirectory() as work:
        scratch = Path(work)
        canonical = python_checks(scratch)
        engine_checks(scratch, canonical)
        kernel_checks(scratch)
