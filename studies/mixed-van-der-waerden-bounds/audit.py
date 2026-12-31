"""Rebuild the C++ search, compare packed proof data and run both oracles."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
os.environ.update(OMP_NUM_THREADS="2", CUDA_VISIBLE_DEVICES="")
modes = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
tools = ("oracle_a.py", "oracle_b.py")


def require(test, message):
    if not test:
        raise SystemExit(message)


def run(args):
    result = subprocess.run(args, capture_output=True, check=True, timeout=45)
    return result.stdout, result.stderr


def reject(oracle, key, target, expected):
    proc = subprocess.run([sys.executable, *modes[0], oracle, key, target],
                          capture_output=True, timeout=15)
    require(proc.returncode == 1 and proc.stderr.startswith(expected),
            f"incorrect rejection by {oracle} for {key} {expected!r}")


def audit(temp):
    commands = [line.split() for line in Path("replay.txt").read_text().splitlines()]
    keys = [cmd[0] for cmd in commands]
    proof = Path("lean/Bounds.lean").read_text()
    packed = dict(re.findall(r"^def c(\d+) : Nat → Nat := digit (\d+)$", proof, re.M))
    require(len(set(keys)) == len(keys) == 8 and set(keys) == set(packed), "inventory")
    require(re.findall(r"^import .+$", proof, re.M) == ["import Init"], "imports")
    table = json.loads(Path("sources.json").read_text())["comparisons"]
    require(set(table) == set(keys), "comparison inventory")
    counts = {}
    for tool in tools:
        output = []
        for flags in modes:
            out, err = run([sys.executable, *flags, tool])
            require(not err, f"{tool} diagnostics")
            output.append(out)
        require(len(set(output)) == 1, f"{tool} output changed with flags")
        print(tool, "three identical runs")
        print(output[0].decode(), end="")
        rows = [s.split() for s in output[0].decode().splitlines()[:-1]]
        data = {row[0]: (int(row[1]), int(row[2])) for row in rows}
        require(list(data) == keys and (not counts or counts == data), "oracle disagreement")
        counts = data
    binary = temp / "search"
    run(["g++", "-std=c++17", "-O3", "-fopenmp", "-Wall", "-Wextra", "-Werror",
         "search.cpp", "-o", binary])
    target = temp / "mutant.txt"
    mutations = 0
    for cmd in commands:
        key = cmd[0]
        raw = Path("witnesses", key + ".txt").read_bytes()
        word = raw[:-1]
        n, tests = counts[key]
        info = table[key]
        require(info["published_lower"] == info["strict_threshold"] + 1 and
                info["certified_lower"] == n + 1 and info["ap_tests"] == tests and
                info["gain"] == n - info["strict_threshold"] > 0, "comparison " + key)
        require(int(word[::-1], 8) == int(packed[key]), "packed digits " + key)
        require(f"theorem W{key} : WGe {list(map(int, key))} {n+1} := by" in proof,
                "theorem " + key)
        for _ in range(2):
            result, log = run([binary, *cmd])
            require(result == raw, "replay " + key)
            require(log.endswith(f"AP tests {tests}\n".encode()), "C++ count " + key)
        for c, digit in enumerate(key):
            k = int(digit)
            # Overwrite the first k entries with one forbidden progression.
            target.write_bytes(bytes([48 + c]) * k + raw[k:])
            for oracle in tools:
                reject(oracle, key, target, b"AP ")
            mutations += 1
        for damaged, reason in ((raw[1:], b"length"), (b"9" + raw[1:], b"alphabet")):
            target.write_bytes(damaged)
            for oracle in tools:
                reject(oracle, key, target, reason)
    print(f"{len(keys)} packed words matched, two identical replays per word")
    print(f"Each oracle rejected {mutations} APs, {len(keys)} short files and {len(keys)} bad digits")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        audit(Path(scratch))
