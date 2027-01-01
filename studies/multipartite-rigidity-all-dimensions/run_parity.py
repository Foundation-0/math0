#!/usr/bin/env python3
"""Run every program of this study in three interpreter modes and record it.

  python3 -I -B run_parity.py           run all, write *.out.txt and PARITY.json
  python3 -I -B run_parity.py --deep    the same, plus the two --deep runs (slow)
  python3 -I -B run_parity.py --check   compare PARITY.json with the files on disk

A run passes when every program exits 0 with empty stderr and its stdout is
byte-identical in the modes -I -B, -I -O -B and -I -B -W error.
"""

import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
PROGRAMS = ("verify_gale.py", "verify_primal.py", "verify_arithmetic.py",
            "mutate_all_dimensions.py")
DEEP = ("verify_gale.py", "verify_primal.py")
DATASET = os.path.join(os.pardir, "multipartite-d-rigidity", "multipartite_rigidity_data.json")
RECORD = "PARITY.json"


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 16), b""):
            digest.update(chunk)
    return digest.hexdigest()


def input_hashes():
    table = {name: sha256_file(os.path.join(HERE, name)) for name in PROGRAMS}
    dataset = os.path.join(HERE, DATASET)
    table["multipartite_rigidity_data.json (study multipartite-d-rigidity)"] = (
        sha256_file(dataset) if os.path.isfile(dataset) else "absent")
    return table


def run(program, flags, extra=()):
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    done = subprocess.run([sys.executable] + list(flags) + [program] + list(extra),
                          cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    text = done.stdout.decode("utf-8")
    return {
        "mode": " ".join(flags + tuple(extra)),
        "rc": done.returncode,
        "stderr_bytes": len(done.stderr),
        "stdout_bytes": len(done.stdout),
        "stdout_sha256": hashlib.sha256(done.stdout).hexdigest(),
        "tail": text.strip().split("\n")[-2:],
    }, done.stdout


def out_name(program, deep=False):
    return program[:-3] + (".deep" if deep else "") + ".out.txt"


def produce(with_deep):
    before = input_hashes()
    record = {"python": sys.version.split()[0], "inputs_sha256": before, "programs": {}}
    ok = True
    for program in PROGRAMS:
        runs = []
        first = None
        for flags in MODES:
            info, stdout = run(program, flags)
            runs.append(info)
            if first is None:
                first = stdout
            print("%-28s %-18s rc %d stderr %d  %s" % (
                program, info["mode"], info["rc"], info["stderr_bytes"], info["tail"][-1]))
            sys.stdout.flush()
        parity = (all(r["rc"] == 0 and r["stderr_bytes"] == 0 for r in runs)
                  and len(set(r["stdout_sha256"] for r in runs)) == 1)
        ok = ok and parity
        with open(os.path.join(HERE, out_name(program)), "wb") as handle:
            handle.write(first)
        record["programs"][program] = {"parity": parity, "runs": runs}
    if with_deep:
        record["deep"] = {}
        for program in DEEP:
            info, stdout = run(program, MODES[0], ("--deep",))
            print("%-28s %-18s rc %d stderr %d  %s" % (
                program, info["mode"], info["rc"], info["stderr_bytes"], info["tail"][-1]))
            sys.stdout.flush()
            ok = ok and info["rc"] == 0 and info["stderr_bytes"] == 0
            with open(os.path.join(HERE, out_name(program, True)), "wb") as handle:
                handle.write(stdout)
            record["deep"][program] = info
    else:
        old = os.path.join(HERE, RECORD)
        if os.path.isfile(old):
            with open(old, "r", encoding="utf-8") as handle:
                previous = json.load(handle)
            same = all(previous.get("inputs_sha256", {}).get(name) == before[name]
                       for name in DEEP)
            if same and "deep" in previous:
                record["deep"] = previous["deep"]      # the deep programs are unchanged
    record["inputs_unchanged"] = input_hashes() == before
    record["all_pass"] = bool(ok and record["inputs_unchanged"])
    with open(os.path.join(HERE, RECORD), "w", encoding="utf-8") as handle:
        json.dump(record, handle, indent=1, sort_keys=True)
        handle.write("\n")
    print("PARITY: %s" % ("PASS" if record["all_pass"] else "FAIL"))
    return 0 if record["all_pass"] else 1


def check():
    with open(os.path.join(HERE, RECORD), "r", encoding="utf-8") as handle:
        record = json.load(handle)
    problems = []
    if not record.get("all_pass"):
        problems.append("record says not all_pass")
    if record.get("inputs_sha256") != input_hashes():
        problems.append("an input file differs from the record")
    for program in PROGRAMS:
        entry = record["programs"].get(program)
        if entry is None or not entry["parity"]:
            problems.append("no passing record for " + program)
            continue
        path = os.path.join(HERE, out_name(program))
        if not os.path.isfile(path) or sha256_file(path) != entry["runs"][0]["stdout_sha256"]:
            problems.append("stored output differs for " + program)
    for program, info in sorted(record.get("deep", {}).items()):
        path = os.path.join(HERE, out_name(program, True))
        if info["rc"] != 0 or info["stderr_bytes"] != 0:
            problems.append("deep run failed for " + program)
        if not os.path.isfile(path) or sha256_file(path) != info["stdout_sha256"]:
            problems.append("stored deep output differs for " + program)
    for line in problems:
        print("PARITY CHECK: " + line)
    print("PARITY CHECK: %s" % ("PASS" if not problems else "FAIL"))
    return 0 if not problems else 1


if __name__ == "__main__":
    arguments = sys.argv[1:]
    if arguments == ["--check"]:
        sys.exit(check())
    if arguments in ([], ["--deep"]):
        sys.exit(produce(bool(arguments)))
    print("usage: run_parity.py [--deep | --check]")
    sys.exit(2)
