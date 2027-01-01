#!/usr/bin/env python3
"""Check the sealed nine-file study and replay its arithmetic and controls."""

import argparse
import ast
from contextlib import contextmanager
import ctypes
import hashlib
import json
import os
from pathlib import Path
import selectors
import signal
import stat
import subprocess
import sys
from time import monotonic_ns


OVERALL_SECONDS = 600
MATH_SECONDS = 480
GRACE_SECONDS = 1
NS = 10**9
SIGNALS = {signal.SIGTERM, signal.SIGINT}
PRIMARY = "verify_folded_seam.py"
ORACLE = "independent_oracle.py"
MUTATION = "mutate_folded_seam.py"
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
FILES = {"README.md", "MANUSCRIPT.md", PRIMARY, ORACLE, MUTATION,
         CERTIFICATE, RECEIPT, MANIFEST, "verify_bundle.py"}
MUTANT_KEYS = {"distinct_mutants", "semantic_baselines", "semantic_mutants",
               "crash_as_kill", "crash_controls", "wrong_scorer_crash_as_kill"}
EXEC_UNMASKED = """
import os, signal, sys
signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGTERM, signal.SIGINT})
os.execv(sys.executable, [sys.executable, *sys.argv[1:]])
"""
SLEEPER = """
import os, signal, subprocess, sys, time
role = int(sys.argv[1])
if role == 2:
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    print(os.getppid(), os.getpid(), flush=True)
else:
    subprocess.Popen([sys.executable, '-I', '-B', '-c', sys.argv[2], str(role + 1), sys.argv[2]])
time.sleep(180)
"""


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def sha(contents):
    return hashlib.sha256(contents).hexdigest()


def exact_json(contents):
    def reject(token):
        raise ValueError(f"inexact numeric token {token}")

    def unique(pairs):
        result = dict(pairs)
        require(len(pairs) == len(result), "duplicate JSON key")
        return result

    parsed = json.loads(contents, parse_float=reject, parse_constant=reject, object_pairs_hook=unique)

    def exact(value):
        if isinstance(value, dict):
            return all(exact(member) for member in value.values())
        if isinstance(value, list):
            return all(map(exact, value))
        return type(value) in (str, int)

    require(type(parsed) is dict and exact(parsed), "JSON schema")
    return parsed


def inventory(root):
    paths = {path.name:path for path in root.iterdir()}
    require(set(paths) == FILES, "expected nine named files")
    for path in paths.values():
        require(stat.S_ISREG(path.lstat().st_mode), f"file type: {path.name}")
    return {name:path.read_bytes() for name,path in paths.items()}


def check_manifest(files):
    expected = "".join(f"{sha(files[name])}  {name}\n" for name in sorted(FILES-{MANIFEST}))
    require(files[MANIFEST] == expected.encode("ascii"), "manifest does not match eight files")


def static_arithmetic(files):
    for name in (PRIMARY, ORACLE):
        for node in ast.walk(ast.parse(files[name], filename=name)):
            require(not isinstance(node, ast.Assert), f"bare assertion in {name}")
            if isinstance(node, ast.Constant):
                require(type(node.value) not in (float, complex), f"inexact literal in {name}")
            if isinstance(node, ast.Name):
                require(node.id not in {"float", "complex"}, f"inexact conversion in {name}")


def seconds_left(deadline):
    remaining = deadline-monotonic_ns()
    require(remaining > 0, "replay deadline exhausted")
    return remaining/NS


def send_group(pid, signum):
    try:
        os.killpg(pid, signum)
    except ProcessLookupError:
        pass


def terminate_group(process):
    previous = signal.pthread_sigmask(signal.SIG_BLOCK, SIGNALS)
    try:
        send_group(process.pid, signal.SIGTERM)
        try:
            output = process.communicate(timeout=GRACE_SECONDS)
        except subprocess.TimeoutExpired:
            output = None
        send_group(process.pid, signal.SIGKILL)
        return process.communicate(timeout=10) if output is None else output
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, previous)


def collect_descendants(group):
    statuses = {}
    while True:
        try:
            pid, status = os.waitpid(-group, 0)
        except ChildProcessError:
            return statuses
        statuses[pid] = status


@contextmanager
def managed_group(arguments, root):
    process = None
    previous = signal.pthread_sigmask(signal.SIG_BLOCK, SIGNALS)
    try:
        try:
            process = subprocess.Popen(
                [sys.executable, "-I", "-B", "-c", EXEC_UNMASKED, *arguments],
                cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                start_new_session=True,
            )
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, previous)
        yield process
    except BaseException:
        if process is not None:
            terminate_group(process)
            collect_descendants(process.pid)
        raise
    finally:
        if process is not None:
            process.stdout.close()
            process.stderr.close()


def replay(root, filename, deadline):
    optimisation = ("-"+"O"*sys.flags.optimize,) if sys.flags.optimize else ()
    warnings = ("-W","error") if "error" in sys.warnoptions else ()
    command = ("-I", *optimisation, "-B", *warnings, str(root/filename), "--root", str(root))
    with managed_group(command,root) as process:
        try:
            output, errors = process.communicate(timeout=seconds_left(deadline))
        except subprocess.TimeoutExpired as error:
            raise ValueError(f"deadline exceeded: {filename}") from error
        require(process.returncode == 0 and not errors and output,
                f"{filename} exited {process.returncode}: {errors.decode(errors='replace').strip()}")
    return {
        "stdout_bytes": len(output), "stdout_sha256": sha(output), "stderr_bytes": len(errors),
        "result": exact_json(output),
    }


def reaper_self_test(root, deadline):
    # Adopt descendants so their final wait statuses remain observable even
    # when the process launching this check does not reap orphaned children.
    prctl = ctypes.CDLL(None, use_errno=True).prctl
    require(prctl(36,1,0,0,0) == 0, "could not enable descendant reaping")
    with managed_group(("-I","-B","-c",SLEEPER,"0",SLEEPER),root) as process:
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout,selectors.EVENT_READ)
            require(selector.select(min(60,seconds_left(deadline))), "reaper fixture readiness")
            middle, leaf = map(int,process.stdout.readline().split())
        members = {process.pid,middle,leaf}
        require(len(members) == 3 and all(os.getpgid(pid) == process.pid for pid in members),
                "reaper fixture process group")
        try:
            process.communicate(timeout=min(1,seconds_left(deadline)))
        except subprocess.TimeoutExpired:
            pass
        else:
            raise ValueError("reaper fixture exited before its timeout")
        _, errors = terminate_group(process)
        statuses = collect_descendants(process.pid)
        require(not errors and process.returncode == -signal.SIGTERM and set(statuses) == {middle,leaf},
                "reaper fixture parent exit")
        require(os.WIFSIGNALED(statuses[middle]) and os.WTERMSIG(statuses[middle]) == signal.SIGTERM,
                "reaper fixture grace signal")
        require(os.WIFSIGNALED(statuses[leaf]) and os.WTERMSIG(statuses[leaf]) == signal.SIGKILL,
                "reaper fixture ignored SIGTERM")
    return {"timeouts":1, "group_pids_dead":len(members), "sigterm_ignored_dead":1}


def check_receipt(record, files, observed):
    require(set(record) == {"certificate_sha256","manifest_entries","sealed_file_count",
                            "primary","oracle","mutation","reaper"}, "receipt fields")
    require(record["certificate_sha256"] == sha(files[CERTIFICATE])
            and record["manifest_entries"] == 8 and record["sealed_file_count"] == len(FILES),
            "receipt inventory")
    for key in ("primary","oracle","mutation","reaper"):
        require(record[key] == observed[key], f"receipt replay: {key}")

    primary, oracle, mutation = (observed[key]["result"] for key in ("primary","oracle","mutation"))
    require(primary["cells"] == oracle["cells"] == 1168 and primary["strip_rows"] == 9
            and oracle["base_depths"] == 3 and oracle["folded_polygons"] > 0
            and len(oracle["memory_traces"]) == oracle["terminal_rejections"] == 4, "receipt coverage")
    for margin in ("ordinary_margin_floor_1e12","enlarged_margin_floor_1e12"):
        require(primary[margin] == oracle[margin] > 0, f"receipt margin: {margin}")
    require(set(mutation) == MUTANT_KEYS and mutation["distinct_mutants"] >= 14,
            "receipt mutant inventory")
    pairs = 2*mutation["distinct_mutants"]
    require(mutation["semantic_baselines"] == mutation["semantic_mutants"] ==
            mutation["crash_controls"] == mutation["wrong_scorer_crash_as_kill"] == pairs
            and mutation["crash_as_kill"] == 0, "receipt mutation scoring")


def check(root):
    overall_deadline = monotonic_ns()+OVERALL_SECONDS*NS
    files = inventory(root)
    check_manifest(files)
    static_arithmetic(files)
    certificate = exact_json(files[CERTIFICATE])
    require(len(certificate["intervals"]) == 1168, "certificate interval count")
    record = exact_json(files[RECEIPT])
    reaper = reaper_self_test(root,overall_deadline)
    math_deadline = min(overall_deadline,monotonic_ns()+MATH_SECONDS*NS)
    primary = replay(root,PRIMARY,math_deadline)
    oracle = replay(root,ORACLE,math_deadline)
    mutation = replay(root,MUTATION,overall_deadline)
    observed = {"primary":primary, "oracle":oracle, "mutation":mutation, "reaper":reaper}
    check_receipt(record,files,observed)
    require(files == inventory(root), "study changed during replay")
    print(f"Certificate SHA-256 {record['certificate_sha256']}")
    print(f"Receipt SHA-256 {sha(files[RECEIPT])}")
    print("Mathematics "+json.dumps(oracle["result"],sort_keys=True,separators=(",",":")))
    print("Controls "+json.dumps(mutation["result"] | reaper,sort_keys=True,separators=(",",":")))
    print("PASS 9 files, 8 SHA-256 entries, PYCACHE=0")


def interrupt(signum, _frame):
    raise InterruptedError(f"interrupted by {signal.Signals(signum).name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--check", action="store_true", required=True)
    args = parser.parse_args()
    for signum in SIGNALS:
        signal.signal(signum,interrupt)
    try:
        check(args.root.resolve(strict=True))
    except (KeyError, ValueError, OSError, TypeError, SyntaxError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"bundle: {error}\n")


if __name__ == "__main__":
    main()
