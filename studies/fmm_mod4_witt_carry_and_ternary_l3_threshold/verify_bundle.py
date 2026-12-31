#!/usr/bin/env python3
"""Seal the nine-file study and replay its mathematical and engineering checks."""

import argparse
import ast
import ctypes
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import re
import select
import signal
import stat
import subprocess
import sys
import tempfile
import time

PRIMARY = "verify_witt_fmm_bridge.py"
ORACLE = "independent_oracle.py"
MUTATOR = "mutate_witt_fmm_bridge.py"
PROGRAM = "verify_bundle.py"
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
DOCS = ("README.md", "MANUSCRIPT.md")
SCRIPTS = (PRIMARY, ORACLE, MUTATOR, PROGRAM)
COVERED = tuple(sorted((*DOCS, *SCRIPTS, CERTIFICATE, RECEIPT)))
MEMBERS = {*COVERED, MANIFEST}
OVERALL_SECONDS = 600
MATH_SECONDS = 480


class GuardError(Exception):
    pass


class CertificateError(Exception):
    pass


class Deadline(Exception):
    pass


def insist(ok, message):
    if not ok:
        raise RuntimeError(message)


def safe_path(raw, *, directory=False, optional=False):
    raw = os.fspath(raw)
    absolute = raw if os.path.isabs(raw) else os.path.join(os.getcwd(), raw)
    parts = [component for component in absolute.split(os.sep) if component]
    path = os.sep
    try:
        mode = os.lstat(path).st_mode
        for i, component in enumerate(parts):
            path = os.path.join(path, component)
            try:
                mode = os.lstat(path).st_mode
            except FileNotFoundError:
                if optional and i == len(parts) - 1:
                    return None
                raise
            if stat.S_ISLNK(mode):
                raise GuardError("symlink path component")
            if i < len(parts) - 1 and not stat.S_ISDIR(mode):
                raise GuardError("path ancestor must be a directory")
        if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
            raise GuardError("unexpected path type")
        return Path(os.path.normpath(path))
    except OSError as issue:
        raise GuardError("unavailable path") from issue


def locations(raw):
    own = safe_path(sys.argv[0])
    root = safe_path(own.parent if raw is None else raw, directory=True)
    configured = []
    for key in ("TMPDIR", "TEMP", "TMP"):
        if value := os.environ.get(key):
            if Path(os.path.abspath(value)).is_relative_to(root):
                raise GuardError("temp inside bundle")
            path = safe_path(value, directory=True)
            if path.is_relative_to(root):
                raise GuardError("temp inside bundle")
            configured.append(path)
    if configured:
        return root, configured[0]
    for raw in ("/dev/shm", "/tmp"):
        candidate = safe_path(raw, directory=True, optional=True)
        if candidate is not None and not candidate.is_relative_to(root):
            return root, candidate
    raise GuardError("no temporary directory outside bundle")


def preflight(root, sealing=False):
    optional = {CERTIFICATE, RECEIPT, MANIFEST} if sealing else set()
    present = {p.name for p in root.iterdir()}
    if not MEMBERS - optional <= present <= MEMBERS:
        raise GuardError("member coverage")
    for name in sorted(present):
        safe_path(root.joinpath(name))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reject_float(_):
    raise CertificateError("noninteger JSON token")


def object_without_duplicates(pairs):
    answer = dict(pairs)
    if len(answer) != len(pairs):
        raise CertificateError("duplicate JSON key")
    return answer


def unpack(data):
    return json.loads(data, parse_float=reject_float, parse_constant=reject_float,
                      object_pairs_hook=object_without_duplicates)


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def compare_certificate(candidate, derived):
    parsed = unpack(candidate)
    if candidate != canonical(parsed):
        raise CertificateError("canonical encoding")
    if candidate != canonical(derived):
        raise CertificateError("certificate mismatch")
    return parsed


def manifest_bytes(root):
    return "".join(f"{sha((root.joinpath(name)).read_bytes())}  {name}\n" for name in COVERED).encode("ascii")


def verify_manifest(root):
    raw = (root.joinpath(MANIFEST)).read_bytes()
    if b"\r" in raw or not raw.endswith(b"\n"):
        raise GuardError("manifest LF")
    records = raw[:-1].split(b"\n")
    if len(records) != len(COVERED):
        raise GuardError("manifest record count")
    for line, name in zip(records, COVERED):
        record = re.fullmatch(rb"([0-9a-f]{64})  ([a-zA-Z0-9_.]+)", line)
        if record is None or record[2] != name.encode("ascii"):
            raise GuardError("manifest names")
        if record[1].decode("ascii") != sha((root.joinpath(name)).read_bytes()):
            raise GuardError("manifest digest mismatch")


def inspect_code(raw):
    for node in ast.walk(ast.parse(raw)):
        kind = type(node).__name__
        if kind in {"Assert", "Pow", "Div"}:
            raise GuardError("inexact or optimizable Python expression")
        if isinstance(node, ast.Constant) and type(node.value) not in {
            int, bool, str, bytes, type(None), type(Ellipsis)
        }:
            raise GuardError("noninteger numeric constant")
        if isinstance(node, ast.Name) and node.id in {"float", "pow"}:
            raise GuardError("inexact numeric operation")
        if isinstance(node, ast.Import) and any(a.name == "fractions" for a in node.names):
            raise GuardError("unsupported arithmetic import")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            if isinstance(node.func.value, ast.Name) and node.func.value.id == "json":
                if node.func.attr in {"loads", "load"}:
                    options = {x.arg for x in node.keywords}
                    if not {"parse_float", "parse_constant"} <= options:
                        raise GuardError("noninteger JSON parsing allowed")


def inspect_public_files(root, sealing=False):
    prohibited = (
        b"/" + b"home/", b"AS" + b"TRA-", b"S" + b"OL-", b"OP" + b"US",
        b"QW" + b"EN", b"LP" + b"I-", b"SO" + b"P-", b"EX" + b"P-",
        b"AU" + b"DIT-", b"VI" + b"BE-", b"cl" + b"aude", b"co" + b"dex",
        b"gp" + b"t-", b"mis" + b"tral", b"gem" + b"ini",
        b"open" + b"ai", b"anth" + b"ropic",
    )
    checked = []
    for name in (*DOCS, *SCRIPTS) if sealing else COVERED:
        path = root.joinpath(name)
        if not path.exists():
            continue
        raw = path.read_bytes()
        if any(word.lower() in raw.lower() for word in prohibited) or re.search(rb"\bF[1-7]\b", raw):
            raise GuardError(f"private string in {name}")
        if name in SCRIPTS:
            inspect_code(raw)
        checked.append(name)
    return checked


def interrupt(_sig, _frame):
    raise Deadline("supervisor interrupted")


def prepare_supervisor():
    # Linux makes orphaned grandchildren waitable by this process before they are reaped.
    if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0):
        raise OSError(ctypes.get_errno(), "cannot become a child subreaper")
    signal.signal(signal.SIGTERM, interrupt)


def child_unblock():
    signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGTERM})


def signal_group(child, sig):
    try:
        os.killpg(child.pid, sig)
    except ProcessLookupError:
        pass


def stop_group(child):
    signal_group(child, signal.SIGTERM)
    try:
        child.communicate(timeout=1)
    except subprocess.TimeoutExpired:
        pass
    finally:
        signal_group(child, signal.SIGKILL)
    out, err = child.communicate()
    while True:
        try:
            os.waitpid(-child.pid, 0)
        except ChildProcessError:
            break
    return out, err


def python(script, *args, optimized=False):
    flags = ["-O"] if optimized else []
    return [sys.executable, "-I", *flags, "-B", "-W", "error", str(script), *map(str, args)]


def run_children(jobs, *, cwd, env=None, scratch=None):
    environment = os.environ.copy() if env is None else env.copy()
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    active = {}
    results = {}
    poller = select.poll()
    with ExitStack() as streams:
        try:
            for index, (command, seconds) in enumerate(jobs):
                out = streams.enter_context(tempfile.TemporaryFile(dir=scratch))
                err = streams.enter_context(tempfile.TemporaryFile(dir=scratch))
                start = time.monotonic_ns()
                prior = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})
                try:
                    child = subprocess.Popen(command, cwd=cwd, env=environment, stdin=subprocess.DEVNULL,
                                             stdout=out, stderr=err, start_new_session=True,
                                             preexec_fn=child_unblock)
                    active[index] = (child, out, err, start, start + seconds * 1000000000)
                finally:
                    signal.pthread_sigmask(signal.SIG_SETMASK, prior)

            while active:
                now = time.monotonic_ns()
                completed = []
                for index, (child, out, err, start, deadline) in active.items():
                    status = child.poll()
                    if status is None and now >= deadline:
                        stop_group(child)
                        status = "timeout"
                    if status is not None:
                        out.seek(0)
                        err.seek(0)
                        results[index] = (status, out.read(), err.read(), time.monotonic_ns() - start)
                        completed.append(index)
                for index in completed:
                    del active[index]
                if active:
                    poller.poll(10)
        except BaseException:
            for child, _, _, _, _ in active.values():
                stop_group(child)
            raise
    return [results[index] for index in range(len(jobs))]


def execute(command, *, cwd, seconds, env=None):
    return run_children([(command, seconds)], cwd=cwd, env=env)[0]


SLEEPER = """import os
import signal
import time

with open({pidfile!r}, "w") as f:
    grandchild = os.fork()
    if not grandchild:
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        f.write(str(os.getppid()) + " " + str(os.getpid()) + "\\n")
        f.flush()
        time.sleep(60)
        os._exit(0)
    time.sleep(60)
"""


def timeout_control(folder):
    pidfile = folder.joinpath("pids")
    command = [sys.executable, "-I", "-B", "-c", SLEEPER.format(pidfile=str(pidfile))]
    status, out, err, _ = execute(command, cwd=folder, seconds=2)
    insist(status == "timeout" and not out and not err, "timeout control did not time out cleanly")
    pids = list(map(int, pidfile.read_text(encoding="ascii").split()))
    insist(len(set(pids)) == 2, "timeout control did not start two processes")
    dead = 0
    for pid in pids:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            dead += 1
    insist(dead == len(pids), "process group left a live PID")
    return dict(timeouts=int(status == "timeout"), pids_dead=dead, orphans=len(pids) - dead)


def clean_result(result, label):
    status, out, err, wall = result
    insist(status == 0 and not err, f"{label} failed (status {status}): {err.decode(errors='replace')}")
    payload = unpack(out)
    insist(out == canonical(payload), f"{label} output encoding")
    return payload, dict(wall_ns=wall, stdout_sha256=sha(out), stdout_bytes=len(out), stderr_bytes=len(err))


def reconcile(primary, oracle):
    for key in ("binary_endpoint", "ternary_endpoint", "plane", "shapes", "cube_pairs", "marked",
                "small_schemes", "flip_components"):
        insist(primary[key] == oracle[key], f"oracle mismatch: {key}")
    insist(oracle["ternary_rank_five"] == primary["ternary_rows"][0], "independent rank-five census")
    for key in ("rank_seven", "order_seven"):
        shared = primary[key].keys() & oracle[key].keys()
        insist(shared and all(primary[key][k] == oracle[key][k] for k in shared),
               f"oracle mismatch: {key}")
    for key in ("minimal", "square_obstructions"):
        insist(primary[key].keys() == oracle[key].keys(), "obstruction coverage")
        for name, row in primary[key].items():
            other = oracle[key][name]
            insist(row.keys() == other.keys(), "obstruction fields")
            for k in row:
                if k in ("fixed_dual", "sign_dual"):
                    insist((row[k] & row["carry"]).bit_count() % 2 == 1
                           and (other[k] & row["carry"]).bit_count() % 2 == 1, "dual pairing")
                else:
                    insist(row[k] == other[k], f"oracle mismatch: {name} {k}")
    return dict(primary=primary, independent=oracle)


def atomic_write(root, name, body):
    fd, stage = tempfile.mkstemp(prefix=".seal-", dir=root)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(body)
        os.chmod(stage, 0o644)
        os.replace(stage, root.joinpath(name))
    finally:
        if os.path.exists(stage):
            os.unlink(stage)


def milliseconds_remaining(deadline):
    return max(0, (deadline - time.monotonic_ns()) // 1000000)


def run_bundle(root, scratch, sealing):
    start = time.monotonic_ns()
    deadline = start + OVERALL_SECONDS * 1000000000
    preflight(root, sealing)
    if not sealing:
        verify_manifest(root)
    inspect_public_files(root, sealing)
    prepare_supervisor()
    environment = os.environ.copy()
    environment["TMPDIR"] = str(scratch)
    env = environment

    optimized = bool(sys.flags.optimize)

    def run(name, *options, maximum=MATH_SECONDS):
        remaining = milliseconds_remaining(deadline) // 1000
        if remaining <= 0:
            raise Deadline("bundle deadline")
        return execute(python(root.joinpath(name), "--root", root, *options, optimized=optimized),
                       cwd=root, seconds=min(maximum, remaining), env=env)

    math_jobs = [(python(root.joinpath(name), "--root", root, optimized=optimized), MATH_SECONDS)
                 for name in (PRIMARY, ORACLE)]
    computed = run_children(math_jobs, cwd=root, env=env, scratch=scratch)
    primary, primary_run = clean_result(computed[0], "primary mathematics")
    independent, oracle_run = clean_result(computed[1], "independent mathematics")
    result = reconcile(primary, independent)
    if not sealing:
        compare_certificate((root.joinpath(CERTIFICATE)).read_bytes(), result)
    certificate = canonical(result)
    with tempfile.TemporaryDirectory(prefix="witt-check-", dir=scratch) as temp:
        folder = Path(temp)
        reference = folder.joinpath("reference.json")
        reference.write_bytes(certificate)
        controls, controls_run = clean_result(run(MUTATOR, "--reference", reference, maximum=180), "controls")
        proof_dir = folder.joinpath("timeout")
        proof_dir.mkdir()
        control = timeout_control(proof_dir)
    if milliseconds_remaining(deadline) == 0:
        raise Deadline("bundle deadline")
    evidence = dict(certificate_sha256=sha(certificate), primary_run=primary_run,
                    oracle_run=oracle_run, mutation_run=controls_run, controls=controls,
                    bundle_timeout=control, seal_wall_ns=time.monotonic_ns() - start,
                    sealed_file_count=len(MEMBERS), manifest_entries=len(COVERED))
    if sealing:
        atomic_write(root, CERTIFICATE, certificate)
        atomic_write(root, RECEIPT, canonical(evidence))
        inspect_public_files(root)
        atomic_write(root, MANIFEST, manifest_bytes(root))
    else:
        raw = (root.joinpath(RECEIPT)).read_bytes()
        receipt = unpack(raw)
        insist(raw == canonical(receipt) and receipt.keys() == evidence.keys(), "receipt format")
        for key in ("certificate_sha256", "controls", "bundle_timeout", "sealed_file_count", "manifest_entries"):
            insist(canonical(receipt[key]) == canonical(evidence[key]), f"receipt mismatch: {key}")
        for name in ("primary_run", "oracle_run", "mutation_run"):
            recorded, live = receipt[name], evidence[name]
            insist(type(recorded["wall_ns"]) is int and recorded["wall_ns"] > 0, "receipt timing")
            insist(all(recorded[k] == live[k] for k in live if k != "wall_ns"), f"receipt stream: {name}")
        insist(type(receipt["seal_wall_ns"]) is int and receipt["seal_wall_ns"] > 0, "seal timing")
    preflight(root)
    verify_manifest(root)
    summary = dict(certificate_sha256=sha(certificate), files=len(MEMBERS), manifest=len(COVERED),
                   controls=controls, bundle_timeout=control)
    print(canonical(summary).decode(), end="")


def main():
    sys.set_int_max_str_digits(10000)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--seal", action="store_true")
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--manifest-control", action="store_true", help=argparse.SUPPRESS)
    mode.add_argument("--certificate-control", nargs=2, help=argparse.SUPPRESS)
    args = parser.parse_args()
    try:
        root, scratch = locations(args.root)
    except GuardError:
        print("REJECT path")
        return 12
    try:
        if args.certificate_control:
            candidate, reference = (safe_path(p) for p in args.certificate_control)
            compare_certificate(candidate.read_bytes(), unpack(reference.read_bytes()))
            print("OK certificate")
        elif args.manifest_control:
            preflight(root)
            verify_manifest(root)
            print("OK manifest")
        else:
            run_bundle(root, scratch, args.seal)
        return 0
    except GuardError as error:
        print(f"REJECT guard {error}")
        return 12
    except CertificateError as error:
        print(f"REJECT certificate {error}")
        return 43


if __name__ == "__main__":
    sys.exit(main())
