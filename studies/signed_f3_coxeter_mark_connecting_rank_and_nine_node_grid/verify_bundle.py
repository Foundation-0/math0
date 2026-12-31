"""Check or reseal a closed nine-file study directory."""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import ctypes
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
from time import perf_counter_ns


PRIMARY = "verify_f3_coxeter_mark.py"
ORACLE = "independent_oracle.py"
MUTATION = "mutate_f3_coxeter_mark.py"
SELF = "verify_bundle.py"
CERT = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
INPUTS = {"README.md", "MANUSCRIPT.md", PRIMARY, ORACLE, MUTATION, SELF}
OUTPUTS = {CERT, RECEIPT, MANIFEST}
MODES = {
    "isolated": ("-I", "-B"),
    "optimized": ("-I", "-O", "-B"),
    "warning_error": ("-I", "-B", "-W", "error"),
}
ENGINE_TIMEOUT = 60  # outer deadline; the mutation runner's inner limit is 30
GRACE = 1  # SIGTERM grace, strictly below ENGINE_TIMEOUT
MIN_PAIRS = 15  # minimum paired mutants a seal or check must observe
TERM_SIGNALS = (signal.SIGHUP, signal.SIGINT, signal.SIGQUIT, signal.SIGTERM)


class Rejected(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Rejected(reason)


def reject_float(_value):
    raise Rejected("noninteger JSON number")


def decode(raw):
    return json.loads(raw, parse_float=reject_float, parse_constant=reject_float)


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode()


def safe_path(path):
    full = Path(path).absolute()
    location = Path(full.anchor)
    mode = os.lstat(location).st_mode
    for name in full.parts[1:]:
        require(stat.S_ISDIR(mode), "non-directory path component")
        location = location.parent if name == ".." else location.joinpath(name)
        mode = os.lstat(location).st_mode
        require(not stat.S_ISLNK(mode), "symbolic path component")
    return location


def outside_scratch(root):
    supplied = []
    for name in ("TMPDIR", "TEMP", "TMP"):
        raw = os.environ.get(name)
        if raw:
            directory = safe_path(raw)
            require(not directory.is_relative_to(root), "temporary path inside root")
            require(directory.is_dir(), "temporary path directory")
            supplied.append(directory)
    if supplied:
        return supplied[0]
    for candidate in (Path("/tmp"), Path("/dev/shm")):
        if candidate.is_dir():
            directory = safe_path(candidate)
            if not directory.is_relative_to(root) and os.access(directory, os.W_OK):
                return directory
    raise Rejected("external temporary directory")


def inventory(root, seal):
    with os.scandir(root) as entries:
        by_name = {entry.name: entry.stat(follow_symlinks=False).st_mode for entry in entries}
    names = set(by_name)
    require(INPUTS <= names <= INPUTS | OUTPUTS and (seal or names == INPUTS | OUTPUTS),
            "bundle file inventory")
    require(all(stat.S_ISREG(mode) for mode in by_name.values()), "regular bundle files")
    return names


def lint(root):
    banned_calls = {"pow", "float", "complex", "eval", "exec"}
    banned_attrs = {"pow", "sqrt", "truediv", "floor", "ceil", "exp", "log", "log2",
                    "log10", "div", "mod", "fmod", "frexp", "ldexp", "hypot", "atan2"}
    allowed_math = {"factorial", "prod", "gcd", "comb", "isqrt", "perm"}
    banned_modules = {"fractions", "decimal"}
    for filename in (PRIMARY, ORACLE, MUTATION, SELF):
        tree = ast.parse(root.joinpath(filename).read_bytes(), filename=filename)
        banned_names = set(banned_calls)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for module in node.names:
                    require(module.name.split(".")[0] not in banned_modules,
                            "exact arithmetic syntax")
            elif isinstance(node, ast.ImportFrom):
                for alias in node.names:
                    require(alias.name not in banned_calls | banned_attrs,
                            "exact arithmetic syntax")
            elif (isinstance(node, ast.Assign) and len(node.targets) == 1
                  and isinstance(node.targets[0], ast.Name)):
                value = node.value
                if isinstance(value, ast.Name) and value.id in banned_names:
                    banned_names.add(node.targets[0].id)
                elif isinstance(value, ast.Attribute) and value.attr in banned_attrs:
                    banned_names.add(node.targets[0].id)
        for node in ast.walk(tree):
            banned_kind = type(node).__name__ in ("Pow", "Div", "Assert")
            banned_number = isinstance(node, ast.Constant) and type(node.value).__name__ in (
                "float", "complex")
            require(not (banned_kind or banned_number), "exact arithmetic syntax")
            if isinstance(node, ast.Call):
                func = node.func
                if isinstance(func, ast.Name):
                    require(func.id not in banned_names, "exact arithmetic syntax")
                elif isinstance(func, ast.Attribute):
                    if isinstance(func.value, ast.Name) and func.value.id == "math":
                        require(func.attr in allowed_math, "exact arithmetic syntax")
                    else:
                        require(func.attr not in banned_attrs, "exact arithmetic syntax")


def digest(data):
    return sha256(data).hexdigest()


def manifest_bytes(root):
    return "".join(f"{digest(root.joinpath(name).read_bytes())}  {name}\n"
                   for name in sorted(INPUTS | {CERT, RECEIPT})).encode()


def verify_manifest(root):
    raw = root.joinpath(MANIFEST).read_bytes()
    require(b"\r" not in raw and raw.endswith(b"\n"), "manifest requires binary LF")
    require(raw == manifest_bytes(root), "manifest digest mismatch")


class _SigSet(ctypes.Structure):
    _fields_ = [("bits", ctypes.c_ulong * 16)]


_LIBC = ctypes.CDLL(None, use_errno=True)
_PR_SET_CHILD_SUBREAPER = 36


def _block_terms():
    old = _SigSet()
    new = _SigSet()
    _LIBC.sigemptyset(ctypes.byref(new))
    for sig in TERM_SIGNALS:
        _LIBC.sigaddset(ctypes.byref(new), sig)
    if _LIBC.pthread_sigmask(signal.SIG_BLOCK, ctypes.byref(new), ctypes.byref(old)) != 0:
        raise Rejected("signal mask")
    return old


def _restore_mask(old):
    if _LIBC.pthread_sigmask(signal.SIG_SETMASK, ctypes.byref(old), None) != 0:
        raise Rejected("signal mask restore")


def _enable_subreaper():
    if _LIBC.prctl(_PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
        raise Rejected("subreaper")


def _descendants(pid):
    found = []
    stack = [pid]
    while stack:
        current = stack.pop()
        try:
            with open(f"/proc/{current}/task/{current}/children") as handle:
                kids = [int(x) for x in handle.read().split()]
        except OSError:
            continue
        for kid in kids:
            if kid not in found:
                found.append(kid)
                stack.append(kid)
    return found


def _live(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


def spawn_group(argv):
    _enable_subreaper()
    return subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)


def reap_group(proc):
    """SIGTERM, then unconditional SIGKILL, to the group and all descendants.

    Descendants in nested sessions are reached individually, adopted via the
    subreaper setting, reaped, and verified dead.
    """
    targets = _descendants(proc.pid)
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(proc.pid, sig)
        except ProcessLookupError:
            pass
        for pid in targets:
            try:
                os.kill(pid, sig)
            except ProcessLookupError:
                pass
        if sig == signal.SIGTERM:
            try:
                proc.wait(timeout=GRACE)
            except subprocess.TimeoutExpired:
                pass
    try:
        proc.wait(timeout=GRACE)
    except subprocess.TimeoutExpired:
        pass
    for pid in targets:
        try:
            os.waitpid(pid, 0)
        except ChildProcessError:
            pass
    survivors = [pid for pid in [proc.pid, *targets] if _live(pid)]
    require(not survivors, "descendant survival")
    return targets


def run_group(argv, timeout):
    """Run argv in a new session under the hardened process-group reaper.

    The calling thread blocks termination signals across the wait and reap
    window (taken after the spawn, so children keep the default mask), so a
    runner always finishes killing its tree.  The inner grace deadline is
    strictly below the outer timeout.
    """
    proc = spawn_group(argv)
    old = _block_terms()
    timed_out = False
    try:
        try:
            out, err = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            reap_group(proc)
            out, err = proc.communicate()
    finally:
        _restore_mask(old)
        if proc.poll() is None:
            reap_group(proc)
        proc.communicate()
    result = subprocess.CompletedProcess(argv, proc.returncode, out, err)
    result.timed_out = timed_out
    return result


def invoke(root, filename, flags, *args):
    command = [sys.executable, *flags, str(root.joinpath(filename)), "--root", str(root), *args]
    return run_group(command, ENGINE_TIMEOUT)


def successful(root, filename, flags, *args):
    start = perf_counter_ns()
    result = invoke(root, filename, flags, *args)
    elapsed = perf_counter_ns() - start
    if result.returncode or result.stderr or result.timed_out:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        raise Rejected(f"{filename} exit {result.returncode} {detail}")
    return result.stdout, elapsed


def derive_certificate(root):
    payload, measurements = {}, {}
    for filename in (PRIMARY, ORACLE):
        raw, elapsed = successful(root, filename, MODES["isolated"], "--derive")
        require(canonical(decode(raw)) == raw, "canonical derived certificate")
        payload[filename] = raw
        measurements[filename] = elapsed
    require(payload[PRIMARY] == payload[ORACLE], "independent derivations disagree")
    return payload[PRIMARY], measurements


def replay_mode(root, flags):
    records, timings = {}, {}
    for filename in (PRIMARY, ORACLE, MUTATION):
        records[filename], timings[filename] = successful(root, filename, flags)
    return records, timings


def replay(root):
    first, observations = None, {}
    with ThreadPoolExecutor(max_workers=len(MODES)) as pool:
        pending = {mode: pool.submit(replay_mode, root, flags) for mode, flags in MODES.items()}
    for mode, task in pending.items():
        records, timings = task.result()
        for filename in (PRIMARY, ORACLE):
            require(records[filename] == b"EXACT CERTIFICATE PASS\n", "certificate replay")
        if first is None:
            first = records
        require(first == records, "isolated, optimized and warning-error replay differ")
        observations[mode] = timings
    controls = decode(first[MUTATION])
    require(controls["crash_as_kill"] == controls["semantic_crashes"] == 0 and
            controls["semantic_kills"] == 2 * controls["paired_mutations"] and
            controls["paired_mutations"] >= MIN_PAIRS and
            controls["staged_crashes"] == 4 and
            controls["cert_crash_controls"] == 2 and
            controls["wrong_scorer_crash_kills"] == (
                controls["staged_crashes"] + controls["cert_crash_controls"]) and
            controls["certificate_tampers"] == 10 and
            controls["path_controls"] == 16 and
            controls["survivor_controls"] == 1 and
            controls["sleeper_pid_deaths"] == 2 * controls["live_timeouts"], "mutation report")
    return controls, observations, {name: digest(raw) for name, raw in first.items()}


def manifest_controls(root, scratch):
    probe = scratch.joinpath("manifest_probe")
    probe.mkdir()
    for name in inventory(root, seal=False):
        shutil.copyfile(root.joinpath(name), probe.joinpath(name))
    target = probe.joinpath(MANIFEST)
    original = target.read_bytes()
    bad_digit = b"0" if original[:1] != b"0" else b"1"
    variants = {
        "binary_crlf": (original.replace(b"\n", b"\r\n"), b"manifest requires binary LF"),
        "digest_mismatch": (bad_digit + original[1:], b"manifest digest mismatch"),
    }
    counts = {}
    for label, (raw, message) in variants.items():
        target.write_bytes(raw)
        result = invoke(probe, SELF, MODES["isolated"], "--check")
        require((result.returncode, result.stdout, result.stderr) ==
                (3, b"", b"REJECTED " + message + b"\n"), "manifest tamper rejection")
        counts[label] = counts.get(label, 0) + 1
    return counts


def positive_integer(value):
    return type(value) is int and value > 0


def check_receipt(root, controls, hashes, manifest_tests):
    raw = root.joinpath(RECEIPT).read_bytes()
    receipt = decode(raw)
    require(raw == canonical(receipt), "canonical receipt")
    current = {"certificate_sha256": digest(root.joinpath(CERT).read_bytes()),
               "manifest_controls": manifest_tests, "mutation_controls": controls,
               "replay_stdout_sha256": hashes}
    require(set(receipt) == set(current) | {"measurements_ns"} and
            all(receipt[key] == value for key, value in current.items()), "receipt replay")
    measurements = receipt["measurements_ns"]
    require(set(measurements) == {"derive", "replay", "manifest_controls"} and
            set(measurements["derive"]) == {PRIMARY, ORACLE} and
            set(measurements["replay"]) == set(MODES) and
            all(set(row) == {PRIMARY, ORACLE, MUTATION} for row in measurements["replay"].values()) and
            all(positive_integer(v) for v in (*measurements["derive"].values(),
                                             measurements["manifest_controls"],
                                             *(n for row in measurements["replay"].values()
                                               for n in row.values()))), "receipt measurements")


def report(root, controls, manifest_tests):
    summary = {"certificate_sha256": digest(root.joinpath(CERT).read_bytes()),
               "manifest_controls": manifest_tests, "mutation_controls": controls,
               "files": len(inventory(root, seal=False)),
               "manifest_entries": len(root.joinpath(MANIFEST).read_bytes().splitlines())}
    sys.stdout.buffer.write(canonical(summary))


def check_bundle(root, scratch):
    verify_manifest(root)
    lint(root)
    controls, _, hashes = replay(root)
    manifest_tests = manifest_controls(root, scratch)
    check_receipt(root, controls, hashes, manifest_tests)
    report(root, controls, manifest_tests)


def install_seal(stage, root):
    # The sibling keeps replacements on one filesystem and keeps temporary
    # files outside the sealed directory. The manifest is committed last.
    with tempfile.TemporaryDirectory(prefix=".f3-seal-", dir=root.parent) as directory:
        sibling = Path(directory)
        for name in (CERT, RECEIPT, MANIFEST):
            shutil.copyfile(stage.joinpath(name), sibling.joinpath(name))
        for name in (CERT, RECEIPT, MANIFEST):
            os.replace(sibling.joinpath(name), root.joinpath(name))


def seal_bundle(root, scratch):
    stage = scratch.joinpath("study")
    stage.mkdir()
    for name in INPUTS:
        shutil.copyfile(root.joinpath(name), stage.joinpath(name))
    lint(stage)
    raw, derivation = derive_certificate(stage)
    stage.joinpath(CERT).write_bytes(raw)
    controls, replay_times, hashes = replay(stage)
    stage.joinpath(RECEIPT).write_bytes(b"{}\n")
    stage.joinpath(MANIFEST).write_bytes(manifest_bytes(stage))
    start = perf_counter_ns()
    manifest_tests = manifest_controls(stage, scratch)
    control_time = perf_counter_ns() - start
    receipt = {"certificate_sha256": digest(raw), "manifest_controls": manifest_tests,
               "mutation_controls": controls, "replay_stdout_sha256": hashes,
               "measurements_ns": {"derive": derivation, "replay": replay_times,
                                   "manifest_controls": control_time}}
    stage.joinpath(RECEIPT).write_bytes(canonical(receipt))
    stage.joinpath(MANIFEST).write_bytes(manifest_bytes(stage))
    require(all(stage.joinpath(name).read_bytes() == root.joinpath(name).read_bytes()
                for name in INPUTS), "input changed during seal")
    verify_manifest(stage)
    check_receipt(stage, controls, hashes, manifest_tests)
    install_seal(stage, root)
    verify_manifest(root)
    report(root, controls, manifest_tests)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=str(Path(__file__).parent))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--seal", action="store_true")
    args = parser.parse_args()
    try:
        safe_path(__file__)
        root = safe_path(args.root)
        require(root.is_dir(), "root directory")
        staging = outside_scratch(root)
        descriptor = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            fcntl.flock(descriptor, fcntl.LOCK_EX if args.seal else fcntl.LOCK_SH)
            inventory(root, seal=args.seal)
            # Reject bad manifests before launching a subprocess or creating scratch.
            if args.check:
                verify_manifest(root)
            with tempfile.TemporaryDirectory(prefix="f3-bundle-", dir=staging) as scratch:
                action = seal_bundle if args.seal else check_bundle
                action(root, Path(scratch))
        finally:
            os.close(descriptor)
        return 0
    except (Rejected, OSError, UnicodeError, json.JSONDecodeError, subprocess.TimeoutExpired) as error:
        detail = str(error) if isinstance(error, Rejected) else type(error).__name__
        print("REJECTED " + detail, file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
