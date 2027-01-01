"""Check or reseal the exact study and its file manifest."""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import ctypes
from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys
import threading
import time
from tempfile import TemporaryDirectory
from time import monotonic_ns


ENGINES = ("verify_frobenius_kdv.py", "independent_oracle.py")
PROGRAMS = (*ENGINES, "mutate_frobenius_kdv.py", "verify_bundle.py")
SOURCES = ("README.md", "MANUSCRIPT.md", *PROGRAMS)
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
SIGNED = tuple(sorted((*SOURCES, CERTIFICATE, RECEIPT)))
FILES = frozenset((*SIGNED, MANIFEST))
MODES = {"plain": ("-I", "-B"), "optimized": ("-I", "-O", "-B"),
         "warnings": ("-I", "-B", "-W", "error")}
ENGINE_DEADLINE = 120
SUITE_DEADLINE = 600
GRACE = 1
ALLOWED_IMPORTS = frozenset((
    "argparse", "ast", "collections", "concurrent.futures", "ctypes", "dataclasses",
    "hashlib", "itertools", "json", "math", "os", "pathlib", "selectors", "signal",
    "stat", "subprocess", "sys", "tempfile", "threading", "time",
))
ALLOWED_FROM = {
    "collections": frozenset(("Counter",)),
    "concurrent.futures": frozenset(("ThreadPoolExecutor",)),
    "dataclasses": frozenset(("dataclass",)),
    "fractions": frozenset(("Fraction",)),
    "hashlib": frozenset(("sha256",)),
    "itertools": frozenset(("combinations", "groupby", "product")),
    "math": frozenset(("comb", "factorial", "gcd", "prod")),
    "pathlib": frozenset(("Path",)),
    "tempfile": frozenset(("TemporaryDirectory",)),
    "time": frozenset(("monotonic_ns",)),
}
ALLOWED_MATH = frozenset(("comb", "factorial", "gcd", "prod"))
ACTIVE = []
ACTIVE_LOCK = threading.Lock()


def terminate_handler(signum, frame):
    with ACTIVE_LOCK:
        children = list(ACTIVE)
    for child in children:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    sys.exit(128 + signum)


class BundleFailure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise BundleFailure(message)


def no_links(raw, kind):
    raw = os.fspath(raw)
    absolute = raw if os.path.isabs(raw) else os.getcwd() + "/" + raw
    cursor = "/"
    try:
        for piece in absolute.split("/"):
            if piece:
                cursor = os.path.join(cursor, piece)
                if stat.S_ISLNK(os.lstat(cursor).st_mode):
                    raise BundleFailure("path rejected")
        require(kind(os.lstat(cursor).st_mode), "path rejected")
    except OSError as error:
        raise BundleFailure("path rejected") from error
    return Path(os.path.normpath(cursor))


def scratch_parent(root):
    candidates = [os.environ.get(key) for key in ("TMPDIR", "TEMP", "TMP")]
    for raw in (*candidates, "/tmp", "/var/tmp", "/dev/shm"):
        if not raw:
            continue
        try:
            candidate = no_links(raw, stat.S_ISDIR)
        except BundleFailure:
            continue
        if not candidate.is_relative_to(root) and os.access(candidate, os.W_OK | os.X_OK):
            return candidate
    raise BundleFailure("external scratch unavailable")


def files_at(root, seal):
    found = {p.name for p in root.iterdir()}
    require(found <= FILES and (set(SOURCES) <= found if seal else found == FILES),
            "bundle inventory rejected")
    return {name: no_links(root.joinpath(name), stat.S_ISREG) for name in found}


def digest(data):
    return sha256(data).hexdigest()


def make_manifest(payloads):
    return "".join(f"{digest(payloads[name])}  {name}\n" for name in SIGNED).encode("ascii")


def check_manifest(paths):
    actual = paths[MANIFEST].read_bytes()
    lines = actual.split(b"\n")
    require(len(lines) == len(SIGNED) + 1 and lines[-1] == b"", "manifest format rejected")
    for row, name in zip(lines[:-1], SIGNED):
        suffix = b"  " + name.encode("ascii")
        require(len(row) == 64 + len(suffix) and row[64:] == suffix
                and all(x in b"0123456789abcdef" for x in row[:64]), "manifest format rejected")
    wanted = make_manifest({name: paths[name].read_bytes() for name in SIGNED})
    require(actual == wanted, "manifest digest rejected")
    return len(lines) - 1


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode() + b"\n"


def reject_float(_):
    raise ValueError("inexact number")


def read_json(payload):
    try:
        value = json.loads(payload, parse_float=reject_float, parse_constant=reject_float)
        require(canonical(value) == payload, "canonical JSON rejected")
        return value
    except (TypeError, ValueError) as error:
        raise BundleFailure("canonical JSON rejected") from error


def source_checks(paths):
    checked = 0
    for name in PROGRAMS:
        source = paths[name].read_bytes()
        require(b"\r" not in source, "source line endings rejected")
        for node in ast.walk(ast.parse(source, filename=name)):
            require(type(node).__name__ not in {"Pow", "Div", "Assert"}, "inexact source rejected")
            if isinstance(node, ast.Constant):
                require(type(node.value).__name__ not in {"float", "complex"}, "inexact literal rejected")
            if isinstance(node, ast.Name):
                require(node.id not in {"pow", "float"}, "inexact name rejected")
            if isinstance(node, ast.Attribute):
                require(node.attr not in {"pow", "float_power"}, "power call rejected")
                if isinstance(node.value, ast.Name) and node.value.id == "math":
                    require(node.attr in ALLOWED_MATH, "math attribute rejected")
            if isinstance(node, ast.Import):
                require(all(n.name in ALLOWED_IMPORTS for n in node.names), "import rejected")
            if isinstance(node, ast.ImportFrom):
                require(node.module in ALLOWED_FROM
                        and all(n.name in ALLOWED_FROM[node.module] for n in node.names),
                        "import rejected")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "json":
                    if node.func.attr in {"load", "loads"}:
                        require({"parse_float", "parse_constant"} <= {k.arg for k in node.keywords},
                                "JSON parser rejected")
        checked += 1
    return checked


def parent_map():
    """Map every visible pid to its parent pid via /proc."""
    parents = {}
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        try:
            with open("/proc/" + entry + "/stat", "rb") as handle:
                data = handle.read()
        except OSError:
            continue
        tail = data[data.rfind(b")") + 2:].split()
        if len(tail) > 1:
            parents[int(entry)] = int(tail[1])
    return parents


def descendant_pids(root, parents):
    found = []
    stack = [root]
    while stack:
        pid = stack.pop()
        for kid, parent in parents.items():
            if parent == pid:
                found.append(kid)
                stack.append(kid)
    return found


def reap_pids(pids):
    """Reap the listed pids as subreaper until every one is gone."""
    pending = set(pids)
    for _ in range(2000):
        for pid in list(pending):
            try:
                os.waitpid(pid, 0)
                pending.discard(pid)
            except ChildProcessError:
                try:
                    os.kill(pid, 0)
                except ProcessLookupError:
                    pending.discard(pid)
        if not pending:
            return
        time.sleep(0)
    raise BundleFailure("descendant survived teardown")


def end_session(child):
    """SIGTERM, a grace period, then unconditional SIGKILL to group and tree."""
    parents = parent_map()
    tree = descendant_pids(child.pid, parents)
    try:
        os.killpg(child.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        child.communicate(timeout=GRACE)
    except subprocess.TimeoutExpired:
        pass
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    for pid in tree:
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    child.communicate()
    reap_pids(tree + [child.pid])


def child_setup():
    # Undo the parent's SIGTERM block so the child keeps default dispositions.
    signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGTERM})


def run_script(name, arguments, flags, root, environment=None, timeout=ENGINE_DEADLINE):
    start = monotonic_ns()
    with ACTIVE_LOCK:
        signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})
        try:
            child = subprocess.Popen([sys.executable, *flags, str(root.joinpath(name)), *arguments],
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=root,
                                     env=environment, start_new_session=True, preexec_fn=child_setup)
            ACTIVE.append(child)
        finally:
            signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGTERM})
    try:
        with child:
            try:
                stdout, stderr = child.communicate(timeout=timeout)
            except subprocess.TimeoutExpired:
                end_session(child)
                raise BundleFailure(f"{name} timed out") from None
    finally:
        with ACTIVE_LOCK:
            ACTIVE.remove(child)
    elapsed = monotonic_ns() - start
    require(child.returncode == 0 and not stderr, f"{name} failed")
    return stdout, {"wall_ns": elapsed, "stderr_bytes": len(stderr), "stdout_sha256": digest(stdout)}


def measure_mathematics(root, seal):
    arguments = ("--root", str(root), "--emit" if seal else "--check")
    jobs = [(name, mode) for name in ENGINES for mode in MODES]

    def measure(job):
        name, mode = job
        return run_script(name, arguments, MODES[mode], root)

    runs = {name: {} for name in ENGINES}
    sections = {}
    plain_output = {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        for (name, mode), (stdout, entry) in zip(jobs, pool.map(measure, jobs)):
            envelope = read_json(stdout)
            require(type(envelope["checks"]) is int and envelope["checks"] > 0, "math count rejected")
            runs[name][mode] = {**entry, "checks": envelope["checks"]}
            if mode == "plain":
                plain_output[name] = stdout
                sections[name] = canonical(envelope["certificate"])
            else:
                require(stdout == plain_output[name], "interpreter mode parity rejected")
    primary, oracle = (sections[name] for name in ENGINES)
    require(primary == oracle, "independent certificate mismatch")
    return primary, runs


def measure_suite(root, scratch):
    environment = dict(os.environ)
    for key in ("TMPDIR", "TEMP", "TMP"):
        environment[key] = str(scratch)
    flags = MODES["optimized"] if sys.flags.optimize else MODES["plain"]
    stdout, measured = run_script("mutate_frobenius_kdv.py", ("--root", str(root), "--check"),
                                  flags, root, environment, timeout=SUITE_DEADLINE)
    return {"run": measured, "counts": read_json(stdout)}


def receipt_matches(recorded, live):
    # Wall times vary on replay. Everything else is bound to live runs.
    require(isinstance(recorded, dict) and set(recorded) == set(live), "receipt structure rejected")
    require(type(recorded["verification_wall_ns"]) is int and recorded["verification_wall_ns"] > 0,
            "receipt timing rejected")
    require(recorded["source_files_checked"] == live["source_files_checked"], "receipt source count rejected")
    require(set(recorded["mathematics"]) == set(live["mathematics"]), "receipt engine list rejected")
    require(set(recorded["suite"]) == set(live["suite"]) and
            recorded["suite"]["counts"] == live["suite"]["counts"], "receipt suite counts rejected")
    records = [(recorded["suite"]["run"], live["suite"]["run"])]
    for name in ENGINES:
        previous = recorded["mathematics"][name]
        require(set(previous) == set(live["mathematics"][name]), "receipt mode list rejected")
        records.extend((previous[mode], live["mathematics"][name][mode]) for mode in MODES)
    for saved, observed in records:
        require(set(saved) == set(observed), "receipt run structure rejected")
        require(type(saved["wall_ns"]) is int and saved["wall_ns"] > 0, "receipt timing rejected")
        require(all(saved[k] == observed[k] for k in observed if k != "wall_ns"), "receipt run rejected")


def write_seal_file(root, name, data):
    path = root.joinpath(name)
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK, 0o644)
    with os.fdopen(descriptor, "wb") as output:
        info = os.fstat(output.fileno())
        require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1, "seal target rejected")
        output.truncate(0)
        output.write(data)


def check_or_seal(root, seal, manifest_only):
    start = monotonic_ns()
    paths = files_at(root, seal)
    if not seal:
        manifest_count = check_manifest(paths)
        if manifest_only:
            print(f"manifest {manifest_count} verified")
            return
    source_count = source_checks(paths)
    with TemporaryDirectory(prefix="frob-kdv-", dir=scratch_parent(root)) as directory:
        scratch = Path(directory)
        certificate, math_runs = measure_mathematics(root, seal)
        if seal:
            staged = scratch.joinpath("bundle")
            staged.mkdir()
            for name in SOURCES:
                staged.joinpath(name).write_bytes(paths[name].read_bytes())
            staged.joinpath(CERTIFICATE).write_bytes(certificate)
            suite = measure_suite(staged, scratch)
        else:
            require(paths[CERTIFICATE].read_bytes() == certificate, "certificate replay rejected")
            suite = measure_suite(root, scratch)
    live = {"mathematics": math_runs, "suite": suite, "source_files_checked": source_count,
            "verification_wall_ns": monotonic_ns() - start}
    if seal:
        updates = {CERTIFICATE: certificate, RECEIPT: canonical(live)}
        payloads = {name: paths[name].read_bytes() for name in SOURCES}
        for name, payload in (*updates.items(), (MANIFEST, make_manifest({**payloads, **updates}))):
            write_seal_file(root, name, payload)
        manifest_count = check_manifest(files_at(root, False))
    else:
        receipt_matches(read_json(paths[RECEIPT].read_bytes()), live)
    result = {"certificate_sha256": digest(certificate), "manifest_files": manifest_count,
              "math_checks": {name: math_runs[name]["plain"]["checks"] for name in ENGINES},
              "source_files_checked": source_count, "suite": suite["counts"]}
    sys.stdout.buffer.write(canonical(result))


def timeout_probe(root):
    """Exercise the run_script timeout branch against a nested-session sleeper."""
    with TemporaryDirectory(prefix="frob-kdv-probe-", dir=scratch_parent(root)) as directory:
        scratch = Path(directory)
        scratch.joinpath("sleep3.py").write_text(
            "import os, signal\n"
            "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
            "with open('pids.txt', 'a') as handle:\n"
            "    handle.write(str(os.getpid()) + '\\n')\n"
            "signal.pause()\n", encoding="ascii")
        scratch.joinpath("sleep2.py").write_text(
            "import os, signal, subprocess, sys\n"
            "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
            "with open('pids.txt', 'a') as handle:\n"
            "    handle.write(str(os.getpid()) + '\\n')\n"
            "subprocess.Popen([sys.executable, '-I', '-B', 'sleep3.py'], start_new_session=True)\n"
            "signal.pause()\n", encoding="ascii")
        scratch.joinpath("sleep1.py").write_text(
            "import os, signal, subprocess, sys\n"
            "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
            "with open('pids.txt', 'a') as handle:\n"
            "    handle.write(str(os.getpid()) + '\\n')\n"
            "subprocess.Popen([sys.executable, '-I', '-B', 'sleep2.py'], start_new_session=True)\n"
            "signal.pause()\n", encoding="ascii")
        try:
            run_script("sleep1.py", (), MODES["plain"], scratch, timeout=2)
        except BundleFailure as error:
            require("timed out" in str(error), "timeout probe rejected")
        else:
            raise BundleFailure("timeout probe rejected")
        pids = [int(line) for line in scratch.joinpath("pids.txt").read_text().split()]
        require(len(pids) == 3, "timeout probe rejected")
        for pid in pids:
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                continue
            raise BundleFailure("timeout probe rejected")
    print("timeout probe verified")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=str(Path(__file__).parent))
    actions = parser.add_mutually_exclusive_group(required=True)
    actions.add_argument("--check", action="store_true")
    actions.add_argument("--seal", action="store_true")
    actions.add_argument("--temp-probe", action="store_true", help=argparse.SUPPRESS)
    actions.add_argument("--timeout-probe", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--manifest-only", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.manifest_only and not args.check:
        parser.error("manifest inspection requires --check")
    if not sys.dont_write_bytecode:
        return 2
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, 1, 0, 0, 0) != 0:
        print("subreaper unavailable")
        return 4
    signal.signal(signal.SIGTERM, terminate_handler)
    try:
        no_links(__file__, stat.S_ISREG)
        root = no_links(args.root, stat.S_ISDIR)
        if args.temp_probe:
            with TemporaryDirectory(prefix="frob-kdv-", dir=scratch_parent(root)) as location:
                require(not Path(location).is_relative_to(root), "internal scratch rejected")
                print("external scratch verified")
        elif args.timeout_probe:
            timeout_probe(root)
        else:
            check_or_seal(root, args.seal, args.manifest_only)
    except (BundleFailure, OSError, ValueError, TypeError, KeyError, SyntaxError) as error:
        print(str(error) if isinstance(error, BundleFailure) else "bundle input rejected")
        return 4
    return 0


if __name__ == "__main__":
    sys.exit(main())
