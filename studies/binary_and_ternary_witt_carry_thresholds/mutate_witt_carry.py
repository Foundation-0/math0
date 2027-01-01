#!/usr/bin/env python3
"""Paired mathematical mutations, tampered seals, and process controls."""

import argparse
from collections import Counter
import ctypes
import hashlib
import json
import os
from pathlib import Path
import selectors
import shutil
import signal
import stat
import subprocess
import sys
import tempfile

def checked_path(path):
    """Inspect each component before interpreting its successor, including '..'."""
    current = Path("/")
    raw = Path(path)
    for part in (raw if raw.is_absolute() else Path.cwd().joinpath(raw)).parts[1:]:
        current = current.joinpath(part)
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise ValueError("path.symlink")
        if part == "..":
            current = current.parent.parent
    return current


def checked_root(path):
    checked_path(sys.argv[0])
    root = checked_path(path)
    if not root.is_dir():
        raise ValueError("path.root")
    for name in ("TMPDIR", "TEMP", "TMP"):
        if value := os.environ.get(name):
            # Check lexically first, even when the requested directory is absent.
            raw = Path(os.path.abspath(value))
            if raw.is_relative_to(root):
                raise ValueError("path.temp_inside")
            try:
                actual = checked_path(value)
            except FileNotFoundError:
                continue
            if actual.is_relative_to(root):
                raise ValueError("path.temp_inside")
    return root


def require(condition, label):
    if not condition:
        raise ValueError(label)


def reject_float(token):
    raise ValueError("json.noninteger")


def json_bytes(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def read_json(data):
    return json.loads(data, parse_float=reject_float, parse_constant=reject_float)


def python(flags, *args):
    return [sys.executable, "-I", *flags, "-B", *map(str, args)]


def terminate_group(process):
    """SIGTERM grace of at most one second, then unconditional SIGKILL."""
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        output = process.communicate(timeout=1)
    except subprocess.TimeoutExpired:
        output = None
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    if output is None:
        output = process.communicate()
    return output


def execute(command, cwd, env=None):
    previous = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM, signal.SIGINT})
    try:
        with subprocess.Popen(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, start_new_session=True) as process:
            try:
                try:
                    output, errors = process.communicate(timeout=15)
                except subprocess.TimeoutExpired:
                    terminate_group(process)
                    return "timeout", b"", b""
                return process.returncode, output, errors
            finally:
                if process.poll() is None:
                    terminate_group(process)
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, previous)


def classify(result, expected):
    status, output, errors = result
    if status == 42 and not errors and output:
        try:
            if read_json(output) == {"rejected": expected}:
                return "mathematical"
        except ValueError:
            pass
    if status == 0:
        return "survived"
    return "crash"


# Each edit is paired to the same probe on unedited source in the same
# interpreter mode. The last field identifies the mathematical failure.
MUTATIONS = [
    ("carry", "binary-witness", "reduce_xor(x & y for j, x",
     "reduce_xor(x ^ y for j, x", "pair formula"),
    ("tangent", "binary-witness", "enumerate((3, 7, 7))\n        for e in units(d)",
     "enumerate((3, 7, 7))\n        for e in units(d)[:1]", "Fano certificate"),
    ("rank", "pair-rank", "min(length - c, a * n - c)",
     "min(length - c - 1, a * n - c)", "pair rank bound"),
    ("lift", "binary-lift", "for h in bits(s):\n            for j, v in enumerate(T[L[h]])",
     "for h in ():\n            for j, v in enumerate(T[L[h]])", "inconsistent"),
    ("averaging", "order-five", "total = 0\n    for _ in range(5):",
     "total = 0\n    for _ in range(4):", "order-five average"),
    ("mod_nine", "ternary-witness", "sum(x * x * x for x in t) // 3",
     "sum(x * x * x for x in t) // 9", "ternary carry formula"),
    ("cancellation", "binary-witness", "U.append((x, m, m))",
     "U.append((x, m, m ^ e[0]))", "Fano cancellation"),
    ("plane-selection", "plane-cover", "for selection in combinations(systems, 7):",
     "for selection in combinations(systems, 8):", "short ternary stress"),
    ("plane-incidence", "plane-cover",
     "line = [j for j, t in enumerate(P) if dot(x, t) % 3 == 0]",
     "line = [j for j, t in enumerate(P) if dot(x, t) % 3 == 0][:3]", "plane order"),
    ("cube-pencil-rank", "cube-pencils", "or not t <= ranks[B] <= ranks[B ^ A]",
     "or not t < ranks[B] <= ranks[B ^ A]", "cube pencils"),
    ("cube-sing-rank", "cube-sing", "if ranks[M] == 4:",
     "if ranks[M] == 3:", "cube sing table"),
    ("c5-weights", "order-five-forms",
     "weights = [(1, 4, 0), (0, 1, 4), (4, 0, 1), (8, 1, 1), (1, 8, 1), (1, 1, 8)]",
     "weights = [(1, 4, 0), (0, 1, 4), (4, 0, 1), (8, 1, 1), (1, 8, 1), (1, 2, 8)]",
     "order-five forms"),
    ("sing5-locus", "order-five-relation",
     "Z = [z for z in range(1, 32) if not any((z & r).bit_count() % 2 for r in rows)]",
     "Z = [z for z in range(1, 31) if not any((z & r).bit_count() % 2 for r in rows)]",
     "order-five relation"),
    ("mask-threshold", "binary-cover", "threshold = 5 if key in NEW_ROWS else 4",
     "threshold = 5 if key in NEW_ROWS else 3", "binary cover"),
    ("ternary-threshold", "ternary-cover", "ok, events = masks3(a, y, wh, bad, 3)",
     "ok, events = masks3(a, y, wh, bad, 2)", "ternary count"),
    ("shape-window", "shape-cover", "for c in range(n, 17 - a - n):",
     "for c in range(n, 16 - a - n):", "shape cover"),
    ("exchange-prune", "binary-cover",
     "return len(b) == 1 << a and orbits[tuple(sorted(extras))] < ref",
     "return len(b) == 1 << a and orbits[tuple(sorted(extras))] <= ref", "binary cover"),
]


def paired_semantics(root, temp):
    source = root.joinpath("verify_witt_carry.py").read_text()
    target = temp.joinpath("paired.py")
    scored = Counter()
    for name, probe, original, replacement, expected in MUTATIONS:
        require(source.count(original) == 1, f"mutation.anchor {name}")
        for flags in ((), ("-O",)):
            command = python(flags, target, "--root", root, "--probe", probe)
            target.write_text(source)
            unmodified = execute(command, temp)
            require(unmodified[0] == 0 and not unmodified[2] and
                    read_json(unmodified[1]) == {"passed": probe}, f"mutation.baseline {name}")
            scored["baselines"] += 1
            target.write_text(source.replace(original, replacement, 1))
            result = classify(execute(command, temp), expected)
            scored[result] += 1
            require(result == "mathematical", f"mutation.{result} {name}")
    # A crashing program goes through the same classifier and both scorers.
    target.write_text('raise RuntimeError("intentional scorer control")\n')
    control = execute(python((), target), temp)
    require(b"RuntimeError: intentional scorer control" in control[2], "mutation.crash_control")
    examples = [classify(control, item[-1]) for item in MUTATIONS]
    proper = sum(value == "mathematical" for value in examples)
    wrong = sum(value in ("mathematical", "crash") for value in examples)
    crash_controls = sum(value == "crash" for value in examples)
    require((proper, wrong, crash_controls) == (0, len(MUTATIONS), len(MUTATIONS)),
            "mutation.scorer_control")
    return {"semantic_baselines": scored["baselines"], "semantic_mutants": scored["mathematical"],
            "crash_as_kill": scored["crash"], "crash_controls": crash_controls,
            "wrong_scorer_crash_as_kill": wrong}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def manifest(root):
    rows = []
    for path in sorted(root.iterdir()):
        if path.name != "SHA256SUMS.txt":
            rows.append(f"{sha(path.read_bytes())}  {path.name}\n")
    return "".join(rows).encode()


def clean_rejection(result, message):
    return result[0] == 1 and not result[1] and message.encode() in result[2] and b"Traceback" not in result[2]


def tamper_checks(root, temp):
    stage = temp.joinpath("tamper")
    stage.mkdir()
    # Keep tamper inputs writable even when the original seal is read-only.
    for source in root.iterdir():
        shutil.copyfile(source, stage.joinpath(source.name))
    seal = stage.joinpath("SHA256SUMS.txt")
    original = seal.read_bytes()
    cert = stage.joinpath("CERTIFICATES.json")
    good = cert.read_bytes()
    readme = stage.joinpath("README.md")
    base_readme = readme.read_bytes()
    command = python((), root.joinpath("verify_bundle.py"), "--root", stage, "--check")
    hits = Counter()

    for mode, expected in (
        ("manifest_crlf", "manifest.encoding"),
        ("manifest_digest", "manifest.digest"),
        ("certificate_float", "certificate.noninteger"),
        ("certificate_duplicate", "certificate.duplicate_key"),
        ("certificate_semantic", "oracle: witness.cancellation"),
    ):
        if mode == "manifest_crlf":
            seal.write_bytes(original.replace(b"\n", b"\r\n"))
        elif mode == "manifest_digest":
            readme.write_bytes(base_readme + b"\n digest control\n")
        else:
            data = read_json(good)
            if mode == "certificate_float":
                value = str(data["plane_selections"]).encode()
                field = b'"plane_selections":' + value
                bad = good.replace(field, field + b".0", 1)
            elif mode == "certificate_duplicate":
                bad = good.replace(b'{', b'{"binary_pairs":[],', 1)
            else:
                data["binary_witness"]["terms"][0][2][0] ^= 1
                bad = json_bytes(data)
            require(bad != good, "tamper.ineffective")
            cert.write_bytes(bad)
            seal.write_bytes(manifest(stage))
        require(clean_rejection(execute(command, temp), expected), f"tamper.{mode}")
        hits["manifest" if mode.startswith("manifest") else "certificate"] += 1
        cert.write_bytes(good)
        seal.write_bytes(original)
        readme.write_bytes(base_readme)
    return {"certificate_tampers": hits["certificate"], "manifest_tampers": hits["manifest"]}


def path_checks(root, temp):
    link = temp.joinpath("link")
    link.symlink_to(root)
    # Resolving '..' first would erase the symlink component.
    unresolved = str(link) + "/../" + root.name
    checked = Counter()
    commands = [
        ("verify_witt_carry.py", ("--probe", "pair-rank")),
        ("independent_oracle.py", ()),
        ("mutate_witt_carry.py", ()),
        ("verify_bundle.py", ("--check",)),
    ]
    for program, args in commands:
        command = python((), root.joinpath(program), "--root", unresolved, *args)
        require(clean_rejection(execute(command, temp), "path.symlink"), "path.root_component")
        checked["symlink"] += 1
        for name in ("TMPDIR", "TEMP", "TMP"):
            env = os.environ.copy()
            env[name] = str(root.joinpath("unused", "..", "scratch-area"))
            command = python((), root.joinpath(program), "--root", root, *args)
            require(clean_rejection(execute(command, temp, env), "path.temp_inside"), "path.temp_component")
            checked["temp"] += 1
    return {"symlink_rejections": checked["symlink"], "temp_rejections": checked["temp"]}


def sleeper_control(temp):
    # Adopt orphaned descendants after killing their session, even in a
    # container where PID 1 does not reap zombies.
    prctl = ctypes.CDLL(None, use_errno=True).prctl
    require(prctl(36, 1, 0, 0, 0) == 0, "timeout.subreaper")
    worker = temp.joinpath("sleeper.py")
    worker.write_text(
        "import os, signal, subprocess, sys, time\n"
        "signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGTERM, signal.SIGINT})\n"
        "if len(sys.argv) == 3:\n"
        "    signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
        "elif len(sys.argv) == 2:\n"
        "    child = subprocess.Popen([sys.executable, '-I', '-B', __file__, 'middle', 'leaf'])\n"
        "    print(os.getpid(), child.pid, flush=True)\n"
        "else:\n"
        "    subprocess.Popen([sys.executable, '-I', '-B', __file__, 'middle'])\n"
        "time.sleep(60)\n"
    )
    pids = []
    terminated = False
    ignored = 0
    previous = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM, signal.SIGINT})
    try:
        with subprocess.Popen(python((), worker), cwd=temp, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, start_new_session=True) as process:
            try:
                with selectors.DefaultSelector() as selector:
                    selector.register(process.stdout, selectors.EVENT_READ)
                    require(selector.select(timeout=4), "timeout.readiness")
                    pids = [process.pid] + list(map(int, process.stdout.readline().split()))
                require(len(set(pids)) == 3 and all(os.getpgid(pid) == process.pid for pid in pids),
                        "timeout.live_group")
                try:
                    process.communicate(timeout=1)
                except subprocess.TimeoutExpired:
                    terminated = True
                    require(all(os.getpgid(pid) == process.pid for pid in pids),
                            "timeout.live_at_deadline")
                # SIGTERM grace: the parent and middle exit, the leaf ignores it.
                try:
                    os.killpg(process.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    process.communicate(timeout=1)
                except subprocess.TimeoutExpired:
                    pass
                try:
                    os.kill(pids[-1], 0)
                    ignored = 1
                except ProcessLookupError:
                    pass
                require(ignored == 1, "timeout.sigterm_ignored")
            finally:
                if process.poll() is None:
                    terminate_group(process)
                else:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                while True:
                    try:
                        os.waitpid(-process.pid, 0)
                    except ChildProcessError:
                        break
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, previous)
    require(terminated, "timeout.did_not_expire")
    dead = 0
    for pid in pids:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            dead += 1
    require(dead == len(pids), "timeout.pid_survived")
    return {"timeouts": int(terminated), "sleeper_pids_dead": dead - 1, "group_pids_dead": dead,
            "sigterm_ignored_dead": ignored}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        root = checked_root(args.root)
        require(all(stat.S_ISREG(os.lstat(path).st_mode) for path in root.iterdir()),
                "inventory.file_type")
        # Explicit parent selection avoids consulting a temp-directory search
        # that probes candidates by opening files.
        parent = checked_path(os.environ.get("TMPDIR") or os.environ.get("TEMP")
                              or os.environ.get("TMP") or "/tmp")
        require(not parent.is_relative_to(root), "path.temp_inside")
        with tempfile.TemporaryDirectory(prefix="witt-mutations-", dir=parent) as name:
            temp = Path(name)
            result = paired_semantics(root, temp)
            result.update(tamper_checks(root, temp))
            result.update(path_checks(root, temp))
            result.update(sleeper_control(temp))
    except (ValueError, OSError) as error:
        parser.exit(1, f"mutation: {error}\n")
    print(json_bytes(result).decode(), end="")


if __name__ == "__main__":
    main()
