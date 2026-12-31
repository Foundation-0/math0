#!/usr/bin/env python3
"""Seal or check the Hagihara verification bundle."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile

PRIMARY = "verify_hagihara_positivity.py"
ORACLE = "independent_oracle.py"
MUTATIONS = "mutate_hagihara_positivity.py"
RUNNER = "run_r4.py"
CERT = "positivity_certificate.json"
RECEIPT = "R4_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
PROGRAMS = (PRIMARY, ORACLE, MUTATIONS)
SOURCE = frozenset((*PROGRAMS, RUNNER, "README.md", "MANUSCRIPT.md"))
PAYLOAD = SOURCE | {CERT, RECEIPT}
SEALED = PAYLOAD | {MANIFEST}
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
MODE_NAMES = tuple(" ".join(mode) for mode in MODES)
DIGEST = re.compile(r"[0-9a-f]{64}")
HYGIENE = (
    re.compile(r"/(?:home|Users|tmp)/"),
    re.compile(r"(?<![\w/])[a-z]:[\\/]", re.IGNORECASE),
    re.compile(r"(?<![:/\\])(?:\\\\|//)[a-z0-9_.-]+[\\/][a-z0-9_.$-]+", re.IGNORECASE),
)


class SealRefusal(Exception):
    """The file inventory, seal, or measurements disagree."""


def require(condition, reason):
    if not condition:
        raise SealRefusal(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("ascii")


def file_inventory(root):
    require(root.is_dir(), "root")
    paths = list(root.iterdir())
    require(all(stat.S_ISREG(path.lstat().st_mode) for path in paths), "inventory-type")
    return {path.name for path in paths}


def contents(root, names):
    return {name: (root/name).read_bytes() for name in sorted(names)}


def hygiene(files):
    for name, raw in files.items():
        try:
            text = raw.decode("utf-8")
        except UnicodeError:
            raise SealRefusal(f"hygiene-encoding {name}") from None
        require(not any(rule.search(text) for rule in HYGIENE), f"hygiene {name}")


def manifest(files):
    return "".join(f"{digest(raw)}  {name}\n" for name, raw in sorted(files.items())).encode("ascii")


def parse_receipt(raw):
    try:
        receipt = json.loads(raw)
    except (json.JSONDecodeError, UnicodeError):
        raise SealRefusal("receipt-format") from None
    require(type(receipt) is dict and set(receipt) == {"schema", "files", "runs", "mutations"},
            "receipt-schema")
    require(raw == canonical(receipt) and type(receipt["schema"]) is int
            and receipt["schema"] == 1 and receipt["files"] == sorted(PAYLOAD), "receipt-schema")
    runs = receipt["runs"]
    require(type(runs) is dict and set(runs) == set(PROGRAMS), "receipt-runs")
    for program in PROGRAMS:
        modes = runs[program]
        require(type(modes) is dict and set(modes) == set(MODE_NAMES), "receipt-runs")
        for details in modes.values():
            require(type(details) is dict and set(details) == {"exit", "stderr_bytes", "stdout_sha256"}
                    and type(details["exit"]) is int and details["exit"] == 0
                    and type(details["stderr_bytes"]) is int and details["stderr_bytes"] == 0
                    and isinstance(details["stdout_sha256"], str)
                    and DIGEST.fullmatch(details["stdout_sha256"]), "receipt-runs")
        require(len({entry["stdout_sha256"] for entry in modes.values()}) == 1, "receipt-runs")
    check_counts(receipt["mutations"])
    return receipt


def check_counts(summary):
    keys = {"semantic_mutants", "paired_source_mutants", "certificate_mutants",
            "primary_killed", "oracle_killed", "primary_certificate_refused",
            "oracle_certificate_refused", "crashes", "survived",
            "unexpected_rejections", "crash_as_kill", "crash_controls"}
    require(type(summary) is dict and set(summary) == keys
            and all(type(count) is int and count >= 0 for count in summary.values()), "mutation-summary")
    source = summary["semantic_mutants"]
    certificate = summary["certificate_mutants"]
    require(source >= 28
            and source == summary["paired_source_mutants"] == summary["primary_killed"]
            == summary["oracle_killed"]
            and certificate >= 12
            and certificate == summary["primary_certificate_refused"]
            == summary["oracle_certificate_refused"]
            and summary["crash_controls"] >= 12
            and all(summary[key] == 0 for key in
                    ("crashes", "survived", "unexpected_rejections", "crash_as_kill")),
            "mutation-counts")


def verify_seal(root):
    require(file_inventory(root) == SEALED, "inventory")
    files = contents(root, PAYLOAD)
    hygiene(files)
    require((root/MANIFEST).read_bytes() == manifest(files), "manifest")
    return parse_receipt(files[RECEIPT])


def snapshot(root, names):
    return {name: ((root/name).lstat().st_mode, (root/name).stat().st_mtime_ns,
                   digest((root/name).read_bytes())) for name in sorted(names)}


def child(command, cwd, scratch):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", TMPDIR=str(scratch))
    try:
        return subprocess.run([sys.executable, *command], cwd=cwd, env=env,
                              capture_output=True, timeout=180, check=False)
    except subprocess.TimeoutExpired as exc:
        raise SealRefusal("child-timeout") from exc


def measure(root, scratch):
    jobs = [(program, mode) for program in PROGRAMS for mode in MODES]

    def launch(job):
        program, mode = job
        args = ["--root", str(root)] if program == MUTATIONS else ["--check"]
        return child([*mode, str(root/program), *args], root, scratch)

    with ThreadPoolExecutor(max_workers=6) as pool:
        outputs = dict(zip(jobs, pool.map(launch, jobs)))
    runs = {}
    for program in PROGRAMS:
        records = {}
        base = outputs[program, MODES[0]].stdout
        for mode in MODES:
            result = outputs[program, mode]
            require(result.returncode == 0 and not result.stderr and bool(result.stdout),
                    f"child {program} {' '.join(mode)}")
            require(result.stdout == base, f"stdout {program}")
            records[" ".join(mode)] = {"exit": result.returncode, "stderr_bytes": len(result.stderr),
                                      "stdout_sha256": digest(result.stdout)}
        runs[program] = records
    try:
        counts = json.loads(outputs[MUTATIONS, MODES[0]].stdout)
    except (json.JSONDecodeError, UnicodeError):
        raise SealRefusal("mutation-output") from None
    check_counts(counts)
    return {"schema": 1, "files": sorted(PAYLOAD), "runs": runs, "mutations": counts}


def write_manifest(root):
    (root/MANIFEST).write_bytes(manifest(contents(root, PAYLOAD)))


def probe_seal(root, scratch):
    motions = []

    def alter(name, value, reseal=False):
        def change(copy):
            (copy/name).write_bytes(value)
            if reseal:
                write_manifest(copy)
        return change

    def probe_tree(name, change, expected, mode="--check", root_arg="bundle"):
        motions.append((name, change, expected, mode, root_arg))

    probe_tree("extra regular file", alter("extra.txt", b"extra"), "inventory")
    probe_tree("extra directory", lambda copy: (copy/"extra").mkdir(), "inventory-type")
    probe_tree("dangling link", lambda copy: (copy/"link").symlink_to("missing"), "inventory-type")
    probe_tree("missing entry", lambda copy: (copy/CERT).unlink(), "inventory")
    crlf = (root/"README.md").read_bytes().replace(b"\n", b"\r\n")
    probe_tree("CRLF in README", alter("README.md", crlf), "manifest")
    probe_tree("manifest altered", alter(MANIFEST, b""), "manifest")
    probe_tree("receipt null", alter(RECEIPT, b"null\n", True), "receipt-schema")
    probe_tree("receipt empty", alter(RECEIPT, b"{}\n", True), "receipt-schema")
    probe_tree("certificate altered", alter(CERT, b"{}\n"), "manifest")
    probe_tree("write over altered receipt", alter(RECEIPT, b"null\n"), "manifest", "--write")
    probe_tree("write over altered manifest", alter(MANIFEST, b""), "manifest", "--write")
    probe_tree("write over incomplete seal", lambda copy: (copy/RECEIPT).unlink(),
               "incomplete-seal", "--write")
    probe_tree("symlink root", lambda copy: (copy.parent/"link").symlink_to(copy.name),
               "root-symlink", root_arg="link")
    probe_tree("symlink root ancestor", lambda copy: (copy.parent/"link").symlink_to("."),
               "root-symlink", root_arg="link/bundle")

    path_examples = ["/" + dir_name + "/sample/path" for dir_name in ("home", "Users", "tmp")]
    path_examples += ["Z" + r":\sample\path", "D" + ":/sample/path",
                      "\\" * 2 + r"server\share\path", "/" * 2 + "server/share/path"]
    for n, leak in enumerate(path_examples):
        payload = (root/"README.md").read_bytes() + b"\n" + leak.encode() + b"\n"
        probe_tree(f"hygiene sample {n+1}", alter("README.md", payload, True), "hygiene README.md")

    for name, change, expected, mode, root_arg in motions:
        with tempfile.TemporaryDirectory(prefix="hagihara-refusal-", dir=scratch) as temporary:
            copy = Path(temporary)/"bundle"
            shutil.copytree(root, copy)
            copy.chmod(copy.stat().st_mode | stat.S_IWUSR)
            for path in copy.iterdir():
                path.chmod(path.stat().st_mode | stat.S_IWUSR)
            change(copy)
            before = probe_snapshot(copy)
            result = child([*MODES[0], str(copy/RUNNER), mode, "--root", root_arg],
                           copy.parent, scratch)
            require(result.returncode == 2 and not result.stderr
                    and result.stdout == f"REJECT R4 {expected}\n".encode(), f"probe {name}")
            require(probe_snapshot(copy) == before, f"probe-wrote {name}")
    return len(motions)


def probe_snapshot(root):
    entries = {}
    for path in root.iterdir():
        metadata = path.lstat()
        if stat.S_ISLNK(metadata.st_mode):
            value = os.readlink(path)
        elif stat.S_ISREG(metadata.st_mode):
            value = digest(path.read_bytes())
        else:
            value = None
        entries[path.name] = (metadata.st_mode, metadata.st_size, metadata.st_mtime_ns, value)
    return (root.stat().st_mtime_ns, entries)


def temporary_base(root):
    candidates = [os.getenv(name) for name in ("TMPDIR", "TEMP", "TMP")]
    candidates += [str(Path(os.sep)/"tmp"), str(Path(os.sep)/"var"/"tmp")]
    for candidate in candidates:
        if candidate:
            path = Path(candidate).resolve()
            if path.is_dir() and not path.is_relative_to(root) and os.access(path, os.W_OK | os.X_OK):
                return path
    raise SealRefusal("temporary-directory")


def create_seal(root, files, scratch):
    start = snapshot(root, files)
    start_directory = root.stat().st_mtime_ns
    with tempfile.TemporaryDirectory(prefix="hagihara-seal-", dir=scratch) as temporary:
        stage = Path(temporary)
        for name in files:
            shutil.copyfile(root/name, stage/name)
        result = child([*MODES[0], str(stage/PRIMARY), "--write"], stage, scratch)
        require(result.returncode == 0 and not result.stderr, "bootstrap-certificate")
        receipt = measure(stage, scratch)
        (stage/RECEIPT).write_bytes(canonical(receipt))
        write_manifest(stage)
        verify_seal(stage)
        probes = probe_seal(stage, scratch)
        require(file_inventory(root) == files and root.stat().st_mtime_ns == start_directory
                and snapshot(root, files) == start, "changed-during-seal")
        require(all((stage/name).read_bytes() == (root/name).read_bytes() for name in files),
                "stage-disagrees")
        created = []
        try:
            for name in (CERT, RECEIPT, MANIFEST):
                if name not in files:
                    with (root/name).open("xb") as dest:
                        created.append(name)
                        dest.write((stage/name).read_bytes())
            require(verify_seal(root) == receipt, "write-readback")
        except (OSError, SealRefusal):
            for name in reversed(created):
                (root/name).unlink()
            raise
    return receipt, probes


def run(root, write):
    files = file_inventory(root)
    if write and not ({MANIFEST, RECEIPT} & files):
        require(files in (SOURCE, SOURCE | {CERT}), "inventory")
        hygiene(contents(root, files))
        return create_seal(root, files, temporary_base(root))
    if write:
        require({MANIFEST, RECEIPT} <= files, "incomplete-seal")
    receipt = verify_seal(root)
    start = snapshot(root, SEALED)
    start_directory = root.stat().st_mtime_ns
    scratch = temporary_base(root)
    require(canonical(measure(root, scratch)) == canonical(receipt), "receipt-measurements")
    probes = probe_seal(root, scratch)
    require(file_inventory(root) == SEALED and root.stat().st_mtime_ns == start_directory
            and snapshot(root, SEALED) == start, "changed-during-check")
    return receipt, probes


def checked_root(path):
    absolute = path.absolute()
    # Inspect the path in traversal order, including components before '..'.
    component = Path(absolute.anchor)
    for part in absolute.parts[1:]:
        component /= part
        mode = os.lstat(component).st_mode
        require(not stat.S_ISLNK(mode), "root-symlink")
        require(stat.S_ISDIR(mode), "root")
    return absolute.resolve(strict=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="verify without changing the bundle")
    action.add_argument("--write", action="store_true", help="create a seal or verify an existing seal")
    parser.add_argument("--root", type=Path, default=Path(__file__).absolute().parent)
    settings = parser.parse_args()
    try:
        receipt, probes = run(checked_root(settings.root), settings.write)
    except SealRefusal as exc:
        print(f"REJECT R4 {exc}")
        return 2
    except OSError as exc:
        print(f"REJECT R4 filesystem {type(exc).__name__}")
        return 2
    counts = receipt["mutations"]
    print(f"PASS R4 | manifest_files={len(receipt['files'])} | identical_runs={len(PROGRAMS)*len(MODES)}")
    print(f"semantic_mutants={counts['semantic_mutants']} | primary_killed={counts['primary_killed']} "
          f"| oracle_killed={counts['oracle_killed']}")
    print(f"certificate_mutants={counts['certificate_mutants']} "
          f"| primary_certificate_refused={counts['primary_certificate_refused']} "
          f"| oracle_certificate_refused={counts['oracle_certificate_refused']}")
    print(f"crash_as_kill={counts['crash_as_kill']} | crash_controls={counts['crash_controls']} "
          f"| refusal_probes={probes}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
