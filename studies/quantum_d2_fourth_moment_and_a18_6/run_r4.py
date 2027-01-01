#!/usr/bin/env python3
"""Verify the bundle and its canonical receipts, or regenerate its local seal."""
import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent
RECEIPTS = {
    "verify_quantum_d4_and_a18_6.py": ("PRIMARY_VERIFICATION.json", "primary_verification"),
    "independent_oracle.py": ("ORACLE_VERIFICATION.json", "oracle_verification"),
    "mutate_records.py": ("MUTATION_REPORT.json", "mutation_report"),
}
CERT_DIR = "certificates"
CERT_FILES = {
    f"{CERT_DIR}/{name}.json"
    for name in ("quantum_detect_n19", "quantum_detect_n21", "quantum_detect_n23",
                 "quantum_detect_n25", "quantum_d4_refinements",
                 "classical_h2_18_6", "classical_h2_17_6_odd")
}
MODES = [("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error")]
SUMS = "SHA256SUMS.txt"
R4 = "R4_RECEIPT.json"
SCHEMA = "QD4-RECORDS-v1"
CLAIMS = {
    "quantum_ceilings": {"19": 121735, "21": 490504, "23": 1973810, "25": 7934893},
    "quantum_first_excluded": {"19": 121736, "21": 490505, "23": 1973811, "25": 7934894},
    "quantum_scaled_floors": {"19": 10468718, "21": 1849697, "23": 611144, "25": 42876},
    "classical_A17_6": 340,
    "classical_A18_6_direct": 682,
    "classical_A18_6_fiber": 680,
}
COMPONENT_FILES = {filename for filename, _ in RECEIPTS.values()}
GENERATED = COMPONENT_FILES | {R4, SUMS}
ALL_FILES = CERT_FILES | set(RECEIPTS) | GENERATED | {"run_r4.py", "README.md", "MANUSCRIPT.md"}


class Rejected(Exception):
    """A violated bundle requirement."""


def require(ok, message):
    if not ok:
        raise Rejected(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical_bytes(document):
    return (json.dumps(document, sort_keys=True, indent=2) + "\n").encode("ascii")


def unique_keys(pairs):
    document = {}
    for key, value in pairs:
        require(key not in document, "duplicate JSON key")
        document[key] = value
    return document


def reject_number(_):
    raise Rejected("noninteger JSON number")


def read_json(data, name):
    try:
        document = json.loads(data, object_pairs_hook=unique_keys,
                              parse_float=reject_number, parse_constant=reject_number)
    except (UnicodeError, ValueError, RecursionError) as exc:
        raise Rejected(f"invalid JSON in {name}: {exc}") from exc
    require(type(document) in (dict, list) and document, f"empty or invalid JSON in {name}")
    return document


def validate_entry(relative, mode):
    if relative == CERT_DIR:
        require(stat.S_ISDIR(mode), f"expected real directory {relative}")
    else:
        require(relative in ALL_FILES and stat.S_ISREG(mode),
                f"unlisted or nonregular entry {relative}")


def inventory(base, allow_missing_receipts=False):
    files = {}

    def visit(directory):
        for path in sorted(directory.iterdir()):
            relative = path.relative_to(base).as_posix()
            mode = path.lstat().st_mode
            validate_entry(relative, mode)
            if stat.S_ISDIR(mode):
                visit(path)
            else:
                files[relative] = path.read_bytes()

    visit(base)
    required = ALL_FILES - GENERATED if allow_missing_receipts else ALL_FILES
    require(required <= files.keys(), f"missing files: {sorted(required - files.keys())}")
    return files


# Separate the literal denylist fragments so the source can scan itself.
POSIX = ["/ho" + "me/", "/Use" + "rs/", "/tm" + "p/"]
INTERNAL = ["LP" + "I-", "AST" + "RA", "OP" + "US-", "VI" + "BE-",
            "SO" + "L-", "SO" + "P-", "EX" + "P-Q",
            "Senti" + "nel_", "Nex" + "us-"]
WINDOWS = re.compile(r"(?i)(?<![\w/])(?:[A-Z]:(?:/|\\{1,2})(?=[^\s\\/\"<>])|"
                     r"\\{2,4}[\w.$-]+\\{1,2}[\w.$-]+|"
                     r"(?<!:)//[\w.$-]+/[\w.$-]+)")


def scan_text(value):
    return ([pattern for pattern in POSIX + INTERNAL if pattern.casefold() in value.casefold()]
            + [match.group() for match in WINDOWS.finditer(value)])


def scanner_controls():
    dirty = [prefix + "person/file" for prefix in POSIX]
    dirty += [prefix + "42" for prefix in INTERNAL]
    dirty += ["C" + r":\Users\name", "d" + ":/folder/file", r"\\" + r"server\share\file",
              r"\\\\" + r"server\\share\\file", "//" + "server/share/file"]
    clean = ["certificates/quantum_detect_n19.json", "A(18,6) <= 680",
             "https://arxiv.org/abs/1005.4959", "ratio: 1/4", "0123456789abcdef"]
    require(all(scan_text(sample) for sample in dirty), "scanner accepted a dirty control")
    require(not any(map(scan_text, clean)), "scanner refused a clean control")
    rejected = 0
    for relative, mode in [("extra.txt", stat.S_IFREG), ("extra", stat.S_IFDIR),
                           ("README.md", stat.S_IFLNK), (CERT_DIR, stat.S_IFLNK),
                           ("README.md", stat.S_IFIFO),
                           (f"{CERT_DIR}/extra.json", stat.S_IFREG)]:
        try:
            validate_entry(relative, mode)
        except Rejected:
            rejected += 1
    require(rejected == 6, "inventory accepted an invalid entry control")
    return {"dirty_refusals": len(dirty), "clean_controls": len(clean),
            "inventory_refusals": rejected}


def scan_files(files, controls):
    for name, data in sorted(files.items()):
        require(not scan_text(name) and not scan_text(data.decode("utf-8")),
                f"denied pattern in {name}")
    return {"files_scanned": len(files), "hits": 0, **controls}


def validate_mutation_summary(document):
    summary = document["summary"]
    require(summary["mutants"] == 60
            and summary["primary_semantic_kills"] == summary["oracle_semantic_kills"] == 60
            and summary["primary_survivors"] == summary["oracle_survivors"] == 0
            and summary["crashes"] == summary["crash_as_kill"] == 0
            and summary["baseline"] == {"primary": "ok", "oracle": "ok"}
            and summary["injected_crashes"] == 10 and summary["boundary_semantic_kills"] == 12,
            "mutation summary failed required controls")
    ids = [row["id"] for row in document["mutants"]]
    require(ids == [f"m{i:02d}" for i in range(1, 61)]
            and all(row["routes"][route]["status"] == "killed"
                    for row in document["mutants"] for route in ("primary", "oracle")),
            "mutation outcomes incomplete")


def fresh_components():
    digests, receipts = {}, {}
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    for script, (name, kind) in RECEIPTS.items():
        streams = []
        for flags in MODES:
            proc = subprocess.run([sys.executable, *flags, str(BASE / script), "--emit-receipt"],
                                  cwd=BASE, env=env, capture_output=True, timeout=1200)
            require(proc.returncode == 0 and not proc.stderr,
                    f"{script} failed under {' '.join(flags)}: "
                    + proc.stderr.decode("utf-8", "replace")[:500])
            streams.append(proc.stdout)
        require(streams[0] == streams[1] == streams[2], f"{script} differs by interpreter mode")
        rendered, separator, payload = streams[0].partition(b"\n\n")
        require(separator and rendered and payload, f"{script} receipt output missing")
        document = read_json(payload, name)
        stdout_hash = digest(rendered + b"\n")
        require(canonical_bytes(document) == payload and document["kind"] == kind
                and document["schema"] == SCHEMA and document["stdout_sha256"] == stdout_hash,
                f"{script} invalid live receipt")
        if kind == "mutation_report":
            validate_mutation_summary(document)
        else:
            require(canonical_bytes(document["claims"]) == canonical_bytes(CLAIMS),
                    f"{script} theorem claims differ")
        digests[script] = stdout_hash
        receipts[name] = payload
    return digests, receipts


def seal(files, digests, receipts):
    sealed = {name: data for name, data in files.items() if name not in GENERATED}
    sealed.update(receipts)
    controls = scanner_controls()
    scanner = scan_files(sealed, controls)
    scanner["files_scanned"] = len(ALL_FILES)
    sealed[R4] = canonical_bytes({
        "schema": SCHEMA, "kind": "r4_receipt", "claims": CLAIMS,
        "files": {name: digest(data) for name, data in sealed.items()},
        "scripts": digests, "receipts": {name: digest(data) for name, data in receipts.items()},
        "modes": [" ".join(flags) for flags in MODES], "stdout_identical": True,
        "scanner": scanner,
    })
    sealed[SUMS] = "".join(f"{digest(data)}  {name}\n" for name, data in sorted(sealed.items())).encode("ascii")
    require(scan_files(sealed, controls) == scanner, "final scan accounting")
    return sealed, scanner


def check_or_write(write):
    files = inventory(BASE, allow_missing_receipts=write)
    for name in sorted(CERT_FILES | (set() if write else COMPONENT_FILES | {R4})):
        read_json(files[name], name)
    if not write:
        scan_files(files, {})
    else:
        scan_files({name: data for name, data in files.items() if name not in GENERATED}, {})
    digests, receipts = fresh_components()
    expected, scanner = seal(files, digests, receipts)
    if write:
        for name in sorted(GENERATED - {SUMS}) + [SUMS]:
            (BASE / name).write_bytes(expected[name])
        require(inventory(BASE) == expected, "written seal changed")
    else:
        for name in sorted(GENERATED):
            require(files[name] == expected[name], f"{name} differs from the reconstructed seal")
    mode = "write" if write else "check"
    print(f"run_r4 --{mode}")
    for script, stdout_hash in digests.items():
        print(f"modes identical {script} stdout_sha256={stdout_hash}")
    print("canonical receipts verified=4")
    print(f"SHA256SUMS.txt coverage={len(expected) - 1} digests=ok")
    print(f"scanner files={scanner['files_scanned']} hits={scanner['hits']} "
          f"dirty_refusals={scanner['dirty_refusals']} clean_controls={scanner['clean_controls']} "
          f"inventory_refusals={scanner['inventory_refusals']}")
    print("PYCACHE=0")
    print(f"PASS run_r4 {mode}")


def main():
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--write", action="store_true")
    check_or_write(parser.parse_args().write)


if __name__ == "__main__":
    try:
        main()
    except (Rejected, OSError, UnicodeError, subprocess.TimeoutExpired) as exc:
        sys.stderr.write(f"FAIL run_r4: {exc}\n")
        sys.exit(1)
