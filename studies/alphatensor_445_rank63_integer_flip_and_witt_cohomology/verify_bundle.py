#!/usr/bin/env python3
"""Verify bundle membership, hashes, exact replays and mutation controls."""

import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


MANIFEST = "SHA256SUMS.txt"
RECEIPT = "BUNDLE_RECEIPT.json"
PROGRAMS = {
    "primary": "verify_flip_witt_cohomology.py",
    "oracle": "independent_oracle.py",
    "mutations": "mutate_flip_witt_cohomology.py",
}
MEMBERS = {
    "README.md",
    "MANUSCRIPT.md",
    "CERTIFICATES.json",
    *PROGRAMS.values(),
    "verify_bundle.py",
    RECEIPT,
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_manifest(root):
    expected = MEMBERS | {MANIFEST}
    entries = {p.name: p for p in root.iterdir()}
    require(entries.keys() == expected, "bundle file coverage")
    require(all(p.is_file() and not p.is_symlink() for p in entries.values()), "regular files required")
    manifest = "".join(f"{sha256(entries[name].read_bytes()).hexdigest()}  {name}\n"
                       for name in sorted(MEMBERS))
    require(entries[MANIFEST].read_bytes() == manifest.encode(), "checksum mismatch")


def integer_source(path):
    for node in ast.walk(ast.parse(path.read_bytes())):
        require(not isinstance(node, (ast.Assert, ast.Div)), f"arithmetic policy in {path.name}")
        if isinstance(node, ast.Constant):
            require(type(node.value) not in (float, complex), f"inexact literal in {path.name}")


def replay(root, script):
    command = [sys.executable, "-I"]
    if sys.flags.optimize:
        command += ["-O"]
    command += ["-B"]
    if "error" in sys.warnoptions:
        command += ["-W", "error"]
    result = subprocess.run(command + [str(root.joinpath(script)), "--root", str(root)],
                            cwd=root, capture_output=True, check=False)
    require(result.returncode == 0 and not result.stderr,
            f"{script} exited {result.returncode} with {len(result.stderr)} stderr bytes")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--check", action="store_true", required=True)
    args = parser.parse_args()
    root = args.root.resolve()
    verify_manifest(root)
    receipt = json.loads((root.joinpath(RECEIPT)).read_bytes())
    require(receipt["schema_version"] == 1 and receipt["sealed_file_count"] == len(MEMBERS) + 1
            and receipt["manifest_entries"] == len(MEMBERS), "receipt file census")
    for name in (*PROGRAMS.values(), "verify_bundle.py"):
        integer_source(root.joinpath(name))
    transcript = [b"Bundle verified: 9 files, 8 SHA-256 checks\n"]
    for key, name in PROGRAMS.items():
        output = replay(root, name)
        observed = {"stdout_bytes": len(output), "stdout_sha256": sha256(output).hexdigest(),
                    "stderr_bytes": 0}
        require(observed == receipt["runs"][key], f"{key} transcript mismatch")
        transcript.append(output)
    verify_manifest(root)
    combined = b"".join(transcript)
    require(sha256(combined).hexdigest() == receipt["bundle_stdout_sha256"], "bundle transcript mismatch")
    sys.stdout.buffer.write(combined)


if __name__ == "__main__":
    main()
