#!/usr/bin/env python3
"""Exercise release refusal paths in disposable copies of the sealed bundle.

Each disposable copy is made owner-writable before tampering, so the probe
also runs when the release tree itself is read-only.
"""
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUNNER = "run_r4.py"
CERTIFICATE = "a27_6_11_certificates.json"
RECEIPT = "R4_RECEIPT.json"


def snapshot(directory):
    return {path.name: (path.stat().st_mtime_ns, path.read_bytes())
            for path in directory.iterdir()}


def make_writable(directory):
    """Grant owner write on every entry of a disposable copy."""
    for path in directory.rglob("*"):
        path.chmod(path.stat().st_mode | 0o200)
    directory.chmod(directory.stat().st_mode | 0o200)


def refusal(case):
    label, args, filename, replacement, diagnostic = case
    with tempfile.TemporaryDirectory(prefix="a27-release-probe-") as temporary:
        copy = Path(temporary)
        for path in HERE.iterdir():
            shutil.copy2(path, copy)
        make_writable(copy)
        target = copy.joinpath(filename)
        if replacement is None:
            target.unlink()
        else:
            target.write_bytes(replacement)
        before = snapshot(copy)
        proc = subprocess.run([sys.executable, "-I", "-B", RUNNER, *args], cwd=copy,
                              env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"),
                              capture_output=True, timeout=900)
        if proc.returncode != 1 or proc.stderr or diagnostic not in proc.stdout:
            raise RuntimeError("expected release refusal: " + label)
        if snapshot(copy) != before:
            raise RuntimeError("release refusal modified its input: " + label)
    return label


def receipt_refusals(runner):
    verify = runner["verify_receipt"]
    original = HERE.joinpath(RECEIPT).read_bytes()
    expected = json.loads(original)
    verify(original, expected)
    bad = (
        b"{",
        b"[]\n",
        original + b"\n",
        original.replace(b'"pycache": 0', b'"pycache": false'),
        original.replace(b'"pycache": 0', b'"pycache": 1, "pycache": 0'),
        original.replace(expected["certificates_sha256"].encode(), b"0" * 64),
    )
    for corrupted in bad:
        if corrupted == original:
            raise RuntimeError("receipt probe did not change its input")
        try:
            verify(corrupted, expected)
        except runner["ReleaseError"]:
            continue
        raise RuntimeError("noncanonical receipt passed")
    return len(bad)


def main():
    runner = runpy.run_path(str(HERE.joinpath(RUNNER)))
    runner["inventory"](False)
    check = ("--check",)
    write = ("--write",)
    mismatch = b"certificate canonical bytes mismatch"
    cases = [
        ("corrupt certificate, check mode", check, CERTIFICATE, b"{}\n", mismatch),
        ("corrupt certificate, default mode", (), CERTIFICATE, b"{}\n", mismatch),
        ("missing certificate", check, CERTIFICATE, None, b"missing bundle entries"),
        ("extra file", check, "unsealed.txt", b"unexpected", b"unexpected bundle entries"),
        ("host path, write mode", write, "README.md",
         ("/" + "home" + "/private\n").encode(), b"release text contains"),
        ("internal ID, write mode", write, "MANUSCRIPT.md",
         ("SOL" + "-123\n").encode(), b"release text contains"),
        ("tmp path, write mode", write, "README.md",
         ("/" + "tmp" + "/work\n").encode(), b"release text contains"),
        ("drive path, write mode", write, "README.md",
         ("C:" + "\\" + "Users" + "\\" + "x" + "\n").encode(),
         b"release text contains"),
        ("UNC path, write mode", write, "README.md",
         ("\\\\" + "server" + "\\" + "share" + "\n").encode(),
         b"release text contains"),
        ("home shorthand, write mode", write, "README.md",
         ("~" + "/private\n").encode(), b"release text contains"),
        ("lowercase internal ID, write mode", write, "MANUSCRIPT.md",
         ("sol" + "-123\n").encode(), b"release text contains"),
    ]
    for key in ("n", "d", "w", "min_johnson_distance", "test_set_size"):
        cert = json.loads(HERE.joinpath(CERTIFICATE).read_bytes())
        cert["parameters"][key] += 1
        cases.append(("certificate parameter " + key, check, CERTIFICATE,
                      runner["canonical"](cert), mismatch))
    with ThreadPoolExecutor(max_workers=4) as pool:
        for label in pool.map(refusal, cases):
            print("PASS refusal with identical bytes and mtimes: " + label)
    print("PASS receipt refusals: %d" % receipt_refusals(runner))
    return 0


if __name__ == "__main__":
    sys.exit(main())
