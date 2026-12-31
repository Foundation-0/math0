#!/usr/bin/env python3
"""Check or seal the nine-file exact tournament verification bundle."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
import sys


RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
AUDITOR = "mutate_flag_diamond.py"
SOURCES = {
    "README.md", "MANUSCRIPT.md", "verify_flag_diamond.py", "independent_oracle.py",
    AUDITOR, "verify_bundle.py", "CERTIFICATES.json",
}
INVENTORY = SOURCES | {RECEIPT, MANIFEST}


class BundleError(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise BundleError(reason)


def checked_root(argument):
    root = Path(argument)
    if not root.is_absolute():
        root = Path.cwd().joinpath(root)
    current = Path(root.anchor)
    for component in root.parts[1:]:
        current = current.joinpath(component)
        kind = os.lstat(current).st_mode
        require(not stat.S_ISLNK(kind), "symlink in root or its parents")
        require(stat.S_ISDIR(kind), "root path component is not a directory")
    return current.resolve()


def check_tmpdir(root):
    setting = os.environ.get("TMPDIR")
    if setting:
        temporary = Path(setting)
        lexical = Path(os.path.abspath(temporary))
        try:
            physical = temporary.resolve()
        except RuntimeError:
            raise BundleError("cannot resolve TMPDIR") from None
        require(not (lexical.is_relative_to(root) or physical.is_relative_to(root)),
                "TMPDIR must be outside the bundle")


def read_inventory(root, writing):
    payloads = {}
    for item in root.iterdir():
        mode = os.lstat(item).st_mode
        require(not stat.S_ISLNK(mode), f"symlink in bundle: {item.name}")
        require(item.name in INVENTORY, f"unlisted bundle entry: {item.name}")
        require(stat.S_ISREG(mode), f"not a regular file: {item.name}")
        data = item.read_bytes()
        require(b"\r" not in data, f"invalid line endings in {item.name}")
        payloads[item.name] = data
    required = SOURCES if writing else INVENTORY
    missing = required.difference(payloads)
    require(not missing, "missing bundle files " + ", ".join(sorted(missing)))
    return payloads


def manifest_bytes(files):
    return "".join(f"{sha256(files[name]).hexdigest()}  {name}\n"
                   for name in sorted(INVENTORY - {MANIFEST})).encode("ascii")


def run_audit(payloads):
    scope = {"__name__": "bundle_auditor", "__file__": AUDITOR}
    exec(compile(payloads[AUDITOR], AUDITOR, "exec"), scope)
    try:
        return scope["audit"](payloads)
    except scope["AuditFailure"] as error:
        raise BundleError(str(error)) from None


def reject_number(token):
    raise BundleError("inexact JSON number")


def make_receipt(report, attacks, certificate):
    canon = json.loads(certificate, parse_float=reject_number,
                       parse_constant=reject_number)
    summary = {
        "format": 1,
        "files": len(INVENTORY),
        "mathematics": {**canon["summary"], "canonical_models": len(report["models"]),
                        "labeled_models": 1 << 21, "orders_per_model_per_engine": 5040,
                        "circular_hits": report["circular_hits"], "circular_words": 128,
                        "matrix_ranks": report["ranks"], "contrast_remainder_rank": report["remainder_rank"],
                        "matrix_denominator": canon["matrix_denominator"],
                        "products_sha256": report["products_sha256"], "witness": report["witness"]},
        "audit": attacks,
    }
    return (json.dumps(summary, sort_keys=True, indent=2) + "\n").encode("ascii")


def write_regular(path, contents):
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW
    with os.fdopen(os.open(path, flags, 0o644), "wb") as output:
        output.write(contents)


def run(root_argument, writing):
    root = checked_root(root_argument)
    check_tmpdir(root)
    payloads = read_inventory(root, writing)
    if not writing:
        require(payloads[MANIFEST] == manifest_bytes(payloads), "manifest mismatch")
    proof, controls = run_audit(payloads)
    receipt = make_receipt(proof, controls, payloads["CERTIFICATES.json"])
    if writing:
        payloads[RECEIPT] = receipt
        write_regular(root.joinpath(RECEIPT), receipt)
        write_regular(root.joinpath(MANIFEST), manifest_bytes(payloads))
    else:
        require(receipt == payloads[RECEIPT], "verification receipt mismatch")
    print(receipt.decode("ascii"), end="")


def main():
    if sys.version_info < (3, 10) or os.name != "posix":
        print("Python 3.10 or later on POSIX is required.", file=sys.stderr)
        return 2
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group(required=True)
    options.add_argument("--write", action="store_true")
    options.add_argument("--check", action="store_true")
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        run(args.root, args.write)
    except (BundleError, OSError) as error:
        print(f"REJECT {error}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
