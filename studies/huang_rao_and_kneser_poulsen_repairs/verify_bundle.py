"""Check a sealed bundle or regenerate its receipt and checksum manifest."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


INPUTS = (
    "README.md", "MANUSCRIPT.md", "verify_repairs.py", "independent_oracle.py",
    "mutate_repairs.py", "verify_bundle.py", "CERTIFICATES.json",
)
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
INVENTORY = frozenset((*INPUTS, RECEIPT, MANIFEST))


class InvalidBundle(Exception):
    pass


def enforce(condition, message):
    if not condition:
        raise InvalidBundle(message)


def reject_noninteger(token):
    raise ValueError("noninteger JSON number: " + token)


def open_root(supplied):
    enforce(os.name == "posix" and sys.version_info >= (3, 10),
            "POSIX and version 3.10 or later are required")
    root = Path(supplied)
    if not root.is_absolute():
        root = Path.cwd().joinpath(root)
    prefix = Path(root.anchor)
    for component in root.parts[1:]:
        prefix = prefix.joinpath(component)
        mode = os.lstat(prefix).st_mode
        enforce(not stat.S_ISLNK(mode) and stat.S_ISDIR(mode),
                "root components must be real directories")
    unresolved = root
    root = root.resolve(strict=True)
    for variable in ("TMPDIR", "TEMP", "TMP"):
        override = os.environ.get(variable)
        if not override:
            continue
        candidate = Path(override)
        if not candidate.is_absolute():
            candidate = Path.cwd().joinpath(candidate)
        for base in (unresolved, root):
            enforce(not candidate.is_relative_to(base)
                    and not candidate.resolve().is_relative_to(base),
                    "temporary directory is inside the bundle")
    scratch = Path(tempfile.gettempdir()).resolve()
    enforce(not scratch.is_relative_to(unresolved) and not scratch.is_relative_to(root),
            "temporary directory is inside the bundle")
    return root


def inventory(root, writing):
    files = {}
    for path in sorted(root.iterdir()):
        mode = os.lstat(path).st_mode
        enforce(not stat.S_ISLNK(mode), "symlink in bundle: " + path.name)
        enforce(path.name in INVENTORY, "unlisted entry: " + path.name)
        enforce(stat.S_ISREG(mode), "not a regular file: " + path.name)
        raw = path.read_bytes()
        enforce(b"\r" not in raw, "non-LF line endings: " + path.name)
        files[path.name] = raw
    required = set(INPUTS) if writing else INVENTORY
    missing = required.difference(files)
    enforce(not missing, "missing entries: " + ", ".join(sorted(missing)))
    return files


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(files):
    rows = [f"{digest(files[name])}  {name}\n" for name in sorted(INVENTORY - {MANIFEST})]
    return "".join(rows).encode("ascii")


def subprocess_result(root, script):
    command = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        command.append("-O")
    if "error" in sys.warnoptions:
        command.extend(("-W", "error"))
    command += [str(root.joinpath(script)), "--root", str(root)]
    outcome = subprocess.run(command, capture_output=True, check=False)
    enforce(outcome.returncode == 0 and not outcome.stderr and outcome.stdout,
            f"{script} exited {outcome.returncode}: {outcome.stderr.decode(errors='replace').strip()}")
    return outcome.stdout


def receipt_from(root, cert_bytes):
    primary = subprocess_result(root, "verify_repairs.py")
    oracle = subprocess_result(root, "independent_oracle.py")
    enforce(primary == oracle, "verifier and oracle disagree")
    data = json.loads(primary, parse_float=reject_noninteger,
                      parse_constant=reject_noninteger)
    mutations = json.loads(subprocess_result(root, "mutate_repairs.py"),
                           parse_float=reject_noninteger, parse_constant=reject_noninteger)
    enforce(mutations["semantic_mutants"] == 32 and
            2 * mutations["semantic_pairs"] == mutations["semantic_mutants"] and
            mutations["certificate_mutants"] == 16 and
            2 * mutations["certificate_mutants"] == mutations["certificate_rejections"] and
            mutations["crash_controls"] == 12 and mutations["crash_classes"] == 6 and
            mutations["crash_as_kill"] == 0 and
            mutations["exactness_controls"] == 36, "incomplete mutation coverage")
    summary = dict(
        files=len(INVENTORY), hashed_files=len(INVENTORY) - 1, math_engines=2,
        certificate_sha256=digest(cert_bytes), mathematical_output_sha256=digest(primary),
        exhaustive_families={n: 1 + sum(row[0] for row in rows) for n, rows in data["small"].items()},
        five_high_feasible=data["boundary"], strict_expansion_pairs=len(data["expansion"]["distances"]),
        minimum_residual_dimension=data["expansion"]["minimum_residual_dimension"],
        wall_atom_mass=data["wall"]["masses"][1], cyclic_nonzero_terms=len(data["ownership"]["cyclic"]),
        **mutations,
    )
    return summary, (json.dumps(summary, sort_keys=True, indent=2) + "\n").encode("ascii")


def replace_file(destination, content):
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(dir=destination.parent, delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(content)
            os.fchmod(stream.fileno(), 0o644)
        os.replace(temporary, destination)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def verify(root, writing):
    files = inventory(root, writing)
    if not writing:
        enforce(files[MANIFEST] == manifest(files), "checksum manifest does not match the bundle")
    summary, receipt = receipt_from(root, files["CERTIFICATES.json"])
    enforce(inventory(root, writing) == files, "bundle changed during verification")
    if writing:
        updated = dict(files, **{RECEIPT: receipt})
        for name, contents in ((RECEIPT, receipt), (MANIFEST, manifest(updated))):
            if files.get(name) != contents:
                replace_file(root.joinpath(name), contents)
    else:
        enforce(files[RECEIPT] == receipt, "receipt does not match live verification")
    print(f"PASS | files {summary['files']} | SHA-256 {summary['hashed_files']}/"
          f"{summary['hashed_files']} | engines {summary['math_engines']} | "
          f"semantic {summary['semantic_mutants']} | certificates {summary['certificate_mutants']} | "
          f"crashes {summary['crash_controls']} | crash_as_kill {summary['crash_as_kill']} | "
          f"AST controls {summary['exactness_controls']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        verify(open_root(args.root), args.write)
    except (InvalidBundle, OSError, ValueError, RuntimeError) as error:
        print(f"BUNDLE REJECT: {error}", file=sys.stderr)
        return 1
    except Exception as error:
        print(f"BUNDLE CRASH: {type(error).__name__}", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
