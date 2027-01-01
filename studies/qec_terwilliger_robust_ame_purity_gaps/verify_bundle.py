#!/usr/bin/env python3
"""Write or check the receipt and file hashes for the exact AME bundle."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile


PAYLOADS = (
    "README.md", "MANUSCRIPT.md", "verify_robust_ame.py", "independent_oracle.py",
    "mutate_robust_ame.py", "verify_bundle.py", "CERTIFICATES.json",
)
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
INVENTORY = frozenset(PAYLOADS + (RECEIPT, MANIFEST))


class BundleFailure(Exception):
    """A bundle check failed."""


def demand(condition, message):
    if not condition:
        raise BundleFailure(message)


def checked_root(argument):
    candidate = Path(argument)
    if not candidate.is_absolute():
        candidate = Path.cwd().joinpath(candidate)
    prefix = Path(candidate.anchor)
    for part in candidate.parts[1:]:
        prefix = prefix.joinpath(part)
        demand(stat.S_ISDIR(os.lstat(prefix).st_mode), "root component is a symlink or is not a directory")
    root = Path(os.path.realpath(candidate))
    scratch = os.getenv("TMPDIR")
    if scratch:
        demand(not Path(os.path.realpath(scratch)).is_relative_to(root), "TMPDIR is inside the bundle")
    return root


def inspect(root, write):
    names = {entry.name for entry in root.iterdir()}
    demand(names <= INVENTORY, "unlisted file or directory")
    required = frozenset(PAYLOADS) if write else INVENTORY
    demand(required <= names, "missing bundle file")
    contents = {}
    for name in sorted(names):
        file = root.joinpath(name)
        info = os.lstat(file)
        demand(stat.S_ISREG(info.st_mode), f"expected a regular file: {name}")
        demand(info.st_size <= 65536, f"file exceeds size limit: {name}")
        data = file.read_bytes()
        demand(b"\r" not in data, f"expected LF line endings: {name}")
        contents[name] = data
    return contents


def hashes(payloads):
    return "".join(f"{sha256(data).hexdigest()}  {name}\n"
                   for name, data in sorted(payloads.items())).encode("ascii")


def serialise(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def check_script(root, script, *options):
    command = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        command.append("-" + "O" * sys.flags.optimize)
    for warning in sys.warnoptions:
        command.extend(("-W", warning))
    command.extend((str(root.joinpath(script)), "--root", str(root), *options))
    result = subprocess.run(command, capture_output=True, check=False, timeout=120)
    demand(result.returncode == 0 and not result.stderr, f"{script} failed: {result.stderr!r}")
    summary = json.loads(result.stdout)
    demand(result.stdout == serialise(summary), f"{script} produced unexpected output")
    return summary


def read_certificate(raw):
    def reject_number(_):
        raise BundleFailure("certificate contains a non-integer number")

    return json.loads(raw, parse_float=reject_number, parse_constant=reject_number)


def compare_table(manuscript, rows):
    pattern = re.compile(
        rb"^\| (\d+) \| (\d+) \| (\d+) \| (-\d+) \| (\d+) \| (\d+/\d+) \|$",
        re.MULTILINE,
    )
    printed = pattern.findall(manuscript)
    expected = [tuple(str(row[key]).encode("ascii") for key in
                      ("n", "D", "t", "s", "positive_mass", "bound")) for row in rows]
    demand(printed == expected, "manuscript table disagrees with the live certificates")


def summarise(root, files):
    primary = check_script(root, "verify_robust_ame.py", "--pure-math")
    oracle = check_script(root, "independent_oracle.py", "--math")
    demand(primary == oracle, "engine summaries disagree")
    certificate = read_certificate(files["CERTIFICATES.json"])
    rows = certificate["bounds"]
    demand(primary == {"bounds": len(rows), "projector": certificate["projector"]},
           "certificate and engine summaries disagree")
    compare_table(files["MANUSCRIPT.md"], rows)
    suite = check_script(root, "mutate_robust_ame.py")
    demand(suite["semantic_mutants"] >= 28 and suite["semantic_mutants"] == 2 * suite["semantic_pairs"]
           and suite["certificate_mutants"] >= 10
           and suite["certificate_rejections"] == 2 * suite["certificate_mutants"]
           and suite["crash_controls"] >= 18 and suite["crash_as_kill"] == 0
           and suite["stage_crash_controls"] >= 6 and suite["stage_rejections"] >= 12
           and suite["full_mode_runs"] == 2 and suite["guard_controls"] >= 15
           and suite["exactness_controls"] >= 30,
           "adversarial coverage incomplete")
    example = next(row for row in rows if (row["n"], row["D"], row["t"]) == (12, 3, 12))
    limits = [Fraction(row["bound"]) for row in rows]
    return {
        "schema": 1,
        "status": "PASS",
        "bounds": len(rows),
        "engines": 2,
        "exactness_sources": 4,
        "manifest_entries": len(PAYLOADS) + 1,
        "minimum_bound": str(min(limits)),
        "maximum_bound": str(max(limits)),
        "example": {key: example[key] for key in ("n", "D", "t", "s", "positive_mass", "bound")},
        "projector": primary["projector"],
        **suite,
    }


def replace_file(path, content):
    """Publish a complete file so a reader cannot see a partial write."""
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix="ame-write-", delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(content)
            stream.close()
            temporary.chmod(0o644)
            os.replace(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)


def verify(root, write):
    original = inspect(root, write)
    if not write:
        expected = hashes({name: original[name] for name in PAYLOADS + (RECEIPT,)})
        demand(original[MANIFEST] == expected, "manifest differs from the eight file hashes")

    receipt = serialise(summarise(root, original))
    demand(inspect(root, write) == original, "bundle changed during verification")
    if write:
        payloads = {name: original[name] for name in PAYLOADS}
        payloads[RECEIPT] = receipt
        manifest = hashes(payloads)
        for name, content in ((RECEIPT, receipt), (MANIFEST, manifest)):
            if original.get(name) != content:
                replace_file(root.joinpath(name), content)
        demand(inspect(root, False) == payloads | {MANIFEST: manifest}, "written files differ")
    else:
        demand(original[RECEIPT] == receipt, "receipt differs from the live results")
    return receipt


def main():
    if sys.version_info < (3, 10) or os.name != "posix":
        print("FAIL: requires Python 3.10 or later on POSIX", file=sys.stderr)
        return 1
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--write", action="store_true", help="verify and regenerate the receipt and hashes")
    modes.add_argument("--check", action="store_true", help="verify all files without writing to the bundle")
    parser.add_argument("--root", default=Path(__file__).parent)
    options = parser.parse_args()
    try:
        receipt = verify(checked_root(options.root), options.write)
    except (BundleFailure, OSError, ValueError, KeyError, StopIteration, subprocess.SubprocessError) as exc:
        message = str(exc) if isinstance(exc, BundleFailure) else type(exc).__name__
        print(f"FAIL: {message}", file=sys.stderr)
        return 1
    sys.stdout.buffer.write(receipt)
    return 0


if __name__ == "__main__":
    sys.exit(main())
