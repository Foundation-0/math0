#!/usr/bin/env python3
"""Verify the release in three interpreter modes.

Default and check modes compare the existing certificate, receipt and
complete checksum manifest byte for byte. Write mode builds a canonical
certificate and reseals the bundle after the checks pass.
"""
import argparse
import contextlib
import hashlib
import io
import json
import os
import re
import runpy
import stat
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = ("verify_a27_6_11.py", "independent_checks.py", "mutate_a27_6_11.py")
VERIFY = SCRIPTS[0]
RUNNER = "run_r4.py"
SOURCES = SCRIPTS + (RUNNER, "probe_release.py")
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
CERTIFICATE = "a27_6_11_certificates.json"
RECEIPT = "R4_RECEIPT.json"
SUMS = "SHA256SUMS.txt"
GENERATED = {CERTIFICATE, RECEIPT, SUMS}
INPUTS = set(SOURCES) | {"A27_6_11.lean", "MANUSCRIPT.md", "README.md"}
INVENTORY = INPUTS | GENERATED
# Prohibited host-path roots, by class: user homes (home, Users, root,
# private) and desktop system folders (Volumes, System, Applications,
# Library); temporary, mount and state points (tmp, var, mnt, media, run,
# srv, opt); system configuration (etc). Portable interpreter directories
# appearing in shebang lines (usr, bin) are not host-specific and stay
# allowed. Internal IDs use token boundaries and ignore case.
PATH_ROOTS = ("home", "Users", "root", "private", "Volumes", "System",
              "Applications", "Library", "tmp", "var", "mnt", "media",
              "run", "srv", "opt", "etc")
ID_PREFIXES = ("LPI", "ASTRA", "OPUS", "SOL", "VIBE", "SOP")
RELEASE_LEAK = (
    r"/(?:" + "|".join(PATH_ROOTS) + r")/"
    r"|\b[A-Za-z]:[\\/]"
    r"|\\\\[A-Za-z0-9._$-]+\\[A-Za-z0-9._$-]+"
    r"|~[A-Za-z0-9._-]*[/\\]"
    r"|(?i:" r"\b(?:" + "|".join(ID_PREFIXES) + r")-|\bexp" r"-q)"
    r"|\bTrack[ \t]+S\b"
)
BAD_ARGUMENTS = (
    (VERIFY, ("--bogus",)),
    (VERIFY, ("extra",)),
    (VERIFY, ("--jsno", "--help")),
    (SCRIPTS[1], ("--bogus",)),
    (SCRIPTS[1], ("extra",)),
    (SCRIPTS[2], ("--typo",)),
    (SCRIPTS[2], ("extra",)),
    (RUNNER, ("--chekc",)),
    (RUNNER, ("--wri",)),
    (RUNNER, ("extra",)),
    (RUNNER, ("--bogus", "--help")),
    (RUNNER, ("--check", "--write")),
)


class ReleaseError(Exception):
    pass


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    try:
        with open(os.path.join(HERE, name), "rb") as handle:
            return handle.read()
    except OSError as err:
        raise ReleaseError("cannot read " + name) from err


def write(name, blob):
    with open(os.path.join(HERE, name), "wb") as handle:
        handle.write(blob)


def canonical(data):
    return (json.dumps(data, indent=1, sort_keys=True) + "\n").encode("utf-8")


def inventory(write_mode):
    with os.scandir(HERE) as entries:
        found = {entry.name: entry.stat(follow_symlinks=False).st_mode for entry in entries}
    required = INPUTS if write_mode else INVENTORY
    missing = sorted(required - found.keys())
    extra = sorted(found.keys() - INVENTORY)
    if missing:
        raise ReleaseError("missing bundle entries: " + ", ".join(missing))
    if extra:
        raise ReleaseError("unexpected bundle entries: " + ", ".join(extra))
    for name, mode in found.items():
        if not stat.S_ISREG(mode):
            raise ReleaseError("bundle entry must be a regular file: " + name)
    return {name: read(name) for name in sorted(found)}


def audit_release_text(name, blob):
    try:
        source = blob.decode("utf-8")
    except UnicodeDecodeError as err:
        raise ReleaseError("release text is not UTF-8: " + name) from err
    for i, line in enumerate(source.splitlines(), 1):
        if re.search(RELEASE_LEAK, line):
            raise ReleaseError("release text contains a host path or internal ID at %s:%d" % (name, i))
    return source


def release_text_probes():
    bad = ["/" + root + "/private" for root in PATH_ROOTS]
    bad.extend(("~" + "/private", "~" + "person/private",
                "C:" + "\\" + "Users" + "\\" + "person" + "\\" + "data",
                "D:" + "/data/file",
                "\\\\" + "server" + "\\" + "share" + "\\" + "file"))
    bad.extend(prefix + "-123" for prefix in ID_PREFIXES)
    bad.extend(prefix.lower() + "-456" for prefix in ID_PREFIXES)
    bad.extend(("exp" + "-q123", "EXP" + "-Q123",
                "Track " + "S", "Track" + "\t" + "S"))
    for token in bad:
        try:
            audit_release_text("probe", ("sample " + token).encode("utf-8"))
        except ReleaseError:
            continue
        raise ReleaseError("release text refusal probe passed unexpectedly")
    good = ("project/homework, /public/user, track selection, Track Support, "
            "https://arxiv.org/pdf/1108.5104#page=6, ratio 19/68")
    audit_release_text("probe", good.encode("utf-8"))
    return len(bad)


def launch(job):
    mode, name, extra = job
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    return subprocess.run([sys.executable, *mode, os.path.join(HERE, name), *extra],
                          cwd=HERE, env=env, stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=900)


def parse_arguments():
    parser = argparse.ArgumentParser(prog=RUNNER, allow_abbrev=False, add_help=False,
                                     description="three-mode release verification")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="verify the sealed bundle")
    group.add_argument("--write", action="store_true", help="regenerate the release seal")
    parser.add_argument("-h", "--help", action="store_true", help="print this help and exit")
    args, unknown = parser.parse_known_args()
    if unknown:
        parser.print_usage(sys.stderr)
        sys.exit(2)
    if args.help:
        parser.print_help()
        sys.exit(0)
    return args


def run_modes():
    jobs = [(mode, name, ()) for name in SCRIPTS for mode in MODES]
    probes = [(MODES[0], name, bad) for name, bad in BAD_ARGUMENTS]
    first = launch(jobs[0])
    check_run(jobs[0], first)
    with ThreadPoolExecutor(max_workers=12) as pool:
        results = [first, *pool.map(launch, jobs[1:] + probes)]

    per_script = {name: [] for name in SCRIPTS}
    for job, proc in zip(jobs, results):
        check_run(job, proc)
        _, name, _ = job
        per_script[name].append(proc.stdout)

    for name, blobs in per_script.items():
        if len(set(blobs)) != 1:
            raise ReleaseError("stdout differs between modes: " + name)

    for (_, name, bad), proc in zip(probes, results[len(jobs):]):
        if proc.returncode != 2 or proc.stdout:
            raise ReleaseError("argument refusal failed: %s %s" % (name, " ".join(bad)))
    return {name: blobs[0] for name, blobs in per_script.items()}


def check_run(job, proc):
    if proc.returncode != 0 or proc.stderr:
        mode, name, _ = job
        lines = proc.stdout.decode("utf-8", "replace").splitlines()
        details = ", ".join(line for line in lines if line.startswith(("FAIL ", "PROBLEM ")))
        raise ReleaseError("%s [%s] exit=%d stderr_bytes=%d%s" % (
            name, " ".join(mode), proc.returncode, len(proc.stderr), ": " + details if details else ""
        ))


def verify_receipt(blob, expected):
    try:
        data = json.loads(blob)
    except (ValueError, UnicodeDecodeError) as err:
        raise ReleaseError("receipt is invalid JSON") from err
    if not isinstance(data, dict) or blob != canonical(expected):
        raise ReleaseError("receipt fields or canonical bytes mismatch")


def seal(options):
    initial = inventory(options.write)
    source_text = {name: audit_release_text(name, blob) for name, blob in initial.items()}
    text_probes = release_text_probes()
    verifier = runpy.run_path(os.path.join(HERE, VERIFY))
    lint = {}
    for name in SOURCES:
        lint[name] = verifier["hygiene"](source_text[name], verifier["TOP_ALLOWED"][name],
                                          verifier["FROM_ALLOWED"][name])
        if any(lint[name].values()):
            raise ReleaseError("source hygiene: %s %s" % (name, lint[name]))

    if options.write:
        with contextlib.redirect_stdout(io.StringIO()):
            try:
                certificate = verifier["verify"]()
            except verifier["VerificationError"] as err:
                raise ReleaseError("%s %s" % (err.check, err.msg)) from err
        audit_release_text(CERTIFICATE, certificate)
        write(CERTIFICATE, certificate)
        initial[CERTIFICATE] = certificate

    outputs = run_modes()
    current = inventory(options.write)
    if current != initial:
        raise ReleaseError("bundle contents changed during verification")

    certificate_digest = digest(current[CERTIFICATE])
    expected_line = ("certificates: %s sha256 %s" % (CERTIFICATE, certificate_digest)).encode("ascii")
    if outputs[VERIFY].splitlines()[-2:] != [expected_line, b"PASS"]:
        raise ReleaseError("verifier certificate digest or terminal result mismatch")

    # The receipt records all inputs and the certificate. Its own digest
    # belongs only in the manifest, whose sole exclusion is itself.
    file_hashes = {name: digest(current[name]) for name in sorted(INPUTS | {CERTIFICATE})}
    stdout_hashes = {name: digest(outputs[name]) for name in SCRIPTS}
    receipt = {
        "modes": [" ".join(mode) for mode in MODES],
        "scripts": {name: {"stdout_sha256": stdout_hashes[name], "exit": 0,
                           "stderr_empty": True} for name in SCRIPTS},
        "hygiene": lint,
        "release_text_refusals": text_probes,
        "rejected_arguments": len(BAD_ARGUMENTS),
        "files": file_hashes,
        "certificates_sha256": certificate_digest,
        "pycache": 0,
    }
    receipt_bytes = canonical(receipt)
    manifest_hashes = {**file_hashes, RECEIPT: digest(receipt_bytes)}
    manifest = "".join("%s  %s\n" % (manifest_hashes[name], name)
                       for name in sorted(INVENTORY - {SUMS})).encode("ascii")

    if options.write:
        audit_release_text(RECEIPT, receipt_bytes)
        audit_release_text(SUMS, manifest)
        write(RECEIPT, receipt_bytes)
        write(SUMS, manifest)
    else:
        verify_receipt(current[RECEIPT], receipt)
        if current[SUMS] != manifest:
            raise ReleaseError("checksum manifest or inventory mismatch")
    return stdout_hashes[VERIFY]


def main():
    options = parse_arguments()
    try:
        primary_hash = seal(options)
    except (ReleaseError, OSError, subprocess.TimeoutExpired) as err:
        print("FAIL " + str(err))
        return 1
    print("R4 PASS modes=%d scripts=%d probes=%d stdout=%s receipt=%s" % (
        len(MODES), len(SCRIPTS), len(BAD_ARGUMENTS), primary_hash[:16],
        "written" if options.write else "current"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
