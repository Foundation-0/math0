#!/usr/bin/env python3
"""Seal or check the complete Witt-carry verification bundle."""

import argparse
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

MANIFEST = "SHA256SUMS.txt"
RECEIPT = "R4_RECEIPT.json"
CERTIFICATE = "witt_minimality_certificates.json"
PROGRAMS = ("verify_witt_minimality.py", "independent_checks.py", "mutate_witt_minimality.py")
PAYLOAD = {*PROGRAMS, "run_r4.py", "README.md", "MANUSCRIPT.md", CERTIFICATE}
SEALED = PAYLOAD | {RECEIPT, MANIFEST}
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
PATH_PATTERN = re.compile(
    r"(?i)(?:/(?:home|users|tmp)/[^\s`<>]*"
    r"|(?<![\w+.-])[a-z]:[/\\]+[^\s`<>]+"
    r"|(?<![:\w])(?:\\{2,}|//)[\w.$-]+[/\\]+[\w.$-]+)"
)
PREFIXES = ("LPI", "ASTRA", "OPUS", "VIBE", "SOL", "SOP", "CS", "AUDIT")
ID_PATTERN = re.compile(
    r"(?i)(?<![\w])(?:(?:" + "|".join(PREFIXES) + r")-"
    + r"|EXP" + r"-Q|Track" + r" S\b)"
)
HEX = re.compile(r"[0-9a-f]{64}\Z")
MUTANT_COUNT = 36
# SHA256 of the sorted registered identifiers joined with newlines.
MUTANT_IDS_SHA256 = "7119a4d1c83421cc1febef942bdab598a69b31dde4de20a6e127dc20df4829d2"
MUTATION_COUNTS = {
    "semantic_mutations": MUTANT_COUNT, "primary_kills": MUTANT_COUNT,
    "independent_kills": MUTANT_COUNT, "injected_crash_controls": 12,
    "mutant_crashes": 0, "survivors": 0, "baseline_failures": 0,
    "injected_classification_failures": 0, "crash_as_kill": 0, "untested_mutants": 0,
}


class SealError(Exception):
    def __init__(self, code, detail=""):
        super().__init__(detail)
        self.code = code


def need(condition, code, detail=""):
    if not condition:
        raise SealError(code, detail)


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def fingerprint(root):
    """Read an exact flat inventory and capture content plus modification metadata."""
    root_info = root.lstat()
    need(stat.S_ISDIR(root_info.st_mode), "inventory.root")
    items = {}
    for entry in sorted(root.iterdir()):
        info = entry.lstat()
        need(stat.S_ISREG(info.st_mode), "inventory.kind", entry.name)
        need(entry.name in SEALED, "inventory.extra", entry.name)
        blob = entry.read_bytes()
        items[entry.name] = (info.st_mode, info.st_size, info.st_mtime_ns, info.st_ctime_ns, digest(blob))
    metadata = root_info.st_mode, root_info.st_size, root_info.st_mtime_ns, root_info.st_ctime_ns
    return metadata, items


def hashes(snapshot):
    return {name: fields[-1] for name, fields in snapshot[1].items()}


def manifest_bytes(file_hashes):
    return "".join(f"{value}  {name}\n" for name, value in sorted(file_hashes.items())
                   if name != MANIFEST).encode()


def decode_json(blob, kind):
    try:
        value = json.loads(blob)
    except (ValueError, UnicodeError) as error:
        raise SealError(kind + ".json", str(error)) from error
    need(isinstance(value, dict) and bool(value), kind + ".object")
    need(blob == json_bytes(value), kind + ".canonical")
    return value


def has_no_nulls(value):
    if isinstance(value, dict):
        return all(has_no_nulls(v) for v in value.values())
    if isinstance(value, list):
        return all(has_no_nulls(v) for v in value)
    return value is not None


def hygiene(text, name):
    hit = PATH_PATTERN.search(text)
    need(hit is None, "hygiene.host_path", name)
    hit = ID_PATTERN.search(text)
    need(hit is None, "hygiene.internal_id", name)
    if name.endswith(".md"):
        markers = ("\u2013", "\u2014", "&mdash;", " -- ", r"\textemdash")
        need(not any(marker in text for marker in markers), "hygiene.prose_dash", name)
        need(re.search(r"(?<!\w)@[\w-]+", text) is None, "hygiene.mention", name)


def scan_tree(root, names):
    for name in sorted(names):
        try:
            hygiene((root / name).read_text(encoding="utf-8"), name)
        except UnicodeError as error:
            raise SealError("hygiene.encoding", name) from error


def mutation_summary_ok(summary):
    return (isinstance(summary, dict)
            and summary.keys() == MUTATION_COUNTS.keys() | {"mutation_ids_sha256"}
            and summary["mutation_ids_sha256"] == MUTANT_IDS_SHA256
            and all(type(summary[k]) is int and summary[k] == v for k, v in MUTATION_COUNTS.items()))


def mutation_results_ok(lines):
    killed = {name: set() for name in PROGRAMS[:2]}
    for line in lines:
        parts = line.split(maxsplit=3)
        if len(parts) != 4:
            return False
        name, identifier, status, _ = parts
        if name not in killed or status != "kill" or identifier in killed[name]:
            return False
        killed[name].add(identifier)
    return all(len(ids) == MUTANT_COUNT
               and digest("\n".join(sorted(ids)).encode()) == MUTANT_IDS_SHA256
               for ids in killed.values())


def inspect_seal(root, snapshot):
    file_hashes = hashes(snapshot)
    need(file_hashes.keys() == SEALED, "inventory.missing",
         ", ".join(sorted(SEALED - file_hashes.keys())))
    need((root / MANIFEST).read_bytes() == manifest_bytes(file_hashes), "manifest.mismatch")
    receipt = decode_json((root / RECEIPT).read_bytes(), "receipt")
    need(has_no_nulls(receipt), "receipt.null")
    need(receipt.keys() == {"schema", "file_inventory_count", "payload_sha256",
                           "stdout_sha256", "mutations", "python_modes"}, "receipt.fields")
    need(type(receipt["schema"]) is int and receipt["schema"] == 1, "receipt.schema")
    need(type(receipt["file_inventory_count"]) is int
         and receipt["file_inventory_count"] == len(SEALED) - 1, "receipt.inventory")
    need(receipt["payload_sha256"] == {name: file_hashes[name] for name in PAYLOAD},
         "receipt.payload")
    outputs = receipt["stdout_sha256"]
    need(isinstance(outputs, dict) and outputs.keys() == set(PROGRAMS)
         and all(isinstance(v, str) and HEX.fullmatch(v) for v in outputs.values()), "receipt.stdout")
    need(receipt["python_modes"] == [list(mode) for mode in MODES], "receipt.modes")
    need(mutation_summary_ok(receipt["mutations"]), "receipt.mutations")
    certificate = decode_json((root / CERTIFICATE).read_bytes(), "certificate")
    need(has_no_nulls(certificate), "certificate.null")
    scan_tree(root, SEALED)
    return receipt


def call(root, name, flags=MODES[0], args=("--check",)):
    config = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    try:
        return subprocess.run([sys.executable, *flags, str(root / name), *args],
                              cwd=root, env=config, capture_output=True, check=False, timeout=480)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise SealError("process.failed", name) from error


def audit(root, snapshot):
    jobs = [(name, mode) for mode in MODES for name in PROGRAMS]
    with ThreadPoolExecutor(max_workers=len(jobs)) as pool:
        results = list(pool.map(lambda job: call(root, *job), jobs))
    outputs = {}
    for (name, mode), result in zip(jobs, results):
        if result.returncode != 0 or result.stderr:
            tail = (result.stderr or result.stdout)[-1500:].decode("utf-8", "replace").strip()
            raise SealError("check.child", f"{name} {' '.join(mode)} exit {result.returncode}\n{tail}")
        reference = outputs.setdefault(name, result.stdout)
        need(reference == result.stdout and bool(reference), "check.stdout", name)
    try:
        mutation_lines = outputs[PROGRAMS[2]].decode("utf-8").splitlines()
        mutations = json.loads(mutation_lines[-1])
    except (IndexError, ValueError) as error:
        raise SealError("mutations.summary") from error
    need(mutation_summary_ok(mutations), "mutations.failed")
    need(mutation_results_ok(mutation_lines[:-1]), "mutations.inventory")
    return {
        "schema": 1,
        "file_inventory_count": len(SEALED) - 1,
        "payload_sha256": {name: fields[-1] for name, fields in snapshot[1].items()
                           if name in PAYLOAD},
        "stdout_sha256": {name: digest(blob) for name, blob in outputs.items()},
        "mutations": mutations,
        "python_modes": [list(mode) for mode in MODES],
    }


def writable_copy(root, destination):
    shutil.copytree(root, destination)
    destination.chmod(destination.stat().st_mode | stat.S_IWUSR)
    for entry in destination.iterdir():
        entry.chmod(entry.stat().st_mode | stat.S_IWUSR)


def refusal(result, code):
    need(result.returncode == 1 and result.stdout == b"", "probe.exit", code)
    try:
        report = json.loads(result.stderr)
    except (ValueError, UnicodeError) as error:
        raise SealError("probe.protocol", code) from error
    need(isinstance(report, dict) and report.get("code") == code, "probe.reason", code)


def probe_hygiene():
    # Build literal examples without embedding local paths or private IDs in the source.
    locations = [
        "/" + root + "/name" for root in ("home", "Users", "tmp")
    ] + ["Q" + ":" + chr(92) + "Users" + chr(92) + "name",
         chr(92) * 2 + "host" + chr(92) + "share", "//" + "host/share"]
    identifiers = [p + "-" + "17" for p in PREFIXES] + ["EXP" + "-Q17", "Track" + " S"]
    for values, code in ((locations, "hygiene.host_path"), (identifiers, "hygiene.internal_id")):
        for value in values:
            try:
                hygiene(value, "probe.txt")
            except SealError as error:
                need(error.code == code, "probe.hygiene_reason", code)
            else:
                raise SealError("probe.hygiene_missed", code)
    hygiene("relative/data.json and an https://example.invalid/path URL", "probe.txt")


def temp_parent(root):
    default = Path(os.sep, "tmp").resolve()
    return root.parent if default.is_relative_to(root) else default


def probes(root):
    probe_hygiene()
    with tempfile.TemporaryDirectory(prefix="witt-probes-", dir=temp_parent(root)) as directory:
        clone = Path(directory) / "bundle"
        writable_copy(root, clone)
        runner = Path(__file__).name
        cert = clone / CERTIFICATE
        receipt = clone / RECEIPT
        manifest = clone / MANIFEST
        original_cert = cert.read_bytes()
        original_receipt = receipt.read_bytes()
        original_manifest = manifest.read_bytes()

        for replacement, primary_code in ((b"{}\n", "certificate.keys"), (b"null\n", "certificate.null")):
            cert.write_bytes(replacement)
            refusal(call(clone, runner), "manifest.mismatch")
            refusal(call(clone, runner, args=("--write",)), "manifest.mismatch")
            for script, expected in zip(PROGRAMS, (primary_code, "ind.certificate.structure")):
                result = call(clone, script)
                need(result.returncode == 1 and result.stdout == b"", "probe.certificate_exit")
                need(json.loads(result.stderr).get("check") == expected, "probe.certificate_reason")
        data = json.loads(original_cert)
        data["global_separation"]["witt_only_weight"] += 1
        cert.write_bytes(json_bytes(data))
        before = fingerprint(clone)
        refusal(call(clone, runner), "manifest.mismatch")
        refusal(call(clone, runner, args=("--write",)), "manifest.mismatch")
        for script, expected in zip(PROGRAMS, ("certificate.section.global_separation",
                                               "ind.certificate.section.global_separation")):
            result = call(clone, script)
            need(result.returncode == 1, "probe.tamper_exit")
            need(json.loads(result.stderr).get("check") == expected, "probe.tamper_reason")
        need(fingerprint(clone) == before, "probe.changed_tree")
        cert.write_bytes(original_cert)

        # A forged manifest still cannot hide stale receipt data.
        data = json.loads(original_receipt)
        data["payload_sha256"][CERTIFICATE] = "0" * 64
        receipt.write_bytes(json_bytes(data))
        manifest.write_bytes(manifest_bytes(hashes(fingerprint(clone))))
        refusal(call(clone, runner), "receipt.payload")
        refusal(call(clone, runner, args=("--write",)), "receipt.payload")
        receipt.write_bytes(b"null\n")
        manifest.write_bytes(manifest_bytes(hashes(fingerprint(clone))))
        refusal(call(clone, runner), "receipt.object")
        receipt.write_bytes(original_receipt)
        manifest.write_bytes(original_manifest)
        receipt.unlink()
        refusal(call(clone, runner, args=("--write",)), "inventory.missing")
        receipt.write_bytes(original_receipt)

        extra = clone / "unlisted.txt"
        extra.write_text("extra\n", encoding="utf-8")
        refusal(call(clone, runner), "inventory.extra")
        extra.unlink()
        extra.mkdir()
        refusal(call(clone, runner), "inventory.kind")
        extra.rmdir()
        extra.symlink_to("absent")
        refusal(call(clone, runner), "inventory.kind")
        extra.unlink()

        for target in (clone, Path(directory) / "absent"):
            alias = Path(directory) / "alias"
            alias.symlink_to(target, target_is_directory=True)
            for mode in ("--check", "--write", "--probe"):
                refusal(call(clone, runner, args=(mode, "--root", str(alias))),
                        "inventory.root_symlink")
            alias.unlink()
    return ["certificate", "receipt", "partial_seal", "inventory", "root_symlink", "hygiene"]


def check_bundle(root, before):
    try:
        sealed = inspect_seal(root, before)
        actual = audit(root, before)
        need(sealed == actual, "receipt.recomputed")
    finally:
        need(fingerprint(root) == before, "check.changed_tree")
    return actual


def install(root, stage, names):
    # Produce all new bytes before changing the selected tree. Publish the manifest last.
    pending = {}
    try:
        for name in names:
            target = root / name
            fd, temp = tempfile.mkstemp(dir=root, prefix=".seal-")
            pending[name] = Path(temp)
            with os.fdopen(fd, "wb") as handle:
                handle.write((stage / name).read_bytes())
            mode = stat.S_IMODE(target.stat().st_mode) if target.exists() else 0o644
            pending[name].chmod(mode)
        for name in names:
            pending[name].replace(root / name)
    finally:
        for path in pending.values():
            path.unlink(missing_ok=True)


def write_bundle(root, before, force):
    names = before[1].keys()
    need(PAYLOAD - {CERTIFICATE} <= names, "inventory.missing")
    old = None
    if names & {MANIFEST, RECEIPT} and not force:
        old = inspect_seal(root, before)
    scan_tree(root, names & (PAYLOAD - {CERTIFICATE}))
    with tempfile.TemporaryDirectory(prefix="witt-seal-", dir=temp_parent(root)) as directory:
        stage = Path(directory)
        for name in sorted(PAYLOAD - {CERTIFICATE}):
            shutil.copyfile(root / name, stage / name)
        emitted = call(stage, PROGRAMS[0], args=("--emit-certificate",))
        need(emitted.returncode == 0 and not emitted.stderr, "write.certificate")
        decode_json(emitted.stdout, "certificate")
        (stage / CERTIFICATE).write_bytes(emitted.stdout)
        actual = audit(stage, fingerprint(stage))
        need(old is None or old == actual, "receipt.recomputed")
        (stage / RECEIPT).write_bytes(json_bytes(actual))
        (stage / MANIFEST).write_bytes(manifest_bytes(hashes(fingerprint(stage))))
        inspect_seal(stage, fingerprint(stage))
        passed = probes(stage)
        need(fingerprint(root) == before, "write.tree_changed")
        changed = [name for name in (CERTIFICATE, RECEIPT, MANIFEST)
                   if name not in names or (root / name).read_bytes() != (stage / name).read_bytes()]
        install(root, stage, changed)
    need(inspect_seal(root, fingerprint(root)) == actual, "write.installed_seal")
    return actual, passed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify the existing seal without writes")
    mode.add_argument("--write", action="store_true", help="build and install the seal")
    mode.add_argument("--probe", action="store_true", help="test refusals in a writable temporary copy")
    parser.add_argument("--force", action="store_true", help="replace an inconsistent seal in write mode")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    if args.force and not args.write:
        parser.error("--force requires --write")
    try:
        # Reject a symlink at the selected root. Ancestors may be symlinks.
        need(not stat.S_ISLNK(args.root.lstat().st_mode), "inventory.root_symlink")
        root = args.root.resolve(strict=True)
        before = fingerprint(root)
        if args.probe:
            try:
                inspect_seal(root, before)
                passed = probes(root)
            finally:
                need(fingerprint(root) == before, "probe.changed_tree")
            print("R4 refusal probes PASS | " + ", ".join(passed))
            return 0
        if args.write:
            receipt, passed = write_bundle(root, before, args.force)
        else:
            receipt = check_bundle(root, before)
    except (SealError, OSError) as error:
        code = error.code if isinstance(error, SealError) else "filesystem"
        print(json.dumps({"code": code, "detail": str(error)}, sort_keys=True), file=sys.stderr)
        return 1
    print(f"R4 PASS | {receipt['file_inventory_count']} manifest entries | {len(MODES)} Python modes")
    if args.write:
        print("refusal probes " + ", ".join(passed))
    print(json.dumps(receipt["mutations"], sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
