#!/usr/bin/env python3
"""Verify or create the manifest and receipt for the G1 proof bundle."""

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
from stat import S_ISDIR, S_ISREG
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory, gettempdir


PAYLOAD = frozenset({"README.md", "MANUSCRIPT.md", "verify_qec_g1.py", "independent_oracle.py",
                     "mutate_qec_g1.py", "verify_bundle.py", "BINARY_DUALS.json", "CERTIFICATE.json"})
RECEIPT = "RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
SEALED = PAYLOAD | {RECEIPT, MANIFEST}
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
SCRIPTS = ("verify_qec_g1.py", "independent_oracle.py", "mutate_qec_g1.py")
HOST_PATH = re.compile(r"/(?:" + "|".join(("home", "Users", "tmp")) + r")/"
                       r"|(?<!\w)[a-zA-Z]:[\\/]"
                       r"|\\\\[\w.-]+\\[^\s\\]+"
                       r"|(?<![:/])//[\w.-]+/[^\s/]+")
# Dependencies are limited to exact arithmetic and the standard-library tools used here.
IMPORTS = frozenset({"argparse", "ast", "collections", "concurrent.futures", "contextlib",
                     "fractions", "functools", "hashlib", "io", "itertools", "json", "os",
                     "pathlib", "re", "shutil", "stat", "subprocess", "sys", "tempfile",
                     "unittest.mock"})
INEXACT_NAMES = frozenset({"float", "complex", "fromhex", "float_info", "getloadavg",
                           "st_atime", "st_ctime", "st_mtime"})
MD_PUNCTUATION = re.compile(r"[\u2013\u2014]|\s--\s|(?<![\w./])@[A-Za-z]")


class BundleRefusal(Exception):
    """The bundle is incomplete, inconsistent or unsafe to verify."""


def require(condition, message):
    if not condition:
        raise BundleRefusal(message)


def as_bytes(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def hash_bytes(data):
    return sha256(data).hexdigest()


def reject_json_number(_token):
    raise BundleRefusal("Receipt uses a noninteger JSON number")


def distinct_keys(pairs):
    obj = {}
    for k, v in pairs:
        require(k not in obj, "Receipt repeats a JSON key")
        obj[k] = v
    return obj


def integer_literal(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        value = integer_literal(node.operand)
        if value is not None:
            return -value if isinstance(node.op, ast.USub) else value
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
        a, b = integer_literal(node.left), integer_literal(node.right)
        if a is not None and b is not None:
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            return a * b
    return None


def scan_python(name, body):
    try:
        parsed = ast.parse(body)
    except SyntaxError as exc:
        raise BundleRefusal(f"Invalid Python syntax in {name}") from exc
    for node in ast.walk(parsed):
        require(not isinstance(node, (ast.Assert, ast.Div)), f"Assertion or true division in {name}")
        if isinstance(node, ast.Constant):
            require(not type(node.value).__name__ in INEXACT_NAMES, f"Inexact literal in {name}")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            modules = [alias.name for alias in node.names] if isinstance(node, ast.Import) else [node.module]
            require(all(module in IMPORTS for module in modules)
                    and not getattr(node, "level", 0), f"Unapproved import in {name}")
        if isinstance(node, (ast.Name, ast.Attribute)):
            identifier = node.id if isinstance(node, ast.Name) else node.attr
            require(identifier not in INEXACT_NAMES, f"Inexact numeric API in {name}")
        exponent = None
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            exponent = node.right
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Pow):
            exponent = node.value
        if isinstance(node, ast.Call):
            called = node.func.id if isinstance(node.func, ast.Name) else getattr(node.func, "attr", None)
            if called in ("pow", "__pow__", "__rpow__", "__ipow__"):
                require(len(node.args) >= 2 and not node.keywords, f"Unchecked power in {name}")
                exponent = node.args[1]
        if exponent is not None:
            value = integer_literal(exponent)
            require(value is not None and value >= 0, f"Unchecked or negative power in {name}")


def real_root(root):
    absolute = Path.cwd().joinpath(root)
    for directory in (*reversed(absolute.parents), absolute):
        require(S_ISDIR(directory.lstat().st_mode), "Bundle root must be a real directory without symlink components")
    return Path(os.path.normpath(absolute))


def external_temp_base(root):
    # tempfile tests candidate directories for writability. Refuse unsafe environment
    # candidates before gettempdir can create a test file inside the bundle.
    for key in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(key)
        if value:
            require(not Path(value).resolve().is_relative_to(root),
                    "Temporary directory must be outside the bundle")
    base = Path(gettempdir()).resolve()
    require(not base.is_relative_to(root), "Temporary directory must be outside the bundle")
    return base


def inventory(root):
    files = {}
    for path in sorted(root.iterdir()):
        mode = path.lstat().st_mode
        require(S_ISREG(mode), f"Nonregular inventory entry {path.name}")
        require(path.name in SEALED, f"Unlisted inventory entry {path.name}")
        raw = path.read_bytes()
        try:
            decoded = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise BundleRefusal(f"Invalid UTF-8 in {path.name}") from exc
        require(not HOST_PATH.search(decoded), f"Host path in {path.name}")
        if path.suffix == ".py":
            scan_python(path.name, decoded)
        if path.suffix == ".md":
            prose = re.sub(r"```.*?```|`[^`]*`", "", decoded, flags=re.DOTALL)
            require(not MD_PUNCTUATION.search(prose) and not set("\u2013\u2014") & set(decoded),
                    f"Disallowed Markdown punctuation in {path.name}")
        files[path.name] = raw
    return files


def manifest_bytes(files):
    lines = [f"{hash_bytes(files[name])}  {name}\n" for name in sorted(files) if name != MANIFEST]
    return "".join(lines).encode("ascii")


def bare_payload(files):
    return {name: hash_bytes(files[name]) for name in sorted(PAYLOAD)}


def environment():
    return {"implementation": sys.implementation.name, "version": list(sys.version_info[:3]),
            "platform": sys.platform, "os_name": os.name}


def validate_seal(files):
    require(files.keys() == SEALED, "Sealed inventory is incomplete")
    require(files[MANIFEST] == manifest_bytes(files), "Manifest differs from the complete inventory")
    try:
        recorded = json.loads(files[RECEIPT], parse_float=reject_json_number,
                              parse_constant=reject_json_number, object_pairs_hook=distinct_keys)
    except (UnicodeError, ValueError) as exc:
        raise BundleRefusal("Receipt is invalid JSON") from exc
    require(type(recorded) is dict and set(recorded) == {"files", "inventory_count", "python", "refusals"}
            and as_bytes(recorded) == files[RECEIPT], "Receipt is not in canonical form")
    python = recorded["python"]
    require(type(python) is dict and set(python) == {"modes", "stdout_sha256", "mutations", "sealed_on"},
            "Receipt has invalid Python metadata")
    sealed_on = python["sealed_on"]
    require(type(sealed_on) is dict and set(sealed_on) == environment().keys()
            and sealed_on["os_name"] == "posix"
            and all(type(sealed_on[k]) is str and sealed_on[k] for k in ("implementation", "platform"))
            and type(sealed_on["version"]) is list and len(sealed_on["version"]) == 3
            and all(type(v) is int and v >= 0 for v in sealed_on["version"])
            and sealed_on["version"][:2] >= [3, 9], "Receipt has invalid sealing environment")
    require(recorded["files"] == bare_payload(files) and recorded["inventory_count"] == len(SEALED) - 1,
            "Receipt does not bind the current payload")
    return recorded


def run_child(root, script, flags, *args, temp_base):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", TMPDIR=str(temp_base))
    for key in ("TEMP", "TMP"):
        env.pop(key, None)
    return subprocess.run([sys.executable, *flags, str(script), *args], cwd=root,
                          env=env, capture_output=True, check=False)


def parity(root, temp_base):
    jobs = [(script, flags) for script in SCRIPTS for flags in MODES]
    with ThreadPoolExecutor(max_workers=len(MODES)) as workers:
        futures = [workers.submit(run_child, root, root.joinpath(script), flags, "--check", temp_base=temp_base)
                   for script, flags in jobs]
        outputs = {script: [] for script in SCRIPTS}
        for (script, flags), future in zip(jobs, futures):
            child = future.result()
            require(child.returncode == 0 and not child.stderr and child.stdout,
                    f"{script} failed with {' '.join(flags)}")
            outputs[script].append(child.stdout)
    for script, variants in outputs.items():
        require(all(value == variants[0] for value in variants), f"Python mode output differs for {script}")
    mutation_output = json.loads(outputs["mutate_qec_g1.py"][0], parse_float=reject_json_number,
                                 parse_constant=reject_json_number, object_pairs_hook=distinct_keys)
    paired = mutation_output["paired_faults"]
    kills = mutation_output["source_logic_kills"]
    internal = mutation_output["internal_math_kills"]
    require(mutation_output["crash_as_kill"] == 0 and paired > 0
            and kills["primary"] == kills["oracle"] and len(kills["primary"]) == paired
            and all(internal[name].keys() == kills[name].keys() for name in kills)
            and all(count == 14 for count in mutation_output["crash_controls"].values())
            and not any(mutation_output["unexpected_crashes"].values()),
            "Mutation results are incomplete")
    return {script: hash_bytes(outputs[script][0]) for script in SCRIPTS}, mutation_output


def tree_stamp(root):
    result = {}
    for path in [root, *sorted(root.rglob("*"))]:
        node = path.lstat()
        body = hash_bytes(path.read_bytes()) if S_ISREG(node.st_mode) else None
        link = str(path.readlink()) if path.is_symlink() else None
        result[path.relative_to(root).as_posix()] = (node.st_mode, node.st_mtime_ns, body, link)
    return result


def copy_payload(root, destination):
    shutil.copytree(root, destination)
    destination.chmod(destination.stat().st_mode | 0o200)
    for path in destination.iterdir():
        path.chmod(path.stat().st_mode | 0o200)


def probe_manifest(directory):
    paths = (path for path in directory.iterdir() if path.name != MANIFEST)
    files = {path.name: path.read_bytes() for path in paths}
    (directory.joinpath(MANIFEST)).write_bytes(manifest_bytes(files))


def probe_edit(kind, directory):
    root = directory
    receipt = directory.joinpath(RECEIPT)
    manifest = directory.joinpath(MANIFEST)
    manuscript = directory.joinpath("MANUSCRIPT.md")
    if kind == "manifest data":
        manifest.write_bytes(b"bad manifest\n")
    elif kind == "manifest CRLF":
        manifest.write_bytes(manifest.read_bytes().replace(b"\n", b"\r\n"))
    elif kind == "receipt data":
        receipt.write_bytes(b"{}\n")
        probe_manifest(directory)
    elif kind == "receipt null":
        receipt.write_bytes(b"null\n")
        probe_manifest(directory)
    elif kind == "receipt format":
        receipt.write_bytes(receipt.read_bytes() + b"\n")
        probe_manifest(directory)
    elif kind == "receipt duplicate key":
        receipt.write_bytes(b'{"files":{},' + receipt.read_bytes()[1:])
        probe_manifest(directory)
    elif kind == "missing receipt":
        receipt.unlink()
    elif kind == "missing manifest":
        manifest.unlink()
    elif kind == "changed payload":
        manuscript.write_bytes(manuscript.read_bytes() + b"\nA changed sentence.\n")
    elif kind == "rehash changed payload":
        manuscript.write_bytes(manuscript.read_bytes() + b"\nA changed sentence.\n")
        probe_manifest(directory)
    elif kind == "extra file":
        (directory.joinpath("extra.txt")).write_bytes(b"extra")
    elif kind == "empty subdirectory":
        (directory.joinpath("extra")).mkdir()
    elif kind in ("nested file", "nested dangling link", "nested live link"):
        folder = directory.joinpath("extra")
        folder.mkdir()
        nested = folder.joinpath("nested.txt")
        if kind == "nested file":
            nested.write_bytes(b"nested")
        else:
            nested.symlink_to("../README.md" if kind == "nested live link" else "absent")
    elif kind == "root link":
        root = directory.parent.joinpath("alias")
        root.symlink_to(directory.name, target_is_directory=True)
    elif kind == "root parent link":
        parent = directory.parent
        branch = parent.joinpath("parent")
        branch.mkdir()
        directory.rename(branch.joinpath(directory.name))
        alias = parent.joinpath("alias")
        alias.symlink_to(branch.name, target_is_directory=True)
        root = alias.joinpath(directory.name)
    elif kind in ("temporary inside root", "temporary link inside root"):
        if kind == "temporary link inside root":
            directory.parent.joinpath("temp_alias").symlink_to(directory.name, target_is_directory=True)
    elif kind == "unlisted link":
        (directory.joinpath("alias")).symlink_to("README.md")
    elif kind == "unlisted dangling link":
        (directory.joinpath("alias")).symlink_to("absent")
    elif kind == "listed link":
        manuscript.unlink()
        manuscript.symlink_to("README.md")
    elif kind == "dangling seal link":
        receipt.unlink()
        receipt.symlink_to("absent")
    else:
        sources = {
            "float literal": "sample = 0" + ".5",
            "assertion": "assert" + " True",
            "true division": "sample = 1 " + "/" + " 2",
            "negative power": "sample = 2 ** (1 - 2)",
            "negative pow call": "sample = pow(2, -1)",
            "variable power": "n = -1\nsample = 2 ** n",
            "variable pow call": "n = -1\nsample = pow(2, n)",
            "variable augmented power": "n = -1\nsample = 2\nsample **= n",
            "float constructor": "sample = float(1)",
            "inexact import": "from math import sqrt as root\nsample = root(2)",
            "home path": "/" + "home" + "/sample/file",
            "user path": "/" + "Users" + "/sample/file",
            "temporary path": "/" + "tmp" + "/sample/file",
            "drive path": "X" + ":/" + "sample/file",
            "UNC path": chr(92) * 2 + "sample" + chr(92) + "share",
        }
        anchor = directory.joinpath("independent_oracle.py")
        separator = "# " if kind.endswith("path") else ""
        anchor.write_bytes(anchor.read_bytes() + ("\n" + separator + sources[kind] + "\n").encode())
        probe_manifest(directory)
    return root


PROBES = {
    "manifest data": "Manifest differs",
    "manifest CRLF": "Manifest differs",
    "receipt data": "Receipt is not in canonical form",
    "receipt null": "Receipt is not in canonical form",
    "receipt format": "Receipt is not in canonical form",
    "receipt duplicate key": "Receipt repeats",
    "missing receipt": "Sealed inventory is incomplete",
    "missing manifest": "Sealed inventory is incomplete",
    "changed payload": "Manifest differs",
    "rehash changed payload": "Receipt does not bind",
    "extra file": "Unlisted inventory entry",
    "empty subdirectory": "Nonregular inventory entry",
    "nested file": "Nonregular inventory entry",
    "nested dangling link": "Nonregular inventory entry",
    "nested live link": "Nonregular inventory entry",
    "root link": "Bundle root must be a real directory",
    "root parent link": "Bundle root must be a real directory",
    "temporary inside root": "Temporary directory must be outside the bundle",
    "temporary link inside root": "Temporary directory must be outside the bundle",
    "unlisted link": "Nonregular inventory entry",
    "unlisted dangling link": "Nonregular inventory entry",
    "listed link": "Nonregular inventory entry",
    "dangling seal link": "Nonregular inventory entry",
    "float literal": "Inexact literal",
    "assertion": "Assertion or true division",
    "true division": "Assertion or true division",
    "negative power": "Unchecked or negative power",
    "negative pow call": "Unchecked or negative power",
    "variable power": "Unchecked or negative power",
    "variable pow call": "Unchecked or negative power",
    "variable augmented power": "Unchecked or negative power",
    "float constructor": "Inexact numeric API",
    "inexact import": "Unapproved import",
    "home path": "Host path",
    "user path": "Host path",
    "temporary path": "Host path",
    "drive path": "Host path",
    "UNC path": "Host path",
}


def seal_refusals(root, receipt, temp_base):
    refusals = {"check": 0, "write": 0}
    for probe, reason in PROBES.items():
        with TemporaryDirectory(dir=temp_base) as temporary:
            sandbox = Path(temporary)
            directory = sandbox.joinpath("bundle")
            copy_payload(root, directory)
            (directory.joinpath(RECEIPT)).write_bytes(as_bytes(receipt))
            probe_manifest(directory)
            validate_seal(inventory(directory))
            target = probe_edit(probe, directory)
            child_temp = {"temporary inside root": directory,
                          "temporary link inside root": sandbox.joinpath("temp_alias")}.get(probe, temp_base)
            before = tree_stamp(sandbox)
            for mode in refusals:
                child = run_child(sandbox, root.joinpath("verify_bundle.py"), MODES[0],
                                  f"--{mode}", "--root", str(target), temp_base=child_temp)
                require(child.returncode == 3 and child.stdout.startswith(("Bundle refused: " + reason).encode())
                        and not child.stderr and tree_stamp(sandbox) == before, f"Refusal probe failed for {probe} in {mode}")
                refusals[mode] += 1
    return refusals


def write_new(path, body):
    with NamedTemporaryFile(dir=path.parent) as handle:
        handle.write(body)
        handle.flush()
        os.fchmod(handle.fileno(), 0o644)
        os.link(handle.name, path)


def create_seal(root, files):
    receipt_path = root.joinpath(RECEIPT)
    write_new(receipt_path, files[RECEIPT])
    try:
        write_new(root.joinpath(MANIFEST), manifest_bytes(files))
    except OSError:
        receipt_path.unlink()
        raise


def run(root, write):
    root = real_root(root)
    temp_base = external_temp_base(root)
    files = inventory(root)
    has_seal = bool({RECEIPT, MANIFEST} & files.keys())
    if has_seal or not write:
        recorded = validate_seal(files)
    else:
        recorded = None
        require(files.keys() in (PAYLOAD, PAYLOAD - {"CERTIFICATE.json"}), "Initial inventory is incomplete")
        if "CERTIFICATE.json" not in files:
            child = run_child(root, root.joinpath("verify_qec_g1.py"), MODES[0], "--write", temp_base=temp_base)
            require(child.returncode == 0 and not child.stderr, "Certificate creation failed")
            files = inventory(root)
            require(files.keys() == PAYLOAD, "Unexpected inventory after certificate creation")
    stamp = tree_stamp(root)
    hashes, mutations = parity(root, temp_base)
    sealed_on = environment() if recorded is None else recorded["python"]["sealed_on"]
    receipt = {"files": bare_payload(files), "inventory_count": len(files.keys() - {RECEIPT, MANIFEST}) + 1,
               "python": {"modes": MODES, "stdout_sha256": hashes, "mutations": mutations,
                          "sealed_on": sealed_on},
               "refusals": {}}
    receipt["refusals"] = seal_refusals(root, receipt, temp_base)
    require(tree_stamp(root) == stamp, "Bundle changed while being verified")
    if recorded is not None:
        require(as_bytes(receipt) == files[RECEIPT], "Receipt differs from the live run")
    else:
        files[RECEIPT] = as_bytes(receipt)
        create_seal(root, files)
        validate_seal(inventory(root))
    print(f"Bundle PASS | inventory={receipt['inventory_count']} | Python modes={len(MODES)} | stderr=0")
    for script in SCRIPTS:
        print(f"{script} stdout SHA256 {hashes[script]}")
    for name, kills in sorted(mutations["source_logic_kills"].items()):
        print(f"{name} source_logic_kills={len(kills)}/{mutations['paired_faults']} | "
              f"crash_controls={mutations['crash_controls'][name]}")
    tested = sum(mutations["certificate_tamper_refusals"].values())
    checked = receipt["refusals"]["check"]
    guarded = receipt["refusals"]["write"]
    print(f"certificate_tamper_refusals={tested} | bundle check refusals={checked} | bundle write refusals={guarded} | "
          f"crash_as_kill={mutations['crash_as_kill']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify without changing bundle files")
    mode.add_argument("--write", action="store_true", help="create a seal if both seal files are absent")
    parser.add_argument("--root", type=Path, default=Path(__file__).absolute().parent)
    args = parser.parse_args()
    try:
        require(sys.version_info >= (3, 9) and os.name == "posix", "Python 3.9 or newer on POSIX is required")
        run(args.root, args.write)
    except (BundleRefusal, OSError) as exc:
        print(f"Bundle refused: {exc}")
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
