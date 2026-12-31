"""Build a first seal or verify a sealed bundle without changing its tree."""
import argparse
import ast
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from unittest.mock import patch

CERT = "CERTIFICATE.json"
RECEIPT = "VERIFICATION.json"
MANIFEST = "SHA256SUMS.txt"
PROGRAMS = ("verify_conj33_dichotomy.py", "independent_oracle.py", "mutate_conj33_dichotomy.py")
SOURCES = frozenset((*PROGRAMS, "verify_bundle.py", "README.md", "MANUSCRIPT.md"))
INVENTORY = SOURCES | {CERT, RECEIPT, MANIFEST}
MODES = (("-I","-B"), ("-I","-O","-B"), ("-I","-B","-W","error"))
UNIX_ROOTS = ("home","Users","tmp")
TRACKING_ID = r"\b(?!(?:I{1,3}|SHA)-)[A-Z]{2,16}-(?:[A-Z]-?)?[0-9]+\b"
TRACK_LABEL = r"\bTrack [A-Z]\b"
DRIVE = re.compile(r"(?<![A-Za-z0-9])[A-Za-z]:[/\\]")
UNC = re.compile(r"(?<!\\)\\\\[A-Za-z0-9._-]+\\[A-Za-z0-9._-]+")
HYGIENE = re.compile("|".join((TRACKING_ID, TRACK_LABEL,
                               *(re.escape("/"+stem+"/") for stem in UNIX_ROOTS),
                               DRIVE.pattern, UNC.pattern)))


class Refusal(Exception):
    pass


def require(value, text):
    if not value:
        raise Refusal(text)


def checked_root(path):
    absolute = path.absolute()
    require(not any(part.is_symlink() for part in (*reversed(absolute.parents),absolute)),
            "symbolic link in root path")
    require(absolute.is_dir(), "root directory")
    return absolute.resolve()


def reject_number(_):
    raise ValueError("receipt number must be an integer")


def canonical(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def digest(value):
    return sha256(value).hexdigest()


def inventory(root):
    require(root.is_dir() and not root.is_symlink(), "root directory")
    entries = {}
    for path in root.iterdir():
        info = path.lstat()
        require(stat.S_ISREG(info.st_mode), "non-regular inventory entry")
        require(path.name in INVENTORY, "unlisted file")
        entries[path.name] = path
    require(SOURCES <= entries.keys(), "missing source files")
    return entries


def scan(name, data):
    require(not HYGIENE.search(name) and not HYGIENE.search(data.decode("utf-8")),
            "hygiene match")


def manifest_bytes(root):
    return "".join(f"{digest(root.joinpath(name).read_bytes())}  {name}\n"
                   for name in sorted(INVENTORY-{MANIFEST})).encode()


def existing_seal(root, entries, build):
    sealed = RECEIPT in entries or MANIFEST in entries
    if not sealed:
        require(build, "missing seal")
        return None
    require(entries.keys() == INVENTORY, "incomplete seal inventory")
    require(entries[MANIFEST].read_bytes() == manifest_bytes(root), "manifest mismatch")
    raw = entries[RECEIPT].read_bytes()
    try:
        receipt = json.loads(raw, parse_float=reject_number, parse_constant=reject_number)
    except (ValueError, UnicodeError) as exc:
        raise Refusal("receipt JSON") from exc
    require(type(receipt) is dict and raw == canonical(receipt), "receipt form")
    require(set(receipt) == {"file_count","modes","program_stdout_sha256","mutations",
                            "exactness_probes","hygiene_probes","refusal_probes"} and
            type(receipt["file_count"]) is int and receipt["file_count"] == len(INVENTORY)-1,
            "receipt schema")
    return receipt


def command(root, script, flags, *args, env=None):
    return subprocess.run([sys.executable,*flags,str(root.joinpath(script)),*args], cwd=root,
                          capture_output=True, check=False, timeout=180, env=env)


ALLOWED_IMPORTS = frozenset({
    "argparse", "ast", "collections", "fractions", "hashlib", "itertools", "json",
    "os", "pathlib", "re", "shutil", "stat", "subprocess", "sys", "tempfile", "unittest.mock",
})
INEXACT_NAMES = frozenset({
    "float", "complex", "Decimal", "pow", "sqrt", "from_float", "float_info",
    "eval", "exec", "compile", "__import__", "getattr", "globals", "locals", "vars",
})


def check_exact_code(data, script):
    tree = ast.parse(data, filename=script)
    exact_bases = {"Laurent","Form"}
    for node in ast.walk(tree):
        if isinstance(node,ast.Import):
            require(all(alias.name in ALLOWED_IMPORTS for alias in node.names), "unsupported import")
        if isinstance(node,ast.ImportFrom):
            require(node.level == 0 and node.module in ALLOWED_IMPORTS and
                    all(alias.name != "*" and alias.name not in INEXACT_NAMES for alias in node.names),
                    "unsupported import")
            if node.module == "fractions":
                exact_bases.update(alias.asname or alias.name for alias in node.names
                                   if alias.name == "Fraction")
    for node in ast.walk(tree):
        require(not isinstance(node,ast.Assert), "optimisation-sensitive assertion")
        if isinstance(node,ast.Constant):
            require(type(node.value) in (int,bool,str,bytes,type(None)), "inexact literal")
        if isinstance(node,ast.Name):
            require(node.id not in INEXACT_NAMES, "inexact API")
        if isinstance(node,ast.Attribute):
            require(node.attr not in INEXACT_NAMES or (node.attr == "compile" and
                    isinstance(node.value,ast.Name) and node.value.id == "re"), "inexact API")
        if (isinstance(node,ast.Call) and isinstance(node.func,ast.Attribute) and
                node.func.attr in {"load","loads"} and isinstance(node.func.value,ast.Name) and
                node.func.value.id == "json"):
            keywords = {item.arg for item in node.keywords}
            require({"parse_float","parse_constant"} <= keywords, "implicit inexact JSON number")
        if isinstance(node,ast.BinOp):
            require(not isinstance(node.op,ast.Div), "implicit division")
            if isinstance(node.op,ast.Pow):
                base, exponent = node.left, node.right
                exact_base = (isinstance(base,ast.Call) and isinstance(base.func,ast.Name)
                              and base.func.id in exact_bases)
                nonnegative = (isinstance(exponent,ast.Constant) and type(exponent.value) is int
                               and exponent.value >= 0)
                length = (isinstance(exponent,ast.Call) and isinstance(exponent.func,ast.Name)
                          and exponent.func.id == "len")
                require(exact_base or nonnegative or length, "power needs an exact base")


def exact_sources(root):
    for path in sorted(root.glob("*.py")):
        check_exact_code(path.read_bytes(),path.name)


def exactness_probes():
    samples = (
        ("result = float(1)", "inexact API"),
        ("convert = float\nresult = convert(1)", "inexact API"),
        ("result = 0.5", "inexact literal"),
        ("result = 1j", "inexact literal"),
        ("result = 1 / 2", "implicit division"),
        ("a = 1\nb = 2\nresult = a / b", "implicit division"),
        ("result = 2 ** -1", "power needs an exact base"),
        ("a = 2\nb = -1\nresult = a ** b", "power needs an exact base"),
        ("import math as m\nresult = m.sqrt(2)", "unsupported import"),
        ("from math import sqrt as root\nresult = root(2)", "unsupported import"),
        ("result = complex(1)", "inexact API"),
        ("from fractions import Fraction\nresult = Fraction.from_float(1)", "inexact API"),
        ('import json\nresult = json.loads("0.5")', "implicit inexact JSON number"),
        ("assert True", "optimisation-sensitive assertion"),
    )
    for sample, reason in samples:
        try:
            check_exact_code(sample,"probe")
        except Refusal as exc:
            require(str(exc)==reason, "exactness probe reason")
        else:
            raise Refusal("exactness probe was accepted")
    check_exact_code("from fractions import Fraction as R\nresult = R(2)**-1", "probe")
    return len(samples)+1


def compare_modes(root):
    hashes = {}
    before = snapshot(root)
    env = dict(os.environ,TMPDIR=str(root))
    for program in PROGRAMS:
        observations = [command(root, program, flags, env=env) for flags in MODES]
        for result in observations:
            require(result.returncode == 0 and not result.stderr,
                    f"{program} runtime failure ({result.returncode}) "
                    + (result.stdout+result.stderr).decode(errors="replace").strip())
            require(result.stdout == observations[0].stdout, "mode stdout mismatch")
        hashes[program] = digest(observations[0].stdout)
    require(snapshot(root)==before, "program changed bundle with local temporary directory")
    mutations = json.loads(observations[0].stdout, parse_float=Fraction, parse_constant=Fraction)
    for name in ("primary","oracle"):
        require(mutations["source_logic_kills"][name] >= 34, "insufficient algebra rejections")
        require(mutations["certificate_tamper_refusals"][name] == 8, "missing tamper refusals")
    require(mutations["crash_as_kill"] == 0 and mutations["injected_crash_controls"] == 12,
            "crash accounting")
    return hashes, mutations


def hygiene_probes():
    illegal = ["GROUP"+"-17", "GROUP"+"-Z17", "GROUP"+"-Z-17", "Track"+" Z"]
    illegal += ["/"+base+"/example" for base in UNIX_ROOTS]
    illegal += ["C:"+"/work/a", "d:"+"\\work\\a", "\\"*2+"server\\share"]
    seen = 0
    for sample in illegal:
        try:
            scan("probe",sample.encode())
        except Refusal:
            seen += 1
        else:
            raise Refusal("hygiene probe was accepted")
    for sample in ("some text", "https://arxiv.org/abs/2611.10920v2", "docs/notes.txt"):
        scan("probe",sample.encode())
        seen += 1
    return seen


def snapshot(root):
    meta = root.stat()
    entries = {".": (meta.st_mode, meta.st_mtime_ns, None)}
    for path in root.iterdir():
        info = path.lstat()
        entries[path.name] = (info.st_mode,info.st_mtime_ns,
                              path.readlink() if path.is_symlink() else
                              digest(path.read_bytes()) if path.is_file() else None)
    return entries


def copy_tree(root, target):
    target.mkdir()
    for name,path in inventory(root).items():
        dest = target.joinpath(name)
        shutil.copy2(path,dest)
        dest.chmod(dest.stat().st_mode | stat.S_IWUSR)


def temporary_area(root, prefix):
    # Select a directory before tempfile performs its writable-directory test.
    # In particular an inherited TMPDIR may point inside the checked tree.
    checked = root.resolve()
    system = Path("/").joinpath("tmp").resolve()
    location = checked.parent if system.is_relative_to(checked) else system
    require(not location.is_relative_to(checked), "no external temporary directory")
    return tempfile.TemporaryDirectory(prefix=prefix, dir=location)


def refusal_probes(root):
    cases = (
        ("extra file","--check","unlisted file"),
        ("extra directory","--check","non-regular inventory entry"),
        ("dangling link","--check","non-regular inventory entry"),
        ("linked certificate","--check","non-regular inventory entry"),
        ("changed receipt","--write","manifest mismatch"),
        ("changed manifest","--write","manifest mismatch"),
        ("CRLF manifest","--check","manifest mismatch"),
        ("linked root","--check","symbolic link in root path"),
        ("linked parent","--check","symbolic link in root path"),
        ("missing manifest","--write","incomplete seal inventory"),
        ("missing receipt","--write","incomplete seal inventory"),
        ("changed certificate","--write","manifest mismatch"),
        ("rehashed null receipt","--write","receipt form"),
        ("unsealed null certificate","--write","certificate order type"),
        ("unsealed hygiene","--write","hygiene match"),
    )
    seen = 0
    with temporary_area(root, "dichotomy-refusal-") as directory:
        for index,(case,mode,reason) in enumerate(cases):
            copy = Path(directory).joinpath(str(index))
            copy_tree(root,copy)
            root_arg = copy
            if case == "extra file":
                copy.joinpath("extra").write_text("probe")
            elif case == "extra directory":
                copy.joinpath("extra").mkdir()
            elif case == "dangling link":
                copy.joinpath("extra").symlink_to("absent")
            elif case == "linked certificate":
                copy.joinpath(CERT).unlink()
                copy.joinpath(CERT).symlink_to(RECEIPT)
            elif case == "changed receipt":
                copy.joinpath(RECEIPT).write_bytes(b"{}\n")
            elif case == "changed manifest":
                copy.joinpath(MANIFEST).write_bytes(b"\n")
            elif case == "CRLF manifest":
                manifest = copy.joinpath(MANIFEST)
                manifest.write_bytes(manifest.read_bytes().replace(b"\n",b"\r\n"))
            elif case == "linked root":
                root_arg = copy.with_name("alias")
                root_arg.symlink_to(copy,target_is_directory=True)
            elif case == "linked parent":
                parent = Path(directory).joinpath("container")
                parent.mkdir()
                alias = parent.with_name("parent-alias")
                alias.symlink_to(parent,target_is_directory=True)
                target = parent.joinpath("bundle")
                copy.rename(target)
                copy = target
                root_arg = alias.joinpath("bundle")
            elif case == "missing manifest":
                copy.joinpath(MANIFEST).unlink()
            elif case == "missing receipt":
                copy.joinpath(RECEIPT).unlink()
            elif case == "changed certificate":
                copy.joinpath(CERT).write_bytes(b"{}\n")
            elif case == "rehashed null receipt":
                copy.joinpath(RECEIPT).write_bytes(b"null\n")
                copy.joinpath(MANIFEST).write_bytes(manifest_bytes(copy))
            else:
                copy.joinpath(RECEIPT).unlink()
                copy.joinpath(MANIFEST).unlink()
                if case == "unsealed hygiene":
                    copy.joinpath("README.md").write_text("/"+UNIX_ROOTS[0]+"/example")
                else:
                    copy.joinpath(CERT).write_bytes(b"null\n")
            before = snapshot(copy)
            result = command(copy,"verify_bundle.py",MODES[0],mode,"--root",str(root_arg))
            require(result.returncode == 3 and not result.stderr and
                    result.stdout.startswith(b"REJECT ") and reason.encode() in result.stdout,
                    f"refusal probe {case}")
            require(snapshot(copy)==before, f"refusal changed files for {case}")
            seen += 1
    before = snapshot(root)
    with patch.dict(os.environ, {"TMPDIR":str(root)}), patch.object(tempfile,"tempdir",None):
        with temporary_area(root,"dichotomy-placement-") as directory:
            require(not Path(directory).is_relative_to(root), "temporary directory inside bundle")
    require(snapshot(root)==before, "temporary directory probe changed bundle")
    return seen+1


def collect(root):
    for name,path in inventory(root).items():
        scan(name,path.read_bytes())
    hashes, mutations = compare_modes(root)
    return dict(file_count=len(INVENTORY)-1, modes=[list(m) for m in MODES],
                program_stdout_sha256=hashes, mutations=mutations,
                exactness_probes=exactness_probes(), hygiene_probes=hygiene_probes(),
                refusal_probes=refusal_probes(root))


def write_first_seal(root, starting):
    with temporary_area(root, "dichotomy-seal-") as directory:
        staging = Path(directory).joinpath("bundle")
        copy_tree(root,staging)
        for path in staging.iterdir():
            scan(path.name,path.read_bytes())
        result = command(staging,PROGRAMS[0],MODES[0],"--write")
        if result.returncode == 3 and not result.stderr and result.stdout.startswith(b"REJECT "):
            raise Refusal(result.stdout.decode().strip()[7:])
        require(result.returncode == 0 and not result.stderr, "certificate build failed")
        # Probes require a sealed input. The provisional receipt stays private.
        staging.joinpath(RECEIPT).write_bytes(canonical({"file_count":len(INVENTORY)-1}))
        staging.joinpath(MANIFEST).write_bytes(manifest_bytes(staging))
        live = collect(staging)
        staging.joinpath(RECEIPT).write_bytes(canonical(live))
        staging.joinpath(MANIFEST).write_bytes(manifest_bytes(staging))
        require(snapshot(root)==starting, "source tree changed during build")
        created = []
        try:
            for name in (CERT,RECEIPT,MANIFEST):
                if name in starting:
                    continue
                path = root.joinpath(name)
                with path.open("xb") as handle:
                    created.append(path)
                    handle.write(staging.joinpath(name).read_bytes())
        except OSError:
            for path in reversed(created):
                path.unlink()
            raise
        require(existing_seal(root,inventory(root),False)==live, "sealed output mismatch")
        return live


def main():
    require(sys.version_info >= (3,9) and os.name == "posix",
            "Python 3.9+ on POSIX required")
    parser = argparse.ArgumentParser()
    select = parser.add_mutually_exclusive_group(required=True)
    select.add_argument("--write",action="store_true")
    select.add_argument("--check",action="store_true")
    parser.add_argument("--root",type=Path)
    args = parser.parse_args()
    root = checked_root(args.root if args.root is not None else Path(__file__).resolve().parent)
    entries = inventory(root)
    saved = existing_seal(root,entries,args.write)
    initial = snapshot(root)
    exact_sources(root)
    if saved is None:
        live = write_first_seal(root,initial)
    else:
        live = collect(root)
        require(canonical(live)==canonical(saved), "receipt content mismatch")
        require(snapshot(root)==initial, "bundle changed during verification")
    print("PASS "+json.dumps(live,sort_keys=True,separators=(",",":")))


if __name__ == "__main__":
    try:
        main()
    except Refusal as exc:
        print(f"REJECT {exc}")
        sys.exit(3)
