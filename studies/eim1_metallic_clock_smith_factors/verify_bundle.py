"""Replay and seal a flat bundle of exact metallic clock proofs and checks."""

import argparse
import ast
import hashlib
import json
import os
import stat
import subprocess
import sys
from pathlib import Path


SOURCES = ("MANUSCRIPT.md", "README.md", "independent_oracle.py",
           "mutate_eim1_smith.py", "verify_bundle.py", "verify_eim1_smith.py")
GENERATED = ("BUNDLE_RECEIPT.json", "CERTIFICATES.json", "SHA256SUMS.txt")
INVENTORY = tuple(sorted(SOURCES + GENERATED))
MANIFEST = "SHA256SUMS.txt"
RECEIPT = "BUNDLE_RECEIPT.json"
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
SAFE_IMPORTS = {"argparse", "ast", "collections", "fractions", "hashlib", "json", "math",
                "os", "pathlib", "stat", "subprocess", "sys"}
INEXACT_NAMES = {"float", "complex", "Decimal", "decimal", "sqrt", "pow", "truediv",
                 "hypot", "fsum", "exp", "log", "log2", "log10", "sin", "cos", "tan",
                 "isclose", "radians", "degrees"}
DYNAMIC_NAMES = {"eval", "getattr", "setattr", "delattr", "__import__",
                 "globals", "locals", "vars"}
CHILD_TIMEOUT = 300
REPLAY_TIMEOUT = 4 * CHILD_TIMEOUT


class BundleRejection(Exception):
    """A file, arithmetic rule, or replay failed verification."""


class EnvironmentRefusal(Exception):
    """The Python version, platform, or path environment is not acceptable."""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def json_bytes(record):
    return (json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def root_path(argument):
    supplied = Path(argument).absolute()
    # Check the spelling supplied at the command line before resolving anything.
    for component in (supplied, *supplied.parents):
        mode = os.lstat(component).st_mode
        if stat.S_ISLNK(mode):
            raise EnvironmentRefusal("symlinked --root path: " + str(component))
        if not stat.S_ISDIR(mode):
            raise EnvironmentRefusal("--root path is not a directory: " + str(component))
    root = supplied.resolve()
    for variable in ("TMPDIR", "TEMP", "TMP"):
        if os.environ.get(variable):
            temporary = Path(os.environ[variable]).resolve()
            if temporary == root or root in temporary.parents:
                raise EnvironmentRefusal(variable + " is inside --root")
    return root


def check_inventory(root, writing=False):
    names = set()
    for path in root.iterdir():
        if path.name not in INVENTORY:
            raise BundleRejection("unlisted bundle entry: " + path.name)
        if not stat.S_ISREG(os.lstat(path).st_mode):
            raise BundleRejection("bundle entry is not a regular file: " + path.name)
        names.add(path.name)
    required = SOURCES if writing else INVENTORY
    absent = set(required) - names
    if absent:
        raise BundleRejection("missing bundle files: " + ", ".join(sorted(absent)))


def exact_ast(data, filename):
    for node in ast.walk(ast.parse(data, filename=filename)):
        problem = ""
        if isinstance(node, ast.Assert):
            problem = "assert can disappear under optimization"
        elif isinstance(node, ast.Constant) and type(node.value) not in (int, bool, str, bytes, type(None)):
            problem = "inexact or unsupported literal"
        elif isinstance(node, (ast.BinOp, ast.AugAssign)):
            if isinstance(node.op, ast.Div):
                problem = "true division is outside the integer arithmetic used here"
            if isinstance(node.op, ast.Pow):
                exponent = node.right if isinstance(node, ast.BinOp) else node.value
                if (not isinstance(exponent, ast.Constant) or type(exponent.value) is not int
                        or exponent.value < 0):
                    problem = "power needs a literal nonnegative integer exponent"
        elif isinstance(node, ast.Name) and node.id in INEXACT_NAMES:
            problem = "inexact numeric API"
        elif isinstance(node, ast.Attribute) and node.attr in INEXACT_NAMES:
            problem = "inexact numeric attribute"
        elif isinstance(node, ast.Import):
            if any(alias.name == "math" or alias.name not in SAFE_IMPORTS for alias in node.names):
                problem = "unsupported import"
        elif isinstance(node, ast.ImportFrom):
            if node.level or node.module not in SAFE_IMPORTS:
                problem = "unsupported import source"
            elif node.module == "math" and any(alias.name != "isqrt" for alias in node.names):
                problem = "math imports must use isqrt"
            elif node.module == "fractions" and any(alias.name != "Fraction" for alias in node.names):
                problem = "fractions imports must use Fraction"
            elif any(alias.name == "*" or alias.name in INEXACT_NAMES for alias in node.names):
                problem = "wildcard import or inexact API"
        elif isinstance(node, ast.Name) and node.id in DYNAMIC_NAMES:
            problem = "dynamic evaluation API"
        elif (isinstance(node, ast.Attribute) and node.attr.startswith("__")
              and node.attr.endswith("__") and node.attr != "__name__"):
            problem = "dunder attribute access"
        elif (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
              and node.func.id in ("exec", "compile") and filename != "mutate_eim1_smith.py"):
            problem = "dynamic code execution outside the mutation runner"
        if problem:
            raise BundleRejection(f"{filename}:{node.lineno}: {problem}")


def ast_controls():
    rejected = (
        "x = 1.25", "x = 1j", "x = float(1)", "x = 1 / 2", "x /= 2",
        "x = 2 ** -1", "x **= -1", "x = 2 ** exponent", "x = pow(2, -1)",
        "import math\nx = math.sqrt(2)", "from math import sqrt as root",
        "from math import *", "from decimal import Decimal", "assert x",
        "x = eval('1 + 1')", "x = (1).__truediv__(2)", "x = getattr(1, 'real')",
        "x = exec('y = 1')",
    )
    for source in rejected:
        try:
            exact_ast(source, "exactness control")
        except BundleRejection:
            continue
        raise BundleRejection("inexact AST control was accepted")
    exact_ast("from math import isqrt\nx = isqrt(2 ** 4) // 3", "integer control")
    return len(rejected)


def scan(root):
    for path in sorted(root.glob("*.py")):
        exact_ast(path.read_bytes(), path.name)
    return ast_controls()


def manifest_bytes(root):
    return "".join(f"{digest((root.joinpath(name)).read_bytes())}  {name}\n"
                   for name in INVENTORY if name != MANIFEST).encode("ascii")


def run_python(root, script, args, mode, timeout):
    environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    result = subprocess.run([sys.executable, *mode, str(root.joinpath(script)), *args],
                            env=environment, capture_output=True, check=False, timeout=timeout)
    if result.returncode != 0 or result.stderr:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        raise BundleRejection(f"{script} returned {result.returncode}: {detail}")
    return result.stdout


def current_mode():
    mode = ["-I"]
    if sys.flags.optimize:
        mode.append("-O")
    mode.append("-B")
    if "error" in sys.warnoptions:
        mode.extend(("-W", "error"))
    return mode


def replay(root, exactness_controls):
    mode = current_mode()
    primary, oracle, mutants = (
        json.loads(run_python(root, name, ["--check"], mode, CHILD_TIMEOUT))
        for name in ("verify_eim1_smith.py", "independent_oracle.py", "mutate_eim1_smith.py")
    )
    if (mutants["semantic_mutants"] < 28 or mutants["certificate_mutants"] < 8 or
            mutants["crash_controls"] < 6):
        raise BundleRejection("insufficient mutation or crash-control evidence")
    for count, observations in (("semantic_mutants", "semantic_rejections"),
                                ("certificate_mutants", "certificate_rejections"),
                                ("crash_controls", "crashes_observed")):
        if mutants[observations] != dict.fromkeys(("primary", "oracle"), mutants[count]):
            raise BundleRejection("incomplete paired verification: " + observations)
    for key in ("semantic_kill_checks", "certificate_kill_checks"):
        if not all(mutants[key].get(engine) for engine in ("primary", "oracle")):
            raise BundleRejection("unsealed kill labels: " + key)
    artifacts = [path.name for path in root.rglob("*")
                 if path.name == "__pycache__" or path.name.endswith(".pyc")]
    if artifacts:
        raise BundleRejection("bytecode artifacts in the bundle: " + ", ".join(artifacts))
    return {
        "PYCACHE": len(artifacts),
        "exactness_controls": exactness_controls,
        "files": list(INVENTORY),
        "mutations": mutants,
        "oracle": oracle,
        "primary": primary,
    }


def compare_modes(root):
    outputs = [run_python(root, "verify_bundle.py", ["--replay", "--root", str(root)], mode,
                          REPLAY_TIMEOUT)
               for mode in MODES]
    if any(output != outputs[0] for output in outputs[1:]):
        raise BundleRejection("replay stdout differs across Python modes")
    return outputs[0]


def main():
    if sys.version_info < (3, 10) or os.name != "posix":
        print("Python 3.10 or newer on a POSIX platform is required", file=sys.stderr)
        return 4
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).absolute().parent)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify the sealed bundle without writes")
    mode.add_argument("--write", action="store_true", help="refresh certificates, receipt, and manifest")
    mode.add_argument("--replay", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    try:
        root = root_path(args.root)
        check_inventory(root, writing=args.write or args.replay)
        controls = scan(root)
        if args.replay:
            sys.stdout.buffer.write(json_bytes(replay(root, controls)))
            return 0
        if args.write:
            run_python(root, "verify_eim1_smith.py", ["--write"], MODES[0], CHILD_TIMEOUT)
        elif (root.joinpath(MANIFEST)).read_bytes() != manifest_bytes(root):
            raise BundleRejection("binary manifest does not match the bundle")
        output = compare_modes(root)
        receipt = dict(json.loads(output), modes=[list(mode) for mode in MODES],
                       manifest_entries=len(INVENTORY) - 1, stdout_sha256=digest(output))
        if args.write:
            (root.joinpath(RECEIPT)).write_bytes(json_bytes(receipt))
            (root.joinpath(MANIFEST)).write_bytes(manifest_bytes(root))
        elif (root.joinpath(RECEIPT)).read_bytes() != json_bytes(receipt):
            raise BundleRejection("receipt differs from replay")
        check_inventory(root)
        sys.stdout.buffer.write(output)
    except EnvironmentRefusal as error:
        print(f"bundle refused: {error}", file=sys.stderr)
        return 4
    except BundleRejection as error:
        print(f"bundle refused: {error}", file=sys.stderr)
        return 2
    except (OSError, SyntaxError, subprocess.SubprocessError, ValueError) as error:
        print(f"bundle refused: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
