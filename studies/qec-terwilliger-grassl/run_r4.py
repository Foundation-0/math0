"""Re-run all nine commands in a read-only copy. Default destination is stdout."""

import ast
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODES = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
PROGRAMS = [
    "verify_qec_terwilliger.py",
    "independent_recheck.py",
    "mutate_qec_terwilliger.py",
]
ENV = dict(
    WEIGHTS="0", CUDA_VISIBLE_DEVICES="", LC_ALL="C", PYTHONDONTWRITEBYTECODE="1"
)


def enforce(ok, why):
    if not ok:
        raise ValueError(why)


def source_check(f):
    local = (
        {"verify_qec_terwilliger", "independent_recheck"}
        if f.name == PROGRAMS[2]
        else set()
    )
    for node in ast.walk(ast.parse(f.read_bytes())):
        if isinstance(node, ast.Constant):
            enforce(type(node.value) not in (float, complex), "floating literal")
        enforce(not isinstance(node, (ast.Assert, ast.Div)), "assert or true division")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = (
                [a.name for a in node.names]
                if isinstance(node, ast.Import)
                else [node.module]
            )
            enforce(
                all(n.split(".")[0] in sys.stdlib_module_names | local for n in names),
                "imports",
            )


def main():
    result = {
        "env": ENV,
        "checks": {},
        "source_checks": "stdlib, no floating literals, true division or asserts",
        "permissions": "0444 files, 0555 directories",
    }
    with tempfile.TemporaryDirectory() as parent:
        root = Path(parent) / "release"
        (root / "certificates").mkdir(parents=True)
        for line in (ROOT / "SHA256SUMS").read_text().splitlines():
            h, path = line.split("  ")
            f = Path(path)
            enforce(
                not f.is_absolute() and ".." not in f.parts, "relative release paths"
            )
            enforce(
                hashlib.sha256((ROOT / f).read_bytes()).hexdigest() == h,
                "input checksum " + path,
            )
            shutil.copyfile(ROOT / f, root / f)
        shutil.copyfile(ROOT / "SHA256SUMS", root / "SHA256SUMS")
        for f in root.rglob("*"):
            if f.is_file():
                f.chmod(0o444)
        try:
            for folder in (root, root / "certificates"):
                folder.chmod(0o555)
            for script in PROGRAMS:
                source_check(root / script)
                rows = []
                baseline = None
                for flags in MODES:
                    run = subprocess.run(
                        [sys.executable, *flags, script],
                        cwd=root,
                        env=dict(os.environ, **ENV),
                        capture_output=True,
                    )
                    if baseline is None:
                        baseline = run.stdout
                    enforce(
                        run.returncode == 0
                        and not run.stderr
                        and run.stdout == baseline,
                        script
                        + " "
                        + str(flags)
                        + " "
                        + repr(run.stderr[:500])
                        + repr(run.stdout[:500]),
                    )
                    rows.append(
                        dict(
                            flags=flags,
                            exit=run.returncode,
                            stderr_bytes=len(run.stderr),
                            stdout_bytes=len(run.stdout),
                            sha256=hashlib.sha256(run.stdout).hexdigest(),
                        )
                    )
                result["checks"][script] = dict(runs=rows, output=json.loads(baseline))
            test = result["checks"][PROGRAMS[-1]]["output"]
            enforce(
                test["cases"] >= 300
                and test["cases"] == test["killed"]
                and test["errors"] == [],
                "mutations",
            )
            result["passes"] = 9
        finally:
            for folder in (root, root / "certificates"):
                folder.chmod(0o755)
    encoded = (
        json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n"
    ).encode()
    if len(sys.argv) == 1 or sys.argv[1] == "-":
        sys.stdout.buffer.write(encoded)
    else:
        Path(sys.argv[1]).write_bytes(encoded)


if __name__ == "__main__":
    main()
