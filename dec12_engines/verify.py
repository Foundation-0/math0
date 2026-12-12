"""Build independent C executables and run the isolated regression suites."""

import argparse
import ast
import os
from pathlib import Path
import re
import resource
from subprocess import run
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ("real", "mzv", "tensor", "abc")
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def hygiene():
    home = re.compile(r"/(?:home|Users)/[\w.-]+")
    token = re.compile(r"(?:hf_|gh[pousr]_|github_pat_|sk-)[\w-]{20}|AKIA[A-Z0-9]{16}")
    for path in ROOT.rglob("*"):
        if path.is_symlink() or path.name == "__pycache__" or path.suffix in {".pyc", ".pyo"}:
            raise ValueError(f"unexpected artifact {path.name}")
        if path.is_file():
            data = path.read_bytes().decode()
            if "\r" in data or home.search(data) or token.search(data):
                raise ValueError(f"unexpected content in {path.name}")
            if path.suffix == ".py" and any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(data))):
                raise ValueError(f"bare assert in {path.name}")


def build(dest, sanitize=False):
    flags = ["-std=c11", "-Wall", "-Wextra", "-Werror"]
    if sanitize:
        flags += ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                  "-fno-omit-frame-pointer", "-no-pie"]
    else:
        flags += ["-O3"]
    print("C build", *flags, flush=True)
    dest.mkdir(parents=True, exist_ok=True)
    for module in MODULES:
        for src in sorted((ROOT / module).glob("*.c")):
            libs = ["-lgmp"] if module == "real" else ["-lm"]
            run([os.environ.get("CC", "cc"), *flags, src, "-o", dest / src.stem, *libs], check=True)


def verify(dest):
    os.environ["ENGINE_BIN"] = str(dest)
    for sanitize in (False, True):
        build(dest, sanitize)
        for mode in MODES:
            for module in MODULES:
                print(module, *mode, flush=True)
                run(["python3", *mode, "test.py"], cwd=ROOT / module, check=True)
    print("Maximum child RSS (KiB on Linux)", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


if __name__ == "__main__":
    os.environ.update(CUDA_VISIBLE_DEVICES="", WEIGHTS="0", PYTHONDONTWRITEBYTECODE="1",
                      ASAN_OPTIONS="detect_leaks=1:quarantine_size_mb=16", UBSAN_OPTIONS="halt_on_error=1")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, metavar="DIR", help="only build optimized binaries in DIR")
    args = parser.parse_args()
    hygiene()
    if args.build:
        build(args.build.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp))
