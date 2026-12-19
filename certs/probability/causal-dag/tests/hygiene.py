"""Audit all source files, including the tests and generation scripts."""

import ast
from pathlib import Path
import re


def audit(path):
    text = path.read_text()
    if "/" + "home/" in text or re.search(r"\d+\.\d+", text):
        raise ValueError(f"home directory or decimal literal in {path}")
    if path.suffix == ".py":
        for node in ast.walk(ast.parse(text)):
            if isinstance(node, ast.Assert):
                raise ValueError(f"removable check in {path}")
            if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
                raise ValueError(f"inexact literal in {path}")
            if isinstance(node, ast.Name) and node.id in ("float", "complex"):
                raise ValueError(f"inexact type in {path}")
    if path.suffix in {".c", ".h"}:
        if re.search(r"\b(float|double|assert)\b|\b[0-9]+[eE][+-]?[0-9]+\b", text):
            raise ValueError(f"inexact type, literal or removable check in {path}")


if __name__ == "__main__":
    files = [Path("README.md"), Path("Makefile"), Path("LICENSE"), Path(".gitignore")]
    for directory in ("python", "c", "docs", "certs", "tests"):
        files.extend(p for p in Path(directory).iterdir() if p.is_file())
    for source in files:
        audit(source)
    print(f"hygiene passed for {len(files)} files")
