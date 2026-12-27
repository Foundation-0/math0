"""Run the three CPU check suites serially and regenerate all receipts.

Usage: python3 -I -B run_all.py  (also supports -I -O -B and -I -B -W error)

Each suite prints one JSON document on stdout; run_all.py captures it and
writes it to the matching receipt file. After the three suites pass it
rewrites SHA256SUMS for every file in this directory except itself, so
sha256sum -c SHA256SUMS always verifies the current state.
"""
import ast
import hashlib
import io
import os
from contextlib import redirect_stdout
from pathlib import Path
from runpy import run_path

os.environ["CUDA_VISIBLE_DEVICES"] = ""

SUITES = (
    ("verify_papers_1_4.py", "receipt_papers_1_4.json"),
    ("verify_papers_5_8.py", "receipt_papers_5_8.json"),
    ("cross_audit_verify.py", "cross_audit_receipt.json"),
)


def main():
    base = Path(__file__).resolve().parent
    for name, _ in SUITES + (("run_all.py", None),):
        path = base / name
        if any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(path.read_bytes()))):
            raise RuntimeError(name + " contains a removable assert")
    for name, receipt in SUITES:
        buffer = io.StringIO()
        with redirect_stdout(buffer):
            run_path(str(base / name), run_name="__main__")
        text = buffer.getvalue()
        if not text.strip().startswith("{"):
            raise RuntimeError(name + " did not print a JSON document")
        (base / receipt).write_text(text)
        print(name + " -> " + receipt, flush=True)
    lines = []
    for path in sorted(base.iterdir(), key=lambda p: p.name):
        if path.is_file() and path.name != "SHA256SUMS":
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            lines.append(digest + "  ./" + path.name)
    (base / "SHA256SUMS").write_text("\n".join(lines) + "\n")
    print("PASS", flush=True)


if __name__ == "__main__":
    main()
