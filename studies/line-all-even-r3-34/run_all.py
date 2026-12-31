"""Offline, deterministic replay of every finite claim, separate from Lean."""

import os
import subprocess
import sys
from hashlib import sha256
from pathlib import Path


def main():
    root = Path(__file__).resolve().parent
    index = root / "SHA256SUMS"
    if not index.exists():
        raise RuntimeError("Missing checksum manifest")
    entries = index.read_text().splitlines()
    if len(entries) != 26 or len({entry.split("  ", 1)[1] for entry in entries}) != 26:
        raise RuntimeError("Expected 26 distinct manifest entries")
    for line in entries:
        digest, name = line.split("  ", 1)
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Checksum mismatch in {name}")
    print(len(entries), "SHA-256 digests passed", flush=True)
    original = (root / "upstream" / "LineAllEvenSets.lean.txt").read_text()
    excerpt = original[original.index("namespace Arxiv") :].strip()
    if excerpt not in (root / "LEAN4_BLUEPRINT.md").read_text():
        raise RuntimeError("Upstream quotation changed")
    lean = (root / "LineEven34.lean").read_text()
    if sha256(lean.encode()).hexdigest() not in (root / "LEAN_AUDIT.txt").read_text():
        raise RuntimeError("Lean source differs from the audited version")
    if any(s in lean for s in ("sorry", "native_decide", "admit", "axiom ")):
        raise RuntimeError("Unexpected Lean placeholder or assumption")
    for marker in ("noncomputable def lineCount", "def IsLineAllEven"):
        if original[original.index(marker) :].split("\n\n")[0] not in lean:
            raise RuntimeError(f"Definition mismatch in {marker}")
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1")
    for name in (
        "layers.py",
        "check_minors.py",
        "verify_conjecture_result.py",
        "check_structure.py",
        "direction_table.py",
    ):
        subprocess.run(
            [sys.executable, "-I", "-B", name], cwd=root, env=env, check=True
        )
    print("All finite checks passed. Lean replay is documented separately.")


if __name__ == "__main__":
    main()
