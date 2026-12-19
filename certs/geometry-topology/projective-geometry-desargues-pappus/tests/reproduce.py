"""Check all input digests and reproduce the exact files in a fresh directory."""

import hashlib
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
GENERATORS = ("generate.py", "generate_conics.py", "generate_obstructions.py")


def inventory(root):
    paths = sorted((root / "data").glob("*.jsonl"))
    if len(paths) != 7:
        raise ValueError("expected seven certificate files")
    return {p.name: p.read_bytes() for p in paths}


def main():
    original = inventory(ROOT)
    hashes = "".join(f"{hashlib.sha256(blob).hexdigest()}  data/{name}\n"
                     for name, blob in original.items())
    if (ROOT / "SHA256SUMS").read_bytes() != hashes.encode("ascii"):
        raise ValueError("SHA256SUMS mismatch")

    flags = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if "error" in sys.warnoptions:
        flags.extend(["-W", "error"])
    with TemporaryDirectory() as folder:
        temp = Path(folder)
        (temp / "data").mkdir()
        for name in GENERATORS:
            shutil.copyfile(ROOT / name, temp / name)
            subprocess.run([*flags, name], cwd=temp, check=True)
        if inventory(temp) != original:
            raise ValueError("regeneration differs from shipped data")
    count = sum(blob.count(b"\n") for blob in original.values())
    print(f"SHA-256 and regeneration PASS files={len(original)} rows={count}")


if __name__ == "__main__":
    main()
