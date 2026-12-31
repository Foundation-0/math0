"""Materialize only missing reference files, pin-checking every byte."""

import csv
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REF = ROOT / "reference"
SHA = "cbf70f6ba1dd743c929f838cf1482f83407ee170"


def check(info, data):
    if hashlib.sha256(data).hexdigest() != info:
        raise ValueError("unexpected reference digest")


def fetch(include_seeds):
    pins = {}
    for s in (REF / "PINNED").read_text().splitlines():
        digest, name = s.split()
        dest = REF / name
        if dest.is_file():
            check(digest, dest.read_bytes())
        elif name.startswith("qc/") or include_seeds:
            pins[name] = digest
    if any(p.startswith("qc/") for p in pins):
        with tempfile.TemporaryDirectory() as repo:

            def git(*args):
                return subprocess.check_output(
                    ["git", "-C", repo, "-c", "pack.threads=1", *args]
                )

            git("init", "-q")
            git("fetch", "-q", "--depth=1", "https://github.com/meamy/feynman.git", SHA)
            for name, digest in pins.items():
                if name.startswith("qc/"):
                    data = git("show", SHA + ":benchmarks/" + name)
                    check(digest, data)
                    (REF / name).parent.mkdir(exist_ok=True)
                    (REF / name).write_bytes(data)
    if include_seeds:
        with (ROOT / "prior/files.tsv").open() as f:
            for row in csv.DictReader(f, delimiter="\t"):
                name = "tfp/" + row["name"] + ".qasm"
                if name in pins and row["source"] == "TfP":
                    data = subprocess.check_output(
                        [
                            "curl",
                            "-fsSL",
                            "--retry",
                            "2",
                            "--max-time",
                            "60",
                            row["url"],
                        ]
                    )
                    check(pins[name], data)
                    (REF / name).parent.mkdir(exist_ok=True)
                    (REF / name).write_bytes(data)
    for name, digest in pins.items():
        check(digest, (REF / name).read_bytes())
    print("Pinned sources ready", SHA)


if __name__ == "__main__":
    fetch("--seeds" in sys.argv[1:])
