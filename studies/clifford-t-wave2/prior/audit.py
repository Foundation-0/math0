"""Replay file-based resource charges. This script does not check equivalence."""

import argparse
import csv
import io
import re
import subprocess
import tempfile
import zipfile
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent


def charge(data, qasm):
    clocks = defaultdict(int)
    count = 0
    width = None
    for raw in data.decode().splitlines():
        line = raw.partition("#")[0].partition("//")[0].strip()
        if not line:
            continue
        op, *args = line.split()
        if op == ".v":
            width = len(args)
        if op.startswith(".") or op in ("BEGIN", "END", "OPENQASM", "include"):
            continue
        if op.startswith(("qreg", "qubit[")):
            width = int(re.search(r"\[(\d+)\]", line)[1])
            continue
        if qasm:
            if line.count(";") != 1:
                raise ValueError(line)
            args = re.findall(r"\[(\d+)\]", line)
        if op.startswith("rz("):
            units = 4 * Fraction(re.fullmatch(r"rz\(([-.0-9]+)\*pi\)", op)[1])
            if units.denominator != 1:
                raise ValueError(op)
            op = "t" if units % 2 else "s"
        if (
            op not in ("tof", "Tof", "Z", "cx", "cz", "cnot")
            and len(args) != 1
            or op
            not in (
                "tof",
                "P",
                "P*",
                "H",
                "X",
                "Z",
                "T",
                "T*",
                "S",
                "S*",
                "Tof",
                "cnot",
                "t",
                "tdg",
                "h",
                "s",
                "sdg",
                "z",
                "x",
                "cx",
                "cz",
            )
            or len(args) not in (1, 2)
        ):
            raise ValueError(line)
        cost = int(op in ("t", "tdg", "T", "T*"))
        depth = max(clocks[a] for a in args) + cost
        count += cost
        for a in args:
            clocks[a] = depth
    if not width:
        raise ValueError("missing width")
    return width, count, max(clocks.values(), default=0)


def feynopt(exe, name):
    source = (HERE.parent / "reference" / "qc" / (name + ".qc")).read_text()
    wires = re.search(r"^\.v (.*)$", source, re.M)[1]
    body = source.split("BEGIN", 1)[1].split("END")[0]
    with tempfile.TemporaryDirectory() as tmp:
        circuit = Path(tmp) / (name + ".qc")
        circuit.write_text(
            "".join(f".{k} {wires}\n" for k in "vio") + "BEGIN\n" + body + "END\n"
        )
        return subprocess.check_output(
            [exe, "-toCliffordT", "-O2", str(circuit)], timeout=120
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--feynopt", help="optional path to Feynman 0.1.0 feynopt executable"
    )
    parser.add_argument("--name", help="restrict to one circuit")
    args = parser.parse_args()
    total = 0
    tpar = None
    with (HERE / "files.tsv").open() as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            name = row["name"]
            if args.name and args.name != name:
                continue
            if row["source"] == "Feynopt":
                if not args.feynopt:
                    continue
                data = feynopt(args.feynopt, name)
                data = data[data.index(b".v ") :]
            elif row["source"] == "Tpar":
                if tpar is None:
                    archive = subprocess.check_output(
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
                    if (
                        sha256(archive).hexdigest()
                        != "c87053a18eb6627ee127575939765a775752941baec7a776ec4d7313fe092e81"
                    ):
                        raise ValueError("T-par archive changed")
                    tpar = zipfile.ZipFile(io.BytesIO(archive))
                data = tpar.read("opt/" + name + ".qc.opt")
            else:
                data = subprocess.check_output(
                    ["curl", "-fsSL", "--retry", "2", "--max-time", "60", row["url"]]
                )
            if sha256(data).hexdigest() != row["sha256"]:
                raise ValueError(f"changed file {row['url']}")
            if charge(data, row["source"] in ("TfP", "qopt")) != tuple(
                int(row[k]) for k in ("width", "T", "D")
            ):
                raise ValueError(f"charge mismatch {name}")
            total += 1
    if total == 0:
        raise ValueError("no matching files")
    print(f"{total} external resource counts checked")


if __name__ == "__main__":
    main()
