"""Local entry point. Isolated Python does not add the script directory."""

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from stepanov import bench, codec
from stepanov.algebra import check


def generate(directory, compare):
    directory.mkdir(exist_ok=True, parents=True)
    records = {}
    for name, record in bench.examples():
        check(name not in records, "duplicate certificate name")
        raw = codec.encode(record)
        records[name] = codec.verify(raw)
        path = directory / (name + ".json")
        if compare:
            check(path.read_bytes() == raw, f"stale certificate {name}")
        else:
            path.write_bytes(raw)
    check(set(records) == {p.stem for p in directory.glob("*.json")}, "unexpected certificate")
    report = bench.audit(records)
    if compare:
        check((ROOT / "AUDIT.md").read_bytes() == report, "stale ledger")
    elif directory.resolve() == (ROOT / "certificates").resolve():
        (ROOT / "AUDIT.md").write_bytes(report)
    else:
        (directory / "AUDIT.md").write_bytes(report)
    print(f"{len(records)} reproducible certificates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="task", required=True)
    gen = sub.add_parser("generate", help="construct the benchmark and write its sharpness ledger")
    gen.add_argument("--out", type=Path, default=ROOT / "certificates")
    sub.add_parser("replay", help="regenerate in memory and compare every byte")
    verify = sub.add_parser("verify", help="check one or more JSON certificates")
    verify.add_argument("files", nargs="+", type=Path)
    opts = parser.parse_args()
    if opts.task == "verify":
        for path in opts.files:
            codec.read(path)
            print(f"verified {path.name}")
    else:
        generate(getattr(opts, "out", ROOT / "certificates"), opts.task == "replay")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"reject: {exc}")
