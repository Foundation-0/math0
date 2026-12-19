"""Local entry point for isolated Python interpreters."""

import argparse
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from diophantine import abc, records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True, dest="action")
    commands.add_parser("verify").add_argument("files", nargs="+", type=Path)
    commands.add_parser("generate").add_argument("--out", required=True, type=Path)
    commands.add_parser("replay")
    triple = commands.add_parser("abc", help="certify a+b and write the record to stdout")
    triple.add_argument("a", type=int)
    triple.add_argument("b", type=int)
    args = parser.parse_args()

    if args.action == "verify":
        status = 0
        for path in args.files:
            try:
                records.verify(records.read_record(path))
            except (OSError, ValueError):
                print("rejected")
                status = 1
            else:
                print("verified")
        return status

    if args.action == "abc":
        try:
            data = records.encode("abc", abc.certify(args.a, args.b))
        except ValueError as error:
            parser.error(str(error))
        sys.stdout.buffer.write(data)
        return 0

    if args.action == "generate":
        files = records.corpus()
        args.out.mkdir(parents=True, exist_ok=True)
        for name, data in files.items():
            (args.out / name).write_bytes(data)
    else:
        files = records.replay(ROOT / "certs")
    for name, data in files.items():
        print(sha256(data).hexdigest(), name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
