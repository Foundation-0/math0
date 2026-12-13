"""Generate or verify the public collection. No external Python packages required."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from src import records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--generate", action="store_true", help="emit the collection to stdout")
    mode.add_argument("--record", type=Path, help="verify a single JSON certificate")
    mode.add_argument("--collection", type=Path, help="verify a complete JSON Lines collection")
    parser.add_argument("--native", action="store_true", help="also check rational SDP pairs in C")
    args = parser.parse_args()
    if args.generate:
        if args.native:
            parser.error("--native applies only to verification")
        sys.stdout.buffer.write(records.generate())
        return
    try:
        if args.record:
            with args.record.open("rb") as stream:
                corpus = [records.read_one(stream.read(records.LIMIT + 1))]
        else:
            corpus = records.read_all(args.collection or records.CORPUS)
        counts = {kind: sum(r["kind"] == kind for r in corpus) for kind in records.VERIFIERS}
        print(f"Verified {len(corpus)} certificates ({counts['sdp']} SDP, "
              f"{counts['graph']} graph, {counts['sos']} SOS)")
        if args.native:
            from src.crosscheck import verify
            print(f"C11 verified {verify(corpus)} rational pairs")
    except (ValueError, OSError) as exc:
        parser.exit(1, f"verification failed ({exc})\n")


if __name__ == "__main__":
    main()
