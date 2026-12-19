"""Check a complete corpus, or reproduce and validate the distributed file."""

import argparse
import io
import sys
from pathlib import Path
from tempfile import NamedTemporaryFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from src.certificates import DATA, check_file, encode, read, records


def regenerate():
    data = b"".join(map(encode, records()))
    list(read(io.BytesIO(data)))
    with NamedTemporaryFile(dir=DATA.parent, delete=False) as out:
        out.write(data)
    path = Path(out.name)
    try:
        path.chmod(0o644)
        path.replace(DATA)
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--write", action="store_true", help="regenerate the bundled file")
    action.add_argument("--file", type=Path, default=DATA, help="check another corpus")
    args = parser.parse_args()
    try:
        if args.write:
            regenerate()
        counts = check_file(args.file)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"Rejected {exc}\n")
    print(f"Verified {sum(counts.values())} records", dict(counts))


if __name__ == "__main__":
    main()
