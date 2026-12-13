"""Isolated-mode entry point for generating and checking certificates."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from modular_certs import generate, verify
from modular_certs.certificate import SIZE_LIMIT


def main(args: list[str]) -> int:
    if len(args) > 1 or args == ["--help"]:
        print("usage: verify.py [--generate|file|-]", file=sys.stderr)
        return 0 if args == ["--help"] else 2
    try:
        if args == ["--generate"]:
            sys.stdout.buffer.write(generate())
            return 0
        if args == ["-"]:
            data = sys.stdin.buffer.read(SIZE_LIMIT + 1)
        else:
            path = Path(args[0]) if args else ROOT / "certs" / "modular.txt"
            with path.open("rb") as source:
                data = source.read(SIZE_LIMIT + 1)
        print(f"verified {verify(data)} records")
        return 0
    except (ArithmeticError, ValueError) as error:
        print(f"verification failed: {error}", file=sys.stderr)
        return 1
    except OSError as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
