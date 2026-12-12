"""Offline command line. Input always comes from standard input."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hyperbolic_cert.records import check, parse, records, verify_catalog


def lines(stream):
    while line := stream.readline(4097):
        if len(line) > 4096:
            while line and not line.endswith(b"\n"):
                line = stream.readline(4097)
            yield b""
        else:
            yield line


def main(options):
    if options == ["--generate"]:
        sys.stdout.buffer.writelines(records())
        return 0
    source = lines(sys.stdin.buffer)
    if options == ["--batch"]:
        seen = failed = False
        for line in source:
            seen = True
            try:
                check(*parse(line))
            except ValueError:
                print(0)
                failed = True
            else:
                print(1)
        return int(failed or not seen)
    if options not in ([], ["--catalog"]):
        print("usage: run.py [--generate|--batch|--catalog]", file=sys.stderr)
        return 2
    try:
        sys.stdout.write(verify_catalog(source))
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
