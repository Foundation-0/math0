"""Isolated entry point for the reference generator, verifier and unit tests."""

import argparse
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from galois.certificate import LIMIT, Verifier, generate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["generate", "check", "test"])
    parser.add_argument("file", nargs="?", type=Path)
    args = parser.parse_args()
    if args.file is not None and args.command != "check":
        parser.error("only check takes an optional path")
    if args.command == "generate":
        sys.stdout.buffer.write(generate())
    elif args.command == "check":
        with (args.file or ROOT/"data"/"proof.txt").open("rb") as src:
            data = src.read(LIMIT+1)
        try:
            Verifier().check(data)
        except ValueError as err:
            print("REJECT", err, file=sys.stderr)
            return 1
        print("OK")
    else:
        suite = unittest.defaultTestLoader.discover(str(ROOT/"tests"))
        result = unittest.TestResult()
        suite.run(result)
        for case, trace in result.errors + result.failures:
            print(case, trace, file=sys.stderr)
        if not result.testsRun or not result.wasSuccessful() or result.skipped:
            return 1
        print(f"OK {result.testsRun} tests, 0 skipped")
    return 0


if __name__ == "__main__":
    sys.exit(main())
