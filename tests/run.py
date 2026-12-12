"""Run all tests with deterministic output for the three interpreter modes."""

from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import corrupt
import mutate


def main():
    tests = unittest.defaultTestLoader.discover(str(HERE))
    result = unittest.TestResult()
    tests.run(result)
    if not result.wasSuccessful() or result.skipped or result.testsRun == 0:
        for case, detail in result.failures + result.errors + result.skipped:
            print(case, detail, file=sys.stderr)
        raise SystemExit("unit test failure or skip")
    print(f"unit tests passed {result.testsRun}/{result.testsRun}")
    mutate.main()
    corrupt.main()


if __name__ == "__main__":
    main()
