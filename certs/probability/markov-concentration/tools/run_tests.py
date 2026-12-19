"""Run every test module in a single isolated interpreter."""

from pathlib import Path
import resource
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from markovcert import native


def main():
    print("ISA paths", *native.available(), flush=True)
    tests = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    result = unittest.TextTestRunner(verbosity=1).run(tests)
    print("peak_rss_kib", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, file=sys.stderr)
    if not result.wasSuccessful() or not result.testsRun or result.skipped:
        raise SystemExit(1)
    print(f"Passed {result.testsRun} tests with no skips")


if __name__ == "__main__":
    main()
