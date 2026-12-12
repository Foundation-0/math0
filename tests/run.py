"""Standard-library test discovery with a reproducible success report."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    result = unittest.TestResult()
    suite.run(result)
    if (not result.wasSuccessful() or result.skipped or result.expectedFailures
            or result.testsRun < 24):
        for test, details in result.errors + result.failures + result.skipped:
            print(test, details, file=sys.stderr)
        sys.exit("unit test gate failed")
    print(f"passed {result.testsRun} unit tests")
