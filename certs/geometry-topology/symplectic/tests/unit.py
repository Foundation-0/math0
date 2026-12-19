"""Deterministic unittest receipt, with no skipped cases."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
result = unittest.TestResult()
suite.run(result)
if not result.wasSuccessful() or result.skipped or result.expectedFailures or not result.testsRun:
    for item in result.errors + result.failures + result.skipped + result.expectedFailures:
        print(*item, file=sys.stderr)
    sys.exit(1)
print(f"unit={result.testsRun} skips=0")
