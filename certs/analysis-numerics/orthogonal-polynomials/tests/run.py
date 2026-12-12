"""Run unit, mutation and record challenges in the caller's interpreter mode."""

import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]
import corruptions
import mutations


def main():
    suite = unittest.defaultTestLoader.discover(str(HERE))
    if not unittest.TextTestRunner(verbosity=1).run(suite).wasSuccessful():
        raise SystemExit(1)
    mutations.main()
    corruptions.main()


if __name__ == "__main__":
    main()
