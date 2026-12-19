"""Run the complete offline suite under the interpreter's current flags."""

from pathlib import Path
import resource
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.discover(str(HERE))
    result = unittest.TextTestRunner(verbosity=1).run(suite)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"Peak RSS {peak} KiB", file=sys.stderr)
    sys.exit(0 if result.wasSuccessful() else 1)
