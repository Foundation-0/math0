"""Run from a checkout, including under the isolated interpreter."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from matroid_certs.cli import main

if __name__ == "__main__":
    sys.exit(main())
