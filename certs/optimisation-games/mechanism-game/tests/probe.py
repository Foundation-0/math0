"""Batch negative inputs in one isolated Python interpreter."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from verify import verify

for path in sorted(Path(sys.argv[2]).glob("*.cert")):
    with path.open("rb") as source:
        try:
            verify(source)
        except ValueError:
            continue
    print(path.name)
    break
