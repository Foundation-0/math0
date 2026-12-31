"""Create the shared theory module for local use, or a single-file Lean candidate."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
text = (root/'sources/Solution.lean').read_text()
lines = text.splitlines(keepends=True)
# Remove unused binary table readers. Keep all text packet validation and author credits.
common = ('/- Apache-2.0. Modified 2026-12-23. Removed unused table decoders,\n'
          'retained ajp88’s theory and certificate, added a four-detector certificate,\n'
          'and changed the two final bounds. See the earlier notices below. -/\n'
          + ''.join(lines[:255]+lines[889:916]+lines[918:920]+lines[966:1043]))
if sys.argv[1:] == ['--common']:
    print(common, end='')
else:
    print(common + (root/'FourDetectors.lean').read_text().removeprefix('import Common\n'), end='')
