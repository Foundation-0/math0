#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OMP_THREAD_LIMIT=4
ulimit -v 3500000
python3 -I -B tests/test.py
python3 -I -O -B tests/test.py
python3 -I -B -W error tests/test.py
