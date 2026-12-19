#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for f in legendre direct; do
    python3 -I -B "$f.py" > "$f.log"
    python3 -I -O -B "$f.py" | cmp - "$f.log"
    python3 -I -B -W error "$f.py" | cmp - "$f.log"
done
cmp direct.log legendre.log
cat direct.log
