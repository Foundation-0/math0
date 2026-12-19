#!/usr/bin/env bash
set -euo pipefail

STUDY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$STUDY_DIR"

export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE="1"

echo "==> [1/3] 3-mode isolated parity: python/verify_all.py"
out1="$(python3 -I -B python/verify_all.py)"
out2="$(python3 -I -O -B python/verify_all.py)"
out3="$(python3 -I -B -W error python/verify_all.py)"
if [ "$out1" != "$out2" ] || [ "$out1" != "$out3" ]; then
  echo "ERROR: verify_all.py output differs across Python modes" >&2
  exit 1
fi
printf '%s\n' "$out1"

echo "==> [2/3] 3-mode isolated parity: tests/test_mutations.py"
m1="$(python3 -I -B tests/test_mutations.py)"
m2="$(python3 -I -O -B tests/test_mutations.py)"
m3="$(python3 -I -B -W error tests/test_mutations.py)"
if [ "$m1" != "$m2" ] || [ "$m1" != "$m3" ]; then
  echo "ERROR: test_mutations.py output differs across Python modes" >&2
  exit 1
fi
printf '%s\n' "$m1"

echo "==> [3/3] Local SHA256SUMS"
sha256sum -c SHA256SUMS

echo "ALL CHECKS PASSED"
