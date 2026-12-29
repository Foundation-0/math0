#!/bin/sh
# Run from the study directory. Requires Python 3 and the pinned Lean toolchain.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
mkdir -p .replay_out
python3 -I -B verify_sr13_c4.py > .replay_out/mode1.out
python3 -I -O -B verify_sr13_c4.py > .replay_out/mode2.out
python3 -I -B -W error verify_sr13_c4.py > .replay_out/mode3.out
cmp .replay_out/mode1.out .replay_out/mode2.out
cmp .replay_out/mode1.out .replay_out/mode3.out
sha256sum .replay_out/mode1.out .replay_out/mode2.out .replay_out/mode3.out
rm -rf .replay_out
cd lean
lake build
lake env lean Audit.lean
