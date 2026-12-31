#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
exec 9>>"${LEAN_BUILD_LOCK:-.build/replay.lock}"
flock 9
./prepare.sh runtime
export MODULE_DIR=single
mkdir -p receipts
./check_arithmetic.sh 2>&1 | tee receipts/arithmetic.log
for stage in spec reference single fresh export check; do
    ./replay.sh "$stage" 2>&1 | tee "receipts/$stage.log"
done
