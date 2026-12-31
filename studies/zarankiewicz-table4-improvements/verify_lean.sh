#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
# A transient user scope covers Lake, the compiler and the full fresh replay.
exec systemd-run --user --scope --quiet -p MemoryMax=480M -p MemorySwapMax=0 -- bash -euo pipefail -c '
group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
test "$(cat "$group/memory.max")" = 503316480
test "$(cat "$group/memory.swap.max")" = 0
printf "MemoryMax bytes %s\n" "$(cat "$group/memory.max")"
lean --version
test "$(lean --version | cut -d, -f1)" = "Lean (version 4.37.1"
lake build --wfail
printf "Peak through build in bytes %s\n" "$(cat "$group/memory.peak")"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
"$HOME/.local/bin/leanchecker" --fresh -v Blitz
echo "leanchecker RC=0"
printf "Scope peak in bytes %s\n" "$(cat "$group/memory.peak")"
cat "$group/memory.events"
'
