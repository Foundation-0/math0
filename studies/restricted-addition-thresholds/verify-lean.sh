#!/usr/bin/env bash
# Run from a CPU with a user systemd manager and cgroup v2.
set -euo pipefail
cd "$(dirname "$0")/lean"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
export MIMALLOC_PURGE_DELAY=0 TMPDIR="$PWD"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
run_limited() {
  systemd-run --user --scope --quiet -p MemoryMax=470M -p MemorySwapMax=0 \
    bash -c '
    group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
    limit=$(cat "$group/memory.max")
    [[ "$limit" = 492830720 ]] || exit 2
    "$@"
    rc=$?
    echo "RC=$rc cgroup_peak_bytes=$(cat "$group/memory.peak") cgroup_max_bytes=$limit"
    cat "$group/memory.events"
    exit "$rc"
    ' _ "$@"
}
lean --version
sha256sum Threshold.lean
echo 'lake build --wfail'
run_limited lake build --wfail
export LEAN_PATH="$PWD/.lake/build/lib/lean"
echo '$HOME/.local/bin/leanchecker --fresh -v Threshold'
run_limited "$HOME/.local/bin/leanchecker" --fresh -v Threshold
