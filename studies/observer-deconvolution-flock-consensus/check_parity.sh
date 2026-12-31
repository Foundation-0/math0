#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1
py=${PYTHON:-python3}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
verify_modes() {
    local script=$1 prefix=$2
    "$py" -I -B "$script" > "$work/normal"
    "$py" -I -B -O "$script" > "$work/optimized"
    "$py" -I -B -W error "$script" > "$work/warnings"
    cmp "$work/normal" "$work/optimized"
    cmp "$work/normal" "$work/warnings"
    if [[ "${RECORD:-0}" == "1" ]]; then
        cp "$work/normal" "$prefix.txt"
    fi
    cmp "$work/normal" "$prefix.txt"
    printf '%s\n' "$script"
    (cd "$work" && sha256sum normal optimized warnings)
}
"$py" -V
verify_modes verify_observer_flock_exact.py R4
if [[ "${1:-}" == "--numerical" ]]; then
    verify_modes audit_graph.py evidence/graph_audit
    verify_modes audit_stream.py evidence/stream_audit
fi
