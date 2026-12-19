#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export ELAN_TOOLCHAIN
read -r ELAN_TOOLCHAIN < lean-toolchain
stage=$(timeout -k 5 10 mktemp -d .kernel.XXXXXXXX)
cleanup() {
  for artifact in "$stage"/*.lean "$stage"/*.olean; do
    if [[ -f $artifact ]]; then timeout -k 5 10 unlink "$artifact"; fi
  done
  timeout -k 5 10 rmdir "$stage"
}
trap cleanup EXIT
trap 'exit 130' INT TERM HUP
export LEAN_PATH=.
case "${1:-current}" in
  current)
    mods=(Ceiling Tail Scalar Projection Verify)
    for mod in "${mods[@]}"; do
      timeout -k 5 10 cp -- "$mod.lean" "$stage/"
    done ;;
  --legacy)
    mods=(Projection ChainRanks TailCheck Verify)
    timeout -k 5 10 cp -- Projection.lean baseline/pairs/ChainRanks.lean baseline/hull/TailCheck.lean "$stage/"
    printf '%s\n' prelude 'import Projection' 'import ChainRanks' 'import TailCheck' > "$stage/Verify.lean" ;;
  *) exit 2 ;;
esac
(
  cd -- "$stage"
  timeout -k 5 20 lean --version
  for mod in "${mods[@]}"; do
    timeout -k 5 180 lean -o "$mod.olean" "$mod.lean"
  done
  timeout -k 5 600 leanchecker --fresh --verbose Verify
  echo "leanchecker --fresh RC=0"
)
