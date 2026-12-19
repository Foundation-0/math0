#!/usr/bin/env bash
# Rebuild every math0 result and re-run every audit.
# Requires elan (https://github.com/leanprover/elan).
# Usage: scripts/verify.sh [--clean] [--expect N] [--shard K/N | --roots-only]
#   --clean       delete lean/.lake/build first, so every math0 module is elaborated and checked by the
#                 kernel in this run instead of being replayed from an earlier build
#   --expect N    fail unless exactly N distinct statement checks ran (one per catalog result)
#   --shard K/N   build only shard K of N (see scripts/lean_shards.py) and stop: no root build, no
#                 count. CI builds the N shards on separate runners at once.
#   --roots-only  skip the module batches and run only the final `lake build` and the checks after it.
#                 CI uses this once the shards' build outputs of the same run are in lean/.lake: the
#                 root build replays every module's messages, so --expect still counts every check,
#                 and anything no shard built is built here.
# MATH0_BATCH (default 2) is how many math0 modules are built at once: the heaviest proof files need
# up to 8 GB of memory each.
set -euo pipefail
clean=0
expect=""
shard=""
roots_only=0
while [ $# -gt 0 ]; do
  case "$1" in
    --clean) clean=1; shift ;;
    --expect) expect="$2"; shift 2 ;;
    --shard) shard="$2"; shift 2 ;;
    --roots-only) roots_only=1; shift ;;
    *) echo "usage: $0 [--clean] [--expect N] [--shard K/N | --roots-only]" >&2; exit 2 ;;
  esac
done
batch="${MATH0_BATCH:-2}"
cd "$(dirname "$0")/../lean"
lake exe cache get
if [ "$clean" = 1 ]; then rm -rf .lake/build; fi
log="$(mktemp)"
# The audit, then every frozen statement, then every result, a few modules at a time.
if [ -n "$shard" ]; then
  mapfile -t mods < <(python3 ../scripts/lean_shards.py "${shard%/*}" "${shard#*/}")
  if [ "${#mods[@]}" -lt 2 ]; then echo "error: no modules for shard $shard" >&2; exit 1; fi
elif [ "$roots_only" = 1 ]; then
  mods=()
else
  mapfile -t mods < <(echo Math0.Audit; sed -n 's/^import //p' Math0/Statements.lean;
                      sed -n 's/^import //p' Math0.lean | grep -v -x -e Math0.Audit -e Math0.Statements)
fi
for ((i = 0; i < ${#mods[@]}; i += batch)); do
  lake build "${mods[@]:i:batch}" 2>&1 | tee -a "$log"
done
if [ -n "$shard" ]; then
  checks=$(grep -o "math0 statement check: .*" "$log" | sort -u | wc -l)
  echo "OK: shard $shard built ${#mods[@]} modules; ${checks} statement checks passed here."
  exit 0
fi
lake build 2>&1 | tee -a "$log"   # the root modules, which only import what is already built
# The upstream statement source must be the pristine pinned checkout.
for pkg in formal_conjectures mathlib; do
  if [ -n "$(git -C ".lake/packages/$pkg" status --porcelain)" ]; then
    echo "error: .lake/packages/$pkg has local modifications" >&2
    exit 1
  fi
done
# A module built in an earlier batch is replayed by later ones, so count distinct checks.
checks=$(grep -o "math0 statement check: .*" "$log" | sort -u | wc -l)
if [ -n "$expect" ] && [ "$checks" != "$expect" ]; then
  echo "error: expected $expect statement checks, found $checks" >&2
  exit 1
fi
echo "OK: build succeeded; ${checks} statement checks passed (only propext, Classical.choice, Quot.sound allowed)."
