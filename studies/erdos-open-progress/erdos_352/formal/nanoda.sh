#!/usr/bin/env bash
# Export the transitive declaration dependencies of literal352 and check in Rust.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${HUMANFIA_DIR:-$here/../upstream/erdos/erdos_352-lean4.35.0-rc3}"
temp=$(mktemp -d "$here/independent.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
prefix=$(lean --print-prefix)
lake env lean --root="$here" -o "$temp/Literal352.olean" "$here/Literal352.lean"
export LEAN_PATH="$temp${LEAN_PATH:+:$LEAN_PATH}"
lake env "$prefix/bin/leanexport" Literal352 -- literal352 |
  "$prefix/bin/nanoda_bin" "$here/nanoda.json" | tee "$here/nanoda.log"
grep -F 'literal352' "$here/nanoda.log" >/dev/null
