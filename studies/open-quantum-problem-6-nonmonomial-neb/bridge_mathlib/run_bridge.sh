#!/usr/bin/env bash
# Supplementary check (Mathlib): run_bridge.sh PACKAGES_DIR LEAN_BIN
#   PACKAGES_DIR : a built `.lake/packages` directory containing mathlib (only read)
#   LEAN_BIN     : the `lean` executable matching that Mathlib build
# Compiles the pure-Init sources with that toolchain into a temporary directory, then the bridge.
set -eu; H="$(cd "$(dirname "$0")" && pwd)"; P="$1"; L="$2"; O="$(mktemp -d)"; trap 'rm -rf "$O"' EXIT
mkdir -p "$O/OQP6"; c(){ LEAN_PATH="$O" "$L" -M 4000 -R "$H/../lean" -o "$O/OQP6/$1.olean" "$H/../lean/OQP6/$1.lean" > "$O/$1.log" 2>&1 || { grep -A5 error "$O/$1.log"; echo "FAIL $1"; exit 1; }; }
cd "$H/../lean"; c Sum; c Defs; c Matrix
c Abstract & a=$!; c Group900 & b=$!; c CompRing & d=$!; wait $a; wait $b; wait $d
c ShiftMultiply & a=$!; c NoSubgroup & b=$!; c Clifford & d=$!; c Model & e=$!; wait $a; wait $b; wait $d; wait $e
c Data; c Counterexample
LP="$O"; for d in "$P"/*/; do [ -d "$d.lake/build/lib/lean" ] && LP="$LP:$d.lake/build/lib/lean"; done
cd "$H"; for m in Upstream Bridge; do LEAN_PATH="$LP" "$L" -M 6000 -R "$H" -o "$O/$m.olean" "$m.lean"; echo "$m RC=0"; done
