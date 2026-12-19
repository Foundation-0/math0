#!/usr/bin/env bash
# Run in the environment of the pinned arithmetic library.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?Set up the arithmetic library first}"
for name in Erdos364 Erdos885 Sharpness
do
    lean -DwarningAsError=true -o "$work/$name.olean" "$name.lean" | tee "$work/$name.log"
    expected=$(grep -c '^#print axioms ' "$name.lean")
    seen=$(grep -Fc "depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/$name.log")
    test "$seen" = "$expected"
    leanchecker -v "$name"
    leanchecker --fresh -v "$name"
done
python3 -I -B oracle.py
python3 -I -O -B oracle.py
python3 -I -B -W error oracle.py
