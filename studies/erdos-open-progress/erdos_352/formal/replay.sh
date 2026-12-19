#!/usr/bin/env bash
# Run after 'lake build' inside the pinned checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${HUMANFIA_DIR:-$here/../upstream/erdos/erdos_352-lean4.35.0-rc3}"
temp=$(mktemp -d "$here/replay.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
prefix=$(lean --print-prefix)
lake env lean --root="$here" -o "$temp/Literal352.olean" "$here/Literal352.lean" | tee "$here/literal.log"
for theorem in EuclideanGeometry.triangleArea_eq_det Erdos352.measurePreserving_planeEquiv EuclideanGeometry.volume_le_of_forall_abs_triangleArea_ne EuclideanGeometry.exists_triangle_of_volume_ge literal352; do
  grep -F "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$here/literal.log" >/dev/null
done
echo 'Five axiom checks passed.'
export LEAN_NUM_THREADS=4
export LEAN_PATH="$temp${LEAN_PATH:+:$LEAN_PATH}"
lake env "$prefix/bin/leanchecker" -v Erdos352 Literal352 | tee "$here/replay.log"
{ find Erdos352 -name '*.lean' | sed 's/\.lean$//;s|/|.|g'; printf '%s\n' Erdos352 Literal352; } | LC_ALL=C sort > "$temp/expected"
sed -n 's/^replaying //p' "$here/replay.log" | LC_ALL=C sort > "$temp/replayed"
diff -u "$temp/expected" "$temp/replayed"
echo "Verified coverage of $(wc -l < "$temp/replayed") modules." | tee -a "$here/replay.log"
