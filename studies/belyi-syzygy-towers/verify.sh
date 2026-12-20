#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
export LEAN_PATH="$work:$(lean --print-libdir)"
modules=(BelyiTowers Balance Composition Divisibility Rigidity PrimeBands PowerFamily Witnesses)
lean --version | tee "$work/version"
grep -q 'version 4\.36\.0,' "$work/version"
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b' ./*.lean; then
  exit 1
fi
test "$(find . -maxdepth 1 -name '*.lean' | wc -l)" -eq "${#modules[@]}"
for m in "${modules[@]}"; do
  lean -DwarningAsError=true -o "$work/$m.olean" "$m.lean" | tee "$work/$m.log"
  awk '/^(private )?theorem /{print ($1=="private" ? $3 : $2)}' "$m.lean" > "$work/expected"
  awk -F"'" '
    /does not depend on any axioms$/ {sub(/^.*BelyiTowers\./, "", $2); print $2}
    /depends on axioms/ {
      sub(/^.*BelyiTowers\./, "", $2)
      if ($3 !~ /^ depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/) exit 1
      print $2
    }
  ' "$work/$m.log" > "$work/actual"
  diff -u "$work/expected" "$work/actual"
  leanchecker -v "$m"
done
printf '%s\n' "${modules[@]}" | xargs -P "${JOBS:-3}" -n 1 leanchecker --fresh -v
echo "All modules replayed."
python3 -I -B oracle.py > "$work/regular"
python3 -I -O -B oracle.py > "$work/optimised"
python3 -I -B -W error oracle.py > "$work/strict"
cmp "$work/regular" "$work/optimised"
cmp "$work/regular" "$work/strict"
cat "$work/regular"
echo "Three identical oracle runs."
