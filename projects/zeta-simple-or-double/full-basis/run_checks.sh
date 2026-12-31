#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
if ! test -f sources/Common.lean; then
  curl -fsSL --retry 3 https://raw.githubusercontent.com/josusanmartin/riemann/c3d190257c51cb16e7b659b94cea0a9706a1e967/submissions/ajp88-rh-simple-or-double-second-order/proof/Solution.lean -o "$d/upstream.lean"
  python3 -I -B assemble.py --common "$d/upstream.lean" > "$d/Common.lean"
  mv "$d/Common.lean" sources/Common.lean
fi
for mode in '-I -B' '-I -O -B' '-I -B -W error'; do
  echo "python3 $mode"
  python3 $mode decode.py live/decoded >"$d/packet"
  python3 $mode search_marked_record.py >"$d/results"
  python3 $mode make_weights.py
  python3 $mode assemble.py
  python3 $mode validate.py --inputs
  sha256sum "$d/packet" "$d/results" marked_search_table.json Weights.lean Solution.lean candidate.json >"$d/sums"
  if test -f "$d/expected"; then cmp "$d/sums" "$d/expected"; else cp "$d/sums" "$d/expected"; fi
  tail -4 "$d/sums"
done
sha256sum -c source.sha256
