#!/bin/sh
set -eu
tmp=$(mktemp -d ./parity.XXXXXX)
trap 'rm -f "$tmp/plain" "$tmp/opt" "$tmp/warn"; rmdir "$tmp"' EXIT
python3 -I -B run_r4_all.py > "$tmp/plain" &
p=$!
python3 -I -O -B run_r4_all.py > "$tmp/opt" &
q=$!
python3 -I -B -W error run_r4_all.py > "$tmp/warn" &
r=$!
code=0
wait "$p" || code=1
wait "$q" || code=1
wait "$r" || code=1
[ "$code" = 0 ]
cmp "$tmp/plain" "$tmp/opt"
cmp "$tmp/plain" "$tmp/warn"
if test -f R4.txt; then cmp R4.txt "$tmp/plain"; fi
cat "$tmp/plain"
sha256sum "$tmp/plain" "$tmp/opt" "$tmp/warn" >&2
