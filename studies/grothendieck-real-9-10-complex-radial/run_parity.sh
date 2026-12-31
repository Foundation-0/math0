#!/bin/sh
set -eu
cd "$(dirname "$0")"
OUT_DIR="${1:-.}"
run_check() {
    name=$1
    shift
    python3 "$@" verify_complex_grothendieck.py > "$OUT_DIR/r4_$name.txt" 2> "$OUT_DIR/r4_$name.err" || {
        cat "$OUT_DIR/r4_$name.err" >&2
        exit 1
    }
    test ! -s "$OUT_DIR/r4_$name.err"
    rm "$OUT_DIR/r4_$name.err"
}
run_check plain -I -B
run_check optimized -I -O -B
run_check warnings -I -B -W error
cd "$OUT_DIR"
cmp r4_plain.txt r4_optimized.txt
cmp r4_plain.txt r4_warnings.txt
sha256sum r4_plain.txt r4_optimized.txt r4_warnings.txt
