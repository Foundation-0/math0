#!/bin/sh
set -eu
cd "$(dirname "$0")"
for program in exact check smooth smooth_check
do
    for flags in "-I -B" "-I -O -B" "-I -B -W error"
    do
        python3 $flags "$program.py" | cmp - "$program.log"
        printf 'PASS %s.py %s\n' "$program" "$flags"
    done
done
