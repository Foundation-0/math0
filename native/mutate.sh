#!/bin/sh
# Each substitution changes a single expression in one implementation.
set -eu
case "$1" in
    transfer)  rule='s/delta = sub(/delta = add(/' ;;
    degree)    rule='s/final = add(/final = sub(/' ;;
    effective) rule='/const Pack effective =/s/fill(-1)/fill(0)/' ;;
    boundary)  rule='s/less(e\[v\], count\[v\])/less(e[v], add(count[v], fill(1)))/' ;;
    time)      rule='s/mul(fill(t + 1)/mul(fill(t)/' ;;
    reduced)   rule='s/reduced = both(/reduced = either(/' ;;
    *) exit 1 ;;
esac
sed "$rule" kernel.c
