#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
dir=$(mktemp -d ./test.XXXXXXXX)
cleanup_digits() {
    for name in rotate out log pylog; do
        if [[ -f "$dir/$name" ]]; then unlink "$dir/$name"; fi
    done
    rmdir "$dir"
}
trap cleanup_digits EXIT
timeout -k 5 45 g++ -O3 -std=c++20 -Wall -Wextra -Werror rotate.cpp -o "$dir/rotate"
timeout -k 5 80 "$dir/rotate" > "$dir/out" 2>"$dir/log"
cmp rotation.txt "$dir/out"
cat "$dir/log"
for args in '-I -B' '-I -O -B' '-I -B -W error'; do
    read -r -a flags <<<"$args"
    timeout -k 5 80 python3 "${flags[@]}" lift.py > "$dir/out" 2>"$dir/pylog"
    cmp rotation.txt "$dir/out"
    cmp "$dir/log" "$dir/pylog"
    echo "$args PASS"
done
sha256sum rotate.cpp lift.py rotation.txt
