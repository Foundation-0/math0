#!/usr/bin/env bash
# Optional arguments select individual programs. Print program and stdout digests.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
check_cache() {
    if [[ -n "$(find . \( -name __pycache__ -o -name '*.pyc' \) -print -quit)" ]]; then
        echo "Bytecode cache found" >&2
        exit 1
    fi
}
check_cache
if (($# == 0)); then
    while read -r source_digest output_digest program; do
        [[ "$program" =~ ^[a-z0-9_]+\.py$ ]]
        set -- "$@" "$program"
    done < VERIFICATION_SHA256.txt
    (( $# > 0 ))
fi
for script in "$@"; do
    initial=$(sha256sum "$script")
    for mode in 1 2 3; do
        case "$mode" in
            1) flags=(-I -B) ;;
            2) flags=(-I -O -B) ;;
            3) flags=(-I -B -W error) ;;
        esac
        if ! python3 "${flags[@]}" "$script" > "$tmp/$mode" 2> "$tmp/err" || [[ -s "$tmp/err" ]]; then
            echo "Failure in $script mode $mode" >&2
            cat "$tmp/err" >&2
            exit 1
        fi
        cmp "$tmp/1" "$tmp/$mode"
        check_cache
    done
    [[ $(sha256sum "$script") == "$initial" ]]
    case "$script" in
        scan_composite_bases.py) cmp scan_output.txt "$tmp/1" ;;
        verify_spec_families.py) cmp verify_spec_families_output.txt "$tmp/1" ;;
    esac
    printf '%s  %s  %s\n' "${initial%% *}" "$(sha256sum < "$tmp/1" | cut -d ' ' -f 1)" "$script"
done
