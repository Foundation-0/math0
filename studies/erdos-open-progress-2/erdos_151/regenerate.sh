#!/usr/bin/env bash
# Rebuild the two omitted certificate streams, check them against
# OMITTED.sha256, and run every C++ checker against the saved tables.
# Needs g++ with C++20, OpenMP and unsigned __int128, gzip, about 3 GB of RAM
# and about four minutes on a 16-thread machine.
# Usage: bash regenerate.sh [all|circulant|cayley|seeds|edits]
set -euo pipefail
cd -- "$(dirname -- "$0")"
what="${1:-all}"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cxx() { g++ -std=c++20 -O3 -march=native "$@"; }

if [[ "$what" == all || "$what" == circulant ]]; then
    echo "== circulant: all distance sets on Z/n, 1 <= n <= 68 =="
    cxx circulant/circulant.cpp -o "$work/circulant"
    cxx circulant/check_circulant.cpp -o "$work/check_circulant"
    (cd "$work" && ./circulant 1 68 2>summary.tsv | gzip -n -1 >circulant-witnesses.tsv.gz)
    cmp "$work/summary.tsv" circulant/circulant-summary.tsv
    gzip -dc "$work/circulant-witnesses.tsv.gz" | "$work/check_circulant" | cmp - circulant/checked-summary.tsv
    gzip -dc "$work/circulant-witnesses.tsv.gz" | sha256sum | sed 's|-$|circulant/circulant-witnesses.tsv|' >"$work/sum"
    grep -F "circulant/circulant-witnesses.tsv" OMITTED.sha256 | cmp - "$work/sum"
    echo "circulant: summaries match, independent checker agrees, digest matches"
fi

if [[ "$what" == all || "$what" == cayley ]]; then
    echo "== cayley: dihedral and C_m x C_2, 2 <= m <= 45; binary group F_2^7 =="
    cxx cayley/layers.cpp -o "$work/layers"
    cxx cayley/verify.cpp -o "$work/verify"
    cxx cayley/cubes.cpp -o "$work/cubes"
    "$work/layers" 2 45 >"$work/certificates.txt" 2>"$work/layers.err"
    sha256sum "$work/certificates.txt" | sed "s|$work/|cayley/|" >"$work/sum"
    grep -F "cayley/certificates.txt" OMITTED.sha256 | cmp - "$work/sum"
    "$work/verify" 2 45 <"$work/certificates.txt" | cmp - cayley/verification.txt
    "$work/cubes" 2>"$work/cubes.err" | cmp - cayley/binary.txt
    cmp "$work/cubes.err" cayley/binary-tally.txt
    echo "cayley: digest matches, verifier agrees, binary witnesses reproduced"
fi

if [[ "$what" == all || "$what" == seeds ]]; then
    echo "== seeds: punctured Ramsey seeds, degree budgets =="
    cxx seeds/slack.cpp -o "$work/slack"
    for pair in '3-10-39-1 9' '3-11-46-1 10' '3-12-52-1 11' '3-13-59-1 12' '3-13-60-1 12' '3-14-66-1 13'; do
        read -r seed b <<<"$pair"
        "$work/slack" "$b" <"seeds/$seed.adj" | cmp - "seeds/$seed.slack.tsv"
    done
    echo "seeds: all six budget tables reproduced"
fi

if [[ "$what" == all || "$what" == edits ]]; then
    echo "== edits: one- and two-pair edits of the 41-vertex graph; support census to order 10 =="
    cxx edits/edit.cpp -o "$work/edit"
    (cd edits && "$work/edit") | cmp - edits/edit.tsv
    cxx -fopenmp edits/support.cpp -o "$work/support"
    "$work/support" 10 | cmp - edits/support.tsv
    echo "edits: edit distribution and support census reproduced"
fi
