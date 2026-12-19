#!/usr/bin/env bash
# Rerun the exhaustive forced-orbit survey (C/GMP) for D_max = 300, 1000, 3000,
# follow the one capped orbit 3/2879 to the end, and repeat D_max = 300 in Python.
# Binaries are built in a temporary directory. Outputs overwrite the saved logs here.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
gcc -O2 -Wall -o "$work/orbit_survey" orbit_survey.c -lgmp
gcc -O2 -Wall -o "$work/single_orbit" single_orbit.c -lgmp
for dmax in 300 1000 3000; do
    "$work/orbit_survey" "$dmax" 60 4194304 > "survey_c_$dmax.txt"
done
"$work/single_orbit" 3 2879 40 > orbit_3_2879.txt
python3 -I -B orbit_survey.py 300 60 > survey_py_300.txt
cat survey_c_*.txt orbit_3_2879.txt survey_py_300.txt
