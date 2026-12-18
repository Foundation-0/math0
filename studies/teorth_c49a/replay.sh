#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 "$@" certify.py
python3 "$@" count.py
python3 "$@" verify.py automaton.txt certificate.json --compare gupta.txt --test
