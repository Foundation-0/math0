#!/usr/bin/env bash
# Rebuilds OQP6 and prints the axiom dependencies of the nine main theorems.
# The `#print axioms` commands themselves sit at the end of `OQP6.lean`.
# Expected output: each theorem depends only on
# [propext, Classical.choice, Quot.sound].
set -eu
cd "$(dirname "$0")"
lake build OQP6 2>&1 | grep "depends on axioms"
