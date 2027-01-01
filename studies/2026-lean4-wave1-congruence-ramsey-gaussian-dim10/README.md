# Lean 4 Wave 1 study

This study ships three standalone Lean 4 target source modules and a dimension-ten supporting module with exact arithmetic certificates. The Python checks use only the standard library. No Lean compilation or kernel replay has been performed.

## Contents

- `FiniteCongruenceGraph_Solution.lean`: full standalone target source for `OAI.FiniteCongruence.graph_criterion`.

- `EuclideanRamseyNine_Solution.lean`: full standalone target source for `OAI.EuclideanRamsey.NineStatement.nine_circle_configuration`.

- `GaussianFiniteEntropy_Solution.lean`: full standalone target source for `OAI.RepeatedLocalization.FiniteEntropy.finite_expected_regularization`.

- `DimensionTenPair_Lemmas.lean`: supporting blueprint through `OAI.DimensionTen.PairLemmas.pair_from_two_primes`. Its compact integer certificates cover 1,296 ordered divisibilities, 241 integral quotients, a two-sided inverse modulo 13, and residue cycle types 1+19 at prime 13 and 2+3+15 at prime 19.

The other files contain the mathematical blueprint, proof reviews, three verifiers and checksums.

## Scope

All four `.lean` modules are `uncompiled_source`. Three exact standard-library verifiers checked the frozen sources for zero `sorry`, zero axiom declarations and zero `native_decide`. These source checks do not establish elaboration or kernel acceptance. `OAI.DimensionTen.main_pair` remains open pending the final `eliminant.integralNormalization` lift and full `lake build` plus `leanchecker --fresh` compilation.

## Verifiers

Run these commands from this directory:

```sh
python3 -I -B verify_dimension_blueprint.py
python3 -I -B verify_lean4_solutions_independent.py
python3 -I -B verify_lean4_solutions_static.py
```

The dimension and static verifiers exit 0 without `refs/`. The independent verifier requires the omitted upstream references. Its default command therefore exits 1, writes `FAIL FileNotFoundError input error` to stdout and writes 0 B to stderr. This is an input diagnostic, not a passing result. No mathematical check has been removed or weakened.

The static `--require-all` command exits 1 after its arithmetic checks with `FAIL missing target OAI.DimensionTen.main_pair`. The independent strict command stops at the same missing-input diagnostic before it can check `main_pair`.

All three default commands have identical stdout, stderr and exit status across `-I -B`, `-I -O -B` and `-I -B -W error`. Stderr is 0 B and no bytecode cache is written. The two passing verifiers have three-mode parity; the independent diagnostic also has parity.

## Integrity

Run `sha256sum -c SHA256SUMS.txt` to check every other shipped file. The manifest excludes itself.
