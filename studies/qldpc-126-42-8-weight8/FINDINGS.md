# Findings: exact parameters and verification counts

Every number below was recomputed locally from the 16 exponents, not copied from the discovery record. Four independent verifiers agree: the certifier extracted from the record, a from-scratch Python oracle, a from-scratch C++ certifier, and the formal module checked by the Lean kernel.

## Verified parameters

| Property | Value |
|---|---|
| Physical qubits n | 126 |
| Logical qubits k | 42 |
| Distance d_X, d_Z | 8, 8 (exact, both sides) |
| Max check weight w_X, w_Z | 8, 8 (every row has weight exactly 8) |
| Max column weight q_X, q_Z | 3, 3 |
| rank of H_X, rank of H_Z over F_2 | 42, 42 |
| Encoding rate | 1/3 |
| Figure of merit k*d^2/n | 64/3, about 21.33 |
| Check matrix shape | 42 x 126 each |

## Orthogonality and weights

All 1764 pairs of an X check and a Z check overlap in an even number of positions, so H_X H_Z^T = 0 over F_2. The integer overlap histogram is exactly {0: 1302, 2: 462}, with zero odd overlaps. Each matrix has 84 columns of weight 3 and 42 columns of weight 2.

## Exact distance counts, per side

H_Z certifies d_X and H_X certifies d_Z. For each of the two matrices:

| Test | Count | Result |
|---|---|---|
| Subsets of size at most 3 enumerated | 333502 | all syndromes distinct |
| Syndrome collisions among them | 0 | injectivity holds |
| Four-subsets enumerated | 10009125 | zero matches against the stored syndromes |
| Nonzero kernel words of weight at most 7 | 0 | lower bound d >= 8 |

The upper bound comes from explicit witnesses. L_X = {0, 1, 33, 39, 60, 85, 97, 122} and L_Z = {0, 2, 4, 57, 62, 64, 116, 118}, zero-based column indices. Each has weight exactly 8.

H_Z L_X^T = 0 and H_X L_Z^T = 0, so both commute with all checks of the opposite type. Appending either witness to its own check matrix raises the rank from 42 to 43, so neither witness is a stabilizer.

Their overlap is 1, so the two logicals anticommute, and their supports intersect only in column 0. Hence d_X = 8 and d_Z = 8 exactly.

## Verifier agreement

| Verifier | Origin | Result |
|---|---|---|
| python/verify.py | extracted verbatim from the record | RC=0, expected output |
| python/independent_css_oracle.py | written from scratch locally | RC=0 in all three modes, byte-identical output |
| cpp/mitm_distance.cpp | written from scratch locally | RC=0, all 23 checks pass |
| lean/Hunt.lean | extracted verbatim from the record | fresh build RC=0, fresh kernel replay RC=0 |

The independent Python oracle ran under `-I -B`, `-I -O -B` and `-I -B -W error`. All three runs returned exit code 0 with byte-identical output.

The file contains zero bare assertions and zero floating-point operations. The extracted certifier uses assertions and refuses `-O` by design; it passed in its documented plain mode.

The formal module imports only `Init` and contains zero occurrences of `sorry`, `admit`, `axiom` and `native_decide`. A fresh `lake build --wfail` returned exit code 0, and `lake env leanchecker --fresh` returned exit code 0. The axiom audit over all four named theorems reports: commute depends on [propext], css on no axioms, groupCSS on [propext], certificate on [propext, Classical.choice]. No other axioms appear.

## Prior-art qualification

Against the checked snapshot, the code improves the weight-8 entry [[126, 42, 7]] at identical block length, logical count and check weight, raising k*d^2/n from about 16.33 to about 21.33. It also reduces the check weight of the previously listed [[126, 42, 8]] code from 9 to 8.

It does not beat the existing weight-8 [[128, 20, 12]] code, whose k*d^2/n is 22.5. Worldwide novelty remains unproven; the comparison is limited to the board snapshot and literature indexes named in the discovery record.
