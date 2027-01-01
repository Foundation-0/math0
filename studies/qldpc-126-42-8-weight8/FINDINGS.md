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

Against the checked snapshot, the code improves the weight-8 entry [[126, 42, 7]] at identical block length, logical count and check weight, raising k*d^2/n from about 16.33 to about 21.33. The listed [[126, 42, 8]] entry is weight 9 and has only an upper-bound distance label; our weight-8 code is exact.

It does not beat the existing weight-8 [[128, 20, 12]] code, whose k*d^2/n is 22.5. Worldwide novelty remains unproven. The comparison uses the [public QEC Challenge board](https://qecchallenge.com/data/index-boardrows.json) downloaded on 27 December 2026, as documented in [Math0 #389, pinned report](https://github.com/Foundation-0/math0/blob/4e320ec4b6b4140a3d384f48d7f53a4bb608d331/studies/qldpc-35-exact-css-improvements/REPORT.md). The raw JSON SHA-256 reported there is `b5f18d87aa78c1acb1379ef873a8311f448fe5c86a8299a1a13a23c78e75b140`. We used its [pinned 8,910-row CSV extraction](https://github.com/Foundation-0/math0/blob/4e320ec4b6b4140a3d384f48d7f53a4bb608d331/studies/qldpc-35-exact-css-improvements/data/board.csv) (SHA-256 `d3f9d6ecfebcae257fddf626f5abd1d0e1901ddf8e0cbdb401c42ee4cd63b4ed`, independently checked against that study's manifest). The relevant rows are preserved in [data/board-comparison.csv](data/board-comparison.csv): `126-42-7-b` (w8, exact), `126-42-8` (w9, distance upper bound), `128-20-12` (w8, exact), and `120-34-8-b` (w8, distance upper bound). Within this snapshot, the maximum listed k at n <= 126, w <= 8 and listed d >= 8 was 34, even crediting upper-bound distances at their listed values. Our exact k = 42 exceeds that named snapshot maximum. This is not a present-day or worldwide priority claim. The underlying raw snapshot was not freshly downloaded here, and unspecified literature indexes in the discovery record are not relied upon. The same code appears as an earlier result in #389; do not count it again as a separate improvement.
