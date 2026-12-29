# Rank-two shtuka integral comparison, reversible Hall inequality and four-dimensional ladder obstruction

This study compares two integral representations of the symmetric square in a rank-two shtuka setting, proves a reversible form of the Hall inequality with an explicit Mordell bound, and records an exact four-dimensional tensor ladder obstruction. It pairs with the Sym2Frobenius module already in this repository. Every numeric claim below is reproduced by the exact verifier in this directory.

## Contents

| File | Contents |
|---|---|
| `SHTUKA.md` | Fibre-level comparison: transport of all seven challenge predicates to the glued integral lattices, digit boxes and an exact real threshold |
| `HALL.md` | Reversible Hall transfer, gap-only Mordell bound, and the rounded constants 94 and 102 at n = 4, 5 |
| `TENSOR_LADDER.md` | Four-port ladder equality, CP ranks 4 and 8 for the diagonal and Hamilton tables, and the forced four-subset obstruction for octonion algorithms |
| `verify_exact.py` | Independent exact verifier, standard library only, no bare asserts |
| `verify.sh` | Runs the verifier in three modes and compares the outputs byte for byte |
| `hall_slack.tsv` | The 54-row Hall slack corpus that the verifier regenerates |
| `receipts/` | Verifier output for each mode, plus the corpus source receipt |
| `SHA256SUMS` | Checksums of every file in this study |

## Main results

- Integral comparison. With the inverse determinant twist, the divided square is the trace kernel and the ordinary symmetric square is the quotient by scalars. On the full order the trace-plus-quotient map has ambient index 2, against 8 for the trace plus doubled traceless part. Each needs exactly one more bit of precision at 2, and intrinsic quotients of either glued image lose nothing.

- Transport. All seven fields of the challenge predicates are invariant under the coordinate change to the glued lattices, at every reduction scale. Digit boxes give explicit bounded maps, and under the stated noise hypothesis the exact real threshold is a limit of scaled digit depths.

- Hall. At input n = k+4 the gap exponent is k/(6(k+6)), and the same constant K gives a reversible equivalence. The exact converse keeps the radical and a shape factor. The rounded double-power parameters at n = 4, 5 drop from 95, 103 to 94, 102, conditional on the cited projective and vanishing lemmas. All 54 slack calculations are in `hall_slack.tsv`.

- Four dimensions. For an exact ladder with sufficient budget, Hamilton multiplication and the diagonal table both cost (1+rho) log 4 and have CP ranks 8 and 4 over the rationals and reals. Any complex 17-product octonion algorithm must contain a nondegenerate four-subset, with 4 to 9 nonisotropic projected first forms among its 13 survivors. This is a necessary condition; the split rank remains open.

## Verification

Run `./verify.sh` in this directory. It sets `CUDA_VISIBLE_DEVICES=""` and runs `verify_exact.py` under `-I -B`, `-I -O -B` and `-I -B -W error`, comparing all three outputs byte for byte and regenerating `hall_slack.tsv`.

The latest run passed 3/3, with 2,870 distinct GL2 elements, all 54 Hall corpus rows, 24 of 24 corruptions rejected, and CP ranks 4 versus 8 in four dimensions. The verifier uses exact integer and rational arithmetic only, with no floating-point literals and no `assert` statements.

## Scope and limits

The symbolic checks certify identities in their stated coefficient rings. The finite tests are witnesses and regression checks. Universal claims over primes, primitive triples, filters and arbitrary decompositions rest on the proofs in the notes and their explicit hypotheses. The verifier does not certify the analytic abc inputs or global shtuka existence, and no Lean elaboration was run for this study.
