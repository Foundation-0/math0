# Witt-Golay rank-23 duality certificate and an unconditional F4 code bound

This study certifies two results. The first is a machine-checked proof, in Lean 4.37.1 using only the core `Init` library, that an explicit symmetric binary 3-tensor on ten variables has symmetric rank exactly 23 over the two-element field. It also proves an 8+8+7 independent layering and a depth lower bound of 3.

The second is an exact zero-float Python verification that no linear code with parameters [98, 16, 61] exists over the four-element field. This lowers the published table upper bound on its minimum distance from 61 to 60 without any conditional assumption.

## Result 1: exact symmetric tensor rank 23 (Lean, kernel-checked)

The tensor is given by 23 explicit bitmasks in 10 variables. The Lean development proves:

- `srank_lower`: every list of masks below 1024 that realizes the same tensor has at least 23 entries.
- `srank_upper`: the 23 listed masks realize the tensor themselves.
- `srank_eq_23`: the symmetric rank over F2 is exactly 23 (both directions combined).
- `layering`: the 23 masks split into three F2-linearly independent layers of sizes 8, 8 and 7.

- `depth_lower`: any partition of any decomposition into F2-independent layers needs at least 3 layers, and the explicit layering attains 3.

Supporting kernel-evaluated facts include `V_gram_zero` (the Gram sum of the 23 masks vanishes mod 2 in all 100 entries) and `cert4_all` (every nonzero direction has a rank-4 contraction certificate).

Further facts are `R4_length` (exactly 15 exceptional directions lack a rank-6 certificate), `one_not_R4`, the moment identities `moment2` and `moment4`, and the quartic certificates `cert16`, `cert18`, `cert20`, `cert22`.

Those quartic certificates close the arithmetic contradiction for decompositions of length 16, 18, 20 and 22. The proof route needs no rank-nullity theorem: any decomposition reduces to a duplicate-free even-length list, every contraction is a Gram sum whose columns lie in a span of size at most the selection size minus 2, and the explicit moment certificates contradict any total length of 22 or less.

## Result 2: unconditional bound d <= 60 for [98, 16] codes over F4 (exact Python)

For a linear code C over F4 let B be the Hermitian form B(x,y) = sum of x_i times the conjugate of y_i. Weight parity satisfies B(c,c) = wt(c) mod 2 because every nonzero element of F4 cubes to 1. The proof splits on the rank m of B restricted to C, which is intrinsic to the code and needs no external table:

- m = 0: all codewords have even weight (branch R0).
- m = 1: the odd-weight words number exactly 3M/4 and the nonzero even-weight words exactly M/4 - 1, where M = |C| (branch R1).
- m >= 2: C contains a 2-dimensional subspace on which B is nondegenerate, and a coset count gives at most 5M/8 odd-weight and at most 5M/8 - 1 nonzero even-weight words (branch R2).

Each branch is closed by an exact integer Farkas certificate against the classical Delsarte-MacWilliams inequalities. All three certificates for [98, 16] at distance 61 are verified column by column in exact integer arithmetic, with strictly negative objectives. The same three certificates are re-verified for [116, 7] at distance 83.

Honest scope note: the Lean formalization covers Result 1 only. The branch theorems of Result 2 are verified in Python by exhaustive finite enumeration and by elementary general arguments written out in the header of `verify_witt_golay_rank23.py`. They are not yet formalized in Lean.

The enumeration covers every subspace of F4^n for n up to 4, all coset parity splits for slice dimensions 1 and 2, and all rank-1 forms in dimension up to 3.

The Delsarte-MacWilliams nonnegativity for linear codes is a classical theorem and is cited, not re-proved.

## Novelty tags

- N1 means a strict improvement over every table checked, with no matching earlier result found in the recorded searches; it is a claim about those searches, not a claim of first publication.
- N0 means the result already appears in prior art.

| Code | Table d_UB | New d_UB | Tag | Status |
|---|---|---|---|---|
| [98, 16] over F4 | 61 | 60 | N1 | unconditional (rank trichotomy, no table cell) |
| [116, 7] over F4 | 83 | 82 | N0 | already in prior lp-dual change logs; re-verified here |

An earlier version of the [98, 16] bound depended on one pinned table cell at length n+1 (an extension license). The rank trichotomy removes that dependency: the case split is exhaustive over the Hermitian rank of the code itself.

## Verification receipts

- `lake build`: exit 0, 12 jobs, no errors (deprecation warnings only).
- `leanchecker --fresh WittGolayDualityCert`: exit 0.
- `#print axioms` on all main theorems: only the standard axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `axiom`, no `native_decide`, no `unsafe` anywhere in the sources.

- Python verifier under three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`): all exit 0 with byte-identical stdout, SHA-256 `40bf20e509184b94d7b9cb0986d20d61c130e79c214b719f8d23906d3f614576`, zero stderr, zero bare asserts, zero floats.

- The verifier re-derives every kernel-evaluated finite fact of the Lean file independently in Python (Gram entries, contraction certificates, the 15 exceptional directions, layering independence, moments, quartic certificates) and recomputes every Krawtchouk entry two independent ways.

## Reproducing

Requires Python 3 (standard library only) and the Lean 4.37.1 toolchain with `lake` and `leanchecker`.

```bash
cd studies/witt-golay-rank23-duality-cert

# exact zero-float verification of both results
python3 -I -B verify_witt_golay_rank23.py
python3 -I -O -B verify_witt_golay_rank23.py
python3 -I -B -W error verify_witt_golay_rank23.py

# Lean kernel build and independent re-check
lake build
lake env leanchecker --fresh WittGolayDualityCert
lake env lean VerifyAxioms.lean
```

## Files

- `Strike06Core/Sums.lean`, `Strike06Core/Bits.lean`: finite sums, parity sums, F2 bitmasks, spans, and the column-space lemma.
- `WittGolay/Rank23.lean`: the tensor, the rank certificates, the moments, and the main theorems.
- `WittGolayDualityCert.lean`: root module re-exporting the main theorems.

- `VerifyAxioms.lean`: prints the axiom dependencies of every main theorem.
- `verify_witt_golay_rank23.py`: standalone zero-float verifier for both results.

- `trichotomy_certs.json`: the exact integer Farkas certificates for all branches.
- `SHA256SUMS`: hashes of every other file in this directory.
