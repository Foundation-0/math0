# Witt carry block merging, polarization rank, and centralizer obstructions for characteristic-p Walsh ladders

This study proves in Lean 4 that neither divided-power rewriting nor Witt-vector lifting preserves the fast complex Walsh-Hadamard ladder in a fixed prime characteristic `p`. It extends `Foundation-0/math0#667`, which showed that no univariate polynomial in `D_-` represents the `p`-th divided power `D_-^{[p]}` modulo `p^e`.

All proofs run standalone in pure `Init` Lean 4.37.1 with zero external imports, zero custom axioms, and an independent exact Python verifier.

## What this study proves

Over the complex numbers, the fast Walsh-Hadamard circuit compresses `a` commuting square-zero deletion operators `B_1, ..., B_a` into one sparse sum `D_- = B_1 + ... + B_a` and expands `D_-^k / k!`.

In a fixed prime characteristic `p`, `D_-^p = 0` while the `p`-th divided power `D_-^{[p]}` (the sum of `p`-fold products of distinct `B_i`) stays nonzero for every `a >= p`. Four groups of theorems close the natural rescue attempts.

### 1. Exact length-2 Witt carry law for block merging

Starting from a pure-`Init` proof of Wilson's theorem (`wilson_theorem`) and the binomial quotient identity `j! * (p - j)! * (C(p, j) / p) = (p - 1)!`, we prove `witt_carry_block_merge` and `w2_block_homomorphism`.

For disjoint blocks `A` and `C` of commuting square-zero generators in any commutative ring of characteristic `p`:

```text
D^{[p]}(A ++ C) = D^{[p]}(A) + D^{[p]}(C) + S_1(p; S(A), S(C))
```

Here `S_1(p; X, Y) = (X^p + Y^p - (X + Y)^p) / p` is the length-2 Witt addition carry polynomial. Whenever `S_1` splits into `p` linear forms over a ring `K`, binary block merging writes `D_-^{[p]}` using at most `ceil(a / (p - 1)) - 1` products of `p` linear forms (`hasMultilinearRep_of_splitsWittCarry`).

Explicit sharp witnesses cover characteristic 2 (`a / 2` terms via `hasMultilinearRep_char2_tight`) and characteristic 3 (`1` term at `a = 6`, `2` at `a = 7`, `3` at `a = 12`, and `2m - 1` at `a = 6m`).

### 2. Universal field-independent lower bounds on product rank

Using a standalone Steinitz dimension bound (`linIndep_length_le_dim`) and greedy basis extraction (`exists_basis_of_subset`), the lower bounds hold over every field `K` of characteristic `p`, including algebraic closures.

Over every characteristic-2 field `K`, the minimum number of bilinear products equals `a / 2` identically (`exact_multilinear_rank_char2`).

Over every field `K` of characteristic `p >= 3` and every `a >= p`, every representation of `D_-^{[p]}` as `M` products of `p` linear forms obeys `a <= p * (p - 1) * M` (`multilinear_lb_odd_char`). This fixes exact ranks `M = 1` at `a = 6` and `M = 2` at `a = 7` over every characteristic-3 field (`exact_multilinear_rank_char3_a6`, `exact_multilinear_rank_char3_a7`), plus `m <= M <= 2m - 1` at `a = 6m`.

### 3. Centralizer non-recoverability

At `a = p` for `p = 2` and `p = 3`, explicit involutions `G_2` (4x4 over `F_2`) and `G_3` (8x8 over `F_3`) commute with `D_-` and conjugate `B_i` to valid commuting square-zero generators `B_i'` (`jordan_centralizer_witness_p2`, `jordan_centralizer_witness_p3`).

The conjugated family satisfies `D_-' = D_-` and `(D_-')^{[2]} = D_-^{[2]}` (at `p = 3`), yet differs on `(D_-')^{[p]}` at `(0, 2^p - 1)`. Therefore no function of `D_-` alone, or of `(D_-, D_-^{[2]})` at `p = 3`, can recover `D_-^{[p]}` (`no_function_recovers_divpow_p2`, `no_function_recovers_divpow_p3`).

### 4. Witt-length conservation law

Lifting `D_-` to truncated Witt vectors `W_e(F_p) = Z / p^e Z` and shifting out `p^{v_p(s!)}` recovers `D_-^{[s]}` algebraically without inverting `s!`, but surviving degree `s` forces `e >= 1 + v_p(s!)` (`vpFact_exact_valuation`, `witt_lift_precision_lb`).

From Legendre's identity `(p - 1) * v_p(s!) + s_p(s) = s` (`legendre_exact_identity`), at the Chebyshev window `s = isqrt(a) + 1` any surviving lift obeys `a < p * (s * e)` and `a + s * (p - 1) < (p - 1) * (s * e) + s * s_p(s)` (`witt_length_conservation_chebyshev`). Across `N = 2^a` entries, total `F_p`-gate work returns to order `N * log N / (p - 1)`.

## Scope and open question

These theorems obstruct single-ladder Taylor or Horner expansions, direct multilinear polarization of `D_-^{[p]}` over any field of characteristic `p`, and `W_e(F_p)` Witt-vector lifts of the three-pass ladder in fixed characteristic `p`.

They do not rule out arbitrary non-Taylor `F_p`-linear circuits for the Walsh-Hadamard matrix `H_n` in fixed odd characteristic `p`, which remains open.

## Files

| File | Role |
| --- | --- |
| `WittCarryPolarizationCore.lean` | Standalone pure-`Init` Lean 4.37.1 proofs (`66` top-level public theorems; `129` public theorems including ring and field helpers) |
| `check_axioms.lean` | Prints axioms for all `66` top-level public theorems |
| `verify_witt_carry_polarization.py` | Independent exact Python (`int` and `Fraction`) verifier across 5 suites |
| `SHA256SUMS.txt` | SHA-256 digests for the three source files |

## How to verify locally

Requires Lean 4.37.1 (`lean`, `leanchecker`) and Python 3.11+ (standard library only).

```bash
cd studies/witt-carry-polarization

# 1. Compile with warnings as errors and replay in the independent kernel checker
lean -DwarningAsError=true -M 2048 -j 1 --root=. -o WittCarryPolarizationCore.olean WittCarryPolarizationCore.lean
LEAN_PATH=. leanchecker --fresh WittCarryPolarizationCore
LEAN_PATH=. lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -f WittCarryPolarizationCore.olean

# 2. Run the exact Python verifier in three isolated modes and check byte-identical output
python3 -I -B verify_witt_carry_polarization.py > /tmp/wcp_m1.json
python3 -I -O -B verify_witt_carry_polarization.py > /tmp/wcp_m2.json
python3 -I -B -W error verify_witt_carry_polarization.py > /tmp/wcp_m3.json
cmp -s /tmp/wcp_m1.json /tmp/wcp_m2.json && cmp -s /tmp/wcp_m1.json /tmp/wcp_m3.json && echo "3-mode parity OK"
rm -f /tmp/wcp_m1.json /tmp/wcp_m2.json /tmp/wcp_m3.json

# 3. Check file digests
sha256sum -c SHA256SUMS.txt
```
