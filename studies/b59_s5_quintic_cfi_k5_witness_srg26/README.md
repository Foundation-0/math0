# From-Scratch B_{59,inf} Quintic S_5 Hecke Field, Short (NOR, ;) CFI(K_5) Formula Witness, All 10 SRG(26,10,3,4), B_{53} <-> B_{41} Tschirnhaus Isomorphism, and B_{47} Gross-Waldspurger Census

Self-contained exact verifier for three pillars, computed with zero
floating point, zero hardcoded Brandt matrices, and zero bare `assert`
statements (stdlib-only integer and `Fraction` arithmetic).

## Pillar 1: Completing the prime-level Ogg-Monster degree tower (1 -> 2 -> 3 -> 4 -> 5) via B_{59,inf}

1. **From-scratch quaternion engine and Ogg Monster prime.** Exact HNF +
   LLL + LDL^T arithmetic on `O_0 = <1, i, (1+j)/2, (i+k)/2>` in
   `B_{59,inf} = (-1, -59 / Q)` (split primes `{3, 5, 7, 11}`, zero
   hardcoded matrices) certifies `disc(O_0) = 3481 = 59^2`, class number
   `h = 6`, unit counts `[4, 2, 2, 6, 2, 2]`, Eichler mass `29/12`,
   weighted self-adjointness `W = diag(3, 6, 6, 2, 6, 6)`, Hecke
   commutation, an exact `M_2(F_11)` split (16/16 basis products), the
   ramified radical `I_59^2 = 0` (rank 4 -> 2 mod 59), and the Ogg
   Monster-Prime theorem `B(59) = I_6` (`W_59` restricted to the cusp is
   `-I_5`, genus of `X_0^+(59)` is 0).
2. **Unsolvable full S_5 quintic field with maximal order.** The monic
   degree-5 cuspidal Hecke factors for `ell = 2, 3, 5, 7` have
   discriminants `[64, 64, 8464, 16] * 138136`. Enlarging `Z[a_7]` twice
   at `p = 2` yields the exact maximal-order field discriminant
   `D_K = 138136 = 2^3 * 31 * 557`. Dedekind Frobenius cycle types `(5)`
   mod 3 and `(2, 3)` mod 13 certify 4/4 irreducible quintics with
   unsolvable Galois group `S_5` (order 120), contrasted against the
   solvable cyclic `C_5` field `2 cos(2 pi / 11)` with square discriminant
   `11^4`.
3. **Zero-float Ramanujan, Hankel, and Graph Zeta RH.** Exact `Q[x]`
   Sturm sequences certify 20/20 strict Ramanujan roots
   `|alpha_i| < 2 sqrt(ell)`; quintic Newton Hankel determinants are
   strictly positive through rank 5 per prime (`det H_{0..4} > 0`) and
   through `d = 0..5` for the combined 20-root measure, while the fake
   totally-real quintic `x^5 - 3x^4 - 5x^3 + 15x^2 + 4x - 11` survives
   `B_0 = 37/20 > 0` yet fails Sturm (4 of 5 roots in `(0, 4 ell)`) and
   flips `det H_1 = -831/200 < 0`. Exact palindromic degree-10
   Ihara-Bass factors (matching the full Brandt determinants) certify the
   Graph Zeta RH for `ell = 2, 3, 5`; the wrong-sign variant breaks the
   Eisenstein pole at `u = 1`.

## Pillar 2: Explicit short counting-free (NOR, ;) CFI(K_5) formula witness, Paley(25) k=3, and all 10 SRG(26,10,3,4)

1. **Compact counting-free CFI(K_5) witness.** On twin-free regular
   graphs, `I = NOT(A ; NOT(A))` in 3 pure `(NOR, ;)` operations. With
   `D_Nu = I & (A;U;A)`, `D_Nv = I & (A;V;A)`, `D_C = D_Nu & D_Nv`,
   `D_S = D_Nv & NOR(D_Nu, U)`, and `G_uv = J;U;A;V;J`, the 5-pebble
   witness `Phi(A,U,V) = (D_S ; A ; D_C ; A ; D_S) & NOR(A, I) & G_uv`
   evaluates to EMPTY on all 1600/1600 pairs of `CFI_0(K_5)` and
   NON-EMPTY on all 640/640 adjacent pairs of `CFI_1(K_5)` (exact
   cardinality 12 each, permutation-invariant), separating the two
   3-WL-blind 40-vertex graphs with zero counting.
2. **Paley(25) exact k=3 shattering.** The individualization-refinement
   closure reaches full rigidity 625 at exact `k = 3`
   (`3 -> 33 -> 325 -> 625`).
3. **Complete 10-graph SRG(26,10,3,4) census.** Exact 10-vertex
   3-regular switching across the 4 regular two-graphs on 26 vertices
   (class list `[1, 2, 2, 5]`) constructs all 10 non-isomorphic
   SRG(26,10,3,4) graphs (1 Paley + 2 L35_nc + 2 CycSTS13 + 5
   NonCycSTS13). The bare invariant collapses 10/10 to 3; `k = 1`
   shatters 8/10 to 676 with 8 distinct spectra (and exact complement
   invariance on SRG(26,15,8,9)); `k = 2` shatters 10/10 to 676 (lifting
   Paley 132 -> 676 and CycSTS13 228 -> 676).

## Pillar 3: Explicit B_{53} <-> B_{41} ring isomorphism and B_{47,inf} Gross-Waldspurger census

1. **Two-sided Z-algebra Tschirnhaus isomorphism.** Exact `Z[x]`/`Z[y]`
   reduction certifies `y = x^2 + x - 2` with inverse
   `x = y^2 + y - 3 = 1/(y - 1)` inducing a two-sided Z-algebra
   isomorphism between `B_53` (`x^3 + x^2 - 3x - 1`) and `B_41`
   (`y^3 - 4y + 2`), both of maximal-order discriminant `D_K = 148 =
   4 * 37`.
2. **B_{47,inf} inert Gross-Waldspurger census.** Across all 15 inert
   fundamental discriminants `-100 < D < 0` (`(D/47) = -1`), 3D Gross
   lattices on the 5 left orders certify 15/15 exact
   `sum(e_D) = 4 h(D) / w_D` and 0/15 orthogonal to the 4D `S_4`
   cuspidal space (all 15 cuspidal heights strictly positive); the split
   control `D = -11` vanishes identically.

## Negative-control traps (8/8 fired)

- `T01`: unweighted `B_59(2)` asymmetry and ramified radical
  `I_59^2 = 0` (rank 2).
- `T02`: fake totally-real quintic evades `B_0 = 37/20` but is caught by
  Sturm and `det H_1 = -831/200`.
- `T03`: solvable `C_5` square discriminant `11^4 = 14641` vs the
  unsolvable `S_5` Frobenius patterns.
- `T04`: wrong-sign quintic Ihara factor breaks the Eisenstein pole
  (`det` at `u = 1`: 0 vs 56).
- `T05`: corrupted CFI witness (dropping `D_C`, or zero delta in `V`)
  collapses the separation.
- `T06`: SRG(26) local-TFP and scalar-spectrum blindness at `k = 4`.
- `T07`: wrong Tschirnhaus constant breaks the isomorphism (nonzero
  remainder mod `f_53`).
- `T08`: split discriminant `D = -11` vanishes (`(-11/47) = 1`, sum 0 vs
  `2h = 2`).

## Contents

- `verify_b59_s5_quintic_cfi_k5_witness_srg26.py` - self-contained
  stdlib-only exact verifier (10 checks C01-C10, 8 adversarial traps
  T01-T08).
- `results.json` - deterministic machine-readable result artifact written
  by the verifier on each run.

## Verification

Run from this directory:

```text
python3 -I -B verify_b59_s5_quintic_cfi_k5_witness_srg26.py
python3 -I -O -B verify_b59_s5_quintic_cfi_k5_witness_srg26.py
python3 -I -B -W error verify_b59_s5_quintic_cfi_k5_witness_srg26.py
```

All three modes exit 0, produce zero bytes on stderr, report
`CHECKS: 10/10 PASS | TRAPS: 8/8 FIRED`, and produce byte-identical
stdout (verified with `cmp`).

## Receipts

- Verifier SHA-256 (69354 bytes):
  `678f841b5a6daedd9c6bf256e8815e824dbdb6d405fef90ae2f7773376cda42b`
- Stdout SHA-256 (1928 bytes, identical in all three modes):
  `d90a47fe50da60dfa8812257fec79049716ccb0965f2102aca5a8920357cdbec`
- results.json SHA-256 (10499 bytes, deterministic across runs):
  `4f329441c190563485d7b953b4972911415bcfd8a5a97b22ca112d0e61d4dabb`
- Payload SHA-256 (first 12 hex of canonical JSON):
  `637b1c56ac72`
