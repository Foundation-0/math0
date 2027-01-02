# Counting-Free Two-Op (NOR, ;) Relation Algebra and From-Scratch B_{41,inf} Cubic S_3 Hecke Field

Self-contained exact verifier for two breakthroughs, computed with zero
floating point, zero hardcoded Brandt matrices, and zero bare `assert`
statements (stdlib-only integer and `Fraction` arithmetic).

## Part A: Counting-free two-operation (NOR, ;) + k * Delta_v relation algebra

The engine closes a set of binary relations under Boolean NOR and relational
composition `;` using only the SET of distinct color pairs seen along
composition paths (no multiset counting), refined to a canonical stable
partition. It matches a brute-force bitmask (NOR, ;) closure bit-for-bit and
is automatically converse-closed on symmetric generators.

1. **2-WL-blind separations.** Bare (NOR, ;) collapses `CFI_0(K_4)` vs
   `CFI_1(K_4)` (16 vertices) and Rook `L_2(4)` vs Shrikhande to 3 atoms
   each. Adding a single-vertex relation `Delta_v` separates ALL 16/16
   vertices of the CFI pair (15 vs 31 atoms) and separates Rook from
   Shrikhande at 1-individuation (15 vs 31) and 2-individuation
   ([50, 55] vs [76, 136]).
2. **Paulus-15 rigidity.** All 15 non-isomorphic `SRG(25, 12, 5, 6)` graphs
   are built standalone from the 4 regular two-graphs on 26 vertices
   (Paley(25), a non-cyclic Latin square, cyclic STS(13), and a
   Pasch-switched non-cyclic STS(13)) and verified to be genuine SRGs. Bare
   (NOR, ;) collapses all 15 to 3 atoms; adding `Delta_v` shatters 12/15
   graphs to full rigidity `625 = 25^2` atoms and splits the 15 graphs into
   exactly 8 distinct 1-individuation spectra with multiplicities
   `[1, 2, 2, 2, 2, 2, 2, 2]`: 1 self-complementary Paley(25) plus 7
   complementary pairs `(G, G_bar)`, reflecting `A_bar = NOR(A, I)` inside
   the algebra. The exact 3 non-1-rigid obstructions are diagnosed:
   Paley(25) (`|Aut| = 600`, max atom count 33 at 1-indiv, 325 at 2-indiv)
   and the `L_3(5)_nc` complementary pair (`|Aut| = 72`, orbits
   [1, 12, 12], 122 at 1-indiv, 625 at 2-indiv).
3. **Exact k = 2 threshold on 3-WL-blind CFI(K_5).** On the 40-vertex
   `CFI_0(K_5)` vs `CFI_1(K_5)` pair, bare (NOR, ;) gives 5 vs 5 atoms and
   k = 1 ties at 43 atoms with an identical canonical algebra across all 5
   gadget representatives. At exactly k = 2 (5 relational pebbles =
   tw(K_5) + 1), the scalar atom counts STILL tie (232 == 232, identical
   39-pair histogram `[(43, 1), (132, 6), (232, 32)]`), yet the full
   canonical Boolean composition table separates the two graphs on 32 of
   232 atoms (first differing atom index 37), with `CFI_0`'s
   adjacent-pair algebra matching 0 of the 39 pairs in `CFI_1`. This
   separation uses zero counting and is certified permutation-invariant.

## Part B: From-scratch B_{41,inf} and the discriminant-148 cubic S_3 Hecke field

1. **Quaternion engine.** Exact HNF + LLL + LDL^T arithmetic on a maximal
   order `O_0` in `B_{41,inf} = (-3, -41 / Q)` (split primes {5, 7, 11})
   certifies `disc(O_0) = 1681 = 41^2`, class number `h(41) = 4`, unit
   counts `[6, 2, 2, 2]`, Eichler mass `5/3`, weighted self-adjointness
   `W = diag(1, 3, 3, 3)`, Hecke commutation for `ell = 2..11`, an exact
   `M_2(F_13)` split (16/16 basis products), the ramified radical
   `I_41^2 = 0` (rank 4 -> 2 mod 41), and the Ogg Monster-Prime theorem
   `B(41) = I_4` (all 4 supersingular j-invariants lie in `F_41`,
   `g(X_0^+(41)) = 0`). No Brandt matrix is hardcoded; all are computed
   from the order.
2. **Cubic S_3 Hecke field.** The cuspidal degree-3 Hecke factors
   `P_ell(x)` in `Z[x]` for `ell = 2, 3, 5, 7, 11` are
   `x^3+x^2-5x-1`, `x^3-4x+2`, `x^3+2x^2-4x-4`, `x^3-6x^2+8x-2`,
   `x^3-2x^2-20x+50`: 5/5 irreducible with discriminants
   `[592, 148, 592, 148, 3700] = [4, 1, 4, 1, 25] * 148`, all non-square,
   so all five generate the same non-Galois `S_3` totally-real cubic field
   `Q[x]/(x^3 - 4x + 2)` of discriminant `148 = 4 * 37` (contrasted with
   the cyclic `C_3` field of square discriminant `81 = 9^2`).
3. **Zero-float Ramanujan, Hankel, and Graph Zeta RH.** Exact `Q[x]` Sturm
   sequences on the squared-root cubics `R_ell(y)` certify 3 real roots and
   3 roots in `(0, 4*ell)` for all 5 primes: all 15/15 roots satisfy the
   strict Ramanujan bound `|alpha_i| < 2*sqrt(ell)`. Exact cubic Newton
   power sums give two-sided Hasse-Weil Hankel determinants
   `det H_d > 0` for `d = 0..4`, while the fake totally-real cubic
   `x^3+x^2-9x-1` (disc 3136) drops its Sturm count in `(0, 8)` to 2 and
   flips `B_0 = -43/12 < 0`. Exact palindromic degree-6 Ihara-Bass factors
   (matching the full determinant of the Brandt matrices) certify the cubic
   Graph Zeta RH for `ell = 2, 3, 5`.

## Contents

- `verify_two_op_nor_paulus15_b41_cubic.py` - self-contained stdlib-only
  exact verifier (8 checks C01-C08, 8 adversarial traps T01-T08).
- `results.json` - deterministic machine-readable result artifact written
  by the verifier on each run.

## Verification

Run from this directory:

```text
python3 -I -B verify_two_op_nor_paulus15_b41_cubic.py
python3 -I -O -B verify_two_op_nor_paulus15_b41_cubic.py
python3 -I -B -W error verify_two_op_nor_paulus15_b41_cubic.py
```

All three modes exit 0, produce zero bytes on stderr, report
`CHECKS: 8/8 PASS | TRAPS: 8/8 FIRED`, and produce byte-identical stdout
(verified with `cmp`).

## Receipts

- Verifier SHA-256 (57383 bytes):
  `9f079abca458b94508764c9408bb10faec7cb32d3f047a236c500a49b0bbe750`
- Stdout SHA-256 (1456 bytes, identical in all three modes):
  `e0d27a50f88e690412199f89b2ad0a619c797dde76a2849497d3fa72d8ad4bea`
- results.json SHA-256 (7101 bytes, deterministic across runs):
  `57616c3695f85d67cd8bb55a60c0c5a4e3bd2da94c7a47b35b6e14011c91874d`
- Payload SHA-256 (first 12 hex of canonical JSON):
  `c4343e3aa536`
