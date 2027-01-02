# Exact Hilbert-Kreiss Constants, Fast Matrix-Multiplication Rank/Border-Rank Sharpness, and the Deligne-Vogel Exceptional Line

This report summarizes a standalone exact-arithmetic study certified by a pure-standard-library Python verifier (`verify_hilbert_kreiss_fast_mm_deligne_vogel.py`). Every computation runs over `int` and `fractions.Fraction` with zero float literals, zero `float()` calls, and zero bare `assert` statements (AST-verified). The verifier runs 6 checks (C01-C06) and 7 adversarial traps (T1-T7); all pass. Full machine-readable output is in `hilbert_kreiss_fast_mm_deligne_vogel_results.json`.

## Pillar 1: Exact Hilbert-Kreiss constants, Crouzeix-Berger sharpness, and the Shields cliff (C01-C02)

**Closed-form law for perturbed Jordan blocks (C01).** For the 2x2 block

```
J_2(1-d, g) = [[1-d, g], [0, 1-d]],   d in (0, 1], g > 0,
```

the exact l2 Kreiss constant is

```
K(J_2(1-d, g)) = 1                        if 0 < g <= 2d,
                 (g^2 + 4d^2) / (4gd)     if g > 2d.
```

The proof is a single exact quadratic identity over Q: with `w = s + d > d` (worst angle theta = 0 by the reverse triangle inequality), the constraint polynomial factors identically as a perfect square,

```
(K^2 - 1) w^2 + (2d - Kg) w + (Kgd - d^2) == (K^2 - 1)(w - w_*)^2 >= 0,
```

with exact rational extremizer `w_* = 2g^2 d / (g^2 - 4d^2) > d` and the universal perfect-square radicand `g^2 + 4w_*^2 == (g(g^2 + 4d^2)/(g^2 - 4d^2))^2`. The verifier certifies the identity at three distinct points per parameter pair (determining the degree-2 polynomial identically), exact attainment `f(s_*) = K`, and five rational sample triples, e.g. `(d,g) = (1/10, 1/2) -> K = 29/20`, `(1/10, 1) -> 13/5`, `(3/17, 7/5) -> 15061/7140`. In the sub-critical regime `g <= 2d` the quadratic reduces to `(2d - g)(w - d) + d^2 >= d^2 > 0`, certifying `K = 1` identically.

**Crouzeix/Berger sharpness on J_2(0, 2) (trap T1).** The nilpotent `A = [[0, 2], [0, 0]]` has exact `K(A) = 1`, exact numerical radius `w(A) = 1` (by AM-GM `2|x||y| <= |x|^2 + |y|^2`), and exact `||A||_2 = 2`: it attains Crouzeix's sharp constant 2, strictly below the Crouzeix-Palencia bound `1 + sqrt(2)` (verified via `2^2 < 3 + 2*sqrt(2)`), and saturates Berger's power bound `||A^n||_2 <= 2` (since `A^2 = 0`). It thereby refutes the fallacy `K(A) = 1 => ||A||_2 <= 1`. Two non-nilpotent 1-Kreiss witnesses confirm power-norm overshoot with spectral radius < 1: `J_2(1/2, 1)` gives `||Ax||^2/||x||^2 = 5/4 > 1` on `x = (1,1)`, and `J_2(9/10, 1/5)^3` gives `1003833/1000000 > 1`.

**Perturbed-Jordan Theta(sqrt(N)) ceiling vs the Shields cliff (C02, trap T2).** General N x N perturbed Jordan blocks satisfy `sup_n ||J_N(1-d, g)^n||_2 / K -> R_N = N^N / ((N-1)! e^{N-1}) ~ (e/sqrt(2 pi)) sqrt(N)`. Using an exact 20-term rational bracket for `e` (remainder bounded by `(1/21!)(21/20)`), the verifier proves `N < R_N^2 < (3/2) N` and `R_N < eN` (Spijker) for all `N = 2..15`, with `R_2 = 4/e` in `(147/100, 148/100)`. This explains why single-Jordan experiments mislead toward Shields's O(sqrt(N)) conjecture. The exact Shields cliff for `beta(K) = 1 - (K + sqrt(K^2-1))^{-2} = 2d/(1+d)` sits at `beta = 1/2 <=> d = 1/3 <=> K_*^2 = 9/8`. Across exact rational quadrupling `N -> 4N` (Shields barrier factor 2), the two-sided joined shift exceeds 2 for `K = 5/4` (b = 3/4, 64->256), `K = 5/3` (b = 8/9, 64->256), and `K = 13/5` (b = 24/25, 128->512) while staying below Spijker's `eNK`; the one-sided shift stays strictly trapped below sqrt(N) (squared 4x ratio < 4 in all three regimes), and at the exact cliff `b = 1/2` the product `prod_{j=17}^{64} (1 + 1/(2j)) < 2`.

## Pillar 2: Fast matrix-multiplication tensor rank vs border rank, and unimodular SNF obstructions (C03-C04)

**Exact rank R(<2,2,2>) = 7 over every field (C03).** Strassen's 7-product bilinear identity is verified symbolically over Z (hence over F_2), and all 15 nonzero F_2 slice combinations have even rank `{2: 9, 4: 6}` (zero rank-1 slices). The field-independent Winograd/Blaser lower bound `R_F(<2,2,2>) >= 7` is certified exhaustively: assuming `R <= 6`, Steinitz exchange yields a rank-1 basis `{X_k}_{k=1..4}` of `M_2(F)` with `W_k = S(X_k) - R_k` in `W = span(R_5, R_6)` (dim W <= 2). Any rank-2 annihilator `P = [P_0 | P_1]` of `col(W)` is classified across all 35 two-dimensional subspaces of `Gr(2,4)(F_2)` (root histogram `{0: 2, 1: 12, 2: 18, 3: 3}`):

- Case 1 (3 subspaces, identically singular pencil): a common right kernel `v != 0` forces `{X_k (x) v}` into `W(I_2 (x) v)`, contradicting `4 <= dim W <= 2`.
- Case 2 (18 subspaces, two distinct roots): disjoint left/right spaces reduce to `P_0 = E_00, P_1 = E_11`, where every nonzero `W` in `span(W_1, W_2)` has disjoint row supports, so `rank(W) = 2` (zero rank-1 matrices in W), contradicting `W = span(R_5, R_6)`. This is additionally verified over Q on an exact integer family across all 24 nonzero `(al, be)` in `{-2..2}^2`.

Combined with Strassen's upper bound, `R_F(<2,2,2>) = 7` exactly, over every field. The verifier also certifies the substitution lower bound `R(<2,2,2> \ {c11}) >= 2 + 4 = 6` and the exact Strassen commutator border-rank lower bounds `underline_R(<2,2,2>) >= 6` and `underline_R(<3,3,3>) >= 14`.

**Exact Z[eps] Bini border-rank gaps (C03, trap T3).** An exact 5-product `Z[eps][a,b]` factorization of the partial tensor `<2,2,2> \ {c11}` is verified coefficient-by-coefficient (`eps^0 == 0`, `eps^1 == (c00, c01, c10)`), proving border rank `<= 5 < 6 = R`. Gluing two Bini-5 blocks gives an exact 10-product `Z[eps][a,b]` factorization of `<3,2,2>`, proving `underline_R(<3,2,2>) <= 10 < 11 = R(<3,2,2>)` (Hopcroft-Kerr). Trap T3 catches two failure modes: the published transcription bug in product P3 (`b01 + b10` instead of `b00 + b10`) leaves a nonzero `eps^0` residual `a01*(b00 - b01)`, and evaluating the valid scheme at `eps = 0` collapses identically to the zero tensor.

**Repaired Laderman <3,3,3> 23-multiplication identity with exact SNF (C04, trap T4).** All 9 outputs of the repaired 23-product Laderman identity are verified symbolically over Z (hence F_2), with 23/23 drop-one-term criticality (removing any single product breaks `C = AB`). The repaired output row is `C[2,2] = [6,7,8,9,23]`; the published transcription `C[2,2] = [6,8,10,11,14,16,23]` fails with 17 nonzero error monomials (16 spurious cross-terms plus coefficient -3 on `a21*b12`, total L1 error 21). All three 9x23 integer factor matrices U, V, W have exact Smith normal form `[1]*9` (unimodular) and `rank_F2 = rank_Q = 9`. The torsion trap: scaling row 0 of U by 2 preserves `rank_Q = 9` while dropping `rank_F2` to 8 and producing SNF `[1]*8 + [2]`.

## Pillar 3: The Deligne-Vogel exceptional line, Mobius duality, and the degree-4 E_{7.5} obstruction (C05-C06)

**Master formula and exact Mobius involution (C05, trap T5).** Along the Deligne exceptional line `(alpha, beta, gamma) = (-2, u, 2u - 4)` (with `t = 3u - 6`), the master formula

```
dim(g)(u) = 30u - 122 + 120/u
```

reproduces all nine exceptional points exactly (`A_1, A_2, G_2, D_4, F_4, E_6, E_7, E_{7.5}, E_8`), alongside exact `X_2`, `Y_2(alpha)`, `Y_2(beta)`, `Y_3(alpha)` and the Sym^2 closure `1 + Y_2(alpha) + Y_2(beta) = dim(g)(dim(g)+1)/2`. The removable `(b - c)` pole at `u = 4` (D_4) is cancelled algebraically via the closed form `Y_2(beta) = 90 (u-2)^2 (3u-5)(3u-8) / (u^2 (u+2))`. The projective Mobius involution `u -> 4/u` (swapping `alpha <-> beta`) preserves `dim(g)` identically and swaps `Y_2(alpha) <-> Y_2(beta)` at every non-pole point.

Cross-pillar collisions certified exactly:

- `SU(4) = A_3` at `(-2, 2, 4)` and `SO(6) = D_3` at `(-2, 4, 2)` are the same projective Vogel point: `dim = 15`, `Y_2 = (84, 20, 15)`.
- `SO(8) = D_4` at `(-2, 4, 4)` sits at the unique triality intersection of the orthogonal line `beta = 4` and the Deligne line `gamma = 2 beta - 4` (`dim = 28`).
- `G_2 = Aut(O)` is the unique member of the Deligne series with the accidental equality `dim(X_2) = dim(Y_2(alpha)) = 77`.

Trap T5 catches two published-Formula errors: a naive `Y_3` formula omitting the factor `1/3` yields `21 > 10 = dim Sym^3(sl_2)` at `A_1`, whereas the exact Cartan-power product gives `Y_3(alpha)(A_1) = 7` (`7 + 3 = 10`); and the shifted line `(-2, 2+2s, s+4)` at `s = 4` gives non-integer `dim = 561/5`, whereas the true Deligne-Vogel line `(-2, s+4, 2s+4)` at `s = 6` gives `dim = 190` (`E_{7.5}`).

**Exhaustive u | 120 pole classification and the degree-4 E_{7.5} shattering (C06, traps T6-T7).** All 14 integer divisors `u | 120` with `u >= 3` partition with zero ambiguity:

- Simple Lie algebras (6): `u in {3, 4, 5, 6, 8, 12}` (`A_2, D_4, F_4, E_6, E_7, E_8`). `E_6` yields the exact palindrome `Y_{0..5}(beta) = [1, 78, 650, 650, 78, 1]`; `E_7` (`[133, 1539, 1463, 0, 0]`) and `E_8` (`[248, 3875, 0, 0, 0]`) terminate cleanly at 0.
- Degree-2 fractional prime poles (5): `u in {15, 24, 30, 60, 120}` fail with exact `Y_2` denominators `{17, 13, 2, 31, 61}`.
- Degree-3 impostors (2, trap T6): `u = 20` passes `dim = 484`, `Y_2(alpha) = 107892`, `Y_2(beta) = 9477`, `Y_3(alpha) = 14912073` as all positive integers before failing via `Y_3(beta) = -30888 < 0`; `u = 40` fails with `Y_3(beta) = -13658435/41`.
- Degree-4 E_{7.5} shattering (1, trap T7): `u = 10` (sextonions, `dim = 190 = 133 + 56 + 1`) passes all of `Y_{1..12}(alpha)` as positive integers and `Y_{1..3}(beta) = [190, 2640, 1520]`, then shatters at degree 4: `Y_4(beta) = -1045 < 0` and `Y_5(beta) = -57 < 0`, driven by the exact linear sign flip `2t - 5 beta = 48 - 50 = -2 < 0` between `E_7` and `E_8`.

## Reproduction

See `README.md` for the exact three-mode reproduction commands. All three isolated interpreter modes exit 0 with empty stderr and byte-identical stdout (SHA-256 `d2a60e598419ef895169287a1398ec52eed68da4638ab8e817e8b1066367944d`), reporting `6/6` checks and `7/7` traps passed.
