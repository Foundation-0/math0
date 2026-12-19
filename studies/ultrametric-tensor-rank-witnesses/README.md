# Ultrametric Geometry, 2-Adic Valuations, Small-Index Mirages & Tensor-Rank Exact Witnesses

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`) exact verification suite covering ultrametric tree geometry, $2$-adic Morse-link obstructions, small-index mirage detection, asymptotic tensor-rank finite lower bounds, curvature walls, and classical Laurent identities.

## Summary of Exact Pillars

1. **Ultrametric Tree Geometry, Wavelets, & Optimal Transport (`ultrametrica_oracles`):**
   - Exhaustively verifies the Monna digit-reversal involution $R_p^2 = \mathrm{id}$, complement commutation, and ball-to-slab contiguity across `(2,7)` (`128` leaves), `(2,6)`, `(3,4)`, `(5,3)`, `(7,2)`.
   - Verifies exact tree-hop ultrametricity, sharp isosceles triangle law, and $d_{\mathrm{tree}}(R_p(x), R_p(y)) = 2(n - v_p(x - y))$ duality across `(2,4)`, `(3,3)`, `(5,2)` (with Euclidean `(0, 1, 2)` control failing).
   - Verifies modular picket-fence ratios, Vladimirov/Kozyrev-Haar wavelet eigenvalues & $[D_K, J] = 0$ (with non-zero-sum failure control), exact `Fraction` tree Schur complements, $\mathbb{Q}(i)$ cyclic Sherman–Morrison solves, and girth-`8` Tutte–Coxeter $1/w$-SPFA conservation (`-30`) contrasted against girth-`3` $K_4$ shortcut divergence (`7061/1980 != -4`) and $K_{1,3}$ leaf-tree failure.
2. **Triple-Independent Dyck Evaluators & 2-Adic Refutation (`dyck_and_combinatorial_oracles`):**
   - Cross-checks brute-force Dyck enumeration (`n=0..9`), height-transfer DP, and Stieltjes first-return recursion (`n=0..40`) for $C_n$ and weighted $L_n^{(2)}$ (`L_3 - C_3 = 57344`).
   - Proves Gao–Gu Conjecture 4.12 ($k=2$) fails for all $(\alpha, c) \in \mathbb{Z}^2$ via parity deduction (`c` forced into `{3, 11}`, `c=11` excluded at `n=4`) plus exhaustive `mod 2^12` verification (`0` solutions across `n in {2, 3, 19}`).
   - Live-computes sibling exact witnesses: all $\binom{16}{6} = 8,008$ minimax LPs on $\mathrm{Had}_{16,3}$ (`-3/7`) vs. Sylvester (`-1/3`), `12`-machine/`20`-job half-integral configuration LP (`36` full configs, mod-`3` obstruction), and $n=17$ alternating-run permutation (`798,783`).
3. **Small-Index Mirage Detector (`small_index_mirage_detector.py`):**
   - Pinpoints the `[2..18] -> 19` $2$-adic mirage for $k=2$ (`conflict_with_n = 3`), flags `[2..18]` as `SHORT_WINDOW_CONGRUENCE_WARNING`, surveys $k \in [1, 22]$ confirming $k \equiv 2 \pmod 4$ fails for $n \ge 2$, reproduces Karatsuba dyadic threshold recrossings (`[58..64]` and `[165..256] -> 280`), and anchors an exact `AG(4, q)` rank-$7$ $Z$-polynomial sweep (`q = 2..29`, plateau `[2..24] -> 25`) against an enumerative `PG(3, 2)` $7$-spread parallelism over `m = 0..7`.
4. **Tensor-Rank Floors, Curvature Walls, & Classical Identities (`tensor_rank_and_curvature_walls`, `classical_laurent_and_duality`):**
   - Exact finite-$n$ tensor-rank floors $R^4 \ge n^9$ (including `81^9 = 19683^4 < 19684^4` and `131072 < 262144` at $n = 256$), rectangular exponent formula $\omega(1, 1, t)$, pointwise 2D Cauchy directional-width identity vs. `CAT(0)` tripod Gram (`det = -4`, `3/4` vs. `9/4`) and explicit unit-quaternion $S^3$ `CAT(+1)` Cayley midpoint violations (`1/4` and `4`), plus exhaustive `2^16` enumeration of the `A_16` `d_min = 4` (`2,048` codewords, `GF(2)` parity rank `5`).
   - Exact non-Archimedean Laurent valuation ($v_0(f+g) = \min$) and al-Samaw'al finite inverse, Thābit $n=3$ composite `287 = 7 * 41`, Ibn al-Nafīs Schur positivity (`97/5`), $1$-Lipschitz Kantorovich zero duality gap (`34`), and $\mathbb{Z}[\sqrt{2}]$ minimal polynomial check.
5. **Pure-`Init` Lean 4.36.0 Companion (`UltrametricExactCompanion.lean`, `12` Theorems):**
   - Zero imports (`lake-manifest.json` `packages = []`), zero `sorry`, zero `Classical.choice`: **`1` zero-axiom `[]` + `4` `[propext]` + `7` `[propext, Quot.sound]` theorems** (`0` warnings), providing universally quantified proofs of Monna involution/contiguity, tree Schur elimination, Gao–Gu $k=2$ $2$-adic impossibility over all $(\alpha, c : \mathrm{Int})$, tensor-rank quadratic dominance, rectangular core nonnegativity, `CAT(0)` tripod vs. $S^3$ walls, al-Samaw'al's geometric identity, and Ibn al-Nafīs's Schur determinant.

## Reproducing All Checks

```bash
cd studies/ultrametric-tensor-rank-witnesses

# 1. Offline certificate verification + static Lean package audit
PYTHONDONTWRITEBYTECODE=1 python3 -I -B ultrametric_tensor_verify.py --check

# 2. Live Lean 4.36.0 kernel + lake build verification across all 3 isolated Python modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B ultrametric_tensor_verify.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B ultrametric_tensor_verify.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error ultrametric_tensor_verify.py --live-lean --check --json

# 3. Full unit, negative-control, mirage, strict-I/O, Lean tamper, and 3x -I parity suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_ultrametric_tensor.py -v
```
