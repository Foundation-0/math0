# Spectral & Combinatorial Exact Pure-Q Oracles and Pure-Init Lean 4.36.0 Companion

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`) exact verification suite for finite spectral, $p$-adic, and combinatorial witnesses extracted from `LuminaBench/solved-conjectures`.

## Summary of Exact Witnesses

1. **Spectral Rank Bounds (`P_4`-Blowups, `102`-v Unique Integer $\lambda_2 \ge 17$, `97`-v & `98`-v Minima):**
   - Constructively verifies the equitable quotient operator $A L = L B_{\mathrm{eq}}$ and explicit $98$-dimensional cell-difference nullspace of the $(34, 17, 17, 34)$ $P_4$-blowup ($|V| = 102, |E| = 1445, \operatorname{rk}(A) = 4$), proving $\lambda_2 = 17 > 2^4 = 4^2$ via Faddeev–LeVerrier characteristic polynomial (`x^4 - 1445x^2 + 334084`) and exact `Fraction` $LDL^T$ Sylvester inertia across $15$ shifts $\mu \in \{\pm 35, \pm 34, \pm 33, \pm 18, \pm 17, \pm 16, \pm 1, 0\}$.
   - Runs an unrestricted exact integer search over all positive $(a, b, c, d)$ with $a + b + c + d \le 102$: `0` blowups with $n \le 96$ achieve $\lambda_2 > 16$; minimal asymmetric $P_4$-blowup refuter has **$97$ vertices** `(27, 19, 15, 36)` (`|E| = 1338`); minimal symmetric refuter has **$98$ vertices** `(33, 16, 16, 33)` (`|E| = 1344`, strictly maximizing $\lambda_2$ among all $8$ symmetric $98$-vertex refuters); `0` blowups with $n \le 101$ achieve rational/integer $\lambda_2 \ge 17$, making `(34, 17, 17, 34)` unique at $n \le 102$.
   - Negative controls: 1-edge cell perturbation increases rank above $4$; `(32, 16, 16, 32)` on $96$ vertices hits exact boundary inertia `(1, 1, 94)` at $\mu = 16$.
2. **Vandermonde Permanent at $n = 37$ (`mod 1369`):**
   - Verifies exact $p$-adic Teichmüller tangent splitting $A = T + 37 D \pmod{37^2}$, doubling-permutation cancellation $\prod_{j=0}^{35} 2^{37 j} \equiv -1 \pmod{1369}$, lift factor `222 mod 1369`, and $6$-pair $(u_t, v_t)$ Fourier minor $M_{35} \equiv 5 \pmod{37}$, yielding $\operatorname{per}(A_{36}) \equiv 1110 \pmod{1369}$ (nonzero modulo $37^2$), alongside small-prime Ryser checks (`p=5 -> 10`, `p=13 -> 0` eligible control, `p=17 -> 221`) and perturbed-quadratic negative control.
3. **Sun $p = 3$ Apéry-Like Weighted Congruence Counterexample:**
   - Evaluates the exact rational quotient $(W_3 - 3 W_1)/9$ at $x = 12/5$ directly from the defining binomial double sum, obtaining `43696784/1875` with $v_3 = -1$ (contrasted with $7$-integral control $p = 7$ and excluded $p = 5$).
4. **Chromatic Polynomial Log-Concavity Failure on Even Cycles at $x = 9/4$:**
   - Calibrates $P_{C_n}(x)$ directly against brute-force colorings ($n \in [3, 6], q \in [0, 4]$) and proves $P_{C_n}(9/4)^2 < P_{C_n}(5/4) P_{C_n}(13/4)$ for all `58/58` even cycles $n \in [6, 120]$ (`-3869325/524288` at $C_6$), with positive controls $C_4$ (`6705/1024`), $C_5$ (`1117125/65536`), and odd cycles $n \in \{3, 5, \dots, 51\}$ over rational grids $\ge \chi(C_n)$.
5. **Pisano Zero Table & Missing Order-Two Recurrences:**
   - Verifies $z_a(\operatorname{lcm}(m, n)) = \max(z_a(m), z_a(n))$ across all admissible $(a, m, n)$ triples (`m, n in 2..24`), off-domain control `(a=4, m=2, n=3)` collapsing to `(1, 2, 1)`, and absence of zero-count `2` for $(0, -2)$ across $m \in [1, 400]$ (while control $(0, -3)$ hits `2`).
6. **Apéry Spectrum of $S = \langle a, b, kb \rangle$, Trinomial Cube Ratios, Neighboring Products, & Rank-2 Zero-Sums:**
   - Cross-checks full two-floor Apéry spectra against direct sumset reachability across `114` coprime triples (`1 <= a < b <= 11`, `k in 3..5`) plus non-coprime refusal; verifies `41` trinomial cube sums against their 6th-order holonomic recurrence plus `10` exact Newton forward-difference polynomial certificates; constructs valid `power-of-2 + 1` neighboring-product permutations for all `138` orders $n \in [13, 150]$; verifies $w_2(p^e) = 4 p^e - 3$ bitmask DP against brute force (`q=3`, `625` sequences), sharp tight constructions for $q \in \{5, 7, 25\}$, and Lucas carry-window identities; and computes exact classical witnesses (Thābit $n=3$ $287 = 7 \cdot 41$, Qin Jiushao non-coprime CRT, and indefinite $D B_{\mathrm{eq}}$ inertia `(2, 0, 2)` / full $102$-vertex inertia `(2, 98, 2)`).
7. **Pure-`Init` Lean 4.36.0 Companion (`LuminaBenchPureInitCompanion.lean`, `12` Theorems):**
   - Zero imports (`lake-manifest.json` `packages = []`), zero `sorry`, zero `Classical.choice`: **`11` zero-axiom `[]` theorems + `1` `[propext]` theorem** (`pisano_zero_two_odd_part_obstruction`), explicitly scoped as constructive arithmetic and quotient/recurrence witnesses (while the full graph-rank, unrestricted integer search, Fourier, and DP verifications live in `spectral_combinatorial_oracles.py`).

## Reproducing All Checks

Requires Python 3.10+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake`) for live Lean kernel replay.

```bash
cd studies/spectral-combinatorial-exact-witnesses

# 1. Offline certificate verification + static Lean package audit
PYTHONDONTWRITEBYTECODE=1 python3 -I -B spectral_combinatorial_verify.py --check

# 2. Live Lean 4.36.0 kernel + lake build verification across all 3 isolated Python modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B spectral_combinatorial_verify.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B spectral_combinatorial_verify.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error spectral_combinatorial_verify.py --live-lean --check --json

# 3. Full unit, negative-control, strict-I/O, Lean tamper, and 3x -I parity test suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_spectral_combinatorial.py -v
```
