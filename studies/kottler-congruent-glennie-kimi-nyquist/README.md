# Eulerian-Schwarzschild Kottler Horizons, Octonionic Clifford-Glennie Bounds, RL Advantage Bias, and Nyquist Quadrature Aliasing

This standalone study uses pure-`Init` Lean 4.37.1 proofs and an exact integer and rational Python verifier to certify four sets of algebraic results. It covers charged black-hole horizon factorization, the 4/27 Glennie bound on the 27-dimensional exceptional Jordan algebra, token-weighted reinforcement learning advantage bias, and zero-aliasing failures in numerical subset-sum quadrature.

## Contents

- `KottlerCongruentGlennieKimiNyquistCore.lean`: 159 public `import Init` Lean 4.37.1 theorems (3,101 lines; zero Mathlib, zero `Std`, zero `sorry`, zero `admit`, zero `native_decide`, zero `ofReduceBool`, zero heartbeat or linter overrides).

- `check_axioms.lean`: `#print axioms` verification across all 159 public theorems (10 zero-axiom, 29 `[propext]`, 120 standard `[propext, Classical.choice, Quot.sound]`, zero custom or forbidden axioms).

- `verify_kottler_congruent_glennie_kimi_nyquist.py`: standard-library Python verifier using exact integers and `fractions.Fraction` across 21,599 checks and negative controls (487 lines; zero floats, zero bare `assert` statements).

- `lean-toolchain`: pins `leanprover/lean4:v4.37.1`.

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## How to Replay

Run the exact Python verifier across three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `910435f74a2e10b8e2260b6c58354e1dd9c6db3b432d709c796a1192ba31569a` and report SHA-256 `2253feb6279a2fac74bc0f83c3dfedf871417928a928b0a931bf170076d3dfbc`:

```bash
python3 -I -B verify_kottler_congruent_glennie_kimi_nyquist.py > out_ib.json
python3 -I -O -B verify_kottler_congruent_glennie_kimi_nyquist.py > out_iob.json
python3 -I -B -W error verify_kottler_congruent_glennie_kimi_nyquist.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `KottlerCongruentGlennieKimiNyquistCore.lean` with warnings treated as errors, run the fresh kernel checker, verify all axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/KottlerCongruentGlennieKimiNyquistCore.olean" KottlerCongruentGlennieKimiNyquistCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh KottlerCongruentGlennieKimiNyquistCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/KottlerCongruentGlennieKimiNyquistCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Scope and proved theorems |
|---|---|
| Base integer and rational arithmetic (21 theorems) | Self-contained order cancellation lemmas over `Int` and an exact rational structure `RatQ` with equivalence, addition, multiplication, inversion, and ordering laws. |
| Pillar 1: Eulerian polynomials, Burgers obstruction, and Kottler horizons (21 theorems) | Proves the second-order Eulerian differential recurrence evaluates at `w = -1` to `-(2n - 3)!!` for every `n >= 1` and matches second-order Eulerian coefficients for `n = 1..8`. Proves the Schwarzschild tortoise lapse identity `1 - r_s/r = w/(1 + w)` at `r = r_s(1 + w)`. Proves an affine latent Burgers residual has nonzero third finite difference `6a` (blocking affine viscous solutions for `a != 0`) alongside an exact inviscid family. For lukewarm charged Kottler (`M = q`), proves the quartic factorization `f_K(r) = -(H r^2 - r + q)(H r^2 + r - q)/r^2`, the partial fraction `1/f_K(r) = -(1/(2H))(1/P_1(r) + 1/P_2(r))`, pairwise residue cancellation on both factors, the `iff` equivalence between four rational horizons and a rational square arithmetic progression `(a^2, 1, b^2)` with step `4Hq`, a Pythagorean parametrization, and the minimal witness `H = 6/25, q = 1, 4Hq = 24/25` (horizons `-5, 5/6, 5/3, 5/2`). |
| Pillar 2: Octonions, 16x16 Clifford embedding, and Glennie 4/27 bound (84 theorems) | Constructs integer quaternions and Cayley-Dickson octonions, verifying all 7 Fano triples, non-associativity, polarized alternativity, and the Degen-Graves 8-square norm law. Proves that the contracted Glennie degree-8 scalar vanishes in every associative ring with a cyclic additive trace. Builds an explicit `16x16` integer Clifford matrix map from the rank-2 octonionic Jordan algebra `J2(O)` into `M_16(Z)`, proving all 9 real symmetric anticommuting generators and proving that the Glennie scalar vanishes identically on every triple in `J2(O) subset J3(O)`. On the full Albert algebra `J3(O)`, certifies the spin-1 maximizer (`jQ128 = 512`, `Q = 4/27`), the sub-family witness `1408/15625` (`9504/15625` share, exact gap `24484/421875`), the 3-variable AM-GM sum-of-squares certificate, the cubic Vandermonde identity `2 V^2 = S^3 - 54 (c1 c2 c3)^2`, the universal slice ceiling `|Q|^2 <= (4/27)^2`, the sharp Vandermonde frame constant `1/54`, and the sub-family cubic sum-of-squares inequality. |
| Pillar 3: Token-summed RL advantage bias, budget gating, and width invariance (17 theorems) | Contrasts sequence-normalized GRPO (whose batch advantage sum is identically zero) against token-summed advantage weighting, proving the exact numerator `k_- L_+ - k_+ L_-` and rational covariance bias `Sigma_A = p(1 - p)(mu_+ - mu_-)/L_bar` with witnesses `1/6`, `45/136`, `-1/3`, and `0`. For threshold-gated length penalties, proves total zero-gradient freeze whenever pass rate `p >= lambda` and all correct rollouts exceed budget `B`, equivalence of over-budget correct and wrong rollouts, and the discontinuous boundary jump `-(1 + 1/K - lambda q)` with witness `+5/16` to `-3/8` (jump `-11/16`). Proves parallel critical-step width invariance for 1-step dummy subagents, the dummy dominance threshold, and the exact `25/7` decay asymmetry ratio. |
| Pillar 4: Graviton-occupation cutoffs, kugelblitz quartic, and Nyquist aliasing (16 theorems) | Proves that in asymptotically flat space (`Lambda = 0`), finite-step graviton occupation can exceed `1600` for unbounded initial radius while any fixed initial radius is unconditionally starved beyond a finite cutoff `l_*`. Certifies the Hubble-capped `l = 2` and `l = 5` inequalities via an exponent bridge (`10^3 < 2^10`) and proves strict monotonicity and the rational root bracket `(313431/250000, 50149/40000)` for `q_sat(r) = r^3(r - 1) = 1/2`. For uniform subset-sum cosine quadrature, proves `2 theta_k w` is an odd integer at every node on both odd endpoint grids and even midpoint grids when `w = m M` with `m` odd, forcing exact zero aliasing despite positive subset counts (`C(20, 10) = 184,756`, plus coprime witnesses with counts `2` and `5`). Certifies a cell-level Lipschitz upper-sum bound that saturates to `1` in aliased regimes, and proves the exact Bernoulli excess kurtosis `-2 (sum w_i^4)/(sum w_i^2)^2`. |

## Prior Work and Attribution

Second-order Eulerian polynomials, Lambert W derivatives, and congruent-number square progressions are classical mathematics. Charged Kottler (Reissner-Nordstrom-de Sitter) lukewarm black holes go back to Romans (1992).

The `4/27` Glennie supremum on `J3(O)` builds on the companion study `studies/glennie-g8-j3o-global/` in this repository, adding pure-`Init` Lean 4 proofs for octonions, the `16x16` Clifford embedding, rank-2 blindness, and spin-1 witnesses. The RL analysis examines token-summed advantages and budget gating from Kimi K2.5 ([arXiv:2602.02276](https://arxiv.org/abs/2602.02276)).

## Scope and Limits

All 159 Lean theorems and 21,599 Python checks certify exact algebraic identities, rational inequalities, finite witness tables, and finite-sum bounds. Continuous PDEs, analytic cosine integration, `F4` orbit uniqueness for Glennie maximizers, live RL training, and physical quantum gravity models lie outside scope.
