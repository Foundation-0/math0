# Sub-7.5 projective rational `abc`, `FormBounds.threshold` decoupling, and Belyi–Syzygy fusion

**Status: claimed and formally verified (Lean 4.36.0 kernel replay, exact-rational Python oracle); not peer reviewed; not independently replicated.** The `abc` bounds are conditional on the validity of the pinned upstream engine (see Lineage below). Of the Belyi–Syzygy rows, only the direct `abc` corollaries are unconditional (relative to upstream); the Chebyshev / elliptic-duplication / binomial-block rows are conditional templates.

**Prior work this builds on (not proved here).** The wall values `7.552559`, `7.644214`, `12233/1600 = 7.645625`, `E(42) = 415` and `E(41) = 408` are taken from open PR [#214](https://github.com/Foundation-0/math0/pull/214). Caveat: #214 itself reports `7.506560` for the exact Gumbel infimum, so the `7.552559` exact-Gumbel figure used below is a claimed predecessor value that is neither re-derived here nor matched by #214; read it as indicative only. The Belyi–Syzygy criterion and its family list come from open PR [#210](https://github.com/Foundation-0/math0/pull/210). **What this study adds:** the two-variable projective auxiliary polynomial (slope `11799/1600`), the direct `ℚ`-projective atlas and the point cutoffs `E(n)`, the conditional `threshold_quadratic_m_wall`, and the Lean formalization of the fusion statements below.

One-variable affine auxiliary polynomials on $\mathbb{P}^1 \setminus \{0, 1, \infty\}$ hit an analytic ceiling at slope `7.644214` (linear-tail weighting) and `7.552559` (exact Gumbel weighting), even after infinity deduplication collapses the four pole series to three punctures at `12233/1600 = 7.645625`. Lifting the auxiliary polynomial to an $S_3$-symmetric two-variable homogeneous projective polynomial $P(X, Y)$ breaks strictly below `7.5` on stock, unmodified [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (`6b1a33c`), reaching the exact rational tower slope **`11799/1600 = 7.374375 < 59/8 < 37/5 < 15/2`** with linear envelopes `⌊59n/8⌋ + 108`, `⌊37n/5⌋ + 92`, and `⌊15n/2⌋ + 85` (only the last, `⌊15n/2⌋ + 85`, strictly beats upstream `12n + 89` for every $n \in \mathbb{N}$; at $n = 0$ the first two envelopes give `108` and `92`, above `89`).

Bypassing the upstream `FormBounds.threshold` wrapper through a direct `ℚ`-projective atlas of decoupled width `15r + 13` (invoking stock `Atlas.affineAbsLogHeight_lt` directly) drops the explicit finite-index cutoffs across the board — bringing `E(42)` down to **`390`** (from `415` at the three-puncture wall and `593` upstream) and `E(41)` to **`383`** — while proving, as a *conditional consequence*, an $\Omega(n^2 \log(n N))$ quadratic depth lower bound on `log S.J` from the stock scale-chain hypotheses (`threshold_quadratic_m_wall`; it takes those hypotheses as premises and does not show that stock `HeightScales` forces them). The fusion section below separates (a) cutoffs for generalized Fermat–Catalan, generalized Beal, Pillai–Tijdeman/Catalan and effective Hall, which are direct corollaries of the `abc` theorems and use no `BelyiSyzygyCert`, from (b) the Chebyshev / elliptic-duplication / binomial-block rows, which are conditional templates over a supplied `BelyiSyzygyCert` and scale hypotheses; a boundary sharpness negative control at $Q_{\mathrm{syz}} \le 1$ is also proved.

## Lineage, attribution, and scope

This package pins [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (Apache-2.0), a Lean 4 rewriting of the public proof released by Alpöge et al. Unlike `studies/abc-improved/` (which copies and modifies nine upstream modules to reach `⌊23n/2⌋ + 84`), **zero files of `lsernau/abc-lean` are copied or modified here**: all three analytic modules import the upstream library unmodified.

Because `Sub74ProjectiveAbc` invokes stock upstream `Atlas.affineAbsLogHeight_lt` and Witt-ring / valuation lemmas from `lsernau/abc-lean@6b1a33c`, every `abc` inequality and Diophantine cutoff here inherits the validity of that upstream engine; this study does not provide an independent peer-reviewed proof of `abc`. The standalone module `lean/Sub75ExactCertificateInit.lean` imports only Lean 4 `Init` (zero Mathlib or upstream dependencies) and certifies the exact rational certificate, threshold separation, reciprocal gaps, and Belyi–Syzygy algebra directly using only standard Lean axioms. Full attribution is in [NOTICE](NOTICE); the license is Apache-2.0 ([LICENSE](LICENSE)).

## Main results

### 1. Universal projective `abc` bounds (`Sub74ProjectiveAbc.lean`)

For all coprime positive integers $a, b, c$ with $a + b = c$ and every $n \in \mathbb{N}$:

| Theorem | Formalized bound on $\log c - \left(1 + \frac{1}{n+1}\right)\log\operatorname{rad}(abc)$ | Slope |
|---|---|---|
| `abc_log_le_exact_slope_11799_1600` | $\le 2^{2^{\lfloor 11799n/1600 \rfloor + 3\lfloor\log_2(n+2)\rfloor + 74}}$ | `11799/1600 = 7.374375` |
| `abc_log_le_59_div_8` | $\le 2^{2^{\lfloor 59n/8 \rfloor + 108}}$ | `59/8 = 7.375` |
| `abc_log_le_37_div_5` | $\le 2^{2^{\lfloor 37n/5 \rfloor + 92}}$ | `37/5 = 7.40` |
| `abc_log_le_15_div_2` | $\le 2^{2^{\lfloor 15n/2 \rfloor + 85}}$ (strictly $< 12n + 89$ for all $n \in \mathbb{N}$) | `15/2 = 7.50` |

Exponential-form corollaries (`abc_le_exp_exact_slope_11799_1600`, `abc_le_exp_59_div_8`, `abc_le_exp_15_div_2`) are proved alongside the log-form statements. The underlying six-block two-variable Gibbs inequality (`DiscreteGumbelProjective.exists_projective_auxiliary_sub_7_375`) clears its budget with exact rational margin `443/400000` (`40121/12500 < 256863/80000`, i.e. `+3.544 A` at $B = 3200A$).

### 2. Decoupled finite-index point cutoffs (`Sub74ProjectiveAbc.lean`)

Direct optimization of $(l, r, B_{\exp})$ over the decoupled `15r + 13` projective atlas sharpens every benchmark index $E(n)$ (with $\log c \le (1 + \frac{1}{n+1})\log\operatorname{rad}(abc) + 2^{2^{E(n)}}$):

| Index $n$ | Theorem | This study $E(n)$ | Three-puncture wall | Upstream (`12n + 89`) | Decoupled witness $(l, r, B_{\exp})$ |
|---:|---|---:|---:|---:|---|
| `0` | `abc_log_le_n0` | **`68`** | — | `89` | `(6, 167, 28)` |
| `1` | `abc_log_le_n1` | **`77`** | — | `101` | `(10, 267, 35)` |
| `3` | `abc_log_le_n3` | **`94`** | — | `125` | `(17, 1064, 51)` |
| `5` | `abc_log_le_n5` | **`110`** | — | `149` | `(24, 4235, 67)` |
| `11` | `abc_log_le_n11` | **`157`** | — | `221` | `(46, 22478, 113)` |
| `15` | `abc_log_le_n15` | **`187`** | — | `269` | `(61, 18119, 143)` |
| `41` | `abc_log_le_n41` | **`383`** | `408` | `581` | `(157, 90170, 337)` |
| `42` | `abc_log_le_n42` | **`390`** | `415` | `593` | `(161, 62425, 345)` |

### 3. Belyi–Syzygy Diophantine cutoffs (`BelyiSyzygyAbcFusion.lean`)

Row types: **Direct** = corollary of the `abc` theorems (unconditional relative to the pinned upstream engine, no `BelyiSyzygyCert` used). **Conditional template** = requires a `BelyiSyzygyCert` (whose Riemann–Hurwitz identity is a structure field `hrh`, so `Q_syz_gt_one_iff` restates that field) and takes the scale realization (`h_ge`, `rad_le`) as hypotheses; the certificates are chosen tuples with `s = 3`, `gX = 0`, `Rout = 0`, with no proved link to any named identity. Family names in those rows are indicative only; e.g. for the actual Chebyshev identity the radical degree equals the degree and the radical quality is 1, not `4j/(4j-1)`.

| Family / Theorem | Type | Formalized bound | Cutoff index |
|---|---|---|---|
| `BelyiSyzygyCert.Q_syz_gt_one_iff`, `canonicalN_admissible` | Cert algebra (`hrh` is a field) | $Q_{\mathrm{syz}} = d/w > 1 \iff s + 2g_X > 2 + R_{\mathrm{out}}$, and $n = \lfloor w/(d-w)\rfloor$ satisfies $1 + \frac{1}{n+1} < d/w$ | general |
| `master_belyi_syzygy_abc_cutoff`, `master_belyi_syzygy_L_le` | Conditional (cert + scale hyps) | Upper bound on syzygy scale $L$ given a cert and the `h_ge`/`rad_le` hypotheses, with slope `11799/1600` | `canonicalN` |
| `fermat_catalan_log_cutoff` | Direct | $A x^p + B y^q = C z^r$ ($\frac{1}{p}+\frac{1}{q}+\frac{1}{r} < 1$) $\implies \log(Cz^r) \le 1764 \cdot 2^{2^{383}} + 1806\log(ABC)$ | `E(41) = 383` |
| `generalized_beal_log_cutoff`, `pure_beal_log_cutoff` | Direct | $A x^p + B y^q = C z^r$ ($p,q,r \ge 3$, not all $3$) $\implies \log(Cz^r) \le 144 \cdot 2^{2^{157}} + 156\log(ABC)$ | `E(11) = 157` |
| `pillai_tijdeman_log_cutoff`, `catalan_log_cutoff` | Direct | $B y^q + K = A x^p$ ($p,q \ge 2$, not both $2$) $\implies \log(Ax^p) \le 36 \cdot 2^{2^{110}} + 42\log(ABK)$ | `E(5) = 110` |
| `effective_hall_cutoff`, `effective_hall_n11_cutoff` | Direct | All $n \ge 5$ explicit Hall bounds approaching $x^{1/2-\varepsilon}$, plus $\frac{7}{26}\log x \le \log\|x^3 - y^2\| + \frac{12}{13}\cdot 2^{2^{157}}$ | all $n \ge 5$ / `E(11) = 157` |
| `chebyshev_belyi_syzygy_cutoff` | Conditional template | Chebyshev-type tuple ($Q_{\mathrm{syz}} = \frac{4j}{4j-1}$, chosen cert; not derived from the Chebyshev identity) with exact `11799/1600` cutoff | $n = 4j - 1$ |
| `elliptic_duplication_cutoff` | Conditional template | Elliptic-duplication-type tuple ($Q_{\mathrm{syz}} = 16/15$): $\frac{1}{16} L \le 2^{2^{187}} + a_0 + \frac{17}{16} b_0$ | `E(15) = 187` |
| `binomial_block_cutoff` | Conditional template | Binomial-block-type tuple ($Q_{\mathrm{syz}} = 4/3$): $\frac{1}{4} L \le 2^{2^{94}} + a_0 + \frac{5}{4} b_0$ | `E(3) = 94` |
| `belyi_syzygy_sharpness_at_boundary`, `boundary_witnesses_Q_eq_one` | Negative control (only 4 rational sums + one cert `(2,2,2,0,0)` for boundary data) | Negative control: $Q_{\mathrm{syz}} \le 1$ cannot bound $L$ under any `abc` slope $\lambda \ge 1$ | $Q_{\mathrm{syz}} = 1$ |

### 4. Obstruction theorems

See [OBSTRUCTION_ANALYSIS.md](OBSTRUCTION_ANALYSIS.md) for the mathematical breakdown of the one-variable `7.552559` Gumbel wall, the conditional quadratic depth consequence of the stock `FormBounds.threshold` scale chain (`Sub74ProjectiveAbc.threshold_quadratic_m_wall`), and the $Q_{\mathrm{syz}} = 1$ sharpness barrier (`BelyiSyzygyAbcFusion.belyi_syzygy_sharpness_at_boundary`).

## Layout

| Path | Role | Public theorems |
|---|---|---:|
| `lean/DiscreteGumbelProjective.lean` | Two-variable discrete Gumbel six-block projective auxiliary-polynomial existence (`11799/1600`) | 72 |
| `lean/Sub74ProjectiveAbc.lean` | Direct `ℚ`-projective atlas (`15r + 13`), Teichmüller Vandermonde dehomogenization, universal/point `abc` theorems, conditional `threshold_quadratic_m_wall`, slope hierarchy | 32 |
| `lean/BelyiSyzygyAbcFusion.lean` | Universal reciprocal gaps, Belyi–Syzygy criterion, direct Diophantine cutoffs and conditional templates, `Q_syz ≤ 1` sharpness negative control | 24 |
| `lean/Sub75ExactCertificateInit.lean` | Standalone Pure-`Init` exact rational certificate (zero Mathlib/upstream imports, standard axioms only) | 11 |
| `lean/CheckAxioms.lean` | Exhaustive `#print axioms` audit across all 139 public theorems | — |
| `scripts/verify_sub75_projective_abc.py` | Float-free, assert-free exact-$\mathbb{Q}$ Python oracle (parameters, envelopes, Belyi–Syzygy gaps, boundary negative controls) | — |
| `scripts/check-package.sh` | End-to-end build, `leanchecker`, 139-theorem axiom audit, and 3-mode Python parity check | — |

## Building and verification

See [VERIFICATION_RECEIPT.md](VERIFICATION_RECEIPT.md) for the recorded Lean 4.36.0 compiler logs, `leanchecker` replays, 139-theorem axiom audit, 3-mode Python parity check, and SHA-256 checksums.

```sh
lake exe cache get
bash scripts/check-package.sh
```

CI: [`.github/workflows/sub-7-5-rational-abc-ci.yml`](../../.github/workflows/sub-7-5-rational-abc-ci.yml) runs `scripts/check-package.sh` (including the strict `-DwarningAsError=true` compile and the three-mode oracle).

Or run the zero-dependency certificate and exact-$\mathbb{Q}$ oracle directly:

```sh
lean -DwarningAsError=true lean/Sub75ExactCertificateInit.lean
python3 -I -B scripts/verify_sub75_projective_abc.py
```

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
