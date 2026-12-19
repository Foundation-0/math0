# Unrestricted Finite-Product $Q_2 < 87$ (Binary $Q_2 < 63$) and General-Dimension Krein Curvature–Rigidity

On any finite heterogeneous product probability space $\prod_{i \in \iota} (A_i, p_i)$—arbitrary finite nonempty alphabets $A_i$, arbitrary coordinate marginals $p_i$ with zero-mass atoms permitted—every function $f$ of Efron–Stein degree at most $2$ bounded by $|f(x)| \le B$ with coordinate influences $\operatorname{Inf}_i(f) \le M$ satisfies

$$\operatorname{Var}(f)^2 \le \left(2\sqrt{3}(1 + \sqrt{2}) + \frac{24}{25}\right)^2 B^2 M \approx 86.91984\,B^2 M < 87\,B^2 M < 100\,B^2 M.$$

This breaks the open unrestricted sub-$100$ threshold and drops the prior formalised heterogeneous constant ($C \approx 105.41624$) by more than $18.496$. When every coordinate alphabet has cardinality at most $2$ under arbitrary heterogeneous Bernoulli marginals, disjointness of the upward and downward flip coordinate sets expands the switching domain from the simplex to the unit square $[0,1]^2$, sharpening the constant further to

$$\operatorname{Var}(f)^2 \le \left(4\sqrt{3} + \frac{24}{25}\right)^2 B^2 M \approx 62.22375\,B^2 M < 63\,B^2 M.$$

The second module develops the general-dimension indefinite Krein curvature–rigidity calculus over any strictly ordered commutative ring $R$ (`Fin n → R`, arbitrary diagonal signature $\sigma$) and separates every tier of the finite metric-to-Krein obstruction hierarchy via six explicit kernel-certified metrics.

## Why the variance–influence constant drops below 87 (and 63)

The prior $105.41624$ bound controlled each pairwise interaction kernel $\operatorname{pairFn}_{ij}(a, b)$ pointwise in $L^\infty$ by its full mixed variation $\Delta_{ij}$, forcing an owner cover budget of $\sum_i c_i \le 8B$. Because the shifted-Hilbert fourth-moment closure uses only the coordinatewise $L^2(p_i)$ Hilbert norm $\|a \mapsto \operatorname{pairFn}_{ij}(a, b)\|_{L^2(p_i)}$, applying Popoviciu's variance inequality cuts each edge weight in half to $\frac{1}{2}\Delta_{ij}$ (`pairFn_hilbert_norm_le_half_delta`). Greedy matching peeling (`greedy_matching_cover`) coupled with uniform sign averaging over $\{\pm 1\}^m$ (`matching_delta_sum_le_four_B`) then yields an ownership partition with $\sum_i c_i \le 4B$ (`exists_hilbert_owner_cover_4B`), halving the additive owner term from $\approx 1.904$ to $\frac{24}{25} = 0.96$.

Closing the local site estimate combines three steps:

1. **Inductive shifted-Hilbert fourth moment (`shifted_hilbert_moments`):** induction over owned neighbours gives $q_i \le 3t_i^4 - 2a_i^4 + 4a_i c_i s_i + c_i^2 s_i$ where $t_i^2 = a_i^2 + s_i$.
2. **Exact two-square rational SOS at $\beta = 6/25$ (`shifted_holder_sos_6_25`):** paired with elementary $(L^1, L^2, L^4)$ Hölder $t_i^6 \le u_i^2 q_i$ (`weighted_holder_l1_l2_l4`), two explicit rational sum-of-squares identities establish $t_i \le \sqrt{3}\,u_i + \frac{6}{25}c_i$.
3. **Switching section budgets (`section_budget_simplex`, `section_budget_binary_square`):** on general alphabets, two-point simplex elimination at $t_0 = \sqrt{2} - 1$ gives $\sum_i s_i(x) \le 2(1+\sqrt{2})B$; on binary alphabets (`Fintype.card (A i) ≤ 2`), the four-point rational square identity
   $$3\Big(G\big(\tfrac{1}{2}, 0\big) - G\big(0, \tfrac{1}{2}\big)\Big) + \Big(G\big(\tfrac{1}{2}, 1\big) - G\big(1, \tfrac{1}{2}\big)\Big) = \sum_i |f(x^{\oplus i}) - f(x)| \le 8B$$
   annihilates all quadratic cross-terms identically and halves via Popoviciu to $\sum_i s_i(x) \le 4B$.

Sharpness controls in `Q2Sub100Record.lean` anchor both ends of the problem: exact degree-$1$ constant $C = 1$ (`heterogeneous_q1_sharp_one`, attained by `degree1_sharpness_witness`), degree-$2$ lower bound $C \ge 9/8 > 1$ via two-bit OR (`degree2_lower_bound_nine_eighths`), and the exact pointwise simplex switching witness $G(s,t) = 2(1+\sqrt{2})(s-t) - (3+2\sqrt{2})(s^2-t^2)$ achieving $4(1+\sqrt{2})$ (`simplex_section_budget_sharpness`). Continuous saddle and bottleneck bounds—showing why this mechanism sits within $0.15$ of its exact bivariate optimum and why crossing below $69.94$ unrestricted (or $48$ binary) requires replacing the $(L^1, L^2, L^4)$ step—are derived in [SOP27_PEEL.md](SOP27_PEEL.md).

## General-dimension Krein calculus and metric obstruction hierarchy

`GeneralDimensionKreinHierarchy.lean` lifts the quadratic defect calculus to `Fin n → R` over any `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]` with arbitrary diagonal signature $\sigma : \operatorname{Fin} n \to R$:

- **Ring-generic curvature–rigidity:** signature-free midpoint flatness $\operatorname{midDefect}_\sigma(x, y, z) = 0$ (`flat_rigidity_general`), arbitrary-$m$ Schoenberg–Gram identity (`gram_flat_general`, `schoenberg_zero_sum_general`), PSD positivity for $\sigma \ge 0$ versus indefinite PSD failure preserving exact flatness (`schoenberg_psd_of_sig_nonneg`, `indefinite_breaks_psd_keeps_flatness`), `Finset`-indexed confinement, CAT(0) flatness, and Jordan flux balance (`confinement_finset`, `cat0_conserved_flat_finset`, `defect_balanced_finset`, `offline_forces_opposing_finset`), radical quotient descent (`KreinKer`, `KreinQuot`, `midDefect_quot_eq_zero`, `isotropic_cone_strictly_larger_than_radical`), and non-compact embedded Pell boosts in every indefinite plane for $n \ge 2$ (`planeBoost_fullNorm`, `indefinite_boost_noncompact_general`).
- **Six-witness metric-to-Krein separation (`metric_to_krein_curvature_rigidity_master`):**
  1. Tripod $K_{1,3}$ (`tripodDist`): tree and cut-cone, non-Hilbert (`starKernel` determinant $-4$, Schoenberg energy $+6$), non-flat in every signature (`midDefect = -8`).
  2. Euclidean unit square (`euclidSquarePts`): Hilbert and flat, non-tree ($2\sqrt{2} > 2$).
  3. Cycle $C_4$ (`c4Dist`): cut-cone (two splits), perturbation-stable non-tree for $\varepsilon < 1/2$ (`c4_stability`), non-Hilbert ($+8$).
  4. Octahedron $K_{2,2,2}$ (`octDist`): metric ($216$ triples), exact cut-cone decomposing into four antipodal triangle splits of weight $1/2$ (zero split-prime residue), neither tree nor Hilbert ($+8$).
  5. Five-point $K_{2,3}$ (`k23Dist`): metric ($125$ triples), strictly Bandelt–Dress split-prime (isolation index $0$ on every nontrivial bipartition), violates cut-cone negative type ($+2$) and Schoenberg PSD ($+8$).
  6. Six-point $K_{3,3}$ (`k33Dist`): metric ($216$ triples), strictly Bandelt–Dress split-prime (all $31$ nontrivial bipartitions have isolation index $0$), violates symmetric cut-cone negative type ($+6$) and Schoenberg PSD ($+8$).

## Contents and theorem inventory

| File | Scope | Verification |
|---|---|---|
| `Q2Sub100Record.lean` | 49 theorems: unrestricted $Q_2 < 87$, binary $Q_2 < 63$, degree-$1$ sharp $C = 1$, degree-$2$ lower bound $C \ge 9/8$, simplex sharpness | Lean 4.36.0 `-DwarningAsError=true`, `leanchecker -v`, standard axioms only |
| `GeneralDimensionKreinHierarchy.lean` | 66 theorems: ring-generic Krein calculus (`Fin n → R`, arbitrary $\sigma$) and six-witness metric-to-Krein master theorem | Lean 4.36.0 `-DwarningAsError=true`, `leanchecker -v`, standard axioms only |
| `exact_q_oracle.py` | Pure exact-$\mathbb{Q}$ (`fractions.Fraction`) check of SOS certificates, switching identities, $K_{1,3}/C_4/K_{2,2,2}/K_{2,3}/K_{3,3}$, and planted-error rejection | Bit-identical `PASS` across `-I -B`, `-I -O -B`, `-I -B -W error`; zero floats, zero bare asserts |
| `SOP27_PEEL.md` | Continuous saddle optimisation, link-by-link sharpness witnesses, and exact structural wall for $Q_2 < 60$ | Exact rational and numerical diagnostics |
| `HEADLINER_ENTRIES.json` | Three structured entries matching the `site/records.json` record convention | Validated JSON, paired TeX delimiters, HTTPS links |

## Scope and open boundaries

All variance–influence theorems hold unconditionally on every finite heterogeneous product probability space, including common-alphabet and degenerate zero-mass marginals. Extending from finite products to countably infinite product measures via martingale truncation is left as a separate measure-theoretic step, and the sharp universal constant for degree-$2$ functions remains open inside $[9/8, 86.91985]$.

## Reproducing the verification

With Lean `v4.36.0` and Mathlib pinned at `fc4f59e` on `LEAN_PATH`:

```bash
lean -DwarningAsError=true -o /tmp/Q2Sub100Record.olean Q2Sub100Record.lean
LEAN_PATH="/tmp:$LEAN_PATH" leanchecker -v Q2Sub100Record

lean -DwarningAsError=true -o /tmp/GeneralDimensionKreinHierarchy.olean GeneralDimensionKreinHierarchy.lean
LEAN_PATH="/tmp:$LEAN_PATH" leanchecker -v GeneralDimensionKreinHierarchy

python3 -I -B exact_q_oracle.py
python3 -I -O -B exact_q_oracle.py
python3 -I -B -W error exact_q_oracle.py
```
