# PRIOR_ART_KP599.md: prior-art ledger for KP599 (Kneser-Poulsen, `1337isnot1337/solved-conjectures#599`)

The table records the scope of the original reading. The appended comparisons are separate.
The classifications distinguish known results from provisional claims.
**N0** = already in the literature (no novelty claimed). **N1_provisional** = we found no prior statement, but
priority is provisional and the item may be folklore.

## 1. Sources read

Third-party PDFs are not committed to this repository. Each source is cited by bibliographic
reference and URL.

| Source | What was read |
|---|---|
| K. Bezdek, R. Connelly, *Pushing disks apart - the Kneser-Poulsen conjecture in the plane*, [arXiv:math/0108098](https://arxiv.org/abs/math/0108098) (2001); J. reine angew. Math. **553** (2002) 221-236 | full text (12 pp.) |
| I. Gorbovickis, *Kneser-Poulsen conjecture for a small number of intersections*, Contrib. Discrete Math. **9** (2014), no. 1, 1-10 (received 2010, revised 2014), [CDM 9(1) 2014](https://cdm.ucalgary.ca/article/download/62082/46716/177471) | full text (10 pp.) |
| H. Cheng, S. P. Tan, Y. Zheng, *On continuous expansions of configurations of points in Euclidean space*, [arXiv:1107.0140](https://arxiv.org/abs/1107.0140) | abstract page only |
| G. Aishwarya, D. Li, *Gaussian Convolution, Internal Energies, and the Kneser-Poulsen Conjecture*, [arXiv:2609.07041v2](https://arxiv.org/abs/2609.07041v2) (Sep 2026) | abstract page only |
| B. Csikós, *On the volume of the union of balls*, Discrete Comput. Geom. **20** (1998) 449-461 | **not re-read**; used only in the form quoted identically by BC (Thm 2) and Gorbovickis (Thm 2.2) |

### Corrections to the brief's attributions

* The Gorbovickis paper linked in #599 is **Contrib. Discrete Math. 9(1), 2014**. It is not "2018 / Conformal
  Dynamical Systems". (Gorbovickis' *central set* paper in DCG 2018 is a different work. It was not read and is not used.)
* Bezdek-Connelly's `N <= d+3` result (Cor. 4) holds for **arbitrary** expansions, not only continuous ones.
  The proof applies Remark 1 to their Lemma 1 motion. Gorbovickis restates it as his Theorem 1.5.
* BC's main theorem (Thm 1) covers **both** unions and intersections, given a piecewise-smooth expansion in `E^{d+2}`.

## 2. What the primary sources contain (verified)

**Bezdek-Connelly 2002.**
* Lemma 1: the analytic motion `p_i(t) = ((p_i+q_i)/2 + cos(πt)(p_i−q_i)/2, sin(πt)(p_i−q_i)/2)` in `E^{2n}`
  has monotone distances.
* Thm 1: a piecewise-smooth expansion inside `E^{n+2}` implies the union and intersection inequalities in `E^n`.
* Cor. 3: KP holds if the vectors `p_i − q_i` lie in a 2-dimensional subspace.
* Remark 1 asks that the dimension of the moving affine span be piecewise constant and at most n+2.
* Cor. 4: `N <= n+3`.
* Cor. 5 assumes a common λ>1 with q_i in {p_i, λp_i} and an expansion.
* Cor. 7: nonemptiness of intersections is monotone (Kirszbraun).
* Thm 3: the weighted boundary volume is monotone under smooth expansions.
* Remark 3 asks for opposite signs of the mixed derivatives of the total union and intersection
  volumes in E^{4k}, expressed as weighted sums of wall derivatives.
* Theorem 2 as printed needs care with coincident power facets under the closed-wall convention.
  See the direct proof of the integrated formula in the report.

**Gorbovickis 2014.**
* Thm 1.3: KP holds if, in the initial configuration, the intersection of every pair of balls meets at most
  `d+1` other balls. Cor. 1.4 is the version with interior points.
* The mechanism:
  * Lemma 3.1 = BC Cor. 6.
  * Cor. 3.2 gives `π^k Vol_n` as a `k`-th `s`-derivative.
  * Lemma 3.3 assumes n≥3 and k≥0, with n halfspaces in E^{n+2k}. It proves nonnegativity
    of the (k+1)-st derivative. For walls the substitutions are n=d+1 and k replaced by k−1.
  * Lemmas 4.3 and 5.1 and Cor. 5.3 run this along Alexander's motion. That motion keeps the points affinely
    independent after perturbation in E^{d+2k} with d+2k ≥ N−1. See pp. 9-10 for the limit.
  * Kirszbraun propagates "niceness" along the motion.

**Cheng-Tan-Zheng 2011.** For every `d >= 2` there are configurations of `(d+1)^2` points in `E^d` with
`q` an expansion of `p` but no continuous expansion in dimension `< 2d`.

**Aishwarya-Li 2026 (v2).** The abstract says majorisation is preserved under Gaussian convolution for `n <= 2`,
with partial results in higher dimensions, and that this implies "several principal known cases" of KP. Which
cases are covered is **not** checked here, and we claim nothing about them.

## 3. Separation of our results from prior art

| Our item (report §) | Relation to prior art | Status |
|---|---|---|
| Prop. C1: `jrank(all) <= d+2` ⇒ KP (unions and intersections) (§6) | Immediate from BC Lemma 1 + Remark 1. BC Cor. 3 is the special case where the affine map is the identity. | **N0** |
| Lemma C2: `jrank = rank(G+G') = dim(col G + col G')`; `n_+(G'−G) >= jrank − rank G` and `n_-(G'−G) >= jrank − rank G'` (§6) | elementary linear algebra; no prior statement found | N1_provisional (minor) |
| Cor. C3: `n_+(G'−G) <= 2` or `n_-(G'−G) <= 2` ⇒ KP (§6) | reformulation of BC Remark 1 through Lemma C2 | N1_provisional (minor; substance is BC) |
| Remark C4 / E3: `jrank <= d+2` is not necessary for a monotone motion in `R^{d+2}` (§6) | trivial observation, certified exactly | N0-level |
| Theorem A | The local joint-rank proposal is credited to #599. The proof combines the unperturbed lift with the derivative mechanism of Gorbovickis, using distributions to dispense with his independence perturbation. BC §2 relates its lift to Alexander. | N1_provisional |
| Cor. A1: Theorem A ⇒ Gorbovickis Thm 1.3 (§4) | recovers known result | N0 |
| Prop. A2 / E2: influence sets defined by the wall disk (halfspace cuts or ball touches) are not monotone under expansion; triple-intersection sets are (BC Cor. 7) (§4) | no prior statement found | N1_provisional (small) |
| Prop. A3 | A negative wall derivative at affine rank d+3, including an exact example on the actual interpolation. No sign conclusion for the weighted sum. | N1_provisional |
| **Theorem B**: radial (lower-bound-only) criterion. Local joint rank up to `d+4` is allowed when every influencing ball strictly power-owns the radical foot along the motion. For `d ∈ {3,4}` there is no rank condition. (§5) | The idea is the #599 "radial convexity" lead. We give the precise form, a proof, and its limit `b >= 2k−4`. | N1_provisional (credit for the idea: #599 author) |
| Lemma B2 | Polynomial cyclic identity for all triples and radical-center interpretation for noncollinear triples. | N0-level algebra, N1_provisional application |
| E1 | Theorem A applies outside the count bound and the global lift test. BC Remark 1 applies via straight interpolation. | illustration |

## 4. Explicit non-claims

* This report does not resolve unrestricted KP. No priority or verification claim is made about recent preprints.
  In particular see the [d+5 result](https://arxiv.org/abs/2611.41086) and the
  [proposed spherical-cap proof](https://hexagonmath.org/2612.04790v1).
  The endpoint integral is also explicit in [equations (2.7)-(2.8)](https://arxiv.org/pdf/2611.41086#page=4).
* We claim no priority for: Csikós' formula; the BC motion; BC Theorem 1, Remark 1, Cor. 3, Cor. 4, Cor. 5,
  Cor. 7; the `(d+2k)`-dimensional `s`-derivative mechanism (Gorbovickis / BC Remark 3); Kirszbraun's theorem.
* Theorems A and B are proved for **unions** only. The intersection analogue (farthest-point walls) is not
  treated.
* The original search did not separate B from A on complete configurations. The additional examples
  in the revised report give a separation of the conditions.
