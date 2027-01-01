# Belyi–Syzygy Master Criterion and Certified Obstructions

**Status.** The Lean file (`import Init` only) was built here with Lean 4.36.0, and its build, `leanchecker` replay and axiom audit are re-run in [CI](../../.github/workflows/belyi-syzygy-master-criterion-ci.yml). The Lean statements have not been independently read against this prose and nothing here is peer reviewed. The *proved* content is: the master equivalence (rational/linear arithmetic), the slope–scale inequality, the two reciprocal-gap theorems for Fermat–Catalan and Beal, the polynomial identities, and the van Doorn and Pell constructions. The tables that attach `(d, w)` to Erdős problems and the Chebyshev/elliptic `Q > 1` values are model bookkeeping and conditional statements, as flagged where they appear. Priority is unconfirmed (see References).

Every effective `abc`-type deduction from a rational map or polynomial identity comes down to one comparison: whether the logarithmic height beats the weighted radical cost of the reduced fibres. When the degree weight is $d$ and the radical weight is $w > 0$, the certificate quality is $Q_{\mathrm{syz}}(\Phi; S \mid d, w) = d / w$ and its defect surplus is $\Delta = d - w$. On $\mathbf{P}^1$, Riemann–Hurwitz fixes the reduced cardinality of the three fibres above $\{0, 1, \infty\}$ at $\#Z = D + 2 + R_{\mathrm{out}}$, so charging marked-factor savings $s$ against $\#Z$ leaves $w = D + 2 + R_{\mathrm{out}} - s$ and yields the master equivalence:

$$Q_{\mathrm{syz}}(\Phi; S) > 1 \iff s > 2 + R_{\mathrm{out}} \qquad (w > 0,\ d = D).$$

On a smooth curve of genus $g_X$, the same balance shifts by $-2 g_X$, giving $w = D + 2 - 2 g_X + R_{\mathrm{out}} - s$ and $Q_{\mathrm{syz}} > 1 \iff s > 2 - 2 g_X + R_{\mathrm{out}}$. For a Belyi map ($R_{\mathrm{out}} = 0$), a strict certificate exists if and only if total savings exceed $2$; on integral inputs where $\infty$ is marked at saving $1$, that reduces to finite savings $s_{\mathrm{fin}} > 1$.

This study formalises the algebraic and arithmetic spine of that criterion in a single self-contained Lean 4 module (`import Init` only, zero Mathlib) paired with an exact-$\mathbb{Q}$ Python consistency oracle. It proves the master equivalence, the slope–scale inequality and its sharpness, the universal sharp reciprocal gaps for Fermat–Catalan and Beal, concrete polynomial and Belyi syzygy families (including all-order Chebyshev identities and elliptic duplication on $y^2 = x^3 - x$), and two arithmetic constructions: moving-step square collapse (realised by an unbounded van Doorn family of powerful 3-term arithmetic progressions) and the exponent-two Pell obstruction excluding any uniform constant for three consecutive powerful parts.

## Scope and boundary of verification

The Lean kernel proves every rational inequality, three-fibre balance, universal reciprocal gap, commutative-ring polynomial identity, residual degree certificate, and infinite Pell/van Doorn arithmetic construction listed below, with `Init` as the sole import and standard axioms only. What stays outside the Lean file is equally explicit: the upstream analytic height bounds (such as explicit `abc` inequalities and their constants), Granville's general existence construction of rational Belyi maps from arbitrary Galois-stable lists, and any finiteness or Northcott descent from bounded scale to finite solution sets. Those enter as explicit hypotheses in the certificate statements rather than unverified axioms.

## 1. Master inequality, sharpness, and orbifold balance

Let a certificate at scale $L \ge 0$ satisfy the height lower bound $h \ge d L - a_0$ and radical upper bound $\rho \le w L + b_0$, together with an `abc`-type slope bound $h \le \lambda \rho + E$ ($\lambda \ge 0$). Subtracting the estimates gives the master slope–scale inequality (`master_slope_scale_inequality`):

$$(d - \lambda w)\, L \le E + a_0 + \lambda b_0.$$

Three structural consequences are formalised alongside it:

1. **Explicit cutoff (`master_explicit_cutoff`):** whenever $d - \lambda w > 0$, the scale satisfies $L \le (E + a_0 + \lambda b_0) / (d - \lambda w)$.
2. **Exact sharpness (`master_inequality_sharpness`):** whenever $d \le \lambda w$ (in particular at the boundary $Q_{\mathrm{syz}} = 1$ with $\lambda = 1$), for every nonnegative error budget $E, a_0, b_0 \ge 0$ and every scale $L \ge 0$, the exact point $(h, \rho) = (d L, w L)$ satisfies all three hypotheses simultaneously. No scale bound can follow from the certificate inequality alone at or below equality.
3. **Admissible slope loss (`exists_admissible_loss_iff`, `exists_abc_loss_iff_quality_gt_one`):** for $w > 0$, there exists a rational loss $\varepsilon > 0$ with $(\lambda_0 + \varepsilon) w < d$ if and only if $\lambda_0 w < d$ (witnessed by $\varepsilon = (d - \lambda_0 w)/(2 w)$); at $\lambda_0 = 1$, a positive `abc` loss works if and only if $Q_{\mathrm{syz}} > 1$.

For three fibres with cardinalities $n_0, n_1, n_2$ and ramification excesses $e_0, e_1, e_2$ satisfying $n_i + e_i = D$ and $e_0 + e_1 + e_2 + R_{\mathrm{out}} = 2 D - 2 + 2 g_X$, `riemann_hurwitz_genus_balance` derives $n_0 + n_1 + n_2 - s = D + 2 - 2 g_X + R_{\mathrm{out}} - s$, which feeds directly into `belyi_syzygy_master_criterion` and its Belyi, affine, and three-point orbifold canonical degree (`orbifold_canonical_three_points`) corollaries.

## 2. Classical Diophantine and Erdős families: two proved gaps and model bookkeeping

Two universal natural-number gap theorems are proved in full rather than checked at single witnesses:

- **Fermat–Catalan sharp gap (`fermat_catalan_sharp_gap`):** for all positive integers $p, q, r$, if $1/p + 1/q + 1/r < 1$ then $1/p + 1/q + 1/r \le 41/42$, attained at $(2, 3, 7)$ with $Q_{\mathrm{syz}} = 42/41$.
- **Beal sharp gap (`beal_sharp_gap`):** for all integers $p, q, r \ge 3$ other than $(3, 3, 3)$, $1/p + 1/q + 1/r \le 11/12$, attained at $(3, 3, 4)$ with $Q_{\mathrm{syz}} = 12/11$.

**The rows from Hall onward are bookkeeping, not recovered results.** In the Lean file and the oracle each row is a closed rational evaluation such as `Qsyz 2 (3/2) = 4/3` or `Qsyz 1 (1/2) = 2`. The weights $(d, w)$ are the ones the model *assumes* for the named problem; the meaning of the savings $s$ ("marked-factor savings", "$r$-full factors") is not formalised, and nothing derives $(d,w)$ from the statements of Erdős #364, #936, #977 and so on. Only the Fermat–Catalan and Beal rows are proved number theory.

| Family / problem | Certificate $(d, w)$ | Exact $Q_{\mathrm{syz}}$ | Strictness criterion / notes |
|---|---|---|---|
| Fermat–Catalan ($1/p+1/q+1/r < 1$) | $(1, 41/42)$ | $42/41$ | Universal sharp gap at $(2,3,7)$ |
| Beal ($p, q, r \ge 3$, not $(3,3,3)$) | $(1, 11/12)$ | $12/11$ | Universal sharp gap at $(3,3,4)$ |
| Hall ($0 < \lvert x^3 - y^2 \rvert \le \lvert x \rvert^\beta$) | $(3, 5/2 + \beta)$ | $6 / (5 + 2\beta)$ | Strict iff $\beta < 1/2$; collapses to $1$ at $\beta = 1/2$ |
| Erdős #364 (three consecutive powerfuls) | $(2, 3/2)$ | $4/3$ | Adjacent pair gives $(1, 1) \to 1$ |
| Erdős #936 ($2^n \pm 1$ or $n! \pm 1$ powerful) | $(1, 1/2)$ | $2$ | Half-degree saving on a single powerful neighbour |
| Erdős #977 / #393 (allowance $1/4$) | $(1, 1/4)$ | $4$ | Zero leading cost with explicit $1/4$ allowance |
| Erdős #367 / unequal shifts ($t$ $r$-full factors) | $(D, D + 1 - t(1 - 1/r))$ | $D / (D + 1 - t(1 - 1/r))$ | Strict iff $t(1 - 1/r) > 1$ |
| Binomial block ($k+1$ $r$-full factors, $D=2^{k-1}$) | $(D, D - k + (k+1)/r)$ | $D / (D - k + (k+1)/r)$ | Strict iff $k(r - 1) > 1$ |
| Erdős #935 (closed block full part $\ge n^{2+\eta}$) | $(D, D - \eta/2)$ | $2D / (2D - \eta)$ | Strict iff $\eta > 0$ |
| Erdős #208 explicit block ($D \ge 2$) | $(D, D - 1)$ | $D / (D - 1)$ | Strict for all $D > 1$ |
| Many-term `abc` arity threshold ($s$ terms) | $C_s = \binom{s-1}{2}$ | $k / (s C_s)$ | Strict iff $k > s C_s$: $k \ge 4, 13, 31, 61$ for $s = 3, 4, 5, 6$ |

## 3. Concrete polynomial and Belyi syzygy families

Every polynomial identity below is proved in `BelyiSyzygyMaster.lean` over an arbitrary commutative ring (`[Lean.Grind.CommRing R]`), while the symbolic univariate ring `ZPoly` certifies the exact residual degrees and leading coefficients in $\mathbb{Z}[X]$, and the Python oracle independently checks polynomial separability via $\gcd(S, S') = 1$ in $\mathbb{Q}[X]$ alongside general binomial blocks $k = 1, \dots, 6$ and Chebyshev orders $j = 1, \dots, 8$.

| Syzygy family | Exact identity | Degree / support data | Exact $Q_{\mathrm{syz}}$ |
|---|---|---|---|
| Block $k = 2$ | $(X - 1)(X + 1) + 1 = X^2$ | $D = 2$, $\deg B_2 = 0$ | $4/3$ (3 powerful) |
| Block $k = 3$ | $X(X + 2)^3 + (2X + 3) = (X + 1)^3(X + 3)$ | $D = 4$, $\deg B_3 = 1$, lead $2!$ | $4/3$ (4 powerful) |
| Block $k = 4$ | $X(X + 2)^6(X + 4) + (6(X+2)^4 - 4(X+2)^2 + 1) = (X + 1)^4(X + 3)^4$ | $D = 8$, $\deg B_4 = 4$, lead $3!$ | $16/13$ (5 powerful) |
| Unequal shifts $\{0, 1, 3\}$ | $X^2(X + 3) + (3X + 1) = (X + 1)^3$ | $D = 3$, $\deg B = 1$, lead $3$ | $6/5$ (3 powerful) |
| Chebyshev all orders ($j \ge 1$) | $T_j(X)^2 = 1 + (X^2 - 1) U_{j-1}(X)^2$ | $D = 2j$, $2j + 1$ simple finite roots | $1$ for the identity itself (Mason–Stothers equality); $4j / (4j - 1)$ **only if** a saving $s = 5/2$ is granted (see below) |
| Elliptic duplication ($y^2 = x^3 - x$) | $(X^4 - 6X^2 + 1)^2 + 16X^2(X^2 - 1)^2 = (X^2 + 1)^4$ | $D = 8$, $R_{\mathrm{out}} = 0$, $9$ simple finite roots | $16/15$ triple and $8/7$ quartic-only **conditional on the assumed saving $s = 5/2$**; $1$ outer pair (pre-squaring $D=4, R_{\mathrm{out}}=2$ gives $8/11 < 1$) |
| Quadratic discriminant | $(2aX + b)^2 = 4a(aX^2 + bX + c) + (b^2 - 4ac)$ | $D = 2$, $w = 3 - t(1 - 1/r)$ | $2 / (3 - t(1 - 1/r))$, strict iff $t(1 - 1/r) > 1$ |
| Pair $X^2 \pm 1$ | $1 + (X^2 - 1)(X^2 + 1) = X^4$ | $D = 4$, $R_{\mathrm{out}} = 0$, $s = 3$ | $4/3$ (both powerful) |

**Conditional status of the $Q > 1$ entries.** For $T_j^2 = 1 + (X^2-1)U_{j-1}^2$ the support has $n_0 = 2j+1$ distinct finite roots, so $D = 2j = n_0 - 1$ is equality in Mason–Stothers and the radical quality of the polynomial identity is exactly $1$. The value $4j/(4j-1)$ appears only after adding the saving $s = 5/2$ by hand, i.e. the theorem `chebyshev_quality_all_orders` proves $2j/(2j + 2 - 5/2) = 4j/(4j-1)$ for that assumed number. Nothing in the Lean file or the oracle links $s$ to the factors $\{X-1, X, X+1\}$ (and $(X^2-1)U_{j-1}^2$ is not a square, so a "triple with $r = 2$" is not the shape of this identity). $Q > 1$ for the Chebyshev and elliptic rows is therefore conditional on an arithmetic hypothesis that is not formalised or proved here. The same applies to the elliptic $16/15$ and $8/7$.

Notice how the elliptic duplication family exposes the role of $R_{\mathrm{out}}$ directly: before squaring the quotient $x(2P) = (x^2+1)^2 / (4x(x^2-1))$, degree $4$ carries $R_{\mathrm{out}} = 2$, so the triple saving $s = 5/2$ fails $s > 2 + R_{\mathrm{out}} = 4$ and yields $Q_{\mathrm{syz}} = 8/11 < 1$. Squaring eliminates the outer ramification ($R_{\mathrm{out}} = 0$), restoring $s = 5/2 > 2$ and lifting the quality to $16/15$ (or $8/7$ on the quartic factor alone, whose factorisation $(X^2 - 2X - 1)(X^2 + 2X - 1)$ is also certified).

## 4. Two certified arithmetic obstructions

Where the master criterion hits equality $Q_{\mathrm{syz}} = 1$, the obstacle is not an artefact of sloppy estimation; in both cases below, an infinite explicit arithmetic family sits directly on the boundary.

1. **Moving-step square collapse (`moving_step_r2_criterion`, `vd_infinite_powerful_3ap`):** for $(X - d)(X + d) + d^2 = X^2$ with $r = 2$ and $d \le X^\theta$, the radical weight is $3/2 + \theta$, so $Q_{\mathrm{syz}} = 2 / (3/2 + \theta) > 1 \iff \theta < 1/2$. Sub-square-root steps succeed (for instance $\theta = 1/3 \to 12/11$ and $\theta = 1/4 \to 8/7$), while at the square scale $\theta = 1/2$, $Q_{\mathrm{syz}} = 1$. Starting from $(u_0, v_0) = (3, 1)$ on $u^2 - 7 v^2 = 2$ and iterating $(u, v) \mapsto (8u + 21v, 3u + 8v)$, every index $n = 7m + 3$ satisfies $7 \mid v_n$, producing an unbounded van Doorn 3-term arithmetic progression of powerful integers
   $$\big((u_n - 2)^2,\ (u_n - 1)^2,\ u_n^2 - 2 = 7^3 (v_n / 7)^2\big)$$
   with step $d_n = 2 u_n - 3$ right at the square scale $\theta = 1/2$. This explains why consecutiveness in the powerful sequence cannot be decided by this identity alone without an additional small quantity detecting gap emptiness.
2. **Exponent-two uniform-constant failure for three consecutive terms (`pell8_hensel_lift`, `erdos_935_no_uniform_constant`):** at $r = 2$, two powerful factors give $Q_{\mathrm{syz}} = 1$ (`affine_exponent_two_boundary`). On the Pell equation $x^2 - 8 y^2 = 1$, starting from the branch $(x, y) = (3, 1)$ ($x \equiv 3, y \equiv 1 \pmod 5$, $5 \mid x^2 + 1$) and the norm-one unit $U_0 = 19601 + 6930\sqrt{8}$, taking iterated fifth powers advances the $5$-adic valuation of the $\sqrt{8}$-coordinate by $1$ per step via $5v + 160v^3 + 1024v^5$ (`pell8_pow5_snd_formula`, `pell8_units`). Multiplying by a level-$5^{k+1}$ unit shifts $(x^2 + 1)/5^{k+1}$ by $+3 \pmod 5$ (`pell8_advance`), yielding a complete $5$-adic Hensel lift with $5^{2(j+1)} \mid x^2 + 1$ for every $j \ge 0$. Setting $n = 8 y^2 = x^2 - 1$ and $z = 2 x y \cdot 5^{j+1}$ gives $z^2 \mid n(n+1)(n+2)$ and $z^2 > C n^2$ for arbitrarily large $n$ and every prescribed constant $C \in \mathbb{N}$. This proves only the case of exactly three consecutive integers with the bound $z^2 > C n^2$ (`erdos_935_no_uniform_constant`); for longer blocks the comparison scale changes and nothing is claimed.

Relation to existing material: Erdős #935, #364, #936, #977 and #393 are also treated in [`studies/abc-erdos-closures`](../abc-erdos-closures/README.md) (abc-conditional proofs), [`studies/effective-abc-bounds`](../effective-abc-bounds/README.md) and [`studies/affine-zpoly-counterexample`](../affine-zpoly-counterexample/README.md), and FormalConjectures already records #935 `ell_two` as solved. This study does not claim to improve any of those; what it adds is the single-criterion bookkeeping above and the Pell $5$-adic lift for three consecutive terms. The Lean file's comment cites the label "#938" for the moving-step obstruction; that label is not verified here.

## 5. Verification and reproduction

### Files

- [`BelyiSyzygyMaster.lean`](BelyiSyzygyMaster.lean) — Pure-Init Lean 4.36.0 formalization (60 public theorems, zero Mathlib).
- [`CheckAxioms.lean`](CheckAxioms.lean) — `#print axioms` audit covering all 60 public theorems.
- [`axioms_audit.txt`](axioms_audit.txt) — real `#print axioms` output of `CheckAxioms.lean`, regenerated and diffed in CI.
- [`verify_belyi_syzygy.py`](verify_belyi_syzygy.py) — exact-$\mathbb{Q}$ consistency oracle (zero floats, zero bare `assert` nodes, 39 negative controls). It re-checks the algebra, the polynomial identities, squarefreeness and the Pell/van Doorn arithmetic; its section 1 is the same linear algebra as the Lean theorems and its negative controls only mutate those constants, so it is not an independent verification of the model inputs.
- [`expected_output.txt`](expected_output.txt), [`SHA256SUMS`](SHA256SUMS) — oracle output compared in CI; checksums.
- [`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml) — Pinned Lean 4.36.0 pure-`Init` build metadata.

### Reproduce locally

```sh
# 1. Build, replay in leanchecker, axiom audit (CI does the same)
lake build
lake env leanchecker -v BelyiSyzygyMaster
lake env leanchecker --fresh BelyiSyzygyMaster
lake env lean -DwarningAsError=true CheckAxioms.lean | diff - axioms_audit.txt

# 2. Exact-Q Python oracle across the three strict interpreter modes
python3 -I -B verify_belyi_syzygy.py | diff - expected_output.txt
python3 -I -O -B verify_belyi_syzygy.py | diff - expected_output.txt
python3 -I -B -W error verify_belyi_syzygy.py | diff - expected_output.txt
```

## References

- R. C. Mason, *Diophantine equations over function fields* (1984), and W. W. Stothers, *Polynomial identities and Hauptmoduln* (1981): the function-field abc (Mason–Stothers) inequality.
- G. V. Belyi, *On Galois extensions of a maximal cyclotomic field* (1979), and A. Granville, *ABC allows us to count squarefrees* (1998): Belyi maps and abc-type radical estimates.
- M. Hall, *The Diophantine equation $x^3 - y^2 = k$* (1971): Hall's conjecture.
- J. van Doorn's construction of arithmetic progressions of powerful numbers (as used in the Erdős-problem discussions).
- Erdős problems pages for #364, #367, #935, #936, #977, #393 and #208 ([erdosproblems.com](https://www.erdosproblems.com)); Google DeepMind FormalConjectures.
- Sibling studies: [`abc-erdos-closures`](../abc-erdos-closures/README.md), [`effective-abc-bounds`](../effective-abc-bounds/README.md), [`affine-zpoly-counterexample`](../affine-zpoly-counterexample/README.md).

Exact citations for the van Doorn construction and for the Erdős-page statements have not been checked against the sources; treat this list as pointers, not verified bibliography.
