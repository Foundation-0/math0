# Bapat–Gurvits stability and two exact certificates

A square table gives a weight to each person and job. Give everyone a different job, multiply the weights in the assignment, and add those products over all assignments. This sum is the permanent. If every row and column totals one and all weights are nonnegative, the uniform table has the smallest permanent.

Let $V$ be the sum of squared differences from the uniform table. The proof below raises the guaranteed minimum by a factor of $e^{V/39}$. The determinant version gives $e^{V/40}$ for positive semidefinite inputs. Here each matrix has diagonal sum one and the matrices add up to the identity.

Two exact certificates concern a sliding strip and a route to a goal. On a fixed red and blue strip, a second change of size $t^2$ combines with the first change of size $t$ to lower the worst overlap by order $t^3$. On a 32-state graph, a route from each state caps its estimate. The estimates attain those caps and sum to $217/2$.

## General theorems

The [Lean source](../../lean/Math0/BapatGurvitsSharpening.lean) proves the statements in this section. The matrix results use the namespace `BapatGurvitsStability`. The mixed discriminant `mixed A` is the coefficient of $z_1\cdots z_n$ in $\det(\sum_i z_i A_i)$. Here $V=\sum_i\|A_i-I/n\|_F^2$, where the squared Frobenius norm adds the squared magnitudes of every entry.

### The matrix bound

The induction eliminates one variable at a time. Its retained coefficient `cc` stays at or above $1/38$. For a weighted matrix sum, the general proof carries entrywise variation through the change of basis. When all inputs are diagonal, each column gives a probability distribution, and a logarithmic bound on its change gives the smaller denominator. A limit from positive definite inputs covers singular matrices.

```lean
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

theorem cc_ge {n : ℕ} (hn : 2 ≤ n) : 1 / 38 ≤ cc n

theorem exponential_bound (n : ℕ) (hn : 2 ≤ n)
    (A : Fin n → Mat n) (hp : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1) :
    (mixed A).im = 0 ∧
      (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp (varianceSum A / 40) ≤ (mixed A).re

theorem exponential_diagonal39 (n : ℕ) (hn : 2 ≤ n)
    (A : Fin n → Mat n) (hp : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (hoff : ∀ i j k, j ≠ k → A i j k = 0) :
    (mixed A).im = 0 ∧
      (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp (varianceSum A / 39) ≤ (mixed A).re

theorem permanent_bound39 (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp ((∑ i, ∑ j, (A i j - 1 / n) ^ 2) / 39) ≤
      A.permanent
```

The permanent is recovered by turning each row into one diagonal matrix. The two unit marginals become trace one for each matrix and sum equal to the identity. The prefactor $n!/n^n$ is attained by the uniform table. For $V>0$, the smaller denominators give a larger lower bound than the upstream denominator $50$.

### The overlap upper bound from contact inequalities

A contact is a shift that attains the original maximum. Let $e$ bound all inward changes in height and let $d$ be the drop in the peak, measured in cell units. In the order $6,30,15,18,19,28$, write the mean inward changes as $g,l,u,v,w,h$. Let $A$ and $B$ be the integrals of aligned products for the cell pairs $(15,18)$ and $(15,19)$.

The contact at $-10$ gives $d\le eh$. Balance combines the rows for shifts 4 and 6. The pointwise box gives $A\ge e(u+v-e)$ by integrating the product of the two unused margins. The theorem `Erdos36Overlap.cubic` combines these and the remaining contact inequalities over the reals.

```lean
theorem cubic (e d g l u v w h A B : ℝ)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hg : 0 ≤ g) (hl : 0 ≤ l) (hA : 0 ≤ A)
    (k10 : d ≤ e*h) (k46 : g+h+3*l+2*d ≤ B)
    (k12 : g-u+v-h+d ≤ e*(g+l)) (k8 : u-w-l+d ≤ 0)
    (k3 : w+h+A+d ≤ v)
    (hu : B ≤ e*u) (hw : B ≤ e*w) (hbox : e*(u+v-e) ≤ A) :
    (2 + 14*e + e^2)*d ≤ e^3
```

Under these hypotheses the drop is at most $e^3/(2+14e+e^2)$. The finite calculation below checks the contact coefficients for the chosen word and tests the construction across its interval.

## Exact rational certificates

The [verifier](verify_certificates.py) checks signed overlaps, exchange weights and flow using integers and exact fractions. The general Lean implications and these calculations have separate inputs and checks. The verifier also retains the supplied checks for induction budgets, stochastic matrices, estimation, prime tails, spectral probes, Walsh sums and marked scores.

### Erdős 36 on a fixed support

The word is `1111101000010000001010001111111100`. Cell heights give red density, and their complements on the strip give blue density. Red and blue each have mass 17 in cell units. A signed shift $s$ contributes the integral of red at $x$ times blue at $x+s$, with both densities taken as zero outside the strip. The original peak is 8.

Split each cell into thirds and use $a+t w+t^2 y$ for the new red profile. Indices start at zero. Cells outside $\{4,6,15,17,18,19,28,30\}$ stay fixed.

| Cell | $w$ on thirds | $y$ on thirds |
|---|---|---|
| 4 | $(-1,-2,0)$ | $(-6,-6,-6)/100$ |
| 6 | $(0,0,0)$ | $(0,0,0)$ |
| 15 | $(1,2,0)$ | $(2,2,2)/100$ |
| 17 | $(0,0,0)$ | $(208,58,58)/100$ |
| 18 | $(0,0,-3)$ | $(-51,-51,-51)/100$ |
| 19 | $(2,0,1)$ | $(0,0,0)$ |
| 28 | $(0,0,0)$ | $(0,0,-150)/100$ |
| 30 | $(0,0,0)$ | $(-3,-3,-3)/100$ |

At $s=-10$, only the pair $(28,18)$ contributes to the improvement. The verified peak drop in cell units for $0<t\le 1/8192$ is

$$
\Delta(t)=\frac{(3t+51t^2/100)(3t^2/2)}{3}=\frac32t^3+\frac{51}{200}t^4.
$$

For each of the other knots, subtract its overlap polynomial from the one for $-10$. Factor out the leading power of $t$. The constant coefficient exceeds the sum of the absolute higher coefficients weighted by the corresponding powers of $1/8192$, so the gap is strict throughout the interval.

The overlap is affine between adjacent knots and zero outside the width of the strip. Checking 203 signed knots therefore covers every real shift.

Both directions preserve mass and move inward. The verifier solves the two exchange equations and checks that the size of their combined correction is strictly below the reserve $1/51$ for each distance throughout the interval. The resulting positive weights give the complementary profile. Complementing reverses the lag and preserves the real peak.

At $t=1/8192$, the normalized improvement $\Delta(t)/17$ is $2457651/15312238733059686400$. In the same units the upstream drop is $(t^4+3t^6)/17$. The ratio of the improvements exceeds 12288. The largest height change is proportional to $t$ near zero, so the construction reaches cubic order in that change. The sharp leading constant and the unrestricted Erdős 36 problem remain open here.

### The 32-state routing linear program

The states are $(x,y,m)\in\{0,1,2,3\}^2\times\{0,1\}$ and the goal is $o=(0,0,0)$. A mode change costs one. In mode 0 the moves $(\pm1,0)$ cost one and $(-1,-1)$ costs $3/2$. In mode 1 the moves $(0,\pm1)$ cost one and $(-1,0)$ costs two. Moves leaving the grid are omitted.

The linear program maximizes $\sum_s f(s)$ under $f(o)=0$ and $f(s)-f(v)\le c_{sv}$ for every directed edge. The two coordinate orders give feasible estimates whose pointwise maximum totals $203/2$. Lock the states already connected to the goal by edges where the estimate drops by the full edge cost. Raise all other states by the smallest slack on an edge into the locked set.

| Estimates | States raised | Increase per state | Total |
|---|---:|---:|---:|
| Maximum of the two coordinate orders | | | $203/2$ |
| First increase | 9 | $1/2$ | $106$ |
| Second increase | 5 | $1/2$ | $217/2$ |

At the end every state has a tight path to the goal. Its path cost equals its estimate. Any feasible $f$ is bounded by that path cost at its start. Route one unit from each state other than the goal along these paths. With flow $y_{sv}\ge 0$ on each edge, every state other than the goal has net outflow one and the goal has net inflow 31. Thus

$$
\sum_s f(s)=\sum_{(s,v)}y_{sv}(f(s)-f(v))\le\sum_{(s,v)} y_{sv}c_{sv}=217/2.
$$

The final estimates attain this bound, and the paths prove optimality state by state. The verifier rebuilds the edges, checks feasibility, finds tight paths, and checks flow conservation and cost. The Lean theorem `OneSidedEstimation.lossGap` concerns squared prediction error, a separate objective.

## Other namespaces carried by this module

These are separate results, not steps of the permanent or overlap proof. Their primary sources in this package are the named Lean namespaces and exact verifier, not external priority claims. No original upstream attribution for these additional namespaces is recorded in the supplied module; any external provenance should be added when established.

### One-sided estimation

For the plug-in estimator of a fixed quadratic risk, `OneSidedEstimation.plugInLoss` identifies the excess risk with a scalar multiple of `tax D x = (x/(D-2x))^2`, provided the denominators are positive. The quadratic majorant in `majorant` touches at $b$ and has double contact at $-a$; `cappedTax` bounds its expectation for a mean-zero finite distribution with upper endpoint $b$, and a variance cap $ab$ (or zero variance price). The two-point distribution attains the bound under the stated assumptions. `oneSided` gives the lower-endpoint bias penalty $V+(V/(u-m))^2$ for a distribution bounded in $[l,u]$ with mean $m<u$. `lossGap` is an exact squared-loss primal/dual identity using flow balance, not the linear routing objective above. See `verify_tax` and `verify_quotient` in the bundled verifier for finite examples, including the specific two-versus-three sample comparison; it is not a universal sample-complexity result.

### Prime and spectral inequalities

`PrimeSpectralBounds.prime_step` proves the local quadratic bound for three successively increasing primes $3<a<p<q$, and `prime_tail` telescopes it on an arbitrary strictly increasing prime sequence. Its lower coefficient is 7 with the explicit boundary payment. The same namespace proves identities for flipping the sign at the origin of a finite additive group: `switch_moment` gives an exact convolution moment, and `switch_main` proves nonzero visibility of real sign characters when the cardinality exceeds two, with the stated character hypotheses. These are distinct from the verifier's `verify_b` exact finite pivot and tail comparisons (including the prime-indexed form, eight-dimensional cyclic probe census, and particular Jacobi gap). They are not claims that every continuum spectral limit or prime infimum has been formalized. Source: the named definitions and the recurrences in `verify_b`, including its explicit prime indices and Jacobi coefficients.

### Walsh peak and exchange bounds

`WalshPeak.Exchange` proves a rational trace exchange identity with an exact sum-of-Frobenius-squares remainder, and derives finite moment bounds under the specified symmetric-matrix, sign-flip and permutation hypotheses. `WalshPeak` proves finite layer sums and polynomial upper/lower indicators for integer hit counts, rational Parseval under column orthogonality, diagonal/operator moment inequalities under bounded level and multiplicity hypotheses, and an affine-plane obstruction for four oriented sign rows and an orthogonal fifth. `verify_c` recomputes finite examples for unnormalized Walsh eigenvalues of Boolean Cayley convolution; `verify_b` and `verify_d` also check finite Boolean function censuses and repairs. These are finite identities, bounds and explicitly enumerated fixtures, not a claim of a global best peak constant. Source: the Lean namespaces and `verify_b/c/d`.

### Mark (1,3) rational detector model

`Mark13` is a separate, conditional ingredient of the simple-or-double zeta-zero detector research. It defines a finite two-variable quadratic score (variables $t,z$), with the ordinary response projection, marked-row identity for every positive degree, residual norm $4426027/619934515200$, and response residual $-41t/7372800$. Completing squares in `score_gap` proves the exact maximum $128987643609263/132052724446327$ (about 97.678896176%) in `score_max`, attained at the specified pair. Its comparator $4061265542324/4157771773255$ is the finite baseline computed by `verify_d` using the index set [0,1,3,14]; it is not the full challenge leaderboard or a world-record claim. The second Mark13 section evaluates the polynomial marked integrals explicitly.

The ordinary-response study [Math0 #319](https://github.com/Foundation-0/math0/pull/319) establishes the separate RH-conditioned challenge fraction $1821503/1864813$. The later [Math0 #349](https://github.com/Foundation-0/math0/pull/349) uses 24 detectors and gives the stronger 97.678944493980% under the challenge RH foundation. Mark13 is only an intermediate finite algebra model: the module's own header says its matrix and response formulas are input definitions and the theorems assert no analytic limits. The verifier separately recomputes the 24-detector 576-entry Gram matrix from its stated kernel formulas and checks an enlarged 17-mark model with a least sufficient ordinary cutoff. The latter is a finite rational calculation, not a new Lean-verified challenge submission, a proof of RH, or a theorem about zeta zeros without the analytic bridge. Sources: the `Mark13` definitions and `verify_d`, with the two linked challenge studies for comparison.

## Why-Peel

| Test | Effect | Boundary |
|---|---|---|
| Retain the right information | Diagonal columns keep their own probability distributions, thirds align the two changing regions, and the full graph shows slack lost in coordinate projections. | The column comparison requires diagonal inputs. The overlap construction uses the fixed support. The routing graph is fixed. |
| Reverse the bound | The overlap construction supplies a drop and the contact inequalities bound it from above. The routing estimates supply a feasible total and the dual flow bounds it from above. | The overlap bounds match in order. The routing bounds agree exactly. |
| Check what fails if a hypothesis goes | Row sums alone permit zero permanent, as in the table with both rows $(1,0)$. On the fixed overlap support the upstream fixed direction stalls at the distance-ten contact. | The sharp matrix constants and the optimal coefficient of the cubic drop are undetermined here. |

## Attribution and scope

| Topic | Baseline and source | Contribution and evidence |
|---|---|---|
| Bapat–Gurvits | `1337isnot1337/solved-conjectures`, `BapatGurvitsStability` at `e0a95d728c13`. FarzanAhmedHossain contributed the Lean induction and the determinant-to-permanent reduction, with retained coefficient $1/48$ and final factor $e^{V/50}$. [Upstream proof](https://github.com/1337isnot1337/solved-conjectures/pull/2800) | The revised induction retains $1/38$. The general mixed bound has factor $e^{V/40}$ and the diagonal and permanent bounds have $e^{V/39}$. These are Lean theorems. The port keeps the upstream MIT notice. |
| Erdős 36 | WadeDavis's successive linear programs in `1337isnot1337/solved-conjectures` [PR #2929](https://github.com/1337isnot1337/solved-conjectures/pull/2929) supply the word, support, first direction and quartic example. [Pinned construction](https://github.com/1337isnot1337/solved-conjectures/blob/96964779233da8d4304de5b910a1bb21a2cd504f/research/erdos-36-minimum-overlap/successive-moves.md) | The new second direction gives a cubic drop with positive exchange weights. The verifier checks the word and the weights. Lean proves the upper bound from the stated contact inequalities. |
| Routing | Foundation-0's asymmetric graph and coordinate projection orders give the baseline $203/2$. [Graph source](https://github.com/Foundation-0/quotient-lp-bounds/blob/996108af84dd03598df1ffca43281a9c331faa72/studies/expedition-farkas-peeling/tropical_quotient_sheaf_bridge.py) | Two increases give $106$ and then $217/2$. Tight paths and matching flow certify the optimum for that graph by exact rational calculation. |

## Reproduce the checks

From the repository root, run the theorem build and kernel replay from `lean/`.

```sh
(cd lean && lake build Math0.BapatGurvitsSharpening)
(cd lean && lake env leanchecker --fresh Math0.BapatGurvitsSharpening)
python3 -I -B studies/bapat-gurvits-sharpening/verify_certificates.py
python3 -I -O -B studies/bapat-gurvits-sharpening/verify_certificates.py
python3 -I -B -W error studies/bapat-gurvits-sharpening/verify_certificates.py
```

The verifier modes each exit successfully with empty stderr and identical stdout. The stdout SHA-256 is `32dc5689c7176bf043f8fb02a9ab355e2793244b4945aa5c61e13416bef40976`. The theorem module contains 186 named proofs. Checking dependencies for all 472 module declarations yielded only `propext`, `Classical.choice` and `Quot.sound`.

## Lean declaration reference

The remaining declaration heads are reproduced below in source order within each topic. Definitions, section variables and proof bodies are available in the module.

<details>
<summary>Bapat–Gurvits stability</summary>

```lean
noncomputable def line (G : MvPolynomial σ R) (x e : σ → R) : Polynomial R

theorem eval_line (G : MvPolynomial σ R) (x e : σ → R) (t : R) :
    (line G x e).eval t = eval (fun j => x j + t * e j) G

theorem eval_smul_of_homogeneous {N : ℕ} {G : MvPolynomial σ R} (hG : G.IsHomogeneous N)
    (c : R) (x : σ → R) : eval (fun j => c * x j) G = c ^ N * eval x G

theorem line_degree_aux {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ k i).natDegree
        ≤ ∑ i ∈ s, k i ∧
      (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ k i).coeff
        (∑ i ∈ s, k i) = ∏ i ∈ s, b i ^ k i

theorem line_degree {N : ℕ} {G : MvPolynomial σ R} (hG : G.IsHomogeneous N) (x e : σ → R) :
    (line G x e).natDegree ≤ N ∧ (line G x e).coeff N = eval e G

theorem line_mul (F G : MvPolynomial σ R) (x e : σ → R) :
    line (F * G) x e = line F x e * line G x e

theorem line_add (F G : MvPolynomial σ R) (x e : σ → R) :
    line (F + G) x e = line F x e + line G x e

theorem line_X (i : σ) (x e : σ → R) :
    line (X i) x e = Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X

theorem line_C (a : R) (x e : σ → R) : line (C a) x e = Polynomial.C a

theorem line_zero (x e : σ → R) : line 0 x e = 0

theorem derivative_line [Fintype σ] (G : MvPolynomial σ R) (x e : σ → R) :
    (line G x e).derivative = ∑ j, Polynomial.C (e j) * line (pderiv j G) x e

theorem pow_card_le_prod_norm (s : Multiset ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ ρ ∈ s, δ ≤ ‖ρ‖) :
    δ ^ Multiset.card s ≤ ‖s.prod‖

theorem norm_eval_ge {N : ℕ} {G : MvPolynomial σ ℂ} (hG : G.IsHomogeneous N) (x e : σ → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ s : ℂ, -δ < s.im → eval (fun j => x j + s * e j) G ≠ 0) :
    ‖eval e G‖ * δ ^ N ≤ ‖eval x G‖

theorem homotopy {N : ℕ} {G : MvPolynomial σ ℂ} (hG : G.IsHomogeneous N) {e : σ → ℂ}
    (he : eval e G ≠ 0) {x : ℝ → σ → ℂ} (hx : Continuous x)
    (hreal : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, eval (fun j => x s j + (t : ℂ) * e j) G ≠ 0)
    (h0 : ∀ t : ℂ, 0 ≤ t.im → eval (fun j => x 0 j + t * e j) G ≠ 0) :
    ∀ t : ℂ, 0 ≤ t.im → eval (fun j => x 1 j + t * e j) G ≠ 0

theorem nonvanishing_core {N : ℕ} {G : MvPolynomial (Fin 3) ℂ} (hG : G.IsHomogeneous N)
    (h1 : ∀ z : ℂ, 0 < z.im → ∀ u v : ℝ, eval ![z, (u : ℂ), (v : ℂ)] G ≠ 0)
    (h2 : ∀ v : ℂ, 0 ≤ v.im → eval ![Complex.I, 0, v] G ≠ 0)
    (h2' : eval ![0, 0, (1 : ℂ)] G ≠ 0)
    (h3 : ∀ u : ℂ, 0 ≤ u.im → eval ![Complex.I, u, 0] G ≠ 0)
    (h3' : eval ![0, (1 : ℂ), 0] G ≠ 0) (z u v : ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    eval ![(z : ℂ), (u : ℂ), (v : ℂ)] G ≠ 0

structure Hyp {ι : Type*} [Fintype ι] (θ : (Fin 2 → ℝ) → ι → ℝ)
    (E : ℕ → MvPolynomial (Fin 2) ℝ) : Prop

theorem prod_sub_eq_sum_esymm {R : Type*} [CommRing R] (Z : R) (t : ι → R) :
    ∏ i, (Z - t i) = ∑ m ∈ Finset.range (Fintype.card ι + 1),
      (-1) ^ m * (Z ^ (Fintype.card ι - m) * eval t (esymm ι R m))

theorem esymm_homogeneous (m : ℕ) : (esymm ι ℝ m).IsHomogeneous m

theorem eval_ofReal {σ : Type*} (p : MvPolynomial σ ℝ) (w : σ → ℝ) :
    eval (fun j => (w j : ℂ)) (map (algebraMap ℝ ℂ) p) = ((eval w p : ℝ) : ℂ)

theorem eval_ofReal_esymm (m : ℕ) (t : ι → ℝ) :
    ((eval t (esymm ι ℝ m) : ℝ) : ℂ) = eval (fun i => (t i : ℂ)) (esymm ι ℂ m)

theorem eval_homogeneousComponent_of_scaling {σ : Type*} (h : MvPolynomial σ ℝ) (m : ℕ)
    (hs : ∀ (c : ℝ) w, eval (fun j => c * w j) h = c ^ m * eval w h) (w : σ → ℝ) :
    eval w (homogeneousComponent m h) = eval w h

noncomputable def form (ι : Type*) [Fintype ι] (E : ℕ → MvPolynomial (Fin 2) ℝ) (α β : ℝ) :
    MvPolynomial (Fin 3) ℂ

theorem Hyp.form_homogeneous (h : Hyp θ E) (α β : ℝ) :
    (form ι E α β).IsHomogeneous (Fintype.card ι)

theorem Hyp.eval_form (E : ℕ → MvPolynomial (Fin 2) ℝ) (α β : ℝ) (z u v : ℂ) :
    eval ![z, u, v] (form ι E α β) = ∑ m ∈ Finset.range (Fintype.card ι + 1),
      (-1) ^ m * ((z + α * u + β * v) ^ (Fintype.card ι - m) *
        eval ![u, v] (map (algebraMap ℝ ℂ) (E m)))

theorem Hyp.eval_form_real (h : Hyp θ E) (α β : ℝ) (z : ℂ) (u v : ℝ) :
    eval ![z, (u : ℂ), (v : ℂ)] (form ι E α β) =
      ∏ i, (z + α * u + β * v - (θ ![u, v] i : ℂ))

theorem Hyp.eval_form_ray (h : Hyp θ E) (α β : ℝ) (z c : ℂ) (w : Fin 2 → ℝ) :
    eval ![z, c * w 0, c * w 1] (form ι E α β) =
      ∏ i, (z + c * (α * w 0 + β * w 1 - (θ w i : ℂ)))

theorem Hyp.le_of_axes (h : Hyp θ E) {α β : ℝ} (hα : ∀ i, θ ![1, 0] i ≤ α)
    (hβ : ∀ i, θ ![0, 1] i ≤ β) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (i : ι) :
    θ ![u, v] i ≤ u * α + v * β

noncomputable def sumsEsymm (n k m : ℕ) : MvPolynomial (Fin n) ℝ

theorem sumsEsymm_symmetric (n k m : ℕ) : (sumsEsymm n k m).IsSymmetric

theorem eval_sumsEsymm (n k m : ℕ) (x : Fin n → ℝ) :
    eval x (sumsEsymm n k m) =
      eval (fun S : {S : Finset (Fin n) // S.card = k} => ∑ i ∈ S.1, x i) (esymm _ ℝ m)

theorem Hyp.sums (h : Hyp θ E) (k : ℕ) :
    ∃ E', Hyp (fun w (S : {S : Finset (Fin n) // S.card = k}) => ∑ i ∈ S.1, θ w i) E'

theorem sum_le_sum_tail {k : ℕ} (x : Fin n → ℝ) (hx : Monotone x) (j : Fin n)
    (hk : (Finset.Ici j).card = k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∑ i ∈ S, x i ≤ ∑ i ∈ Finset.Ici j, x i

theorem abel_nonneg: ∀ (n : ℕ) (c δ : Fin (n + 1) → ℝ), Monotone c →
    (∀ j, 0 ≤ ∑ i ∈ Finset.Ici j, δ i) → c 0 * ∑ i, δ i ≤ ∑ i, c i * δ i

theorem eval_deg_one {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous 1) (u v : ℝ) :
    eval ![u, v] F = u * eval ![1, 0] F + v * eval ![0, 1] F

theorem Hyp.sum_le (h : Hyp θ E) (hmono : ∀ w, Monotone (θ w)) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v = 1) (ψ D : ℝ → ℝ) (I : Set ℝ)
    (hψ : ∀ a ∈ I, ∀ b ∈ I, ψ a + D a * (b - a) ≤ ψ b)
    (hD : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → D a ≤ D b) (hI : ∀ i, θ ![u, v] i ∈ I)
    (hI1 : ∀ i, θ ![1, 0] i ∈ I) (hI2 : ∀ i, θ ![0, 1] i ∈ I) :
    ∑ i, ψ (θ ![u, v] i) ≤ u * ∑ i, ψ (θ ![1, 0] i) + v * ∑ i, ψ (θ ![0, 1] i)

structure TPos {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop

theorem ne_zero (h : TPos d p) (z : Fin n → ℂ) (hz : ∀ i, 0 ≤ (z i).im) (hz' : ∃ i, 0 < (z i).im) :
    eval z (map (algebraMap ℝ ℂ) p) ≠ 0

theorem eval_conj (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ) :
    eval (fun j => (starRingEnd ℂ) (z j)) (map (algebraMap ℝ ℂ) p) =
      (starRingEnd ℂ) (eval z (map (algebraMap ℝ ℂ) p))

theorem ne_zero' (h : TPos d p) (z : Fin n → ℂ) (hz : ∀ i, (z i).im ≤ 0)
    (hz' : ∃ i, (z i).im < 0) : eval z (map (algebraMap ℝ ℂ) p) ≠ 0

theorem im_eq_zero (h : TPos d p) (x e : Fin n → ℝ) (he : ∀ i, 0 ≤ e i) (he' : ∃ i, 0 < e i)
    (t : ℂ) (ht : eval (fun j => (x j : ℂ) + t * (e j : ℂ)) (map (algebraMap ℝ ℂ) p) = 0) :
    t.im = 0

theorem single_nonneg (i : Fin n) : ∀ j, (0 : ℝ) ≤ (Pi.single i 1 : Fin n → ℝ) j

theorem single_pos (i : Fin n) : ∃ j, (0 : ℝ) < (Pi.single i 1 : Fin n → ℝ) j

theorem eval_derivative_line_single {R : Type*} [CommRing R] (G : MvPolynomial (Fin n) R)
    (x : Fin n → R) (i : Fin n) :
    (line G x (Pi.single i 1)).derivative = line (pderiv i G) x (Pi.single i 1)

theorem ofReal_single (i : Fin n) :
    (fun j => (((Pi.single i 1 : Fin n → ℝ) j : ℝ) : ℂ)) = Pi.single i 1

theorem sum_re_pos (s : Multiset ℂ) (hs : s ≠ 0) (φ : ℂ → ℝ) (hφ : ∀ a ∈ s, 0 < φ a) :
    0 < (s.map φ).sum

theorem logDeriv_eq (h : TPos (d + 1) p) (i : Fin n) (z : Fin n → ℂ)
    (hz : eval z (map (algebraMap ℝ ℂ) p) ≠ 0) :
    ∃ s : Multiset ℂ, s ≠ 0 ∧
      (∀ a ∈ s, eval (fun j => z j + a * (Pi.single i 1 : Fin n → ℂ) j)
        (map (algebraMap ℝ ℂ) p) = 0) ∧
      eval z (map (algebraMap ℝ ℂ) (pderiv i p)) /
        eval z (map (algebraMap ℝ ℂ) p) = (s.map fun a => 1 / (0 - a)).sum

theorem deriv (h : TPos (d + 1) p) (i : Fin n) : TPos d (pderiv i p)

noncomputable def restr {R : Type*} [CommRing R] (p : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial (Fin n) R

theorem eval_restr {R : Type*} [CommRing R] (p : MvPolynomial (Fin (n + 1)) R) (x : Fin n → R) :
    eval x (restr p) = eval (Fin.cons 0 x : Fin (n + 1) → R) p

theorem map_restr (p : MvPolynomial (Fin (n + 1)) ℝ) :
    map (algebraMap ℝ ℂ) (restr p) = restr (map (algebraMap ℝ ℂ) p)

theorem restrict {p : MvPolynomial (Fin (n + 2)) ℝ} (h : TPos d p) : TPos d (restr p)

theorem line_map {σ R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial σ R)
    (x e : σ → R) :
    (line G x e).map f = line (map f G) (fun j => f (x j)) (fun j => f (e j))

theorem derivs_prod {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (hθ : ∀ i ∈ s, θ i ≠ 0) :
    let f : Polynomial ℝ

theorem exists_rts (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) :
    ∃ θ : Fin d → ℝ, Monotone θ ∧
      line p x (Pi.single i 1) = Polynomial.C (eval (Pi.single i 1) p) *
        ∏ r, (Polynomial.X + Polynomial.C (θ r))

noncomputable def rts (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) : Fin d → ℝ

theorem rts_mono (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) : Monotone (h.rts i x)

theorem line_eq (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) :
    line p x (Pi.single i 1) = Polynomial.C (eval (Pi.single i 1) p) *
        ∏ r, (Polynomial.X + Polynomial.C (h.rts i x r))

theorem lead_pos (h : TPos d p) (i : Fin n) : 0 < eval (Pi.single i 1) p

theorem eval_eq (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    eval (fun j => x j + t * (Pi.single i 1 : Fin n → ℝ) j) p =
      eval (Pi.single i 1) p * ∏ r, (t + h.rts i x r)

theorem le_rts (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (r : Fin d) :
    x i ≤ h.rts i x r

theorem prod_X_add_C_coeff_eq (θ : Fin d → ℝ) {m : ℕ} (hm : m ≤ d) :
    (∏ r, (Polynomial.X + Polynomial.C (θ r))).coeff (d - m) = eval θ (esymm (Fin d) ℝ m)

theorem esymm_scale (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (c : ℝ) {m : ℕ} (hm : m ≤ d) :
    eval (h.rts i fun j => c * x j) (esymm (Fin d) ℝ m) =
      c ^ m * eval (h.rts i x) (esymm (Fin d) ℝ m)

theorem exists_hyp (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) :
    ∃ E, Hyp (fun w : Fin 2 → ℝ => h.rts i fun j => w 0 * P j + w 1 * Q j) E

theorem sum_rts_le (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v = 1) (ψ D : ℝ → ℝ) (I : Set ℝ)
    (hψ : ∀ a ∈ I, ∀ b ∈ I, ψ a + D a * (b - a) ≤ ψ b)
    (hD : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → D a ≤ D b)
    (hI : ∀ r, h.rts i (fun j => u * P j + v * Q j) r ∈ I)
    (hI1 : ∀ r, h.rts i P r ∈ I) (hI2 : ∀ r, h.rts i Q r ∈ I) :
    ∑ r, ψ (h.rts i (fun j => u * P j + v * Q j) r) ≤
      u * ∑ r, ψ (h.rts i P r) + v * ∑ r, ψ (h.rts i Q r)

theorem derivs (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hθ : ∀ r, h.rts i x r ≠ 0) :
    let a

noncomputable def lg (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ

noncomputable def gg (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ

theorem rts_pos (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : 0 < x i)
    (r : Fin d) : 0 < h.rts i x r

theorem lg_eq (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : 0 < x i) :
    lg p i x = ∑ r, (h.rts i x r)⁻¹ ∧ gg p i x = ∑ r, (h.rts i x r)⁻¹ ^ 2

theorem comb_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {P Q : Fin n → ℝ}
    (hP : ∀ j, 0 ≤ P j) (hQ : ∀ j, 0 ≤ Q j) (j : Fin n) : 0 ≤ u * P j + v * Q j

theorem lg_seg (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hQ : ∀ j, 0 ≤ Q j) (hPi : 0 < P i) (hQi : 0 < Q i) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) :
    lg p i (fun j => u * P j + v * Q j) ≤ u * lg p i P + v * lg p i Q

theorem gg_seg (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hQ : ∀ j, 0 ≤ Q j) {M : ℝ} (hM : 0 < M) (hPi : M⁻¹ ≤ P i) (hQi : M⁻¹ ≤ Q i) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    3 * M * lg p i (fun j => u * P j + v * Q j) - gg p i (fun j => u * P j + v * Q j) ≤
      u * (3 * M * lg p i P - gg p i P) + v * (3 * M * lg p i Q - gg p i Q)

theorem hasDerivAt_eval_line (F : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => eval (fun j => x j + s * v j) F) (∑ j, v j * eval x (pderiv j F))
      0

theorem tangent_of_chord {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D 0)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ (1 - s) * f 0 + s * f 1) : f 0 + D ≤ f 1

noncomputable def dv (v : Fin n → ℝ) (x : Fin n → ℝ) (F : MvPolynomial (Fin n) ℝ) : ℝ

noncomputable def dv2 (v : Fin n → ℝ) (x : Fin n → ℝ) (F : MvPolynomial (Fin n) ℝ) : ℝ

theorem hasDerivAt_lg {x v : Fin n → ℝ} (i : Fin n) (hp : eval x p ≠ 0) :
    HasDerivAt (fun s : ℝ => lg p i (fun j => x j + s * v j))
      ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) / eval x p ^ 2) 0

theorem hasDerivAt_gg {x v : Fin n → ℝ} (i : Fin n) (hp : eval x p ≠ 0) :
    HasDerivAt (fun s : ℝ => gg p i (fun j => x j + s * v j))
      (2 * lg p i x * ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) /
          eval x p ^ 2) -
        (dv v x (pderiv i (pderiv i p)) * eval x p - eval x (pderiv i (pderiv i p)) * dv v x p) /
          eval x p ^ 2) 0

theorem lg_tangent (h : TPos d p) (i : Fin n) (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hxv : ∀ j, 0 ≤ x j + v j) (hi : 0 < x i) (hi' : 0 < x i + v i) :
    lg p i x + (dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) / eval x p ^ 2 ≤
      lg p i (fun j => x j + v j)

theorem gg_tangent (h : TPos d p) (i : Fin n) (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hxv : ∀ j, 0 ≤ x j + v j) {M : ℝ} (hM : 0 < M) (hi : M⁻¹ ≤ x i) (hi' : M⁻¹ ≤ x i + v i) :
    3 * M * lg p i x - gg p i x +
      (3 * M * ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) /
          eval x p ^ 2) -
        (2 * lg p i x * ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) /
          eval x p ^ 2) -
        (dv v x (pderiv i (pderiv i p)) * eval x p - eval x (pderiv i (pderiv i p)) * dv v x p) /
          eval x p ^ 2)) ≤
      3 * M * lg p i (fun j => x j + v j) - gg p i (fun j => x j + v j)

theorem coeff_two_nonneg {R : Polynomial ℝ} (h0 : R.coeff 0 = 0) (h1 : R.coeff 1 = 0) {ε : ℝ}
    (hε : 0 < ε) (hR : ∀ s ∈ Set.Ioo 0 ε, 0 ≤ R.eval s) : 0 ≤ R.coeff 2

theorem line_coeffs (F : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    (line F x v).coeff 0 = eval x F ∧ (line F x v).coeff 1 = dv v x F ∧
      2 * (line F x v).coeff 2 = dv2 v x F

theorem TPos.lg_second (h : TPos d p) (i : Fin n) (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hi : 0 < x i) {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ s ∈ Set.Ioo 0 ε, (∀ j, 0 ≤ x j + s * v j) ∧ 0 < x i + s * v i) :
    0 ≤ eval x p ^ 2 * dv2 v x (pderiv i p) - eval x p * eval x (pderiv i p) * dv2 v x p -
      2 * (dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) * dv v x p

noncomputable def UU {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ

def ww (m : ℕ) : Fin (m + 2) → ℝ

theorem pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ ℝ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f)

theorem ww_nonneg (j : Fin (m + 2)) : 0 ≤ ww m j

@[simp] theorem ww_zero: ww m 0 = 0

@[simp] theorem ww_succ (i : Fin (m + 1)) : ww m i.succ = 1

theorem euler_w {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ} (hF : F.IsHomogeneous k) :
    ∑ i : Fin (m + 1), eval (ww m) (pderiv i.succ F) = k * eval (ww m) F

theorem euler_one {n k : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F.IsHomogeneous k) :
    ∑ i, eval (fun _ => 1) (pderiv i F) = k * eval (fun _ => 1) F

def dir (a b c : ℝ) (i : Fin (m + 1)) : Fin (m + 2) → ℝ

theorem dv_dir {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ} (hF : F.IsHomogeneous k) (a b c : ℝ)
    (i : Fin (m + 1)) : dv (dir a b c i) (ww m) F =
      a * eval (ww m) (pderiv 0 F) + b * (k * eval (ww m) F) +
        c * eval (ww m) (pderiv i.succ F)

theorem dv2_dir {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ} (hF : F.IsHomogeneous (k + 1))
    (a b c : ℝ) (i : Fin (m + 1)) : dv2 (dir a b c i) (ww m) F =
      a * dv (dir a b c i) (ww m) (pderiv 0 F) + b * (k * dv (dir a b c i) (ww m) F) +
        c * dv (dir a b c i) (ww m) (pderiv i.succ F)

theorem pderiv_restr {n : ℕ} (i : Fin n) (F : MvPolynomial (Fin (n + 1)) ℝ) :
    pderiv i (TPos.restr F) = TPos.restr (pderiv i.succ F)

theorem elim_data (h : TPos (m + 2) p)
    (hlam : eval (ww m) (pderiv 0 p) = ((m : ℝ) + 2) / (m + 1) * eval (ww m) p) :
    ∃ W W1 W3 : ℝ,
      (∀ c : ℝ, 0 ≤ (1 - (((m : ℝ) + 1) / (m + 2)) ^ 2 *
          (eval (ww m) (pderiv 0 (pderiv 0 p)) / eval (ww m) p) - 1 / (m + 2)) -
            c * W1 + c ^ 2 * W3) ∧
      W3 ≤ W ∧ (m = 1 → W3 = W / 2) ∧ (m = 0 → W = 0 ∧ W3 = 0) ∧
      (1 - 2 / ((m : ℝ) + 2)) * W + W1 ≤ UU (TPos.restr (pderiv 0 p)) ∧
      UU p ≤ (((m : ℝ) + 1) / (m + 2)) ^ 2 * (W + (m + 2) / (m + 1) + W1 +
          3 * ((m + 2) / (m + 1)) *
            ((m + 2) / (m + 1) * (m + 2 - lg p 0 (fun _ => 1)) - (m + 2))) +
        gg p 0 (fun _ => 1) - 1

noncomputable def cc: ℕ → ℝ

theorem cc_one: cc 1 = 0

theorem cc_two: cc 2 = 1 / 8

theorem log_upper_nonneg {z : ℝ} (hz : 0 ≤ z) : 3 * z ^ 2 / (6 + 4 * z) ≤ z - Real.log (1 + z)

theorem log_upper_nonpos {z : ℝ} (hz : z ≤ 0) (hz1 : -1 < z) :
    z ^ 2 / 2 ≤ z - Real.log (1 + z)

theorem pointwise {P K L z : ℝ} (hz1 : -1 < z)
    (h1 : 0 ≤ z → (P * (1 + z) ^ 2 + K * (1 + z) + L) * (6 + 4 * z) ≤ 3 * (1 + z) ^ 2)
    (h2 : z ≤ 0 → 2 * (P * (1 + z) ^ 2 + K * (1 + z) + L) ≤ (1 + z) ^ 2) :
    P * z ^ 2 + K * (z ^ 2 / (1 + z)) + L * (z ^ 2 / (1 + z) ^ 2) ≤ z - Real.log (1 + z)

theorem quad_elim {V W W1 W3 B D γ : ℝ} (hq : ∀ c : ℝ, 0 ≤ V - c * W1 + c ^ 2 * W3)
    (hB : 0 < B) (hD : 0 < D) (hγ : 0 < γ) (h3 : W3 ≤ γ * W) :
    -(B ^ 2 * γ / D * V) ≤ D * W + B * W1

theorem const_bounds {k : ℝ} (hk : 0 ≤ k) :
    let c

theorem poly_bounds {z : ℝ} (hz1 : -(1 / 6) ≤ z) (hz2 : z ≤ 1) :
    (0 ≤ z → (1 / 4 * (1 + z) ^ 2 + 3 / 38 * (1 + z) + 1 / 38) * (6 + 4 * z) ≤
      3 * (1 + z) ^ 2) ∧
    (z ≤ 0 → 2 * (1 / 4 * (1 + z) ^ 2 + 3 / 38 * (1 + z) + 1 / 38) ≤
      (1 + z) ^ 2)

theorem step_data (h : TPos (m + 2) p)
    (hlam : eval (ww m) (pderiv 0 p) = ((m : ℝ) + 2) / (m + 1) * eval (ww m) p) :
    ∃ ζ : Fin (m + 2) → ℝ, (∀ j, -(1 / ((m : ℝ) + 2)) ≤ ζ j ∧ ζ j ≤ 1 - 1 / ((m : ℝ) + 2)) ∧
      ∑ j, (ζ j - Real.log (1 + ζ j)) =
        Real.log (eval (fun _ => 1) (TPos.restr (pderiv 0 p))) - Real.log (eval (fun _ => 1) p) -
          ((m : ℝ) + 1) * Real.log ((m + 1) / (m + 2)) ∧
      ∃ W W1 W3 : ℝ, (∀ c : ℝ, 0 ≤ ∑ j, ζ j ^ 2 - c * W1 + c ^ 2 * W3) ∧
        W3 ≤ W ∧ (m = 1 → W3 = W / 2) ∧ (m = 0 → W = 0 ∧ W3 = 0) ∧
        (1 - 2 / ((m : ℝ) + 2)) * W + W1 ≤ UU (TPos.restr (pderiv 0 p)) ∧
        UU p ≤ (((m : ℝ) + 1) / (m + 2)) ^ 2 * (W + W1 +
          (3 * m + 4) / (m + 1) * ∑ j, ζ j ^ 2 / (1 + ζ j) + ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2)

theorem step (h : TPos (m + 2) p)
    (hlam : eval (ww m) (pderiv 0 p) = ((m : ℝ) + 2) / (m + 1) * eval (ww m) p) :
    cc (m + 2) * UU p ≤
      Real.log (eval (fun _ => 1) (TPos.restr (pderiv 0 p))) - Real.log (eval (fun _ => 1) p) -
        ((m : ℝ) + 1) * Real.log ((m + 1) / (m + 2)) +
          cc (m + 1) * UU (TPos.restr (pderiv 0 p))

noncomputable def scale {n : ℕ} (y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ

theorem eval_scale {n : ℕ} (y x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (scale y p) = eval (fun j => y j * x j) p

theorem eval_map_scale {n : ℕ} (y : Fin n → ℝ) (z : Fin n → ℂ) (p : MvPolynomial (Fin n) ℝ) :
    eval z (map (algebraMap ℝ ℂ) (scale y p)) =
      eval (fun j => (y j : ℂ) * z j) (map (algebraMap ℝ ℂ) p)

theorem pderiv_scale {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    pderiv i (scale y p) = C (y i) * scale y (pderiv i p)

theorem TPos.scale {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (h : TPos d p) {y : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) : TPos d (scale y p)

theorem restr_scale {n : ℕ} (a : ℝ) (y : Fin n → ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    TPos.restr (scale (Fin.cons a y) p) = scale y (TPos.restr p)

theorem restr_C_mul {n : ℕ} (a : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    TPos.restr (C a * p) = C a * TPos.restr p

theorem UU_C_mul {n : ℕ} {a : ℝ} (ha : a ≠ 0) (p : MvPolynomial (Fin n) ℝ) :
    UU (C a * p) = UU p

noncomputable def ones (n : ℕ) : Fin n →₀ ℕ

theorem ones_apply {n : ℕ} (j : Fin n) : ones n j = 1

theorem coeff_restr {n : ℕ} (e : Fin n →₀ ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (TPos.restr p).coeff e = p.coeff (e.cons 0)

theorem coeff_step {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (TPos.restr (pderiv 0 p)).coeff (ones n) = p.coeff (ones (n + 1))

theorem factorial_log {r : ℕ} (hr : 1 ≤ r) :
    Real.log (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) =
      Real.log ((r.factorial : ℝ) / (r : ℝ) ^ r) + r * Real.log ((r : ℝ) / (r + 1))

theorem capacity: ∀ (r : ℕ) (p : MvPolynomial (Fin (r + 1)) ℝ), TPos (r + 1) p → ∀ b : ℝ,
    (∀ y : Fin (r + 1) → ℝ, (∀ i, 0 < y i) →
      b ≤ Real.log (eval y p) - ∑ i, Real.log (y i) + cc (r + 1) * UU (scale y p)) →
    0 < p.coeff (ones (r + 1)) ∧
      b + Real.log (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) ≤
        Real.log (p.coeff (ones (r + 1)))

theorem mul_self_entry {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j k : Fin n) :
    A j k * A k j = ((‖A j k‖ ^ 2 : ℝ) : ℂ)

theorem norm_symm {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j k : Fin n) :
    ‖A j k‖ = ‖A k j‖

theorem row_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (d : Fin n → ℝ)
    (hd : ∀ j, 0 < d j)
    (hD : (diagonal (fun j => (((d j)⁻¹ : ℝ) : ℂ)) - A).PosSemidef) (j : Fin n) :
    ∑ k, ‖A j k‖ ^ 2 * d k ≤ (A j j).re

theorem quad_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (m : Fin n → ℝ) (g : ℝ) :
    0 ≤ ∑ j, ∑ k, ‖A j k‖ ^ 2 * (m j * m k) + 2 * g * ∑ j, (A j j).re * m j + n * g ^ 2

theorem dev_bound {d : ℝ} (hd : 0 < d) :
    0 ≤ d - 1 - Real.log d ∧ (d ≤ 1 → (1 - d) ^ 2 ≤ 2 * (d - 1 - Real.log d)) ∧
      (1 ≤ d → (1 - d) ^ 2 ≤ 2 * (d - 1 - Real.log d) * d)

theorem pair_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - a) * (1 - b) ≤ (a - 1 - Real.log a) * (if a ≤ 1 then 1 else b) +
      (b - 1 - Real.log b) * (if b ≤ 1 then 1 else a)

theorem diff_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hA1 : (1 - A).PosSemidef)
    (d : Fin n → ℝ) (hd : ∀ j, 0 < d j)
    (hD : (diagonal (fun j => (((d j)⁻¹ : ℝ) : ℂ)) - A).PosSemidef) :
    ∑ j, ∑ k, ‖A j k‖ ^ 2 * ((1 - d j) * (1 - d k)) ≤
      2 * ∑ j, (A j j).re * (d j - 1 - Real.log (d j))

theorem compare_diag (hn : 0 < n) (A : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (y ρ : Fin n → ℝ) (hy : ∀ i, 0 < y i) (hρ : ∀ j, 0 < ρ j)
    (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ)) {c : ℝ}
    (hc : 1 / 38 ≤ c) :
    ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1 ≤
      40 * (∑ j, Real.log (ρ j) - ∑ i, Real.log (y i) +
        c * (∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) - 1))

noncomputable def pencil (A : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)

theorem eval_pencil (A : Fin n → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (pencil A).det = (∑ i, z i • A i).det

theorem pencil_homogeneous (A : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    (pencil A).det.IsHomogeneous n

theorem exists_real (A : Fin n → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).IsHermitian) :
    ∃ p : MvPolynomial (Fin n) ℝ, MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det

theorem eval_real {A : Fin n → Matrix (Fin n) (Fin n) ℂ} {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det) (x : Fin n → ℝ) :
    ((MvPolynomial.eval x p : ℝ) : ℂ) = (∑ i, ((x i : ℝ) : ℂ) • A i).det

theorem comb_posDef {A : Fin n → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i, (A i).PosDef)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hx' : ∃ i, 0 < x i) :
    (∑ i, ((x i : ℝ) : ℂ) • A i).PosDef

theorem pencil_tpos {A : Fin n → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i, (A i).PosDef)
    (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det) : TPos n p

theorem det_one_add_smul {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) (t : ℂ) :
    (1 + t • B).det = ∏ k, (1 + t * (hB.eigenvalues k : ℂ))

theorem sum_eigenvalues_sq {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) :
    ∑ k, hB.eigenvalues k ^ 2 = ∑ j, ∑ k, ‖B j k‖ ^ 2

theorem derivs_prod_one_add {ι : Type*} (s : Finset ι) (μ : ι → ℝ) :
    let f : Polynomial ℝ

theorem gg_pencil {A : Fin n → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i, (A i).IsHermitian)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det) (y ρ : Fin n → ℝ)
    (hρ : ∀ j, 0 < ρ j) (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ))
    (i : Fin n) : gg p i y = ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k)

theorem gg_scale (p : MvPolynomial (Fin n) ℝ) {y : Fin n → ℝ} (i : Fin n) :
    gg (scale y p) i (fun _ => 1) = y i ^ 2 * gg p i y

theorem sum_sq_conj {A U : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hU : U * star U = 1) :
    ∑ j, ∑ k, ‖(star U * A * U) j k‖ ^ 2 = ∑ j, ∑ k, ‖A j k‖ ^ 2

theorem posDef_bound {r : ℕ} (A : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hr : 1 ≤ r) (hA : ∀ i, (A i).PosDef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1) :
    ∃ a : ℝ, (pencil A).det.coeff (ones (r + 1)) = (a : ℂ) ∧
      ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp ((∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1) / 40) ≤ a

noncomputable def mixed {n : ℕ} (A : Fin n → Mat n) : ℂ

noncomputable def varianceSum {n : ℕ} (A : Fin n → Mat n) : ℝ

theorem mixed_eq {n : ℕ} (A : Fin n → Mat n) : mixed A = (pencil A).det.coeff (ones n)

theorem varianceSum_eq {n : ℕ} (hn : 0 < n) (A : Fin n → Mat n) (hs : ∑ i, A i = 1) :
    varianceSum A = ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1

noncomputable def perturb {n : ℕ} (A : Fin n → Mat n) (s : ℝ) (i : Fin n) : Mat n

theorem continuous_mixed_perturb {n : ℕ} (A : Fin n → Mat n) :
    Continuous fun s : ℝ => mixed (perturb A s)

theorem sum_single_eq_ones {n : ℕ} (f : Fin n → Fin n) :
    ∑ j, Finsupp.single (f j) 1 = ones n ↔ Function.Bijective f

theorem mixed_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    mixed (fun i => Matrix.diagonal (A i)) = A.permanent

theorem permanent_bound (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp ((∑ i, ∑ j, (A i j - 1 / n) ^ 2) / 40) ≤
      A.permanent

theorem log_barrier {z : ℝ} (hz1 : -1 < z) : 3 * z ^ 2 / (6 + 4 * z) ≤ z - Real.log (1 + z)

theorem ratio_abs {d : ℝ} (hd : 0 < d) (s : ℝ) :
    s * |d-1| - s^2 * (1 + 2*d) / 6 ≤ d - 1 - Real.log d

theorem ltwo_lone (u : Fin n → ℝ) (h : ∑ i, u i = 0) :
    2 * ∑ i, u i ^ 2 ≤ (∑ i, |u i|)^2

theorem column_pinsker (p d : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    (h1 : ∑ i, p i = 1) (h2 : ∑ i, p i * d i = 1) :
    ∑ i, (p i * d i - p i)^2 ≤ ∑ i, p i * (d i - 1 - Real.log (d i))

theorem compare_diagonal39 (hn : 0 < n) (A : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (hoff : ∀ i j k, j ≠ k → A i j k = 0)
    (y ρ : Fin n → ℝ) (hy : ∀ i, 0 < y i) (hρ : ∀ j, 0 < ρ j)
    (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ)) {c : ℝ}
    (hc : 1 / 38 ≤ c) :
    ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1 ≤
      39 * (∑ j, Real.log (ρ j) - ∑ i, Real.log (y i) +
        c * (∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) - 1))

theorem posDef_diagonal39 {r : ℕ} (A : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hr : 1 ≤ r) (hA : ∀ i, (A i).PosDef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (hoff : ∀ i j k, j ≠ k → A i j k = 0) :
    ∃ a : ℝ, (pencil A).det.coeff (ones (r + 1)) = (a : ℂ) ∧
      ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp ((∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1) / 39) ≤ a

```

</details>

<details>
<summary>One-sided estimation</summary>

```lean
def tax (D x : ℝ)

def price (D a b : ℝ)

def slope (D a b : ℝ)

def budget (D a b : ℝ)

theorem majorant (D a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hD : 2*b < D) (hx : x ≤ b) (hc : 4*a*(D-2*b) ≤ D*(D+2*a)) :
    tax D x ≤ budget D a b + slope D a b * x + price D a b * (x^2 - a*b)

theorem cappedTax {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (D a b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (h0 : ∑ i ∈ s, p i * x i = 0) (ha : 0 ≤ a) (hb : 0 < b)
    (hD : 2*b < D) (hx : ∀ i ∈ s, x i ≤ b) (hc : 4*a*(D-2*b) ≤ D*(D+2*a))
    (hv : (∑ i ∈ s, p i * (x i)^2) ≤ a*b ∨ D*(D+2*a) = 4*a*(D-2*b)) :
    (∑ i ∈ s, p i * tax D (x i)) ≤ budget D a b

theorem attained (D a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hD : 2*b < D) :
    a/(a+b)*tax D b + b/(a+b)*tax D (-a) = budget D a b

theorem oneSided {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (m l u : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (hx : ∑ i ∈ s, p i * x i = m)
    (h : ∀ i ∈ s, l ≤ x i ∧ x i ≤ u) (hu : m < u) :
    let V

theorem lossGap {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (cost y : E → ℝ) (mass mean var cap h r z : V → ℝ)
    (flow : ∀ f : V → ℝ, (∑ i, mass i * r i * f i) =
      (∑ e, y e * (f (src e) - f (dst e))) + ∑ i, z i * f i) :
    (∑ i, mass i * (var i + (mean i - h i)^2)) -
      ((∑ i, mass i * (var i + 2*r i*mean i - (r i)^2)) -
        2*((∑ e, y e * cost e) + ∑ i, z i * cap i)) =
      (∑ i, mass i * (mean i - h i - r i)^2) +
        2*((∑ e, y e * (cost e - (h (src e) - h (dst e)))) +
          ∑ i, z i * (cap i - h i))

theorem plugInLoss (A B C x : ℝ) (D : ℝ) (he : D = A+B-2*C)
    (hd : 0 < D) (hx : 0 < D-2*x) :
    let R

```

</details>

<details>
<summary>Prime and spectral bounds</summary>

```lean
private theorem small_remainders (n : ℕ) (hp : n.Prime) (hn : 3 < n) :
    n % 2 ≠ 0 ∧ n % 3 ≠ 0

theorem prime_step (a p q : ℕ) (ha : a.Prime) (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < a) (hap : a < p) (hpq : p < q) (x y : ℝ) :
    (7 + (p : ℝ)) * x^2 ≤ ((q : ℝ) * x - a * y)^2 + a * y^2

theorem prime_tail (p : ℕ → ℕ) (hp : ∀ i, (p i).Prime) (h3 : 3 < p 0)
    (hinc : StrictMono p) (x : ℕ → ℝ) (m : ℕ) :
    7 * (∑ i ∈ range m, (x (i+1))^2) + (p m : ℝ) * (x m)^2 ≤
      (p 0 : ℝ) * (x 0)^2 +
      ∑ i ∈ range m, ((p (i+2) : ℝ) * x (i+1) - p i * x i)^2

def signAtOrigin (x : G) : ℝ

theorem switched_sum (f : G → ℝ) :
    ∑ i, signAtOrigin i * f i = (∑ i, f i) - 2 * f 0

private theorem translated_sum (f : G → ℝ) (i : G) :
    ∑ j, f (i+j) = ∑ j, f j

theorem switch_moment (f : G → ℝ) :
    (∑ i, ∑ j, signAtOrigin i * (signAtOrigin j * f (i+j))) =
      ((Fintype.card G : ℝ) - 4) * (∑ i, f i) + 4 * f 0

theorem switch_visible (χ : G → ℝ) (h0 : χ 0 = 1)
    (hc : ∀ x y, χ (x+y) = χ x * χ y) (hn : 2 < Fintype.card G) :
    ∑ i, signAtOrigin i * χ i ≠ 0

theorem switch_main (f χ : G → ℝ) (h0 : χ 0 = 1)
    (hc : ∀ x y, χ (x+y) = χ x * χ y) (hs : ∀ i, χ i * χ i = 1)
    (hn : 2 < Fintype.card G) :
    (∑ i, signAtOrigin i * χ i) ≠ 0 ∧
    ∀ i, ∑ j, (signAtOrigin i * f (i+j) * signAtOrigin j) * (signAtOrigin j * χ j) =
      (∑ j, f j * χ j) * (signAtOrigin i * χ i)

```

</details>

<details>
<summary>Walsh sums</summary>

```lean
def t (X Y D : Matrix ι ι ℚ) (k j : ℕ) : ℚ

def V (X Y D : Matrix ι ι ℚ) (k r : ℕ) : Matrix ι ι ℚ

def gap (A B : Matrix ι ι ℚ) : ℚ

lemma gap_nonneg (A B : Matrix ι ι ℚ) : 0 ≤ gap A B

lemma cross (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D)
    {k r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) :
    trace ((V X Y D k r)ᵀ * V X Y D k s) = t X Y D k (r+s)

lemma dist (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D)
    {k r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) :
    gap (V X Y D k r) (V X Y D k s) =
    t X Y D k (2*r) - 2*t X Y D k (r+s) + t X Y D k (2*s)

private lemma grouped (f : ℕ → ℚ) (k : ℕ) :
    ∑ j ∈ range (2*k+1), f j =
      (∑ r ∈ range k, (f (2*r) + f (2*r+1))) + f (2*k)

theorem sumSquares (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D) (k : ℕ) :
    (2*(k:ℚ)+1) * (t X Y D k 0 + t X Y D k (2*k)) -
       2 * (∑ j ∈ range (2*k+1), t X Y D k j) =
    ∑ r ∈ range k, (gap (V X Y D k r) (V X Y D k (r+1)) +
      2 * ((r:ℚ)+1) * (k-r-1:ℚ) * gap (V X Y D k r) (V X Y D k (r+2)))

theorem traceExchange (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D) (k : ℕ) :
    2 * (∑ j ∈ range (2*k+1), t X Y D k j) ≤
      (2*(k:ℚ)+1) * (t X Y D k 0 + t X Y D k (2*k))

lemma flipBound {X Y D : Matrix ι ι ℚ} (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D)
    (h : X - Y = D + D) (k : ℕ) :
    trace (D * X^(2*k+1)) - trace (D * Y^(2*k+1)) ≤
    (2*(k:ℚ)+1) * (trace (D * D * X^(2*k)) + trace (D * D * Y^(2*k)))

theorem finiteMomentStep (R : Ω → Matrix ι ι ℚ) (D : Γ → Ω → Matrix ι ι ℚ)
    (flip : Γ → Equiv.Perm Ω) (v : ℚ)
    (hd : ∀ i w, (D i w)ᵀ = D i w) (hr : ∀ w, ∑ i, D i w = R w)
    (hflip : ∀ i w, D i (flip i w) = -D i w)
    (hstep : ∀ i w, R w - R (flip i w) = D i w + D i w)
    (hsq : ∀ w, ∑ i, D i w * D i w = v • (1 : Matrix ι ι ℚ)) (k : ℕ) :
    ∑ w, trace (R w ^ (2*(k+1))) ≤ (2*(k:ℚ)+1)*v * ∑ w, trace (R w ^ (2*k))

theorem finiteMomentBound (R : Ω → Matrix ι ι ℚ) (D : Γ → Ω → Matrix ι ι ℚ)
    (flip : Γ → Equiv.Perm Ω) (v : ℚ) (hv : 0 ≤ v)
    (hd : ∀ i w, (D i w)ᵀ = D i w) (hr : ∀ w, ∑ i, D i w = R w)
    (hflip : ∀ i w, D i (flip i w) = -D i w)
    (hstep : ∀ i w, R w - R (flip i w) = D i w + D i w)
    (hsq : ∀ w, ∑ i, D i w * D i w = v • (1 : Matrix ι ι ℚ)) (k : ℕ) :
    ∑ w, trace (R w ^ (2*k)) ≤
      (∏ j ∈ range k, (2*(j:ℚ)+1)*v) * (Fintype.card Ω * Fintype.card ι : ℚ)

def hits {ι : Type*} (I : Finset ι) (s : ι → ℕ) (j : ℕ) : ℕ

def pair (a n : ℕ) : ℚ

def upper (a L n : ℕ) : ℚ

def lower (a b n : ℕ) : ℚ

lemma pair_nonneg (a n : ℕ) : 0 ≤ pair a n

lemma pair_zero {a : ℕ} (ha : 0 < a) : pair a 0 = 1

lemma upper_valid {a L n : ℕ} (ha : 0 < a) (hL : 0 < L) (hn : n ≤ L) :
    (if 0 < n then (1 : ℚ) else 0) ≤ upper a L n

lemma lower_valid {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    lower a b n ≤ (if 0 < n then (1 : ℚ) else 0)

theorem layerSum (S : Finset Ω) (I : Finset ι) (s : Ω → ι → ℕ) (f : ℕ → ℚ)
    (hf : f 0 = 0) (d : ℕ) (hd : ∀ w ∈ S, I.sup (s w) ≤ d) :
    ∑ w ∈ S, f (I.sup (s w)) =
      ∑ j ∈ range d, (f (j + 1) - f j) *
        ∑ w ∈ S, if 0 < hits I (s w) j then (1 : ℚ) else 0

theorem peakMoment (S : Finset Ω) (I : Finset ι) (s : Ω → ι → ℕ) (f : ℕ → ℚ)
    (hf : f 0 = 0) (hm : Monotone f) (d : ℕ) (hd : ∀ w ∈ S, I.sup (s w) ≤ d)
    (a L : ℕ → ℕ) (ha : ∀ j ∈ range d, 0 < a j) (hL : ∀ j ∈ range d, 0 < L j)
    (hcap : ∀ j ∈ range d, ∀ w ∈ S, hits I (s w) j ≤ L j) :
    ∑ w ∈ S, f (I.sup (s w)) ≤
      ∑ j ∈ range d, (f (j + 1) - f j) *
        ∑ w ∈ S, upper (a j) (L j) (hits I (s w) j)

def transform (I : Finset ι) (H : ι → ι → ℚ) (x : ι → ℚ) (i : ι) : ℚ

theorem parseval [DecidableEq ι] (I : Finset ι) (H : ι → ι → ℚ) (N : ℚ)
    (hh : ∀ j ∈ I, ∀ k ∈ I, ∑ i ∈ I, H i j * H i k = if j = k then N else 0)
    (x : ι → ℚ) : ∑ i ∈ I, (transform I H x i) ^ 2 = N * ∑ i ∈ I, x i ^ 2

theorem diagonalBound [DecidableEq ι] (I : Finset ι) (H : ι → ι → ℚ) (N : ℚ) (hN : 0 < N)
    (hh : ∀ j ∈ I, ∀ k ∈ I, ∑ i ∈ I, H i j * H i k = if j = k then N else 0)
    (x y lam : ι → ℚ) (hdiag : ∀ i ∈ I, transform I H y i = lam i * transform I H x i)
    (M : ℚ) (hM : ∀ i ∈ I, lam i ^ 2 ≤ M) :
    ∑ i ∈ I, y i ^ 2 ≤ M * ∑ i ∈ I, x i ^ 2

theorem operatorMoment [DecidableEq ι] (S : Finset Ω) (I : Finset ι) (H : ι → ι → ℚ)
    (N : ℚ) (hN : 0 < N)
    (hh : ∀ j ∈ I, ∀ l ∈ I, ∑ i ∈ I, H i j * H i l = if j = l then N else 0)
    (x y lam : Ω → ι → ℚ)
    (hdiag : ∀ w ∈ S, ∀ i ∈ I, transform I H (y w) i = lam w i * transform I H (x w) i)
    (s : Ω → ι → ℕ) (v : ℕ → ℚ) (h0 : v 0 = 0) (hm : Monotone v)
    (hv : ∀ w ∈ S, ∀ i ∈ I, lam w i ^ 2 ≤ v (s w i))
    (d : ℕ) (hd : ∀ w ∈ S, I.sup (s w) ≤ d)
    (a L : ℕ → ℕ) (ha : ∀ j ∈ range d, 0 < a j) (hL : ∀ j ∈ range d, 0 < L j)
    (hcap : ∀ j ∈ range d, ∀ w ∈ S, hits I (s w) j ≤ L j)
    (k : ℕ) (hk : k ≠ 0) :
    ∑ w ∈ S, ((∑ i ∈ I, y w i ^ 2) / (∑ i ∈ I, x w i ^ 2)) ^ k ≤
      ∑ j ∈ range d, (v (j + 1) ^ k - v j ^ k) *
        ∑ w ∈ S, upper (a j) (L j) (hits I (s w) j)

theorem planeObstruction (I : Finset ι) (u z : ι → ℚ) (N : ℚ) (hN : 0 ≤ N)
    (hsize : (I.card : ℚ) = N)
    (hn : ∑ i ∈ I, u i ^ 2 = 4 * N) (ho : ∑ i ∈ I, u i * z i = 0)
    (hz : ∀ i ∈ I, z i ^ 2 = 1)
    (hp : (∀ i ∈ I, u i ^ 2 = 0 ∨ u i ^ 2 = 16) ∨ (∀ i ∈ I, u i ^ 2 = 4)) :
    (∑ i ∈ I, u i) ≤ 4 * N / 3 ∨ (∑ i ∈ I, z i) ≤ N / 3

```

</details>

<details>
<summary>Marked scores</summary>

```lean
def A (x : ℝ) : ℝ

def B (x : ℝ) : ℝ

def response (t x : ℝ) : ℝ

def D (x y : ℝ) : ℝ

def mixed (x : ℝ) : ℝ

def projection (f : ℝ → ℝ) : ℝ

theorem all_rows (x : ℝ) (hx : 0 < x) : mixed x = projection (D x)

theorem norm_residual:
    529/25804800 - projection mixed = 4426027/619934515200

theorem response_residual (t : ℝ) :
    (1-t)*(-11/7680) - t*(31/114688) - projection (response t) =
      -41*t/7372800

theorem ordinary_rows (t x : ℝ) (hx : 0 < x) :
    response t x = (4/3-349*t/360)*D x 1 + (181*t/4320-4/9)*D x 2 +
      t/32*D x 4

def score (t z : ℝ) : ℝ

theorem score_gap (t z : ℝ) :
    128987643609263/132052724446327 - score t z =
      4426027/619934515200 * (z + 3447444*t/4426027)^2 +
      132052724446327/1541872010649600 *
        (t - 235801722616320/132052724446327)^2

theorem score_max:
    (∀ t z : ℝ, score t z ≤ 128987643609263/132052724446327) ∧
    score (235801722616320/132052724446327) (-183666578135040/132052724446327) =
      128987643609263/132052724446327 ∧
    (4061265542324/4157771773255 : ℝ) < 128987643609263/132052724446327

def first (a : ℝ)

def second (a : ℝ)

def shift (a : ℝ)

theorem first_eval (a : ℝ) : first a = a^5/20

theorem second_eval (a : ℝ) : second a = a^6/30

theorem shift_eval (a : ℝ) : shift a = a^6/120

theorem constant_integral: shift (1/2) - first (1/2) = -11/7680

theorem hat_integral:
    (∫ x in (0:ℝ)..1, (1-x)*((x-1)*first (1/2)+shift (1/2))) +
    (∫ x in (0:ℝ)..1/2, (1-x)*(x^3*((1/2-x)/2+(1/2-x)^2/2)
      + first (1/2-x) - shift (1/2-x))) = 31/114688

```

</details>
