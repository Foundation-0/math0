# Reading the rational abc proof

The rational abc proof in this edition is a single cutoff family serving two theorems, and most of the architecture becomes legible once that is fixed in mind. The published statement (`AbcInequality`, `RationalAbc/Reduction.lean`) is abc with an explicit constant: for coprime positive `a`, `b` and `c = a + b`,

    c ≤ T₃(12n + 90) · rad(abc)^(1 + 1/(n+1)),

where `T₀(x) = x` and `T_{h+1}(x) = 2^{T_h(x)}`. For every `j ≥ 2` the proof produces one number `B_j` with `B_j ≤ T₂(12j + 65)` and the property that `log c ≥ B_j` forces `(1 − 1/j) log c < log rad`. Above the cutoff that is abc with exponent `1 + 1/(j−1)`; below it, `c < e^{B_j} ≤ 4^{B_j}` and `4^{B_j} ≤ T₃(x+1)`, because `T₂(x+1) = T₂(x)²` and `T₂(x) ≥ 2`. Read the other way round, the same cutoff gives the triple-log gap `LogGap 12 78`: taking `j = ⌊(x − 66)/12⌋` is the inverse of the tower estimate, and the second output costs nothing extra. It is a pleasant shape for a proof to have, and it explains why the top of `RationalAbc.lean` is a ladder of theorems each returning `AbcInequality ∧ LogGap 12 78`, peeling one interface at a time.

What follows is my reading of the whole standalone library, from a single full pass over its 828 modules, in the order in which I think a reader should meet the ideas.

## 1. The arithmetic skeleton

Every parameter comes from `j` alone (`Size.lean`): depth exponent `h = 4j − ⌊j/11⌋ − 2`, depth `m = 2^h`, rank `r = 600j`, scale `t = 40(m+1)²`, degree `D = 10t(2h+5)`, ambient degree `N = 2D + 77t`, and the size `k = (r+2)³(N+1) + 4κ + 2`, where `κ = (2(m+1)+2)N(2m)!(N+1)^{2m}` bounds the certificate degree. `parameters_admissible` certifies the numerical inequalities the analysis needs. The `12j` in the final tower traces directly to `3h + 3⌊j/11⌋ = 12j − 6`: the depth exponent grows with slope roughly four, and the cubic factor `(m+1)³` in the height contributes `3h`. `Cutoff.lean` proves the bound `B_j ≤ T₂(12j+65)` and openly records that the exponent it actually obtains is `12j + 64`, so the published `+1` is one unit of slack. I like that the library says so rather than rounding it away.

## 2. Witt coordinates and the p-typical derivative

The whole proof lives in `WittCoordinatePolynomial K dep`, polynomials in the variables `(l, i)` with `i < dep l`, one slot `l` at each Witt level. Two weights matter: `coordWeight p v = p^{i+1}/p^{dep l}`, and `indexWeight p ω a = weight (fun v => ω v.slot * coordWeight p v) a`. The normalisation `indexWeight p 1 I = totalDegree I / p^m` is the bridge between the integer degree used in the elimination and the real weight used in the analysis.

The central object is `wittDerivative p K I`, the coefficient of `η^I` in `Q(x + η)` with Witt addition in every slot (`Auxiliary/Calculus.lean`). No factorial is ever divided out, so it is well defined in characteristic `p`. Three of its properties carry the argument: the product rule is the convolution `D_I(QR) = ∑_{i+j=I} D_i Q · D_j R`; a monomial `a` of `D_I Q` comes from a monomial `b` of `Q` with `slotDegree b = slotDegree a + slotDegree I`, because Witt carries preserve each level weight `p^j`; and distinct derivatives commute. Conjugating through the regular representation gives the convolution identity on operator coefficients, and from it the single relation that organises everything:

    D_{single (l,i) s}^p = D_{single (l,i+1) s}.

That is the Frobenius shift: at level `i`, the `p`-th power of a derivative moves up one Witt level. It is the divided-power analogue of `∂^p = ∂` in the algebra of a p-typical formal group, and it is the reason elimination has to descend to level zero and pay in powers of `p`.

## 3. Elimination

`Certificates/Ideal.lean` defines `derivativeIdeal p c Q` as the span of the `D_I Q` with `indexWeight p 1 I ≤ c`, and proves the projection lemma that turns an ideal expression into one with multipliers of bounded weight: project onto the exact weight `δ` of a lifted form, and since a nonzero `D_I Q` has weight `γ − w(I) ≥ 0`, every surviving multiplier has weight at most `δ`.

`Elimination/Assembly.lean` proves, from 27 inputs, that one level-zero reduction gives two conclusions: a factorial grid theorem (for `d` slots of depth `n`, a polynomial of weight `≤ Mθ` vanishing at translated weight `> θ` on all of `{0,…,B}^d` is zero when `p > B = (n−1)!(2ndM+1)^n`) and a homogeneous-elimination theorem producing a binary form of degree at most `C = (r(m+1)+2)N L!(N+1)^L` whose lift lies in a derivative ideal. The chain in `Elimination.md` is worth following in full because it is the part of the corpus I found hardest: a unique box remainder gives a normal form, reduction to the box preserves a combined weight budget, localising at the complement field yields a monic relation for the parameter with leading coefficient supported on the retained variables, a determinant (a norm in the box basis) pays one ideal factor per low-weight row, and an ideal-power reduction plus descent converts a power of an ideal into an element of the ideal itself with explicit weight cost. The exponent in the descent counts a closed simplex of lattice points, and the lower bound `T^N/(N! ∏ w)` for the number of points in `{weight < T}` is exactly where the factorial and the product `∏ p^j` of level weights come from. From there, coordinates are removed one positive level at a time, using a prime ideal disjoint from supported nonzero elements, an irreducible factor inside it, and a level-zero derivative of strictly smaller weight to eliminate the coordinate from a pair. The grid branch then translates one slot at a time, and the certificate branch lifts a homogeneous form at level zero and descends it to the base field.

## 4. The auxiliary polynomial

`Auxiliary.lean` proves `auxiliary_polynomial : AuxiliaryPolynomialExists` from three layers: a weighted dimension count, a divisibility estimate, and a derivative estimate. The dimension count (`Weights/Dimension.lean`) is the most beautiful piece of analysis in the project. With `y = exp(−1/(T p^m))` and partition function `Z = ∑_α y^{levelWeight α}`, coordinate `j` is geometric with ratio `y^{k p^k}`; the mean of the degree is `T p^m H_m` up to an error of `2 p^m`, the tail over `pDegree > g` is at most `m y^g Z`, and the excess constraints sum geometrically to `exponentialTail m D i T = m e^{−D/T}(−T log(1 − e^{−i/T}) + T/i)`. After cancelling the finite term `(q−2)KZ`, the available-monomial side exceeds the constraint side by a strict amount, because the degree cap is inclusive. A kernel argument then produces a finitely supported nonzero solution, and `Weights/Support.lean` builds the actual polynomial from it, choosing two frames (identity and swap) and the substitution `U^e V` so that one polynomial passes every test. `frame_weights` shows a change of frame preserves total degree, by applying the signed weight estimate at `+1` and `−1`, and cannot increase level weight; `substitution_support` shows the power substitution cannot increase level weight and treats the head degree at `e = 1` separately.

`Divisibility.lean` then converts the support gap into divisibility `U₀^g` by a modular inverse of `e` mod `p^m` and an injective "lift" of monomials that reads off the head exponent as a signed weight, and `Derivative.lean` pays for differentiation with the identity `(x+y)^{e+m} ∈ span{x^e, y^{m+1}}` in characteristic `p`, realized by a substitution that fixes the head. `Vanishing.lean` combines three frames and lands the final statement `AuxiliaryPolynomialExists` with both slot bounds and all three vanishing tests.

## 5. The two membership stages

`Membership.lean` is short and says a lot:

    factors  : FactorMembership  := factor_membership coordinate_substitution substitution_weights
    first_stage : FirstStageMembership := first_stage_membership weight_transfer factors
    second_stage : SecondStageMembership := second_stage_membership weight_transfer first_stage
    radical_bound_from_certificate : LogBoundFromCertificate homogeneousCertificate
        (PrimeSelection terminalVanishing) := radical_bound second_stage

Stage one writes each factor as `Y + (ρ(X) − Y)` in the Witt ring and expands; each Taylor term is either a relation, of weight at least one and hence in the relation space, or of vanishing order, of weight below one, where the vanishing condition provides a high power of the chosen parameter. Stage two decomposes the fixed power of `Y(X+Y)` twice, once with respect to `Y` and once with respect to `X+Y`, using the homogeneous certificate `h` of degree `δ ≤ κ`:

    (Y(X+Y))^{2κ+1} = h q₁ + ℓ^{3κ+2} q₂,   ℓ = Y or X+Y.

The second decomposition is the first applied under the involution `(X,Y) ↦ (−X, X+Y)`, which exchanges the two linear forms; the degree bookkeeping `δ + G ≤ 2G'` is exactly why `3κ + 2` appears. Finally `WeightedPoint.lean` derives the contradiction: assume the radical is small, build the integer point with the two-stage weights, choose the prime avoiding `bc`, note that the lift of `(Y(X+Y))^{2κ+1}` lies in the second space and must therefore vanish at the prime, and observe that its value is `(b^{p^m} c^{p^m})^{2κ+1}`, which is nonzero because Frobenius is injective and `p ∤ bc`. The evaluation of the lift is identified with `aeval (z ^ p^m)` in `evalWitt_liftForm`, and that is the only place the Frobenius power enters.

## 6. Prime selection and the uniform input

The interface is a finite selection problem (`PreliminaryRules.lean`): a rule compares a point test with a join of a weight cut and, for each factor, a point test at its own slot. `LengthBounds` is what the local estimate must supply: nonnegativity, the triangle inequality, subadditivity for meets, an upper bound `≤ 1/k` for a short length, and a lower bound `1 ≤ len` at a nonzero value with many small multiples in the constraint space. `LocalSelection` says one prime family does all of it at once, with the first prime chosen before the admissible data.

The standalone part of the uniform bound (`LocalEstimateProof.lean`, `local_estimate`) applies 24 results to an assembly theorem. The analytic core is the sampling law (a uniform residue coupled to an integer sample with mismatch `≤ 2q/e^z`), the Gaussian box estimates, the slab bound `2w/(5σ)`, the weighted dimension argument, and the two membership stages. The entropy enters through `entropy_decay`: `4√(H(τ) + τ log p^n) ≤ l^{−1}` from `binEntropy q ≤ 2√q` and `3l⁴ ≤ J`. The same `J` carries the residue coupling through `Experiment.union_bound`, and the renaming argument `Reindexes` turns one exceptional set for all nodes into a single prime.

The lift family lives in `Lifts/`, 476 files of CAT(0) geometry. The foundation is a `HadamardSpace` with CN-inequality midpoints and a `MetricCone` with a vertex, an `ℝ≥0`-action scaling distances, `coneNorm x = dist x 0`, `coneInner x y = (‖x‖² + ‖y‖² − dist(x,y)²)/2` and `x ⊞₂ y = 2 • mid(x,y)`. On real-indexed lattice filtrations the L² distance of the step functions makes this a genuine Hadamard cone, with `dist x y² = ∫ (p₁ − p₂)² d(joint measure)`. The column induction, the energy-descent fixed point, the radius-doubling induction and the `all_sizes` recursion are then all geometric statements with small arithmetic interfaces, and the arithmetic enters only through explicit Gaussian laws, uniformity and independence. That is the cleanest separation of concerns in the whole development.

## 7. Where the constants come from

Each large constant is traceable. `certificateDegreeBound r m N = (r(m+1)+2)N (rm)! (N+1)^{rm}`: the determinant is over `∏ a_v` box monomials, the simplex count gives `D ≤ t! e^t ρ`, and `(rm)!` with `(N+1)^{rm}` is the size of the box and the binomial expansion of the parameter space. `k = (r+2)³(N+1) + 4κ + 2`: `(r+2)³` is the dimension bound `t = card σ + 1` for a parameter space of polynomials in `σ + 1` variables, and `4κ` pays for the certificate multipliers. The scale `t = 40(m+1)²` and the degree `D = 10t(2h+5)` are chosen so the slack dominates the rounding and the log term (`PreliminaryBounds.lean`), with stage scales decreasing geometrically at ratio `1/(12k⁴)`. And `B_j ≤ T₂(12j+65)` is the height envelope, the outer square of `squareEnvelope (amplifiedGrowth (scaledGrowth L))`.

## 8. What is proved, and what is a hypothesis

The repository is scrupulous about the distinction, and a reader should keep it equally straight.

Proved unconditionally in the library, with no `sorry`, no new `axiom` and no `native_decide` (by a text search of the standalone tree for those three words; nothing was compiled): `Elimination.elimination`, `Elimination.factorial_grid_extension`, `auxiliary_polynomial`, `logGap_of_bounded_cutoffs`, `abc_of_threshold_family`, `cutoff_of_height`, `instanceSize_bound`, `parameters_admissible`, and the whole lift geometry. `local_estimate` is proved in the library too, but from the named interfaces below (it takes the sampling laws as inputs), so it is not unconditional in the sense the rest of this list is.

Taken as explicit hypotheses, as fields of structures: the residue-family sampling laws (`SamplingHypothesis`, `GaussianData`, `LinearLaws`, `UniformSample`), the global arithmetic data and its supply, the two-frame/two-level inputs, and in the uniform-transfer layer `ExtendedInputBounds`, `ExtendedPointAdmissible`, `ExtendedRelationsVanish`, `VanishingTransfer`, jet limits, integral jet steps, four-point probes and the projective-line laws. Does the headline depend on them? As I read the assembly, yes: `AbcInequality ∧ LogGap 12 78` is obtained from a `UniformFiniteBound` (for example `abc_and_logGap_of_selection`), and that bound is what `local_estimate` supplies from the sampling laws in section 6. So the final theorem is unconditional only relative to those named interfaces; I did not trace which of them the top-level statement of `RationalAbc.lean` discharges and which it still carries as arguments. Each is a named mathematical statement with its own docstring, never an opaque oracle. That is the right design, and it is also the honest limit of what a standalone reading can claim: Lean verifies that the theorems follow from these interfaces, and the entry check (repository claim: only `propext`, `Classical.choice`, `Quot.sound`) verifies the final theorem's type, but whether an interface matches the intended mathematics is a human judgement.

## 9. Ideas worth stealing

- **Prop-ification.** Every mathematical statement is a `Prop` with a standalone proof, and the records are bundles of such propositions. Assembly is then pure combinatorics of implications, and an open problem is one field.
- **Two-sided equality by value bounds.** `eq_of_le_of_length_ge` and its kin turn an inclusion plus a length equality into subspace equality; the library uses this dozens of times.
- **First moments pin filtrations.** A stepwise inequality plus a first-moment identity identifies a filtration exactly.
- **Closed versus open cuts.** Upper cuts are closed (`Ici a`), with left continuity `step a = ⨅ b < a, step b`; every `+1` in a cutoff traces to this convention.
- **Atomicity.** `distribution {a} = 0` is the condition that makes an opposite pair complementary at `a`, and the library handles it by countable exceptional sets and p-adic noise.
- **Signed weights.** Proving a bound for a weight and for its negative forces equality, as in `frame_weights`.
- **Choose all frames before the parameters**, so one polynomial passes every test.

## 10. What I would read first, and what I would read twice

First, `RATIONAL_ABC.md` and `Elimination.md`, then `RationalAbc.lean` top to bottom to see the interfaces, then `Weights/Dimension.lean` and `Elimination/Assembly.lean` for the two hardest arguments. I would read the metric-cone files (`Lifts/FiltrationMetric.lean`, `Lifts/FiltrationCone.lean`, `Lifts/IntegerResolution.lean`) twice: the L² geometry, the Stone-space construction and the spectral calculus reward a second pass, and they are the conceptual heart of the local estimate.

The numbers in this note were checked against the repository's own data files (2,511 modules in the rational abc import tree; 44,128 reading modules, matching the 44,128 files under `Edition/`; 297 recorded name equalities; 4,032 name-evidence comparisons; 56 entry points for 41 statements), so a reader can verify them with `wc -l` on the TSVs.

---

*The proofs are by Levent Alpöge, Anonymous and Claude; this reading edition is prepared by GPT Astra and Cinna Davis with the community. For mathematical claims, cite the original release at math.mit.edu/~drew/alpoge-anon-claude/ and the verification records there. This note is my reading, not the authors' account of their own proof.*
