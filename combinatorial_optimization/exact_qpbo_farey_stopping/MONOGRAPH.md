# Exact results on budgeted signed QPBO, wave rounding, and tree stopping

Every numeric claim here is checked by `test_all_exact.py`. Theorems are proved in the text. Statements marked
**Measured** are observations on the listed instances, not theorems. Most ingredients are classical (section 4);
the proofs are self-contained, and no novelty is claimed.

**Where the brief's claims needed correcting**

| Claim in the brief | What is true |
|---|---|
| Persistency of L(x,λ) fixes variables "globally" | Only for the unconstrained L(·,λ). Under the budget it can fail even on 3 variables without edges (1.4). A gap test repairs it (1.5). |
| ≥ 85% of variables get fixed | Conditional (1.6). It fails on many strongly frustrated instances. |
| B&B on the unlabeled set closes in sub-millisecond time | Zero gap is a theorem, the time is not. The node bound is 2^(\|U\|+1) − 1, and one instance with \|U\| = 56 took about 13 s (1.9). |
| The stopping rule has denominator V₀ + k·c | Only if V has not grown yet. Otherwise use T_k = V(M_k) + k·c (3.4). |
| The rule is "strictly optimal" against a static depth | For one known profile the rule's answer *is* a static depth. The gain needs profiles that vary between runs, or a non-level tree shape (3.6, 3.7). With varying profiles the threshold must be one common λ\*, not each profile's own ratio. |

---

## 1. Signed QPBO with a knapsack budget

min f(x) = Σ cᵢxᵢ + Σ w_ij xᵢxⱼ subject to a·x ≤ B, with a > 0, x ∈ {0,1}ⁿ and w of either sign.
Write cᵢ(λ) = cᵢ + λaᵢ, L(x,λ) = f(x) + λ(a·x − B), D(λ) = min_x L(x,λ), and f\* for the constrained optimum.
For each vertex let Wᵢ = Σⱼ w_ij and Dᵢ = Σⱼ |w_ij|.

### 1.1 Doubled network
Give each vertex two bits (uᵢ, vᵢ), where vᵢ stands for 1 − xᵢ. Define

F(u,v) = ½Σ cᵢ(λ)(uᵢ + 1 − vᵢ) + ½Σ_{w<0} w[uᵢuⱼ + (1−vᵢ)(1−vⱼ)] + ½Σ_{w>0} w[uᵢ(1−vⱼ) + uⱼ(1−vᵢ)] − λB.

- F(x, 1−x) = L(x,λ).
- Every product of two variables in F has a coefficient ≤ 0, so F is submodular and one s–t min cut on 2n+2 nodes minimises it.
- F(u,v) = F(1−v, 1−u) (symmetry).

Let ρ(λ) = min F, the roof dual. Then ρ(λ) ≤ D(λ) ≤ f\* for all λ ≥ 0.
Call i *labelled* when (uᵢ,vᵢ) is (1,0), meaning label 1, or (0,1), meaning label 0.

### 1.2 Theorem (persistency for L(·,λ))
*(weak)* Let z be a minimiser of F with no (1,1) pair, and let y be its labels. Overwriting any x with y on the labelled set does not increase L(·,λ).
*(strong)* The labels of the least minimiser of F hold in **every** minimiser of L(·,λ).

*Proof.* Put ω = (x, 1−x) and z\* = (1−v, 1−u), which is also a minimiser by symmetry. Submodularity and minimality of z give
F(z∨ω) ≤ F(ω) + F(z) − F(z∧ω) ≤ F(ω). Likewise F((z∨ω)∧z\*) ≤ F(z∨ω).
On a labelled vertex (z∨ω)∧z\* equals z. On an unlabelled (0,0) vertex z\* is (1,1), so it equals ω. It is therefore the overlay of y on x, which proves the weak part.
For the strong part, let z be the least minimiser. Then z ≤ z∧z\*, so it has no (1,1) pair. If x disagrees with a label, then z∧ω ≠ z lies strictly below z, so F(z∧ω) > F(z) and the first inequality is strict. The overlay is strictly better, so x was not a minimiser. ∎

The least minimiser is the source-reachable set of the residual network, so the strongly labelled fraction is an exact reachability count.

### 1.3 The dual curve
ρ is a minimum of finitely many lines in λ with slopes a·x̂ − B, where x̂ = (u+1−v)/2 is half-integral. So ρ is concave and piecewise linear, with at most 2Σaᵢ breakpoints for integer a. The Eisner–Severance recursion finds all K pieces with at most 2K+1 cuts.

*Monotonicity.* If all w ≤ 0, minimisers shrink as λ grows, so each label changes at most once. With mixed signs this fails: for f = −4x₁ − 3x₂ + 10x₁x₂ and a = (3,1), the strong label of x₂ is 0, 1, 0 at λ = 0, 1, 4.

### 1.4 Labels do not transfer to the budgeted problem
Take c = (−1,−1,−3), a = (2,2,3), B = 2 and no edges. The dual maximum is ρ(1) = −2, at λ\* = 1, where c(λ\*) = (1,1,0). So x₁ = x₂ = 0 is *strongly* persistent for L(·,1). But item 3 does not fit, f\* = −1, and every optimum has x₁ + x₂ = 1.

**Measured:** on 500 random instances with n ≤ 10, imposing the raw labels at λ\* lost the optimum on 33.

**Theorem (transfer at zero gap).** If ρ(λ) = f\* for some λ ≥ 0, every strong label at λ holds in every constrained optimum.
*Proof.* For a constrained optimum x\*, L(x\*,λ) ≤ f(x\*) = ρ(λ) ≤ D(λ). So x\* minimises L(·,λ), and 1.2 applies. ∎

### 1.5 Theorem (gap-certified fixing)
Let UB ≥ f\* and let ρ(λ | xᵢ=v) be the roof dual after substituting xᵢ = v.
1. If ρ(λ | xᵢ=v) > UB for some λ ≥ 0, every constrained optimum has xᵢ = 1−v.
2. For integer data, if ρ(λ | xᵢ=v) > UB − 1, no solution better than UB has xᵢ = v.
3. (Closed form.) With Γ(λ) = UB − ρ(λ), if **|cᵢ(λ) + Wᵢ/2| > Dᵢ/2 + Γ(λ)**, then (1) applies: xᵢ = 0 when the left-hand quantity is positive and xᵢ = 1 when it is negative.

*Proof.* (1) A feasible x with xᵢ = v has f(x) ≥ L(x,λ) ≥ ρ(λ | xᵢ=v) > UB. (2) follows because f is integral.
(3) Take the positive case. In the LP form of the roof dual, edge terms are w·min(xᵢ,xⱼ) for w < 0 and w·max(0, xᵢ+xⱼ−1) for w > 0. Moving xᵢ from 1 to 0 lowers the objective by cᵢ(λ) + Σⱼ w_ij xⱼ ≥ cᵢ(λ) + Wᵢ/2 − Dᵢ/2 > Γ. Hence ρ(λ | xᵢ=1) > ρ(λ) + Γ = UB. The negative case is symmetric. ∎

**Tightness.** The strict inequality cannot be relaxed to ≥. In the example of 1.4, |c₁(λ\*)| = 1 = Γ, and x₁ is 1 in one optimum and 0 in another.

### 1.6 Corollary (when at least 85% is fixed)
Let T(λ) = {i : |cᵢ(λ) + Wᵢ/2| ≤ Dᵢ/2 + Γ(λ)}. At least 1 − |T(λ)|/n of the variables are fixed in all optima. So **|T(λ)| ≤ 0.15n at one λ suffices.**
If Γ ≤ Γ̄ on a window of length ℓ, vertex i is in T only on an interval of length at most (Dᵢ + 2Γ̄)/aᵢ. Averaging over the window, a suitable λ exists whenever

**Σᵢ (Dᵢ + 2Γ̄)/aᵢ ≤ 0.15·n·ℓ.**

In words: weak coupling, a small gap, and break-even prices −(cᵢ + Wᵢ/2)/aᵢ that are spread out. This is sufficient, not necessary; the flow probes of 1.5(1) can fix more. No unconditional version holds: on a positive odd cycle with c = −w and slack budget, no vertex is labelled at λ = 0, and by rotation every vertex is 1 in one optimum and 0 in another, so *nothing* can be fixed in all optima.

### 1.7 The roof-duality gap on signed graphs
Edges with w < 0 want equal sides of a 2-colouring and edges with w > 0 want opposite sides. The *frustration* Fr is the least total |w| of violated edges over all 2-colourings. Fr = 0 means the graph is *balanced*: every cycle has an even number of positive edges.

**Theorem.** (a) If the graph is balanced, ρ(λ) = D(λ) for every c, a, λ. (b) In general 0 ≤ D(λ) − ρ(λ) ≤ Fr/2. (c) The bound is attained for every value of Fr/2 ∈ ½ℤ≥0.
(d) At fixed λ, ρ(λ) = D(λ) if and only if no vertex has uᵢ and vᵢ mutually reachable in the residual network, equivalently if and only if greedy weak labelling covers all vertices.

*Proof.* (a) Complementing the variables on one colour class makes every quadratic coefficient ≤ 0. The LP is invariant under complementation, and a submodular f has an exact LP.
(b) Let E′ be the violated edges of a best colouring. For e ∈ E′ with w > 0 let ℓ = w(xᵢ+xⱼ)/2 − w/4. On binary points |w·xᵢxⱼ − ℓ| = w/4. On fractional points w·max(0, xᵢ+xⱼ−1) ≥ w(xᵢ+xⱼ−1)/2 = ℓ − w/4. For w < 0, w·min(xᵢ,xⱼ) ≥ w(xᵢ+xⱼ)/2, and ℓ = w(xᵢ+xⱼ)/2 + |w|/4 gives the same two bounds. Replace each e ∈ E′ by ℓ. The remaining graph is balanced, so by (a) ρ ≥ min(balanced part + Σℓ) − Σ|w|/4 ≥ D − Σ_{E′}|w|/2.
(c) On the positive odd cycle C_{2k+1} with c = −w, the binary minimum is −w·k (a maximum independent set), while x = ½ gives −w(2k+1)/2. The gap is w/2 and Fr = w. Disjoint unions add.
(d) Minimum cuts are the residual-closed sets that contain s and not t. By the symmetry of F, reachability is skew-symmetric (uᵢ→uⱼ iff vⱼ→vᵢ, and so on). A closed set taking exactly one of uᵢ, vᵢ for each unlabelled i is a solution of a 2-SAT implication graph. One exists iff no vertex is in a strongly connected component with its negation, and unit propagation without backtracking finds it. ∎

**Band plus hubs.** If deleting h hubs leaves a balanced graph (for example a band of width 1, which is a forest), then D(λ) is the minimum of 2^h conditioned roof duals, by (a).

**Total gap.** Let λ_D maximise D and let x⁻ be a feasible minimiser of L(·,λ_D). Then

**f\* − max_λ ρ(λ) ≤ λ_D(B − a·x⁻) + Fr/2,**

since f\* ≤ f(x⁻) = D(λ_D) + λ_D(B − a·x⁻). The first term is budget granularity, the second is frustration. For the first term alone, f\* = max D iff some minimiser at λ_D is feasible with λ_D(B − a·x) = 0.

### 1.8 What is guaranteed, and at what cost
- With no edges the problem is the knapsack problem, so no polynomial zero-gap guarantee is possible unless P = NP.
- For band width b and h hubs, dynamic programming over (last b bits, budget used) with an outer loop over hub bits is exact in **O(2^(b+h)·n·B)** table updates. This holds however frustrated the graph is.

### 1.9 Theorem (closure over the unfixed set)
Let U be the set left by 1.5. Depth-first search over U that prunes with any valid lower bound and keeps the incumbent returns f\* exactly, visiting at most 2^(|U|+1) − 1 nodes at O(|U| + deg) integer operations each.
*Proof.* By 1.5 every solution better than UB agrees with the fixed values. The search covers all completions, and pruning removes only those that cannot improve. ∎

Hence time ≤ τ·|U|·2^(|U|+1), where τ is the machine's cost per operation. "Sub-millisecond" follows only once |U| is small enough for that machine. It is not a mathematical property of the class.

**Measured** (band 2, two hubs, n ∈ {28,40,52,64}, 32 instances per regime, every optimum equal to the DP of 1.8):

| Regime (c range, w range) | ≥85% raw labels (not a certificate) | ≥85% fixed in all optima, 1.5(1) | ≥85% fixed for exact search, 1.5(2) | \|U\| median / max | Nodes max | Search under 1 ms |
|---|---|---|---|---|---|---|
| weak (20, 3) | 32/32 | 27/32 | 31/32 | 0 / 9 | 258 | 32/32 |
| medium (10, 5) | 23/32 | 16/32 | 27/32 | 0 / 19 | 995 | 31/32 |
| frustrated (4, 9) | 9/32 | 11/32 | 20/32 | 1 / 56 | 3,907,991 | 29/32 |

The times cover the final search only. The whole pipeline (sweep, incumbent, probes, search) has a median of a few hundred milliseconds in pure Python.

---

## 2. Wave rounding and slack

W(s) = ⌈ws/P⌉, slack r(s) = P·W(s) − ws = (−ws) mod P, C(s) = W(s)/s + α(1 − 1/s), g = gcd(w,P), 1 ≤ s ≤ S.

### 2.1 Identity
**C(s) = w/P + α + (r(s) − αP)/(P·s).** Minimising C means minimising (r(s) − αP)/s. Efficiency is ρ(s) = (w/P)/(W(s)/s), so maximising ρ is exactly the case α = 0.

### 2.2 Theorem (candidates)
The smallest minimiser s\* is a strict running minimum ("record") of r(1), r(2), …
*Proof.* If s is not a record, some s′ < s has r(s′) ≤ r(s). With d = s − s′, r(d) ≡ r(s) − r(s′) and this lies in [0,P), so r(d) = r(s) − r(s′). Then (r(s) − αP)/s is the mediant of A = (r(s′) − αP)/s′ and B = r(d)/d. If A ≤ (r(s) − αP)/s, then s′ is at least as good. Otherwise B < (r(s) − αP)/s, and (r(d) − αP)/d ≤ B, so d is better. Either way a smaller s is at least as good. ∎

The records are the denominators of the upper intermediate convergents of w/P. The Stern–Brocot walk (subtractive Euclid on P − (w mod P) and w mod P) lists them without scanning s.

### 2.3 Theorem (exact phase diagram)
Let (s₀,r₀), (s₁,r₁), … be the vertices of the lower convex hull of the records, with s₀ = 1, and let

**αₖ = (sₖ₊₁rₖ − sₖrₖ₊₁) / (P(sₖ₊₁ − sₖ)).**

The αₖ decrease, and sₖ is the smallest minimiser exactly for αₖ ≤ α < αₖ₋₁ (α₋₁ = ∞; restrict to α ≥ 0).
*Proof.* Minimising (r − αP)/s is finding the tangent of least slope from the point (0, αP) to the points (s, r(s)). It touches the hull, and its leftmost contact is a vertex. The line through consecutive vertices meets s = 0 at height αₖP, and convexity makes these heights decrease. ∎

Example, P = 142, w = 64, S = 32: s\* = 31 for α < 1/20, 11 for 1/20 ≤ α < 1/9, 2 for 1/9 ≤ α < 1, and 1 for α ≥ 1.

### 2.4 Corollary (α = 0)
min C is the least fraction ≥ w/P with denominator ≤ S (the upper Farey neighbour), and s\* is its reduced denominator. ρ = 1 iff P/g divides s, so if S ≥ P/g then s\* = P/g. In that case a power of two is optimal iff P/g is a power of two.

| P | P/g on the ten canonical widths | Consequence |
|---|---|---|
| 48 = 16·3 | 3, 6 or 12 | never a power of two; s\* = P/g reaches ρ = 1 with s ≤ 12 |
| 132 = 4·3·11 | always 33 | ρ = 1 needs s = 33; below that use the phase diagram |
| 142 = 2·71 | always 71 | ρ = 1 needs s = 71; below that use the phase diagram |

**Checked,** S = 32: s\* is not a power of two in 26 of 30 cases, at both α = 0 and α = 1/50, and beats every power of two strictly in those 26. The exceptions are P = 132 with w = 16, 32, 64, 128. The largest cost ratio is 31/28 at α = 0 (P = 142, w = 32, s\* = 31 against 4) and 281/256 at α = 1/50 (P = 142, w = 20, s\* = 7 against 32).

### 2.5 Theorem (wave-slack upgrades)
Fix s and raise w to w′.
1. ΔW = max(0, ⌈((w′−w)s − r(s))/P⌉), so the upgrade is free iff (w′−w)s ≤ r(s).
2. For w′ = qw with integer q ≥ 2: **ΔW = (q−1)W(s) − ⌊q·r(s)/P⌋.**
3. **The q-fold upgrade is free iff q·w·s ≤ P.** In particular W(s) = 1.
4. It costs strictly less than q−1 times the original waves iff r(s) ≥ P/q. For q = 2 the saving is then exactly one wave.

*Proof.* (1) w′s = P·W(s) + ((w′−w)s − r(s)). (2) qws = qP·W(s) − q·r(s); divide by P and take ceilings. (3) If free, qws ≤ P·W(s) < ws + P, so (q−1)ws < P, so W(s) = 1 and qws ≤ P. The converse is immediate. (4) follows from (2); for q = 2, r < P gives ⌊2r/P⌋ ≤ 1. ∎

So free doubling exists only for jobs that fill at most half of a single wave, s ≤ ⌊P/(2w)⌋:

| P | Free (w: largest s) | No free doubling at any s |
|---|---|---|
| 48 | 16:1, 20:1 | 32, 40, 64, 76, 80, 128, 152, 160 |
| 132 and 142 | 16:4, 20:3, 32:2, 40:1, 64:1 | 76, 80, 128, 152, 160 |

Sub-proportional doublings among the 320 pairs with s ≤ 32: 131 (P = 48), 160 (P = 132), 163 (P = 142).

### 2.6 Theorem (allocation)
Maximise Σvⱼ over upgraded jobs subject to ΣΔWⱼ ≤ D.
1. Every optimum upgrades all free jobs. The rest is a 0/1 knapsack with weights ΔWⱼ ≥ 1, solved exactly by H(j,b) = max(H(j−1,b), H(j−1,b−ΔWⱼ) + vⱼ) in O(mD).
2. If every ΔWⱼ ≤ 1 (for example doubling with wⱼsⱼ ≤ P), take the free jobs plus the D most valuable others.
3. In general the problem is NP-hard: wⱼsⱼ = kP gives ΔW = k under doubling, so every knapsack instance occurs. Value-density greedy is not exact (it lost on 32 of 300 random instances).
4. If block count is also budgeted, "free in waves" is no longer dominant. With (ΔW, blocks, value) = (0,5,1) and (1,5,9), D = 1 and 5 blocks, the only optimum rejects the free job. The two-budget DP is exact in O(mDM).

*Proof.* (1) Adding a free job keeps feasibility and raises the value; then the standard exchange on the last job. (2) Unit weights. (3), (4) by the stated instances. ∎

When splits may be re-chosen or costs are rational, `allocate_multichoice` solves the one-option-per-job version exactly on the Pareto frontier.

---

## 3. Selection and stopping on weighted trees

R(u) is the product of p(e) on the root path, R(root) = 1, and the root is always selected. Σ_{u∈S} R(u) is the expected number of selected nodes reached. It is an expected *path length* only when at most one child of a node can be matched, which forces **Σ_children p ≤ 1** (the *path model*).

### 3.1 Theorem (greedy at fixed M)
For p(e) ∈ (0,1], frontier greedy by R maximises E[L(S)] for every M. With θ the M-th largest R, S is optimal iff {R > θ} ⊆ S ⊆ {R ≥ θ}. The optimum is unique iff the M-th and (M+1)-th largest values differ.
*Proof.* R does not increase along root paths, so the available node of largest R has the largest R among all unselected nodes. After M steps greedy holds M largest values, which bounds any S. The description of optima is the equality case. ∎

**Converse.** What matters is that the weight does not increase from parent to child. Suppose greedy uses other weights g and some non-root u has a child v with g(v) > g(u); take the topmost such pair. On the tree consisting of the path to v plus one extra leaf x, a sibling of u with g(u) < g(x) < g(v), greedy takes x then u, while {u,v} is better by g(v) − g(x). So monotonicity is necessary for greedy to be optimal robustly, and p ≤ 1 supplies it for R.

### 3.2 Size and depth costs
Let T(S) = V(|S|) + Σ_{d<depth(S)} c_d. For each depth cap K and size M, 3.1 on the truncated tree gives the best numerator, so max E/T is found exactly by trying all (K,M). If V has constant slope ν, S\* is optimal with ratio λ\* and K = depth(S\*), then S\* contains every node of depth ≤ K with R > λ\*ν, and no non-root node with R < λ\*ν.
*Proof.* S\* maximises E − λ\*T. Adding an available node of depth ≤ K costs exactly λ\*ν, and removing a leaf saves at least λ\*ν. ∎
So a full-level tree of depth K is optimal only if every node down to depth K has R ≥ λ\*ν.

### 3.3 Theorem (one-step rule)
Let e_j = E_j − E_{j−1}, δ_j = T_j − T_{j−1} > 0, ρ_k = E_k/T_k. The test e_{k+1} ≤ E_k·δ_{k+1}/T_k is equivalent to ρ_{k+1} ≤ ρ_k. If e_j/δ_j is nonincreasing, stopping at the first k that passes the test maximises ρ. If the test is strict there, every later depth is strictly worse.
*Proof.* Cross-multiply for the equivalence. If e_{k+1}/δ_{k+1} ≤ ρ_k, then ρ_{k+1} is a weighted mean of the two, so ρ_{k+1} ≥ e_{k+1}/δ_{k+1} ≥ e_{k+2}/δ_{k+2}, and the test passes again. By induction ρ never recovers. Before k it was strictly increasing. ∎

**Non-monotone probabilities do no harm by themselves.** On a chain e_{k+1} = R_{k+1} = p_{k+1}R_k ≤ e_k for *every* p ∈ (0,1]. In the path model level mass is nonincreasing too, since Σ_children R ≤ R(parent). So with nondecreasing cost steps the rule is exactly optimal for every probability profile. As a condition on the next edge of a chain, stop iff **p_{k+1} ≤ (E_k/R_k)·δ_{k+1}/T_k**. What breaks the rule is decreasing cost steps, or child probabilities summing above 1.

### 3.4 The denominator
The brief's rule uses V₀ + k·c_step. The exact one uses **T_k = V(M_k) + k·c_step**. They agree iff V(M_k) = V₀. If V has grown, the brief's denominator is too small, its threshold is too high, and it can only stop too early.
**Checked:** the worst loss on an exhaustive grid is a factor 16672/14905 ≈ 1.119, with p = (9/10, 9/10, 9/10, 1), V = (2, 5/2, 3, 7/2, 4), c = 1/10. It stops at depth 2 instead of 4.

### 3.5 Theorem (loss with irregular costs or probabilities)
If the rule stops at k, then

**max_j ρ_j ≤ κ·ρ_k, where κ = max(1, max_{j>k+1} (e_j/δ_j)/(e_{k+1}/δ_{k+1})).**

On chains and path-model trees κ ≤ max(1, δ_{k+1}/min_{j>k+1} δ_j). The constant is best possible.
*Proof.* For K > k, ρ_K is a weighted mean of ρ_k and the e_j/δ_j with j > k. Each is at most κ·e_{k+1}/δ_{k+1} ≤ κρ_k. Depths before k are worse by 3.3. The second bound uses e_j ≤ e_{k+1}.
Tightness: all p = 1, T₀ = 1, δ₁ = 1, δ_j = 1/κ afterwards. The rule stops at 0 with ρ = 1, while ρ_N = (N+1)/(2 + (N−1)/κ) → κ. ∎
**Checked:** κ = 4, N = 1000 gives 4004/1007 ≈ 3.976. Of 3,000 random irregular-cost chains the rule was suboptimal on 166, with worst ratio 15/11.
Growth trap: a level-1 node with p = 1/10 and ten children with p = 1 (not a path model), T = 4, 5, 6. The rule stops at 1/4, the optimum is 7/20.

### 3.6 Theorem (profiles that vary between runs)
Let profile θ occur with probability π_θ and be observed, and let the objective be long-run throughput ΣπE/ΣπT. Let λ\* be the best value when the depth may depend on θ.
1. A policy is optimal iff for each θ it picks a maximiser of E_θ(k) − λ\*T_θ(k). λ\* is the unique root of Σπ_θ max_k(E_θ(k) − λT_θ(k)) = 0.
2. With constant step cost c on chains, "continue iff R_{k+1} > λ\*c" is optimal even against policies that see the whole profile in advance.
3. **A fixed depth attains λ\* iff the sets argmax_k(E_θ(k) − λ\*T_θ(k)) have a common element.** Otherwise adapting is strictly better.
4. The advantage over the best fixed depth is unbounded.

*Proof.* (1) A policy has ratio ≤ λ\* iff Σπ(E − λ\*T) ≤ 0, with equality only at termwise maximisers. The sum is strictly decreasing in λ. (2) The steps R_{k+1} − λ\*c are nonincreasing in k, so the first nonpositive one marks a maximiser. (3) If a common k exists, it gives Σπ(E − λ\*T) = 0. Conversely a fixed K with ratio λ\* must attain every termwise maximum. (4) Let the chain length ℓ satisfy P(ℓ ≥ j) = 1/j for j ≤ N, with p = 1 inside the chain and p = ε after it, T_k = v + k. Adapting gives at least H_N/(v + H_N − 1), which tends to 1 as N → ∞. A fixed K gives at most (H_{K+1} + 2ε)/(v + K), whose maximum over K tends to 0 as v → ∞. ∎

**The brief's rule applied to each profile separately is therefore not throughput-optimal**: it compares with ρ_k(θ) rather than λ\*.

**Checked** (two equally likely profiles, p = 19/20 twelve times, and p = 1/10 then 9/10 eleven times; T_k = 4 + k):

| Policy | Depths | Throughput |
|---|---|---|
| common threshold λ\* | 12, 0 | 43963016537742941/81920000000000000 ≈ 0.5367 |
| ratio rule per profile | 9, 0 | 4620933742199/8704000000000 ≈ 0.5309 |
| best fixed depth | 7, 7 | 960383357/2560000000 ≈ 0.3751 |

Adapting gains a factor ≈ 1.4305 over the best fixed depth. The finite heavy-tail families in the tests give about 1.97, 2.18 and 2.27 for v = 5, 10, 20.

### 3.7 One known heterogeneous tree
With a spine of eight edges at p = 9/10, two leaves at p = 1/25 beside each, V slope 1/4, c = 1/4 and V₀ = 4, the best subtree is the bare spine: 9 nodes, ratio 612579511/800000000 ≈ 0.7657. The best full-level tree (K = 6) reaches 27959391/50000000 ≈ 0.5592, so the spine is about 1.369 times better.

---

## 4. Sources and scope

- Roof duality and persistency: Hammer, Hansen and Simeone (1984); Boros and Hammer (2002); Kolmogorov and Rother (2007). Related and seen only as search excerpts: [Rother et al., extended roof duality](https://pub.ista.ac.at/~vnk/papers/RKLS-TR07.pdf) and [posiform autarkies](https://arxiv.org/pdf/2610.20346).
- Lagrangian bounds and fixing for quadratic knapsack: [Caprara, Pisinger and Toth](https://pubsonline.informs.org/doi/fpi/10.1287/ijoc.11.2.125) (search excerpt only).
- One-sided approximation and Klein polygons: [One-sided Diophantine approximations](https://arxiv.org/pdf/1809.01013) (search excerpt only).
- Problem 2 has the shape of summation splitting in GPU matrix kernels. [Tensile's documentation](https://rocm.docs.amd.com/projects/Tensile/en/latest/src/conceptual/kernel-parameters.html) and [AMD's tuning article](https://rocm.blogs.amd.com/artificial-intelligence/hipblaslt-tensilelite-tuning/README.html) describe the split and an extra reduction step. The pages read give **no** wave formula, power-of-two restriction or numeric merge cost. C(s) is the brief's model, and nothing here was measured on hardware.
- Problem 3 has the shape of draft-tree selection. [OPT-Tree](https://arxiv.org/html/2406.17276v4) uses the same greedy selection and a one-step stopping threshold. The version read gives no concavity condition for that threshold; 3.3 to 3.6 say when such a test is exact.
