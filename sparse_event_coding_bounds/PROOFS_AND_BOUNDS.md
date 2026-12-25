# Folded bitfields, overflow-carry queues, unequal-cost trees and coalesced waves: proofs and bounds

**Conventions.** `log` is natural and `log₂` binary. `⌈·⌉` is the ceiling. Every result carries a status:

- **Theorem / Proposition / Corollary**: proved below.
- **Checked**: also confirmed exactly by `verify_eim1_pure_math.py` on a finite grid.
- **Lean**: the integer kernel is also proved in `Eim1CodingBounds.lean`.

Section 5 lists corrections to the specification, modelling choices, and what is *not* established.

## Summary of results

| Problem | Result |
|---|---|
| 1 | `S2 < R0 ⇔ 8q+f₀ > 1+1/C`. In an explicit `(p,β,γ)` chain, `m*` is decided exactly by pairwise dyadic thresholds whenever `S2` is useful at all; to leading order `m* ≈ √((1/C+βσ)/(p(1−β)))`, with switch points at `2m²`. |
| 2 | Each fiber is a product of Catalan-type numbers over runs of ones. The minimum worst-case side information is `R_B = log₂ min_{x>1} (x+…+x^B)/(x−1)` bits per burst; `R₂ = log₂(3+2√2) ≈ 2.543`, and `R_B = 2log₂B + 0.627 + o(1)`. |
| 3 | Dominance for all `k ≥ 2`. For general costs the gap is *exactly* `D(u‖p*)/c̄`, with matching variance bounds above and below. Two exact dynamic programs. |
| 4 | Against per-window optima the sharp ratio is `2 − 1/min(W,8)` for `C > W`, and `1` for `C ≤ W`. Against the global chain-DAG optimum it is `min{W, max(min(T,C), 1+min(T,(C−W)⁺)(1−1/W))}`. Sharp skew and Gini bounds. |

---

# Problem 1. Folded two-level coding

## 1.1 Crossover

**Theorem 1.1 (Lean, Checked).** Let `Z = qTC` be the number of empty blocks and `F = f₀T` the number of empty windows, with block-size `m`. Then
`L_S2 < L_R0 ⇔ mq + f₀ > 1 + 1/C`. For `m=8` this is `8q + f₀ > 1 + 1/C`, and if `f₀=0` it is `q > (C+1)/(8C)`.

*Proof.* `L_S2 = T + (T−F)C + m(TC−Z)` and `L_R0 = mTC`. Hence `L_S2 < L_R0 ⇔ T + TC < mZ + FC`. Divide by `TC > 0`. ∎

## 1.2 The model

The specification names `β` and `γ` but fixes no process. We use the following stationary ergodic one, for `0<p<1`, `0≤β<1`, `0≤γ≤1`.

> At each tick, with probability `β` the whole vector `X ∈ {0,1}^C` is kept. With probability `1−β` it is redrawn from `π`, where `π` is: with probability `γ`, all `C` coordinates equal one common Bernoulli(`p`) bit; with probability `1−γ`, the coordinates are i.i.d. Bernoulli(`p`).

This is a renewal process (redraw epochs are regenerations). Each channel is a two-state Markov chain with
`P(0→1) = p(1−β)` and `P(1→0) = (1−p)(1−β)`.

**Proposition 1.2 (Checked).** The density is `p`, the lag-1 autocorrelation of a channel is `β`, and the same-tick correlation of two channels is `γ`. Put
`s = 1−p`, `r = 1−p(1−β)`, `s₀ = γ(1−p)+(1−γ)(1−p)^C`, `σ = 1−s₀`, `r₀ = 1−σ(1−β)`. Then
`q(m) = P(a channel is silent for m ticks) = s r^{m−1}` and `f₀(m) = P(all channels are silent for m ticks) = s₀ r₀^{m−1}`.

*Proof.* `π` is stationary, with marginal `p` and `E[X_cX_c'] = γp+(1−γ)p²`, which gives correlation `γ`. Also `E[X(t)X(t+1)] = βp+(1−β)p²`, which gives autocorrelation `β`. A silent channel stays silent with probability `β+(1−β)s = r`; the all-silent vector stays all-silent with probability `β+(1−β)s₀ = r₀`. Multiply along the chain. ∎

By stationarity and ergodicity, bits/event converges almost surely as `T→∞` to `J(m)/p`, where `J` is the expected number of bits per slot:

`J_S2(m) = 1/(mC) + (1−f₀(m))/m + 1 − q(m)`,

`J_SW(m) = 1/(mC) + (1−f₀(m))/m + (1/m) Σ_{w=1}^m P_m(w) ℓ_m(w)`, with `ℓ_m(w) = ⌈log₂m⌉ + ⌈log₂ C(m,w)⌉`.

Raw coding costs `J = 1`.

## 1.3 Exact optimisation of S2

Write `c = 1+1/C`, `λ = −log r > 0`, `μ = −log r₀ > 0`, extend `q, f₀` to real `m>0`, and set
`V(m) = 1−J_S2(m) = q(m) + (f₀(m) − c)/m`. So S2 beats raw iff `V(m)>0`.

**Theorem 1.3 (shape).** `V` is increasing, then decreasing on a possibly empty bounded interval, then increasing; and `V<0` throughout the final increasing piece. Hence if `V>0` somewhere, `V` has a unique positive local maximum, which is its global maximum. It is the smaller root of

`λ m² q(m) + (1+μm) f₀(m) = 1 + 1/C`.  (1)

*Proof.* Differentiating, `V'(m) = (c − Ψ(m))/m²` with `Ψ(m) = λm²q(m) + (1+μm)f₀(m)`. Here `Ψ(0) = s₀/r₀ ≤ 1 < c`, since `r₀ = s₀+β(1−s₀) ≥ s₀`. Also

`Ψ'(m) = m[ λ(2−λm)q(m) − μ²f₀(m) ]`.

Since `q ∝ e^{−λm}` and `f₀ ∝ e^{−μm}`, `Ψ'(m)>0` iff `(2−z)e^{(κ−1)z} > K`, where `z=λm`, `κ=μ/λ` and `K>0` is a constant. The `z`-derivative of the left side has the sign of `(κ−1)(2−z)−1`. As `κ ≥ 1` (because `s₀ ≤ s`), this is nonincreasing in `z`, so the left side rises and then falls (either part may be empty). Thus `{Ψ'>0}` is an interval and `Ψ` has sign pattern (−,+,−) for its slope. Starting below `c`, `Ψ` crosses `c` upward at most once and then downward at most once, so `{V'<0}` is empty or an interval `(m₁,m₂)`.

As `m→∞`, `V(m) = −c/m + (exponentially small)`, so `V→0` from below. Hence `V` is eventually increasing, `m₂<∞`, and `V<0` on `[m₂,∞)`. If `{V'<0}` is empty then `V<0` everywhere. ∎

**Theorem 1.4 (exact regime thresholds; Checked).** For dyadic `m`, `J_S2(2m) < J_S2(m)` iff

`s r^{m−1}(1−r^m) < (1/2m)·[ 1/C + 1 − 2s₀r₀^{m−1} + s₀r₀^{2m−1} ]`.  (2)

If `min_{m∈{4,8,16,32}} J_S2(m) < 1`, then `m*` is the first `m ∈ {4,8,16}` at which (2) fails, and `32` if it never fails. If the minimum is `≥ 1`, raw coding is at least as good.

*Proof.* (2) is `J_S2(2m) − J_S2(m) < 0` written out. Suppose the best sample `m*` has `V(m*)>0`. Then `m*<m₂`, and `V` is increasing-then-decreasing on `(0,m₂)`. Samples before `m*` are therefore strictly increasing up to `m*` (an equal sample could only be a tie for the maximum, and then the first one is returned). The next sample does not improve on `m*`, by optimality. So the scan stops at a maximiser. ∎

The hypothesis is needed. For dense data `J` can fall again towards `1⁺`: with `C=20, p=0.31, β=γ=0`, `J = 1.0358, 1.0799, 1.0630, 1.0328`. Raw coding wins there.

**Closed form without shared silence.** If `f₀` is negligible, (1) is `λm²(s/r)e^{−λm} = c`, whose smaller root is

`m° = −(2/λ) W₀( −½ √(cλr/s) )`, which exists iff `cλr/s ≤ 4/e²`,

with `W₀` the principal Lambert branch. (Take square roots to get `−(λm/2)e^{−λm/2} = −½√(cλr/s)`.) For `β=0` this is the classical Dorfman pooling trade-off, `m° ≈ 1/√p`.

## 1.4 Sparse closed form with certified error

Let `A = 1/C + βσ`, `B = p(1−β)`, `a₀ = σ(1−β)` and `J_lin(m) = A/m + mB + a₀ + pβ`.

**Theorem 1.5 (Checked).** For every integer `m≥1`, `J_lin(m) − ε(m) ≤ J_S2(m) ≤ J_lin(m)`, where

`ε(m) = (m−1)Bp + C(m−1,2)B² + [ (m−1)a₀σ + C(m−1,2)a₀² ]/m`.

Consequently:

1. `J_lin(2m) < J_lin(m) ⇔ A/B > 2m²`. The leading-order optimum is

   | `A/B = (1/C+βσ)/(p(1−β))` | `<32` | `32…128` | `128…512` | `>512` |
   |---|---|---|---|---|
   | `m*` | 4 | 8 | 16 | 32 |

   and the real-valued optimum is `√(A/B)`.
2. If `J_lin(m₀) < J_lin(m) − ε(m)` for all other `m ∈ {4,8,16,32}`, then `m* = m₀` exactly.

*Proof.* For `0≤a≤1`, Bonferroni gives `1−na ≤ (1−a)^n ≤ 1−na+C(n,2)a²`. With `n=m−1` and `a=B`,
`1−q(m) = 1−(1−p)(1−B)^{n}` lies between `p+nB−nBp−C(n,2)B²` and `p+nB(1−p) ≤ p+nB`. Likewise `1−f₀(m)` lies between `σ+na₀−na₀σ−C(n,2)a₀²` and `σ+na₀`. Substitute, using `p+(m−1)B = pβ+mB` and `σ+(m−1)a₀ = βσ+ma₀`. Item 2 follows since `J_S2(m₀) ≤ J_lin(m₀) < J_lin(m)−ε(m) ≤ J_S2(m)`. ∎

**Fully shared silence.** If `γ=1` then `σ=p`, and `A/B > 2m²` becomes an explicit burstiness threshold: the switch `m→2m` happens at

`β > (2m² − 1/(Cp)) / (2m² + 1)`.

## 1.5 The weight-class code SW

**Proposition 1.6 (Checked).** Let `a=p(1−β)`, `b=(1−p)(1−β)`. Then `P_m(0)=(1−p)(1−a)^{m−1}`, `P_m(m)=p(1−b)^{m−1}`, and for `1≤w≤m−1`, `z=m−w`,

`P_m(w) = Σ_{i≥1} C(w−1,i−1)(1−b)^{w−i} { C(z−1,i−1)(1−a)^{z−i}[p bⁱa^{i−1} + (1−p)aⁱb^{i−1}] + C(z−1,i−2)(1−a)^{z−i+1} p(ab)^{i−1} + C(z−1,i)(1−a)^{z−i−1}(1−p)(ab)ⁱ }`,

where a term with a vanishing binomial is omitted (and `C(z−1,−1)=0`).

*Proof.* Condition on `i` runs of ones and `l` runs of zeros, `|i−l| ≤ 1`. There are `C(w−1,i−1)C(z−1,l−1)` such strings. All those with the same end symbols have the same probability, read from the number of transitions of each type. The cases are: `l=i` (two orientations), `l=i−1` (starts and ends with 1), `l=i+1` (starts and ends with 0). ∎

`J_SW` is thus an explicit rational function and `m*` is the minimiser of four explicit numbers. No analogue of Theorem 1.3 is claimed for SW, because of the integer ceilings.

**Theorem 1.7 (sparse regime for SW).** Put `n_w = β^{w−1}(1−β)[2+(m−w−1)(1−β)]` for `w<m`, `n_m=β^{m−1}`, and `K_m(β) = (1/m) Σ_w ℓ_m(w) n_w`. For fixed `β` and `m`, uniformly in `C` and `γ`, as `p→0`:

`J_SW(m) = [1/C+1−f₀(m)]/m + p K_m(β) + O(p²)`.

When `J_lin`'s linearisation of `f₀` applies, `2m` beats `m` to leading order iff `A/p > 2m(K_{2m}(β) − K_m(β))`.

*Proof.* By Prop. 1.6, `P_m(w)` for `w≥1` is a polynomial in `p` with no constant term. Its linear coefficient comes from `i=1`: two border placements of a run of `w` ones, each contributing `(1−β)β^{w−1}`, and `m−w−1` interior placements, each contributing `(1−β)²β^{w−1}`; the full run contributes `β^{m−1}`. ∎

Thresholds on `x=A/p` (exact at `β=0`, where `K_m=2log₂m`; other entries rounded):

| `β` | 4→8 | 8→16 | 16→32 |
|---|---|---|---|
| 0 | 16 | 32 | 64 |
| 1/2 | 11.21 | 23.46 | 46.76 |
| 9/10 | 3.29 | 10.78 | 29.20 |

In these units S2 switches at `2m²(1−β)`, i.e. 32, 128, 512 at `β=0`. SW therefore tolerates larger blocks in sparse data, as its payload grows like `log m` instead of `m`.

## 1.6 Sharp examples (exact rational evaluation; Checked)

`C=20, p=1/100, γ=1`, changing **only** `β`. Entries are bits/event at `m = 4, 8, 16, 32`.

| `β` | `m*` (both codes) | S2 | SW |
|---|---|---|---|
| 1/2 | **4** | 4.347, 5.590, 8.994, 15.881 | 4.439, 5.115, 6.157, 7.274 |
| 9/10 | **8** | 2.871, 2.527, 2.942, 4.305 | 2.552, 2.219, 2.513, 3.223 |
| 97/100 | **16** | 2.611, 1.984, 1.847, 2.133 | 2.169, 1.477, 1.294, 1.528 |
| 199/200 | **32** | 2.519, 1.789, 1.454, 1.346 | 2.028, 1.185, 0.744, 0.573 |

- Changing only `γ` (`C=20, p=1/100, β=9/10`): `m*=16` at `γ=0` and `m*=8` at `γ=1`, for both codes.
- Changing only `p` (`C=20, β=1/4, γ=1/2`), for S2: `m*=4,8,16,32` at `p=1/20, 1/1000, 1/4000, 1/20000`.

**The reference instance.** Matching the model to the instance's `(p, q, f₀)` at `m=8` gives `β≈0.267`, `γ≈0.695`, and reproduces 7.454 bits/event at `m=8`. The fitted model predicts 6.043, 7.454, 10.377, 14.638 bits/event for S2, so it prefers `m=4`. This extrapolates from three summary statistics; it is not a measurement on the data.

## 1.7 Query cost

A decoded block has at most 32 bits, so on a word-RAM with word size at least 32, AND, XOR and CLZ on aligned blocks take `O(1)` for each `m ∈ {4,8,16,32}`. This does not constrain `m*` within the set. Two costs lie outside `L_S2` and `L_SW`:

- *Random* access to block `(t,c)` needs a rank directory over the two masks. A sequential cursor needs nothing extra.
- SW blocks must be unranked before bitwise use: `O(m) ≤ 32` steps, or a `2^m`-entry table, which is practical for `m≤8` or so.

---

# Problem 2. FIFO overflow-carry

## 2.1 Conservation and displacement

**Theorem 2.1 (Lean for the identity; Checked).** For every `n`, `Σ_{t<n}Y(t) + Q(n−1) = Σ_{t<n}A(t)`. If the queue is empty at `N'≥N`, then `ΣY=ΣA`. Under FIFO service, the largest delay equals `max_t Q(t)`.

*Proof.* If `x=Q(t−1)+A(t)≥1` then `Y=1, Q(t)=x−1`; if `x=0` then `Y=Q(t)=0`. Either way `Q(t)=Q(t−1)+A(t)−Y(t)`; telescope. The `j`-th arrival of slot `t` departs at `t+Q(t−1)+j−1`, so the largest delay in a slot with `A(t)≥1` is `Q(t−1)+A(t)−1 = Q(t)`. In a slot with no arrivals `Q` does not increase, so `max Q` is attained at a slot with arrivals (or is 0). ∎

## 2.2 The fiber

**Theorem 2.2 (Lean for the prefix criterion; Checked).** Let `Y` be a drained output whose maximal runs of ones have lengths `L₁,…,L_s`. Then `Φ(A)=Y` iff `A=0` wherever `Y=0`, and on each run of length `L` the arrivals `a₁,…,a_L` satisfy

`S_j := a₁+…+a_j ≥ j` for `1≤j≤L`, and `S_L = L`.  (3)

Hence, with multiplicities unrestricted or bounded by `B`,

`|Φ^{-1}(Y)| = Π_i Cat(L_i)`,  `|Φ_B^{-1}(Y)| = Π_i T_B(L_i)`,  `T_B(L) = (1/(L+1)) [x^L](1+x+…+x^B)^{L+1}`.

*Proof.* `Y(t)=0` iff `Q(t−1)=0` and `A(t)=0`. So each run starts from backlog 0 and must end with backlog 0. Within a run, as long as outputs are 1, the backlog after `j` slots is `S_j−j`, and output `j` equals 1 iff `S_{j−1}−(j−1)+a_j ≥ 1`, i.e. `S_j ≥ j`. The end condition is `S_L=L`. This is (3), and runs do not interact.

To count, append `a_{L+1}=0`. Condition (3) says that the word `a₁…a_{L+1}` with steps `a_i−1` first reaches `−1` at time `L+1`. Among words of length `L+1` with letter sum `L`, the total step is `−1`, so by the cycle lemma the `L+1` rotations are distinct and exactly one has this property (its last letter is then 0). Dividing the number of words by `L+1` gives `T_B(L)`, and for `B≥L` this is `(1/(L+1))C(2L,L) = Cat(L)`. ∎

**Excursion form.** Replace slot `i` by `a_i` up-steps and one down-step. Then (3) is precisely a Dyck path of semilength `L` (unique decoding: arrivals are the numbers of up-steps before successive down-steps). Returns to 0 split it into busy periods, and a busy period of length `j` can be filled in `Cat(j−1)` ways, giving `Cat(L)=Σ_{j=1}^L Cat(j−1)Cat(L−j)`. Special cases: `B=1` gives 1 and `B=2` gives the Motzkin numbers.

**Corollary 2.3 (boundary run).** The number of `(a₁,…,a_L)` with `S_j≥j` and `S_L=L+h` is `b(L,h) = ((h+2)/(L+h+1)) C(2L+h−1, L−1)`. If arrivals are confined to `t<N` and a run of `Y` has `L` slots before `N` and `h≥1` from `N` on, its factor in the fiber is `b(L,h)` instead of `Cat(L+h)`.

*Proof.* These are ballot paths with `L+h` up-steps and `L` down-steps that end in a down-step. Delete it, and apply the ballot formula to `L+h` up-steps and `L−1` down-steps. In the boundary run the arrivals after `N` are 0, so `S` must have reached `L+h` by slot `L`, and later inequalities hold automatically. ∎

**Corollary 2.4 (per-output cost).** The least number of bits sufficient to identify any `A` with the given `Y` by a fixed-length label is exactly `⌈Σ_i log₂T_B(L_i)⌉`. Moreover `T_B(L) ≤ τ_B^L` with `τ_B = min_{x>0}(1+x+…+x^B)/x`, and for `B≥2` `(1/L)log₂T_B(L) → log₂τ_B`: `log₂3` for `B=2`, increasing to 2 as `B→∞`.

*Proof.* The first claim is a count. Concatenation gives `T_B(L)T_B(L') ≤ T_B(L+L')`, and `T_B(L) ≤ φ(x)^{L+1}x^{−L}` with `φ=1+x+…+x^B`; Fekete's lemma then gives `T_B(L)^{1/L} ≤ lim ≤ φ(x)/x` for every `x`. For the matching lower bound (`B≥2`), let `x̂` be the minimiser, so `x̂φ'(x̂)/φ(x̂)=1`, and let `Z_1,…,Z_{L+1}` be i.i.d. on `{0,…,B}` with `P(Z=i)=x̂^i/φ(x̂)`; these have mean 1. Then `[x^L]φ(x)^{L+1} = φ(x̂)^{L+1}x̂^{−L}·P(ΣZ_i=L)`. The target `L` is within 1 of the mean `L+1`, and `Z` has span 1, so by the local limit theorem this probability is `Θ(L^{−1/2})`. ∎

## 2.3 The minimum rate per burst

A *burst* is a slot with `A(t)≥1`; let `k(A)` be the number of bursts, and `2≤B<∞`. Consider prefix codes for `A` given `Y` (the decoder knows `Y`).

**Theorem 2.5 (Checked).** Let `g(x)=x+…+x^B` and

`R_B := log₂ min_{x>1} g(x)/(x−1)`.

- **Achievability.** There is a side-information prefix code whose length is at most `⌈R_B·k(A)⌉` for *every* drained `A` with multiplicities at most `B`.
- **Converse.** For `R<R_B`, no family of codes has length at most `R·k(A)+o(k(A))` for all `A`.

*Proof.* Let `N_B(L,k)` count the solutions of (3) with `k` nonzero letters, all at most `B`. As in Theorem 2.2,
`N_B(L,k) = (1/(L+1)) [y^k x^L] (1+y g(x))^{L+1}`.

*The minimiser.* Stationarity of `g/(x−1)` reads `x g'(x)/g(x) = x/(x−1)`. The left side is the mean of the law `∝x^i` on `{1..B}`, increasing in `x`; the right side decreases. So there is a unique minimiser `x*`. The left side also increases with `B`, so `x*` decreases with `B`; for `B=2` the equation is `x²−2x−1=0`, whence `x* ≤ 1+√2`. Put `y*=(x*−1)/g(x*) = 2^{−R_B}`, so `1+y*g(x*)=x*`.

*Achievability.* For each run,
`Σ_k N_B(L,k) y*^k = (1/(L+1))[x^L](1+y*g(x))^{L+1} ≤ (1/(L+1)) x*^{L+1}/x*^{L} = x*/(L+1)`.
For `L≥2` this is at most `(1+√2)/3 < 1`; for `L=1` the sum is `y*<1`. Multiplying over runs, `Σ_{A∈Φ_B^{-1}(Y)} 2^{−R_B k(A)} ≤ 1`. Kraft's inequality gives a prefix code with lengths `⌈R_B k(A)⌉`.

*Converse.* Let `α_k = max_L N_B(L,k)`. Concatenating runs gives `α_kα_l ≤ α_{k+l}`, so `α_k^{1/k}` converges to its supremum. Let `T(y)=1+Σ_{k≥1}y^kΣ_L N_B(L,k)`, the generating function of plane trees with out-degrees at most `B` in which `y` marks internal nodes, so `T=1+y g(T)`. Inside its disc of convergence and for `y>0`, `T(y)>1` is finite and `y=(T−1)/g(T) ≤ y*`, so the radius is at most `y*`. As `L≤Bk`, `Σ_L N_B(L,k) ≤ Bk·α_k`. Hence `limsup (Bkα_k)^{1/k} ≥ 1/y*`, i.e. `lim α_k^{1/k} ≥ 2^{R_B}`; equality follows from the achievability bound `N_B(L,k) ≤ 2^{R_B k}`. So for each `ε>0` and large `k` some single output has at least `2^{k(R_B−ε)}` preimages with exactly `k` bursts, and one of them needs at least `k(R_B−ε)` bits. ∎

| `B` | 1 | 2 | 3 | 4 | 8 | 16 |
|---|---|---|---|---|---|---|
| `R_B` (bits/burst) | 0 | `log₂(3+2√2)` ≈ 2.5431 | 3.7615 | 4.6073 | 6.6220 | 8.6256 |

(For `B=1` the map is injective.)

**Corollary 2.6.** `R_B = 2log₂B + log₂κ + o(1)`, `κ = min_{c>0}(e^c−1)/c² ≈ 1.5441`, so `log₂κ≈0.627`.

*Proof.* Put `x=1+c/B`. Then `g(x)/((x−1)B²) = (1+c/B)((1+c/B)^B−1)/c² → (e^c−1)/c²` locally uniformly on `c>0`. Binomial expansion bounds the left side below by `1/c + (B−1)(B−2)c/(6B²)`, so for `B≥3` minimisers stay in a fixed compact subset of `(0,∞)`. ∎

So the true cost is about *twice* the naive `log₂B`: burst positions inside a run cost as much as burst sizes.

**Proposition 2.7 (overflow bursts have no finite rate; Checked).** If only slots with `A(t)≥2` count as bursts, the minimum rate is infinite for every `B≥2`. *Proof.* In a run of length `L`, choose `i<j`, set `a_i=2, a_j=0`, and all other letters 1. All `C(L,2)` choices satisfy (3) and have a single overflow burst. ∎

**Proposition 2.8 (average case).** If arrivals are i.i.d. with `P(A=a)∝θ^a` on `{0,…,B}`, then, conditionally on a drained `Y`, `A` is uniform on its fiber, and `H(A|Y)=E Σ_i log₂T_B(L_i)`. *Proof.* The probability of `A` depends only on `ΣA=ΣY`. ∎

---

# Problem 3. Unequal costs

## 3.1 The binary case

**Theorem 3.1 (Lean, rational form; Checked for `k≤300`).** For every integer `k≥2`, `P_k(4^{1/(k+1)}) = −(u−2)²/u² < 0` with `u=4^{1/(k+1)}`, and `C(1,k) > 2/(1+k)`.

*Proof.* As `u^{k+1}=4`, `u^k=4/u` and `u^{k−1}=4/u²`. So `P_k(u) = 4/u−4/u²−1 = −(u²−4u+4)/u²`. Now `u=2` iff `k=1`, so the value is negative for `k≥2`. For `x≥1`, `P_k'(x)=x^{k−2}(kx−k+1)>0`, so `P_k(u)<0=P_k(ρ_k)` with `u>1` gives `ρ_k>u`. Thus `ρ_k^{k+1}>4`, i.e. `log₂ρ_k>2/(k+1)`. Each step is reversible, which proves the stated equivalences. ∎

The Lean statement avoids real roots: if `a,b>0`, `a≠2b` and `(a/b)^{n+2}≤4`, then `aⁿ(a−b)<b^{n+1}`, for all `n`.

## 3.2 General costs

Let `c₁≤…≤c_m` be positive integers, `m≥2`, with mean `c̄`, variance `v=(1/m)Σ(c_i−c̄)²` and range `Δ=c_m−c₁`. Let `ρ>1` solve `Σρ^{−c_i}=1`, `θ*=log ρ`, `θ₀=(log m)/c̄`, and `p*_i=ρ^{−c_i}`; `u` is the uniform law. Define the cumulant function `ψ(θ)=logΣe^{−θc_i}`.

**Theorem 3.2 (exact gap).**

`C(c) − log₂m/c̄ = D₂(u‖p*)/c̄ = (1/(c̄ log 2)) ∫₀^{θ*}(θ*−s) Var_s(c) ds`,

where `D₂` is relative entropy in bits and `Var_s` is the variance of the costs under weights `∝e^{−sc_i}`. The gap is positive iff the costs are not all equal.

*Proof.* `D(u‖p*) = Σ(1/m)[−log m + c_iθ*] = c̄θ*−log m`. For the integral, `ψ(0)=log m`, `ψ'(0)=−c̄`, `ψ''(s)=Var_s(c)` and `ψ(θ*)=0`; use Taylor's formula with integral remainder. Relative entropy vanishes iff `p*=u`, i.e. iff all costs coincide. ∎

**Theorem 3.3 (variance bounds; Checked).** If `Δ>0`,

`(v/c̄)·(e^{−Δθ₀}−1+Δθ₀)/Δ² < θ*−θ₀ < (v/c̄)·(e^{Δθ*}−1−Δθ*)/Δ²`.  (4)

Divide by `log 2` for bits. The leading constant is sharp: for `c=(n,n+1)` the gap divided by `v(log m)²/(2c̄³)` tends to 1.

*Proof.* Let `w_i(s)=e^{−sc_i}/Σ_je^{−sc_j}`. Then `e^{−sΔ} ≤ m w_i(s) ≤ e^{sΔ}`. As `Var_s(c)=min_a Σw_i(s)(c_i−a)²`, comparing with uniform weights gives `e^{−sΔ}v ≤ Var_s(c) ≤ e^{sΔ}v`, with strict inequality for `s>0`. Insert into Theorem 3.2, using `∫₀^θ(θ−s)e^{∓sΔ}ds = (e^{∓Δθ}−1±Δθ)/Δ²`. The lower expression increases in `θ`, and `θ*>θ₀`, so `θ*` may be replaced by `θ₀`. If `Δθ*→0`, both sides of (4) are `(vθ²/2c̄)(1+o(1))` with `θ₀~θ*`, and `θ₀=(log m)/c̄`. ∎

| costs | capacity (bits/cost) | gap | lower bound (4) |
|---|---|---|---|
| (1,2) | 0.694242 | 0.027575 | 0.022135 |
| (1,3) | 0.551463 | 0.051463 | 0.034832 |
| (1,1,2) | 1.271553 | 0.082831 | 0.063154 |
| (1,2,3) | 0.879146 | 0.086665 | 0.051930 |

## 3.3 Finite-horizon trees

"Total integer cost budget `B`" has two natural readings; both are solved.

**Theorem 3.4 (horizon budget: every codeword costs at most `B`; Lean for `m=2`; Checked).** Let `L(b)` be the largest number of codewords of a prefix code with all codeword costs at most `b`. Then

`L(b) = max(1, Σ_{i:c_i≤b} L(b−c_i))`,

computable in `O(mB)` additions, and an optimal tree is read off by expanding a node whenever the sum is at least 2 and stopping otherwise. Moreover `ρ^{b−c_m+1} ≤ L(b) ≤ ρ^b`, so `(1/b)log₂L(b)→C(c)`.

*Proof.* A tree is a single leaf, or a root whose `i`-th subtree is absent or is a tree with horizon `b−c_i`; the latter needs `c_i≤b`. Subtrees are chosen independently and leaf counts add. This yields both the bound and an optimal tree, by induction on `b`. *Upper bound:* Kraft's inequality `Σ_wρ^{−cost(w)}≤1` holds for prefix codes (induct on the tree, using `Σρ^{−c_i}=1`), and each term is at least `ρ^{−b}`. *Lower bound:* if `b≤c_m−1` the bound is at most 1. If `b≥c_m`, all `m` terms are present, and by induction `L(b) ≥ Σρ^{b−c_i−c_m+1} = ρ^{b−c_m+1}`. ∎

**Theorem 3.5 (sum budget: the codeword costs add up to at most `B`; Checked).** Let `G(n)` be the least total codeword cost of an `n`-word prefix code. Then `G(1)=0` and, for `n≥2`,

`G(n) = min{ Σ_i[G(n_i)+c_in_i] : Σn_i=n, 0≤n_i<n }`, `G(0)=0`.

Processing symbols one at a time (min-plus convolution) takes `O(mn²)` operations for all sizes up to `n`. `G` is strictly increasing, and the maximum cardinality is `max{n : G(n)≤B}`. Also `G(n) ≥ n log_ρ n`.

*Proof.* In an optimal tree with `n≥2` leaves no node has exactly one child, as contracting it lowers the cost; hence `n_i<n`. If `n_i` leaves lie below symbol `i`, that edge contributes `c_in_i` and the subtree at least `G(n_i)`; independent optimal choices attain equality. Deleting a leaf from an optimal `(n+1)`-leaf tree and contracting any unary node strictly lowers the cost, so `G` is strictly increasing. By Kraft and Jensen, `1 ≥ Σρ^{−ℓ_j} ≥ nρ^{−G(n)/n}`. ∎

**Theorem 3.6 (greedy closed form; Checked).** Give each node `v` of the infinite `m`-ary tree the increments `cost(v)+c₁+c₂` and `cost(v)+c_j` for `3≤j≤m`. Then `G(n)` is at least the sum of the `n−1` smallest increments. Equality holds if `m=2` or `c₃≥c₁+c₂`. Without that hypothesis equality can fail.

*Proof.* By exchange, an optimal node with `j` children uses the `j` cheapest symbols. Splitting leaf `v` in two adds `cost(v)+c₁+c₂` to the total and adds one leaf; adding child `j≥3` adds `cost(v)+c_j` and one leaf. So a tree with `n` leaves is a set of `n−1` increments closed under precedence: `(v,j)` needs `(v,j−1)`, and any increment at `v·i` needs `(v,max(i,2))`. This gives the lower bound. Under the hypothesis each predecessor is no more expensive than its successor: `c₁+c₂≤c₃≤c₄≤…`, and an increment at `v·i` costs at least `cost(v)+c_i+c₁+c₂`, which exceeds the increment `(v,max(i,2))`. So the `n−1` smallest, with ties broken along precedence, form a closed set. For costs `(1,1,1)` and `n=2`, `G(2)=2` but the smallest increment is 1. ∎

---

# Problem 4. Coalesced waves

## 4.1 Setting

Fix a per-window depth cap `m` (`m=8` for bytes). In window `t` let `h_{t,r}=|{c:w_{t,c}>r}|` be the layer sizes, `R_t=max_cw_{t,c}`, `E_t=Σ_cw_{t,c}`, and `Λ=ΣR_t`, `E=ΣE_t`. A wave is a set of at most `W` events from distinct channels. Two offline optima are natural:

- `OPT_win`: waves may not mix windows; the events of a channel within a window form a chain.
- `OPT_glob`: only the per-channel chains over the whole horizon constrain the schedule.

**Lemma 4.1 (Checked).** `OPT_win = Σ_t max(R_t,⌈E_t/W⌉)` and `OPT_glob = max(max_cΣ_tw_{t,c}, ⌈E/W⌉)`.

*Proof.* Chain length and capacity give the lower bounds. For the upper bound let `D` be the claimed value and place the events, channel by channel, at consecutive positions `0,1,2,…`; position `x` goes to wave `x mod D`. A channel has at most `D` events, so they land in distinct waves and can be put in chain order. At most `WD` events give at most `W` per wave. ∎

Clearly `OPT_glob ≤ OPT_win ≤ N_waves`. Since `⌈h/W⌉ ≤ 1+(h−1)/W`,

`N_waves ≤ E/W + Λ(1−1/W)`.  (5)

## 4.2 Per-window optimum

**Theorem 4.2 (Lean for the upper bound and `2≤W≤8` layer witnesses; Checked).** Over all `T` and all matrices with depth cap `m`,

`sup N_waves/OPT_win = 1` if `C≤W`, and `= 2 − 1/min(W,m)` if `C>W`.

*Proof.* It suffices to treat one window, as a ratio of sums is at most the largest ratio. If `C≤W` every layer is one wave, so `N=R≤OPT`. Let `C>W` and `D=OPT`. Since `N` is an integer, (5) and `E≤WD` give `N ≤ D+R−⌈R/W⌉`, where `R≤min(D,m)`, and `R−⌈R/W⌉` is nondecreasing in `R`.
If `D≤m`, `N/D ≤ 2−⌈D/W⌉/D`. For `D≤W` this is `2−1/D ≤ 2−1/min(W,m)`; for `D>W` it is at most `2−1/W`, and then `W<m`. If `D>m`, `N/D ≤ 1+(m−⌈m/W⌉)/D`, smaller than the value at `D=m`.

*Witness.* Let `d=min(W,m)`, with `d−1` layers of size `W+1` and one of size 1: channel 0 has weight `d` and `W` further channels have weight `d−1`. Then `E=(d−1)(W+1)+1 ≤ Wd` (as `d≤W`), so `OPT=d`, while `N=2(d−1)+1=2d−1`. In bytes, `M_{0,0}=2^d−1` and `M_{0,c}=2^{d−1}−1` for `1≤c≤W`. ∎

## 4.3 Global optimum

**Theorem 4.3 (Checked).** For all `T,C,W`,

`N_waves/OPT_glob ≤ ϱ(T,C,W) := min{ W, max( min(T,C), 1 + min(T,(C−W)⁺)·(1−1/W) ) }`.

The bound is attained whenever `W≤m`, hence for all `W≤8` with bytes. For `W>m` it is attained if `ϱ=min(T,C,W)`, or if `W/gcd(W,k)≤m` with `k=min(T,C−W)`.

*Proof of the bound.* Let `D=OPT_glob`. For each nonempty window pick a leader `ℓ(t)` with `w_{t,ℓ(t)}=R_t`; let `K` be the set of leaders and `k=|K|≤min(T,C)`. Then `Λ=Σ_tw_{t,ℓ(t)} ≤ kD`.

1. `N≤E≤WD`.
2. By (5), `N ≤ D+kD(1−1/W)`. If `k≤C−W`, this is at most `D(1+min(T,C−W)(1−1/W))`.
3. Let `k>C−W`. If `C>2W` then `min(T,C)≥k>W`, so `ϱ=W` and step 1 suffices. If `C≤2W`, each layer needs one or two waves. A layer `(t,r)` needing two has at least `W` active channels besides `ℓ(t)`. Only `C−k<W` channels lie outside `K`, so some `c'∈K∖{ℓ(t)}` has `w_{t,c'}>r`. Assign the layer to the event `(t,c',r)`; different layers get different events. Therefore `N ≤ Σ_tΣ_{c∈K}w_{t,c} ≤ kD ≤ min(T,C)D`.

*Attainment.* If `ϱ=min(T,C,W)=:k`, put one event of channel `t` in window `t` for `t<k`: `N=k`, `OPT_glob=1`. Otherwise `ϱ=1+k(1−1/W)` with `k=min(T,C−W)<W` (for `k≥W` one has `ϱ=W=min(T,C,W)`). Let `d=W/gcd(W,k)` and `e=d−kd/W`, an integer with `0<e<d`. Window `t<k` has leader channel `t` with weight `d`; in window 0, `W` further channels, none a leader, have weight `e`. Every channel total is at most `d` and `E=kd+We=Wd`, so `OPT_glob=d`. All `kd` layers need one wave except `e` layers of size `W+1`, which need two. So `N=kd+e=d(1+k(1−1/W))`. The largest weight is `d≤W`. ∎

Reading the formula: for `T≥min(W,C)` the ratio is exactly `min(W,C)`, so window barriers can cost a full factor `W`; for `T=1, C>W` it is `2−1/W`. For `W<C<W+T` the obvious guess `1+T(1−1/W)` is wrong: `(T,C,W)=(2,4,3)` has sharp ratio 2, not 7/3.

## 4.4 Skew and Gini

Consider one window and drop `t`. Let `κ=CR/E` be the peak-to-mean ratio, `λ=E/(WR)=C/(Wκ)` the load factor, and
`G=Σ_{c,c'}|w_c−w_{c'}|/(2CE)` the Gini coefficient.

**Theorem 4.4 (skew; Checked).** `1 ≤ N/OPT_win ≤ 1 + min{ λ−1/W, (1−1/W)/λ }`. For every `W≥2` the upper bound is attained on both branches, given enough channels and depth.

*Proof.* Divide (5) by `max(R,E/W)`; note `λ≥1/W` as `E≥R`. *Branch `λ≤1`:* with `x≤R(1−1/W)` layers of size `W+1` and `R−x` of size 1, `E=R+Wx`, `OPT=R`, `N=R+x`. *Branch `λ≥1`:* with `R=W` layers of sizes `a_rW+1`, `Σa_r=a≥W−1`, `E=W(a+1)`, `OPT=a+1`, `N=a+W`. Both equal the bound. The lower bound 1 is attained when, e.g., all layers have size at most `W`. ∎

**Lemma 4.5 (Gini identity; Checked).** `C(1−G) = Σ_rh_r²/Σ_rh_r =: g`, the size-biased mean layer size. Hence `1≤g≤C` and `λ≤g/W`.

*Proof.* `|w_c−w_{c'}|` counts the levels `r` separating the two channels, so `Σ_{c,c'}|w_c−w_{c'}|=2Σ_rh_r(C−h_r)`. Divide by `2CE`. By Cauchy–Schwarz `E²≤RΣh_r²=RgE`. ∎

**Theorem 4.6 (Gini; Lean for the per-layer inequality; Checked).** With `g=C(1−G)`:

`N/OPT_win ≤ min{ 2−1/W, 1 + (g/(2W+2−g))² }`, the second term for `g<2W+2`.  (6)

The second term is attained for every even `g ≤ 2W(W+1)/(2W+1)` when the depth cap is large enough. The first is attained at `g=W+1−1/W`. For several windows, (6) holds with `G` replaced by the event-weighted mean `Σ_t(E_t/E)G_t`.

In the other direction, `N ≥ (E/W)·[ 1 + (W⌈C/W⌉/C − 1)(1−CG) ]`, with equality at `G=0`.

*Proof.* Let `n_r=⌈h_r/W⌉`. We claim, for `g<2W+2`,

`(n_r−1)(2W+2−g)² ≤ (2h_r−g)²`.  (7)

This is trivial if `n_r=1`. Let `k=n_r−1≥1`, `d=2W`, `e=2−g`. Then `h_r≥kW+1` gives `2h_r−g ≥ kd+e ≥ d+e > 0`, and

`(kd+e)²−k(d+e)² = (k−1)(kd²−e²)`.

If `k=1` this is 0. If `k≥2`, `|e|<2W=d` for `2≤g<2W+2` (and `|e|≤1` for `g<2`), so it is nonnegative. Sum (7) over `r`; since `Σh_r²=gΣh_r`,
`(N−R)(2W+2−g)² ≤ Σ(4h_r²−4gh_r+g²) = Rg²`. Now use `R≤OPT`. The term `2−1/W` follows from (5) with `R,E/W≤OPT`. The same summation over all layers of all windows, with `Σ_{t,r}h²=gE`, gives the multi-window form, since `Σ_{t,r}h²=CΣ_tE_t(1−G_t)`.

*Sharpness.* Let `g=2s`, `R=(W+1−s)²`, with `s²` layers of size `W+1` and the rest of size `s`. The size-biased mean equals `2s` because `s²(W+1)(W+1−2s) = (R−s²)s²`, as `R−s²=(W+1)(W+1−2s)`. The condition `E≤WR` reduces to `s≤W(W+1)/(2W+1)`; then `OPT=R` and `N=R+s²`. The witness of Theorem 4.2 with `d=W` has `g=(W²+W−1)/W` and ratio `2−1/W`.

*Lower bound.* Layers with `h_r<C` carry at most `Σh_r(C−h_r)=CEG` events, so full layers number at least `E(1−CG)/C`. Each wastes `W⌈C/W⌉−C` places in its waves, and no layer wastes a negative number, so `WN−E ≥ (E/C)(1−CG)(W⌈C/W⌉−C)`; if `CG>1` the claim is weaker than `N≥E/W`. ∎

**A byte witness.** For `W=8, C=9`, take 25 windows with layers of size 9 and 4: five 9s in 22 windows and six 9s in 3 windows, eight layers each. The event-weighted Gini is `1/9`, so `g=8`; `N=328`, `OPT_win=200`, and the ratio `41/25` equals the bound in (6).

**Gini does not control the global ratio.** In the diagonal instance `T=C=W`, `w_{t,c}=1` iff `c=t`, every window has the largest possible Gini, `1−1/C`. There `N/OPT_win=1`, but `N/OPT_glob=W`. High within-window concentration is harmless with window barriers and is compatible with the worst case without them.

---

# 5. Corrections, choices and limits

1. **Convexity sign.** The specification refers to "strict concavity of `logΣρ^{−c_i}`". As a function of `θ=log ρ` it is strictly *convex* (`ψ''=Var_s(c)≥0`), and that is what drives the gap.
2. **Undefined parameters.** `β, γ` were not tied to a process. The results of 1.3–1.6 are for the chain in 1.2; Theorem 1.1 holds for all data.
3. **"Burst"** was not defined. Theorem 2.5 takes a slot with `A≥1`; Prop. 2.7 shows that with `A≥2` the answer is infinite; Corollary 2.4 gives the exact cost per run.
4. **Offline optimum.** Two DAGs are treated, since the answer depends strongly on whether windows are barriers.
5. **Audited figures.** The reference values 157/215, 2579/346, 16, 3440/173 and 5.719, the crossover for that instance, and the pipeline counts 8/5, 34 and 108/2 were recomputed and agree. The value 2289/346 for SW, the "100/100 permutations" and the 20.13% dividend need the raw matrix, which the specification does not contain, so they are **not** verified here.
6. **Open here.** (a) A unimodality theorem for SW. (b) The sharp Gini curve between the attained points of (6). (c) The exact global ratio when `W>8`, `W/gcd(W,k)>8` and `ϱ>min(T,C,W)`; there Theorem 4.3 is an upper bound only.
7. **Lean scope.** The Lean file covers the integer kernels tagged above, not the analytic arguments (Theorems 1.3, 2.5, 3.2, 3.3) or the counting by the cycle lemma. It uses only Lean's standard axioms.
