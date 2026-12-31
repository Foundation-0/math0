# Erdős 934: local degree-sensitive bound and a spectral gap proof

Status: N1. Independent refinement and alternate proof. Not a first-priority global breakthrough; see the prior art section below.

Conventions. G is finite and simple with max degree ≤ d, and no two edges are at distance ≥ t ("admissible"). So for all edges
uv, xy some endpoint pair has dist ≤ t−1. m = |E(G)| ≥ 1; isolated vertices are deleted. d_v = degree. h_t(d) − 1 = max m.
|E(T_{t,d})| := d·Σ_{i=0}^{t−1}(d−1)^i, the number of edges of the d-regular tree of depth t.

## Results

**Theorem 1 (every d ≥ 1, t ≥ 2).** For every non-isolated vertex u, with R = Σ_{i=0}^{t−2}(d−1)^i and d_u the degree of u,
m ≤ d_u·R + (d + d_u/2)(d−1)^{t−1}.   (∗)
Setting d_u = d gives the global form m ≤ |E(T_{t,d})| + (1/2)d(d−1)^{t−1}.
Equality in (∗) holds for the odd graph O4 (d=4, t=3, m=70) and for odd cycles C_{2t+1} (d=2, m=2t+1).

**Corollary.** h_3(4) ≤ 71, h_3(5) ≤ 146, h_3(6) ≤ 262, h_4(3) ≤ 58.

**Theorem 2 (every fixed t ≥ 2).** limsup_{d→∞} h_t(d)/d^t < 3/2 (strict; the proof gives no explicit gap).

## Prior art and what is actually new here

An earlier draft of this note overstated novelty. Several headline claims were already in the literature. This section corrects the record.

**The global upper bound is not new.** The bound m ≤ |E(T_{t,d})| + (1/2)d(d−1)^{t−1} appears explicitly on page 9 of Cambie, Cames van Batenburg, de Joannis de Verclos and Kang (CCJK22, arXiv:2103.11898), immediately after Proposition 13, which displays the weaker form m ≤ (3/2)|E(T_{t,d})|. Claim 14 of the same paper contains the normalised θ = 1 multiplicity inequality used in Lemma 1 below.

**The exact value h_3(4) = 71 is not new.** It follows by combining the CCJK22 page 9 bound with the lower bound from Kumar, Mohar and Pragada (KMP26, arXiv:2607.02698, Lemma 3.1), which exhibits O4 with 70 edges. It was also independently formalised and verified in a Lean development by Bitter Lemma (github.com/bitterlemma/erdos-934, December 2026).

**A strict asymptotic improvement below 3/2 is not new.** Cinna Davis gives an explicit quantitative proof (December 2026, itsdavis.com/solved-conjectures/results/erdos-934-line-diameter/gap/) that m ≤ 3d^t / (2(1 + 4^{-(t−1)}/400)), which implies limsup h_t(d)/d^t < 3/2 with a concrete gap.

**What this note adds.** Two things remain as distinct contributions:

1. The arbitrary-root, degree-sensitive local bound (∗). It is strictly tighter than the global bound whenever the minimum degree δ(G) < d, because the right side increases with d_u. The global bound is the d_u = d special case; the local form is stronger for irregular graphs. Equality is achieved by O4 and by C_{2t+1}.

2. An independent, self-contained non-quantitative proof of limsup h_t(d)/d^t < 3/2 for all t ≥ 2, using a spectral fourth-moment and compactness argument (Theorem 2 below). This proof is non-explicit: it gives no numerical gap. It does not improve the constant 253/225 for t = 3 (Target A) and says nothing about lower bounds above 1 for t ≥ 4 (Target B). The quantitative proof by Davis cited above is stronger in that it gives an explicit gap.

## Proof of Theorem 1

Fix a non-isolated u, θ = d_u/d ∈ (0,1]. L_i = vertices at distance i from u, S = L_0∪…∪L_{t−1}, L = L_{t−1}. For z ∈ L let
w(z) = #{v ∈ N(u): dist(v,z) ≤ t−2} ≥ 1, l(z) = |N(z)∩L|, o(z) = |N(z)∖S|. Call an edge *free* if both ends are outside S. Every edge meets
L_0∪…∪L_{t−2} (say E_1 of them), lies inside L, joins L to V∖S, or is free (e_0 of them):
m = E_1 + (1/2)Σ_L l(z) + Σ_L o(z) + e_0.   (1)
- E_1 ≤ d_u·R: charge an edge to an end of lowest level i ≤ t−2. A vertex of level i ≥ 1 has an edge to level i−1, so is charged ≤ d−1 times, and |L_i| ≤ d_u(d−1)^{i−1}.
- o(z) + l(z) ≤ d−1, as z ∈ L has a neighbour in L_{t−2}.
- Σ_L w(z) ≤ d_u(d−1)^{t−2}: if v ∈ N(u), z ∈ L, dist(v,z) ≤ t−2, the distance is exactly t−2 and a shortest v–z path avoids u, so for each v there are ≤ (d−1)^{t−2} such z.   (2)

For x ∉ S let s_x = |N(x)∩S| = |N(x)∩L|, φ_x = d_x − s_x (the number of free edges at x), ρ_x = Σ_{z∈N(x)∩L} w(z) = s_x + ξ_x with ξ_x ≥ 0. Then
Σ_{x∉S} s_x = Σ_L o(z) and Σ_{x∉S} ξ_x = Σ_L (w(z)−1)o(z).

**Claim.** If xy is free then ρ_x + ρ_y ≥ d_u.
Proof. Let v ∈ N(u). Edges uv and xy are not far apart and u is at distance ≥ t from x and y, so dist(v,x) ≤ t−1 or dist(v,y) ≤ t−1;
say x. Here v ≠ x because v ∈ S. The neighbour z of x on a shortest x–v path has dist(z,v) ≤ t−2, so z ∈ S, hence z ∈ L, and (v,z) is
counted in ρ_x. Different v give different pairs. ∎

**Lemma 1.** Let τ = 2−θ ∈ [1,2), λ = 4/τ − 1, F = 2θ/(2−θ) = 4/τ − 2 = λ − 1. For P,Q ∈ (0,1], ζ,ζ' ≥ 0 with
P + Q ≤ τ + ζ + ζ':  1/P + 1/Q − 2 + λ(ζ/P + ζ'/Q) ≥ F.
Proof. Let P ≥ Q and z = ζ+ζ'; then ζ/P+ζ'/Q ≥ z/P. If P+Q ≤ τ use 1/P+1/Q ≥ 4/(P+Q) ≥ 4/τ. Otherwise z ≥ P+Q−τ, and
PQ·[1/P+1/Q+λ(P+Q−τ)/P − 4/τ] = H(P) := P(1−Q) + Q − λQ(τ−Q), nondecreasing in P. If Q ≤ τ/2 then P ≥ τ−Q and
H(τ−Q) = (2Q−τ)²/τ ≥ 0. If Q ≥ τ/2 then P ≥ Q and H(Q) = Q(2Q−τ)(2−τ)/τ ≥ 0. ∎
*Equality at θ = 1* (τ=1): only P=Q=1/2, ζ=ζ'=0. If P+Q ≤ 1 this is AM–GM. If P+Q > 1: for Q < 1/2, H(P) > H(1−Q) ≥ 0;
for Q > 1/2, H(Q) > 0; for Q = 1/2, H(P) = (P−1/2)/2 > 0.

For a free edge xy put a = s_x/d, ζ = ξ_x/d, p = φ_x/d > 0, P = 1−a, and b, ζ', q, Q likewise for y. Since a + p = d_x/d ≤ 1, we get
P ≥ p, a/p ≥ 1/P − 1 and ζ/p ≥ ζ/P. The Claim reads P + Q ≤ τ + ζ + ζ'. By Lemma 1,
F(xy) := (s_x+λξ_x)/φ_x + (s_y+λξ_y)/φ_y ≥ F.
Sum over free edges; each x with φ_x > 0 contributes exactly s_x + λξ_x:
F·e_0 ≤ Σ_{x∉S}(s_x+λξ_x) = Σ_L o(z)[1 + λ(w(z)−1)].   (3)
Since λ = F+1, 1 + [1+λ(w−1)]/F = (1+1/F)w, and 1+1/F = (2+θ)/(2θ) ≥ 3/2. By (1) and (3),
m ≤ d_u R + Σ_L [ (1/2)l(z) + (1+1/F)w(z)o(z) ] ≤ d_u R + (1+1/F)(d−1)Σ_L w(z) ≤ d_u R + ((2+θ)/(2θ))·θd·(d−1)^{t−1},   (4)
which is (∗). It is increasing in d_u; d_u = d gives dR + (3/2)d(d−1)^{t−1} = |E(T_{t,d})| + (1/2)d(d−1)^{t−1}. ∎

## Proof of Theorem 2

Suppose limsup ≥ 3/2. By Theorem 1 there are admissible G with d → ∞ in some infinite set and m = (3/2−o(1))d^t. All o(1) below are
uniform in the vertex u. By (∗), m ≤ (1+θ/2)d^t + O(d^{t−1}), so θ = d_u/d ≥ 1−o(1) for every u, and F → 2. As 2m = Σd_x, n = |V| = (3+o(1))d^{t−1}.

**Step 1 (stability).** All inequalities used in (4) are tight up to o(d^t). So for every u: Σ_{free}(F(xy) − F) = o(d^t);
Σ_{x∉S, φ_x=0} s_x = o(d^t); and Σ_L l(z) = o(d^t), because o(z) ≤ d−1−l(z) leaves slack ≥ l(z)[(1+1/F)w(z) − 1/2] ≥ l(z). As E_1 = O(d^{t−1}),
S = S_u spans e(S_u) = o(d^t) edges. Fix ε > 0. All but o(d^{t−1}) of the x ∉ S satisfy |s_x/d − 1/2| ≤ ε:
- φ_x = 0: here s_x = d_x ≥ d/2, so there are o(d^{t−1}) such x.
- 0 < φ_x ≤ d/8: here s_x/φ_x ≥ 6 for large d and F ≤ 2, so each free edge at x has F(xy) − F ≥ (2/3)s_x/φ_x. Summing over its
  φ_x edges, Σ s_x over such x is o(d^t); again o(d^{t−1}) vertices.
- φ_x > d/8 and |s_x/d − 1/2| > ε: by the equality case and compactness there is δ(ε) > 0 with F(xy) − F ≥ δ for each free edge at x,
  for θ close to 1. (If the left side of Lemma 1 stayed ≤ 2+o(1), then P,Q stay ≥ 1/5 and ζ,ζ' stay bounded, so a limit
  point would be an equality case with P ≠ 1/2.) Hence again o(d^{t−1}) vertices.

Let A be the adjacency matrix and c(u,x) = 1 if dist(u,x) ≤ t−1, else 0. Then (cA)(u,x) = |N(x)∩S_u|, and
Σ_{x∈S_u}(cA)(u,x) = 2e(S_u) = o(d^t). So, uniformly in u,
Σ_x |(cA)(u,x) − (d/2)(1 − c(u,x))| = o(d^t).   (5)
Summing without absolute values, (1−o(1))d|S_u| = (d/2)(n−|S_u|) + o(d^t), so |S_u| = (1+o(1))d^{t−1}.

**Step 2 (a quadratic equation).** Let C = c/d^{t−1}, a = A/d, J' = J/d^{t−1}; "≈" means row-ℓ1 distance o(1), uniformly over rows.
Right multiplication by a does not increase row-ℓ1 norms, and J'a ≈ J'. (5) says Ca ≈ (J'−C)/2, so by induction
C a^k ≈ α_k J' + β_k C, with β_k = (−1/2)^k, α_k = (1−β_k)/3.
Next, c ≤ Σ_{k≤t−1} A^k entrywise, the row sums on the right are ≤ (1+O(1/d))d^{t−1}, and those of c are (1+o(1))d^{t−1}; the terms with k < t−1
have row sums O(d^{t−2}). Hence C ≈ a^{t−1}. Row sums of C are bounded, so with β = β_{t−1}: C² ≈ αJ' + βC, α = (1−β)/3.
For N = C − J'/3, using CJ' ≈ J' ≈ J'C and J'² ≈ 3J', we get N² ≈ βN. All entries here are O(d^{−(t−1)}) and n = O(d^{t−1}), so
row-ℓ1 error o(1) implies Hilbert–Schmidt error o(1): ‖N² − βN‖_HS → 0.   (6)

**Step 3 (finite rank).** d^{t−1}N has entries 2/3 (on c=1) and −1/3 (on c=0), so ‖N‖²_HS → 3·(4/9) + 6·(1/9) = 2. Let λ_i be the
eigenvalues of the symmetric matrix N with orthonormal eigenvectors f_i, and I = {i: |λ_i−β| ≤ |β|/2}. By (6), Σ_{i∉I} λ_i² → 0 and
Σ_{i∈I}(λ_i−β)² → 0. So r = |I| is bounded, rβ² → 2, and r = 2/β² = 2·4^{t−1} for large d. With Ψ = Σ_{i∈I} f_i f_iᵀ, ‖N − βΨ‖_HS → 0.
Put ψ = d^{t−1}Ψ. Since f_i(x) = λ_i^{−1}(Nf_i)(x) and |λ_i| ≥ |β|/2, Bessel gives ψ(x,x) ≤ d^{t−1}(4/β²)Σ_y N(x,y)² = O(1), so |ψ(x,y)| = O(1).

**Step 4 (fourth moment).** ψ and d^{t−1}N/β are bounded and L²-close, so
d^{−2(t−1)} Σ_{x,y} ψ(x,y)⁴ → β^{−4}(3·16/81 + 6·1/81) = (2/3)β^{−4} = r²/6.
But the matrix (ψ(x,y)²) is positive semidefinite of rank ≤ r(r+1)/2 (Gram matrix of the symmetric squares of vectors in R^r), with trace
Σψ(x,x)² ≥ (Σψ(x,x))²/n = r²d^{2(t−1)}/n. Since HS² ≥ trace²/rank,
d^{−2(t−1)} Σ_{x,y} ψ⁴ ≥ (r²/3)²·2/(r(r+1)) − o(1) = 2r³/(9(r+1)) − o(1).
So r²/6 ≥ 2r³/(9(r+1)), i.e. r ≤ 3, contradicting r = 2·4^{t−1} ≥ 8. ∎

(For t = 3 the excluded limit has the parameters of generalized hexagons of order (2,s), s → ∞, and the last step plays the role of a Krein condition.)

## Targets A, B, C

- *C: h_3(4) = 71.* Settled by combining CCJK22 page 9 with the KMP26 lower bound, and independently formalised in Lean by Bitter Lemma. Theorem 1 above gives an independent verification of the upper bound side.
- *A: no improvement.* KMP26 (arXiv 2607.02698) obtain 253/225 from the truncated Witt graph (M23, 506 vertices, degree 15, 3795 edges) and a product with a projective-plane polarity-type graph; `verify_erdos934.py` rechecks both base graphs and one product. No construction beating 253/225 was found.
- *B: no result.* No construction with constant > 1 for t ≥ 4 was found, and no computer search was run for t = 4.

## Scope and verification

Upper bounds only; no lower bound is new. Theorem 1 holds for all d, t but keeps the leading constant 3/2 in its global form. Theorem 2 lowers the limsup below 3/2 without an explicit value; the quantitative proof by Davis cited above gives an explicit gap and is stronger on that axis. For t = 2 both are weaker than the known 5/4 (CGTT90).

Not peer reviewed, not formalised in Lean by the author. `verify_erdos934.py` checks finite instances, every step of the proof of Theorem 1 on many graphs (including individual free-edge charges and the intermediate inequalities in (4)), the algebra of Lemma 1 and Theorem 2, and fourteen negative controls. The general statements rest on the proofs above; finite computation cannot establish "for all d, t" claims.
