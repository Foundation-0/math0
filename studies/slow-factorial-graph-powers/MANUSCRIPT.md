# Neighbourhood complexity in the slow factorial range, and powers of small classes

Source problem paper: J. Sylvester, V. Zamaraev, M. Zhukovskii, *Small classes have linear neighbourhood complexity*, arXiv:2611.15299v1 (11 Nov 2026), cited as **[SZZ]**. All quotations were checked against its TeX source.

## 0. Status, provenance and what is claimed

**Problem 8 of [SZZ] is not claimed here as a new result.** Two earlier public claims of the answer YES exist:

* `1337isnot1337/solved-conjectures#3658` (opened 27 Dec 2026) claims YES and gives a proof sketch. On 30 Dec 2026 the issue was open, with no comments, no linked branch or PR, and no written proof in the repository.
* Z. He, *Small hereditary classes remain small under graph powers*, Zenodo 10.5281/zenodo.25143900. The local file `sources/zenodo_25143900/rec.json` is a JSON API response recording HTTP 410 with removal reason "spam" dated 18 Dec 2026; the record itself was not retrievable and we could not read its content, so we cannot say whether it contained a correct proof. This provenance could not be independently verified.

The directory `sources/` contains: `sources/arxiv_2611.15299/` (abs.html, p.pdf, p.txt, src.bin, and tex/ with main.tex, main.bbl, preamble.tex, references.bib, 00README.json, figures/) and `sources/zenodo_25143900/rec.json` (the JSON API response described above). No other files are present.

We therefore pivoted to another question which [SZZ] explicitly leaves open. After Propositions 2 and 3 (quoted in Section 1) the authors write: *"We leave it as an open problem to close the gap between the upper and lower bounds."*

| Item | Content | Tag |
|---|---|---|
| Theorem 1(a) | Classes of speed o((n!)^{1+ε}) with neighbourhood complexity Ω((n log n)^{1+ε}) | `N2_provisional` |
| Theorem 1(b) | Matching upper bound O((n log n)^{1+ε}) | `N1` (the [SZZ] argument with a better parameter) |
| Theorem 5 | Problem 8: YES | `N0` (answer and idea public in the solved-conjectures issue; full write-up here) |
| Corollary 8 | Linear distance-r neighbourhood complexity | `N0` (also claimed in the same issue) |
| Proposition 9 | "Small" cannot be relaxed to speed O((n!)^{1+δ}) in Problem 8 | `N1` |
| Proposition 10 | Fixed-r universality requires δ ≥ 1/(r−1) | `N1` |

`N2_provisional` means that we found no earlier source in arXiv, Zenodo, GitHub, the tracker and web searches on 30 Dec 2026. It does not mean that experts have confirmed novelty. Nothing here has been refereed.

**Dependence.** Theorem 1 and Propositions 9, 10 are self-contained. Theorem 5 and Corollary 8 use the main theorem of [SZZ], itself a preprint, as a black box.

## 1. Definitions and the open gap

Graphs are finite and simple; log is the natural logarithm. A class is *hereditary* if it is closed under isomorphism and induced subgraphs. 𝒞_n is the set of graphs in 𝒞 with vertex set [n], and n ↦ |𝒞_n| is the *speed*. A hereditary class is *small* if |𝒞_n| ≤ n! c^n for some constant c and all n ≥ 1.

For A ⊆ V(G) let 𝒩_G(A) = {N_G(v) ∩ A : v ∈ V(G)}. Then ν_G(k) = max{|𝒩_G(A)| : |A| = k} and ν_𝒞(n) = sup{ν_G(n) : G ∈ 𝒞, |V(G)| ≥ n}.

The r-th power G^{(r)} has vertex set V(G), with distinct vertices adjacent iff their distance in G is at most r. For hereditary 𝒞, **𝒞^{(r)} is the hereditary closure of {G^{(r)} : G ∈ 𝒞}**. ([SZZ] notes that taking powers alone cannot increase the number of graphs; the closure is the whole difficulty.)

> **Problem 8 [SZZ].** Is it true that for every small class 𝒞 and every r ∈ ℕ, the class 𝒞^{(r)} is small?

> **Propositions 2 and 3 [SZZ].** Fix ε ∈ (0,1). Some hereditary class has speed O((n!)^{1+ε}) and neighbourhood complexity Ω(n^{1+ε²/64}). Every hereditary class with speed at most (n!)^{1+ε} has neighbourhood complexity at most n^{1+ε+o(1)}.

**Theorem 1.** Fix ε ∈ (0,1).

(a) There is a hereditary class 𝒞 with |𝒞_n| = o((n!)^{1+ε}) and ν_𝒞(n) = Ω((n log n)^{1+ε}).

(b) If 𝒞 is hereditary and |𝒞_n| ≤ K (n!)^{1+ε} for all n, then ν_𝒞(n) = O((n log n)^{1+ε}).

So the largest possible neighbourhood complexity in this range has order exactly (n log n)^{1+ε}, with constants depending on ε and K. This is a statement about the asymptotic speed family O((n!)^{1+ε}): the lower-bound construction yields some finite multiplicative constant, not attainability for every prescribed constant. In particular K = 1 is not achieved: the hereditary closure of 1-subdivisions contains all 7 labelled graphs on 3 vertices that are bipartite (every graph on 3 vertices except the triangle), while (3!)^{1+ε} = 6^{1+ε} < 7 for sufficiently small ε. In particular the exponent 1+ε of the upper bound in [SZZ] is correct and ε²/64 can be replaced by ε.

*Remark.* The proof of (b) also works for ε = 0, giving the known O(n log n) for speed O(n!). There the truth is O(n), by the main theorem of [SZZ]. So the logarithm is necessary for every fixed ε ∈ (0,1) and disappears at ε = 0.

# Part I. Proof of Theorem 1

## 2. The construction

Fix ε ∈ (0,1). For a graph H, let S(H) be its 1-subdivision: the bipartite graph with parts V(H) and E(H) in which e ∈ E(H) is adjacent to its two ends. Put

  p_n = γ (log n)^{1+ε} n^{−(1−ε)},

where γ = γ(ε) ∈ (0,1] is fixed in Lemma 4. Let I = {2^i : i ≥ i₀}, with i₀ ≥ 2 so large that p_n ≤ 1 on I (and as required in Lemma 5). Take independent random graphs H_n ~ G(n, p_n), n ∈ I, and let 𝒞 be the hereditary closure of {S(H_n) : n ∈ I}.

**Lemma 2 (encoding).** Let F ∈ 𝒞_N be an induced subgraph of S(H_n). Then [N] has an ordered partition (A, B₂, B₁, B₀), with sizes a, b, b₁, b₀, such that F is determined by the partition, an injection φ : B₂ → {pairs in A} and a map B₁ → A. Moreover n ≥ a, and the graph K_φ on A with edge set φ(B₂) is isomorphic to a subgraph of H_n.

*Proof.* Fix an embedding of F. Let A be the set of vertices sent to V(H_n), and let B_j be the set of other vertices with exactly j neighbours in F, all of which lie in A. Here j ≤ 2. Vertices of B₂ go to distinct edges of the simple graph H_n, so their neighbour pairs are distinct and are edges of H_n. ∎

**Lemma 3 (first moment).** For fixed φ, P(K_φ embeds in H_n) ≤ n^a p_n^b.

*Proof.* Union bound over at most n^a injections A → V(H_n), each succeeding with probability p_n^b. ∎

**Lemma 4 (speed).** For a suitable γ = γ(ε) there is C such that E|𝒞_N| ≤ C 4^{−N} (N!)^{1+ε} for all N.

*Proof.* There are at most 4^N ordered partitions. Fix one. If a = 0 it gives one graph, the edgeless one. Let a ≥ 1. If b > C(a,2) there is no injection of b distinct pairs into A, so the partition contributes zero graphs and is discarded before X is defined. For a feasible partition there are at most (a²/2)^b choices of φ and a^{b₁} maps B₁ → A. So the expected number of graphs in 𝒞_N with this partition is at most

  X = a^{b₁} (a²/2)^b · min{1, Σ_{n ∈ I, n ≥ a} n^a p_n^b}.  (1)

Set θ = (1−ε)b − a, so that n^a p_n^b = γ^b (log n)^{(1+ε)b} n^{−θ} and

  2b − θ = (1+ε)b + a.  (2)

Set τ = ε(1−ε)/4 and λ = 6. We show that for all large N, uniformly in the partition,

  X ≤ C₂ e^{−λN} N^{(1+ε)N}, where C₂ = C₂(ε) ≥ 1.  (3)

(The case a = 0 trivially satisfies (3) for large N.)

**Case 1: θ ≤ τb.** Bound the minimum in (1) by 1, so X ≤ a^{2b+b₁} ≤ N^{2b+b₁}. By (2), 2b + b₁ ≤ (1+ε)b + a + b₁ + τb, hence

  (1+ε)N − (2b+b₁) ≥ εa + εb₁ + (1+ε)b₀ − τb.

Also a = (1−ε)b − θ ≥ (1−ε−τ)b ≥ (3/4)(1−ε)b, because τ ≤ (1−ε)/4. So b ≤ 4a/(3(1−ε)) and τb ≤ εa/3. The deficit is therefore at least (2ε/3)a + εb₁ + (1+ε)b₀. Since N ≤ a(1 + 4/(3(1−ε))) + b₁ + b₀, the deficit is at least c₀N with

  c₀ = (2ε/3) / (1 + 4/(3(1−ε))) = 2ε(1−ε)/(7−3ε) > 0.

Thus X ≤ N^{(1+ε)N} N^{−c₀N}, which implies (3) for large N.

**Case 2: θ > τb.** For a feasible partition with b ≥ 1 we must have a ≥ 2 (there is no injection of b ≥ 1 distinct pairs into a 1-element set). Write n = ay with y ≥ 1. As a ≥ 2, log n ≤ (log a)(1 + log₂ y). Let

  C₁ = sup_{y ≥ 1} (1 + log₂ y)^{1+ε} y^{−τ/2} < ∞.

Then (log n)^{(1+ε)b} n^{−θ} ≤ (log a)^{(1+ε)b} a^{−θ} · C₁^b · y^{−τb/2}. The values of y that occur are at least 1 and successive ones differ by factors of 2, so Σ y^{−τb/2} ≤ C₂ := 1/(1 − 2^{−τ/2}). With (1) and (2),

  X ≤ C₂ (γC₁/2)^b a^{(1+ε)b + a + b₁} (log a)^{(1+ε)b}.  (4)

Let R be the right side of (4) divided by N^{(1+ε)N}. Put u = N − b, so u ≥ a + b₁ and u ≥ a ≥ 2, and put z = (u log N)/N > 0. We use (a+b₁) log a ≤ u log N and (a log a)/N ≤ z:

  log R ≤ log C₂ + b log(γC₁/2) + (1+ε) b log((a log a)/N) − εu log N
     ≤ log C₂ + b log(γC₁/2) + (1+ε) b log z − εzN.  (5)

Let g(z) = (1+ε) log z − εz and M = max{0, sup_{z>0} g(z)} < ∞. If z ≤ 1 the last two terms of (5) are at most 0. If z > 1 they are at most N g(z). So they are always at most MN. Choose γ ∈ (0,1] with log(γC₁/2) ≤ −2(M+λ); this depends only on ε.

* If b ≥ N/2, then (5) gives log R ≤ log C₂ − (M+λ)N + MN = log C₂ − λN.
* If b < N/2, then u > N/2 and z > (log N)/2. As g(z) → −∞ when z → ∞, for large N the last two terms of (5) are at most −λN, and the second term is negative. Again log R ≤ log C₂ − λN.

This proves (3). Summing over at most 4^N partitions and using N^N ≤ e^N N! and (1+ε) ≤ 2, for large N

  E|𝒞_N| ≤ C₂ 4^N e^{−6N} e^{2N} (N!)^{1+ε} = C₂ (4e^{−4})^N (N!)^{1+ε} ≤ C₂ 4^{−N} (N!)^{1+ε},

since 16 < e⁴. For the finitely many remaining N, |𝒞_N| ≤ 2^{N²}, and we enlarge C. ∎

**Lemma 5 (many edges).** If i₀ is large enough, then with probability at least 3/4, e(H_n) ≥ γ (n log n)^{1+ε}/8 for every n ∈ I.

*Proof.* e(H_n) is binomial with mean μ_n = p_n n(n−1)/2 ≥ p_n n²/4 = γ(n log n)^{1+ε}/4 and variance at most μ_n. By Chebyshev, P(e(H_n) < μ_n/2) ≤ 4/μ_n ≤ 16/(γn). The sum over n ∈ I is at most 32/(γ 2^{i₀}) ≤ 1/4 for large i₀. ∎

*Proof of Theorem 1(a).* By Lemma 4 and Markov, P(|𝒞_N| > 4C 2^{−N} (N!)^{1+ε}) ≤ 2^{−N}/4. Summing over N ≥ 1 gives failure probability at most 1/4. Together with Lemma 5, with probability at least 1/2 both of the following hold: |𝒞_N| ≤ 4C 2^{−N}(N!)^{1+ε} for all N, and the bound of Lemma 5 for all n ∈ I. Fix such an outcome.

Let n ≥ 2^{i₀} and let m ∈ I with m ≤ n < 2m. The vertices of S(H_m) in E(H_m) have pairwise distinct neighbourhoods in V(H_m), so 𝒩(V(H_m)) has at least e(H_m) members. Moreover |V(S(H_m))| ≥ e(H_m) ≥ (γ/8)(m log m)^{1+ε} ≥ 2m > n, where the third inequality holds for all m ∈ I after enlarging i₀. So V(H_m) can be extended inside S(H_m) to a set of exactly n vertices. Enlarging the set never decreases the number of traces. Hence

  ν_𝒞(n) ≥ e(H_m) ≥ (γ/8)(m log m)^{1+ε} ≥ (γ/128)(n log n)^{1+ε},

using m > n/2, log m ≥ (log n)/2 and 4^{1+ε} ≤ 16. ∎

*Why the first moment suffices.* Small subgraphs are controlled by the number of abstract graphs, dense ones by their rarity in H_n. By (2), the two bounds combine to exponent (1+ε)b + a + b₁ at every scale. The proof in [SZZ] used a uniform sparsity condition below one scale and counted all injections above it, which loses in the exponent.

## 3. The upper bound

*Proof of Theorem 1(b).* We may take K ≥ 1. Let n ≥ 3, G ∈ 𝒞 and |A| = n. Choose B ⊆ V(G) \ A containing one vertex for each trace on A realised outside A. Then |𝒩_G(A)| ≤ n + |B|. Put t = ⌈n log n⌉ and N = n + t. If |B| < 2t we are done. Assume |B| ≥ 2t.

Label A by [n] in one fixed way. For each ordered t-tuple of distinct vertices of B, label them n+1, …, N in order. The neighbourhood of n+j in [n] identifies the j-th vertex, so different tuples give different members of 𝒞_N. Each factor of |B|(|B|−1)…(|B|−t+1) is at least |B|/2, hence

  (|B|/2)^t ≤ K (N!)^{1+ε} ≤ K N^{(1+ε)N}, so |B| ≤ 2K N^{(1+ε)(1+n/t)} ≤ 2K N^{1+ε} · N^{(1+ε)/log n}.

As N ≤ n + n log n + 1 ≤ 3n log n, we get log N / log n ≤ 1 + (log 3)/(log n) + (log log n)/(log n) ≤ 2 + 1/e, so N^{1/log n} ≤ e^{2+1/e} < 11. Therefore |B| ≤ 2K (33 n log n)^{1+ε}. ∎

# Part II. Problem 8: powers of small classes are small

The idea of this part (representatives of distance patterns, linearity from Theorem 1 of [SZZ], dividing out their labels) is that of the sketch in that issue, which we had read. This is a complete write-up, not an independent discovery.

**Theorem (main theorem of [SZZ]).** For every small class 𝒬 there is K with ν_𝒬(k) ≤ Kk for all k ≥ 1.

**Theorem 5.** If 𝒞 is small and r ≥ 1, then 𝒞^{(r)} is small.

For a graph G put d_r(u,v) = min{dist_G(u,v), r+1}, with dist = ∞ between components. Let 𝒟_{r,n} be the set of functions [n]² → {0,…,r+1} obtained by restricting d_r to an n-subset of V(G), for some G ∈ 𝒞, and transporting it to [n] by a bijection. Call 𝒟_r *small* if |𝒟_{r,n}| ≤ n! c^n for some c ≥ 1 and all n. Two facts:

* 𝒟_1 is small: d_1 on a set A encodes exactly G[A], so |𝒟_{1,n}| = |𝒞_n|.
* |𝒞^{(r)}_n| ≤ |𝒟_{r,n}|: the graph G^{(r)}[A] is determined by d_r on A.

So Theorem 5 follows by induction on r from Lemma 7 below.

**Lemma 6.** If 𝒟_r is small, there is K such that for all G ∈ 𝒞 and all non-empty A ⊆ V(G), at most K|A| functions d_r(w,·)|_A, w ∈ V(G), are distinct.

*Proof.* Let P(G) be the bipartite graph with parts V(G)×{1,…,r} and V(G)×{0}, where (v,i) is adjacent to (w,0) iff dist(v,w) ≤ i. Let 𝒬 be the hereditary closure of {P(G) : G ∈ 𝒞}.

*𝒬 is small.* Let F ∈ 𝒬_n and fix an embedding of F in P(G). Project [n] to V(G), and let the image have m elements, indexed by [m] in the order of the least elements of the fibres. Then F is determined by the partition of [n] into fibres, the level in {0,…,r} of each element of [n], and the member of 𝒟_{r,m} induced on [m]. The number of partitions of [n] into m blocks is at most (n!/m!)·C(n−1,m−1) ≤ 2^n n!/m!: order the blocks, choose their sizes, and divide a multinomial coefficient, which is at most n!, by m!. So

  |𝒬_n| ≤ Σ_{m=1}^{n} (2^n n!/m!)(r+1)^n m! c^m ≤ n · n! (2(r+1)c)^n,

and 𝒬 is small. By the main theorem of [SZZ], ν_𝒬(k) ≤ K₀k. Apply this to the set A×{1,…,r} in P(G), which has r|A| elements.

For w ∉ A, every distance from w to a vertex of A is at least 1, so the trace of (w,0) on A×{1,…,r} determines d_r(w,·)|_A exactly: for each a ∈ A, the least level i with (a,i) in the trace equals dist(w,a) when dist(w,a) ≤ r, and an empty column {a}×{1,…,r} means d_r(w,a) = r+1. Thus distinct functions d_r(w,·)|_A with w ∉ A give distinct traces on A×{1,…,r}, so there are at most K₀r|A| of them.

For w ∈ A the trace does not determine d_r(w,·)|_A: in G = K₂ with A = {x}, both (x,0) and (y,0) have trace {(x,1),…,(x,r)} on A×{1,…,r}, yet d_r(x,x) = 0 while d_r(y,x) = 1. But there are at most |A| vertices in A, contributing at most |A| additional functions.

In total at most K₀r|A| + |A| = (K₀r + 1)|A| functions d_r(w,·)|_A are distinct. ∎

**Lemma 7.** If 𝒟_r is small, then 𝒟_{r+1} is small.

*Proof.* Let K be the constant of Lemma 6, which may be taken to be an integer; by the repaired Lemma 6 we may take K = K₀r + 1. For each T ∈ 𝒟_{r+1,n} fix G ∈ 𝒞, a set A ⊆ V(G) and a bijection A → [n] realising T. Let W ⊆ V(G)\A contain exactly one vertex for each function d_r(w,·)|_A with w ∈ V(G)\A. Then s := |W| ≤ Kn: Lemma 6 bounds all distinct functions by K|A|, and W selects only those realised outside A. (The K₂ boundary case w ∈ A is irrelevant here since W ⊆ V(G)\A by construction.)

*T is determined by d_r on A ∪ W together with the set A.* Let u, v ∈ A be distinct. If d_r(u,v) ≤ r, this is dist(u,v). Otherwise dist(u,v) ≥ r+1, with equality iff some w ∈ V(G) satisfies dist(u,w) ≤ 1 and dist(w,v) ≤ r. Because r ≥ 1, both conditions depend only on d_r(w,·)|_A. So if such a w exists, one exists in A ∪ W.

*Counting.* For fixed s, label A by [n] as given and W by n+1,…,n+s in all s! ways. The elements of W have distinct functions d_r(w,·)|_A, so this gives s! distinct members of 𝒟_{r,n+s}. By the previous paragraph and since A corresponds to [n], each of them determines T. So the sets obtained from different T are disjoint, and the number of T with |W| = s is at most |𝒟_{r,n+s}|/s!. Hence

  |𝒟_{r+1,n}| ≤ Σ_{s=0}^{Kn} (n+s)! c^{n+s}/s! = n! Σ_{s=0}^{Kn} C(n+s,n) c^{n+s} ≤ n! (Kn+1)(2c)^{(K+1)n}. ∎

This proves Theorem 5. ∎

**Corollary 8.** For every small class 𝒞 and every r there is K' such that for all G ∈ 𝒞 and non-empty A ⊆ V(G), the closed r-neighbourhoods of G have at most K'|A| distinct traces on A.

*Proof.* Apply Lemma 6 with 𝒟_r small (Lemma 7): the trace of the closed r-neighbourhood of w on A is determined by d_r(w,·)|_A. ∎

# Part III. Smallness is the right hypothesis

**Proposition 9.** For ℓ ≥ 1 let 𝒮_ℓ be the hereditary closure of the ℓ-subdivisions of all graphs (each edge becomes a path with ℓ inner vertices). Then |(𝒮_ℓ)_N| = O((N!)^{1+1/ℓ}) as N → ∞, with the implicit constant depending only on ℓ, while (𝒮_ℓ)^{(ℓ+1)} is the class of all graphs.

*Proof.* Let G be the ℓ-subdivision of a graph J. For u, v ∈ V(J), dist_G(u,v) = (ℓ+1) dist_J(u,v), so G^{(ℓ+1)}[V(J)] = J and (𝒮_ℓ)^{(ℓ+1)} contains every finite graph.

For the speed, fix N and F ∈ (𝒮_ℓ)_N, and fix an embedding of F as an induced subgraph of the ℓ-subdivision G of some graph J: an injection ι : [N] → V(G) carrying the edges of F exactly to the edges of G[ι([N])]. Let A = ι^{−1}(V(J)) ⊆ [N] be the retained branch vertices and a = |A|. Call an edge of J *full* when both its ends and all ℓ inner vertices of its subdivided path lie in ι([N]), and let b be the number of full edges. The inner vertices of distinct edges are distinct and disjoint from V(J), so

  bℓ + a ≤ N.  (6)

For each full edge with ends u, v, write û = ι^{−1}(u), v̂ = ι^{−1}(v) and suppose û < v̂; delete from F the edge joining û to the first inner vertex of the path. In the remainder F′ every maximal run of inner vertices along one subdivided path is adjacent to at most one vertex of A: a run touches an end only through its first or last vertex, hence two ends only when it is the whole inner path with both ends present, which is exactly the full case, where one such edge was deleted. Inner vertices have degree at most 2 in G and distinct paths share no inner vertices, so a cycle of F′ would alternate between A and inner vertices and contain a run adjacent to two members of A, which is impossible. Thus F′ is a forest on [N].

F is recovered from F′, the set A, the set L of the b deleted inner endpoints, and the map m : L → A sending each deleted inner endpoint to its branch end: F = F′ ∪ {{l, m(l)} : l ∈ L}. Labelled forests on [N] number at most (N+1)^{N−1} (add a vertex N+1 adjacent to the least vertex of each component; this injects forests into trees on [N+1], counted by Cayley's formula). For fixed a ≥ 1 the choices of (A, L, m) number at most C(N,a) · Σ_{b≤(N−a)/ℓ} C(N,b) a^b ≤ C(N,a) · 2^N · a^{⌊(N−a)/ℓ⌋}, using (6) and a ≥ 1. Summing over a ≥ 1 and adding the branch-free case a = 0 (then b = 0 and F = F′ is itself a forest, and max_{1≤a≤N} a^{⌊(N−a)/ℓ⌋} ≥ N^0 = 1):

  |(𝒮_ℓ)_N| ≤ 4^N (N+1)^{N−1} max_{1≤a≤N} a^{⌊(N−a)/ℓ⌋}.  (7)

It remains to bound the right side. We use only three elementary facts: (1+1/n)^n ≤ 3 (binomial expansion, C(n,k)/n^k ≤ 1/k!, and Σ_k 1/k! < 3); N^N ≤ 3^N N! (induction on N via the first fact); and (N+1)^{N−1} ≤ 3 N^{N−1}. Hence

  4^N (N+1)^{N−1} ≤ (3/N) · 12^N · N!.  (8)

Put M = 108^ℓ and split the maximum in (7) at a = N/M.

* If a ≤ N/M (vacuous unless N ≥ M), then a^{⌊(N−a)/ℓ⌋} ≤ (N/M)^{N/ℓ} ≤ (3/M^{1/ℓ})^N (N!)^{1/ℓ}, because N^{N/ℓ} = (N^N)^{1/ℓ} ≤ (3^N N!)^{1/ℓ} ≤ 3^N (N!)^{1/ℓ} for ℓ ≥ 1. Since M^{1/ℓ} = 108 = 36 · 3, the combined factor with (8) is 12 · 3 / M^{1/ℓ} = 1/3, so this case contributes at most (3/N) · 3^{−N} · (N!)^{1+1/ℓ} = (3^{1−N}/N) · (N!)^{1+1/ℓ} ≤ (N!)^{1+1/ℓ} for all N ≥ 1.

* If a > N/M, then N − a < N(1 − 1/M), so for N ≥ 2 we get a^{⌊(N−a)/ℓ⌋} ≤ N^{(N−a)/ℓ} < N^{N(1−1/M)/ℓ} = N^{N/ℓ} · N^{−N/(Mℓ)} ≤ 3^N · N^{−N/(Mℓ)} · (N!)^{1/ℓ} (N = 1 is trivial: |(𝒮_ℓ)_1| = 1). The combined factor with (8) is 12 · 3 · N^{−1/(Mℓ)} = 36 · N^{−1/(Mℓ)} ≤ 1/3 once N ≥ 108^{Mℓ}, and then this case also contributes at most (3^{1−N}/N) · (N!)^{1+1/ℓ} ≤ (N!)^{1+1/ℓ}.

So |(𝒮_ℓ)_N| ≤ (N!)^{1+1/ℓ} for all N ≥ N₀(ℓ) := max{3, 108^{Mℓ}}, a constant depending only on ℓ; the finitely many smaller N satisfy |(𝒮_ℓ)_N| ≤ 2^{N²} and are absorbed into the implicit constant. Hence |(𝒮_ℓ)_N| = O((N!)^{1+1/ℓ}). ∎

Proposition 9 has the quantifier order ∀δ > 0 ∃r ≥ 2 ∃𝒞: for every δ > 0 there exist r ≥ 2 and a hereditary class 𝒞 of speed O((n!)^{1+δ}) whose r-th power class 𝒞^{(r)} contains all finite graphs. (Take ℓ = ⌈1/δ⌉ and r = ℓ+1 in Proposition 9; then 1/ℓ ≤ δ, so the speed O((n!)^{1+1/ℓ}) is O((n!)^{1+δ}).)

**Proposition 10 (fixed-r necessary threshold).** Let r ≥ 2 and δ ≥ 0. If 𝒞 is a hereditary class of speed O((n!)^{1+δ}) whose r-th power class 𝒞^{(r)} contains all finite graphs, then δ ≥ 1/(r−1).

*Proof.* Suppose |𝒞_n| ≤ C^n (n!)^{1+δ} for all n and 𝒞^{(r)} contains all finite graphs. Fix m ≥ 2 and put b = ⌈m log m⌉. Consider all labelled graphs J on vertex set [m] with exactly b edges; there are C(C(m,2), b) of them.

For each such J, since J ∈ 𝒞^{(r)}, there is G ∈ 𝒞 and a set T ⊆ V(G) of m terminals with G^{(r)}[T] ≅ J. Among all such realizations pick one with the fewest vertices; call it G_J with terminal set T_J. For each edge {u,v} of J pick one shortest u-v path in G_J; its length is at most r. Let S be the set of nonterminal vertices lying on at least one chosen path. Each chosen path has at most r−1 internal vertices, so s := |S| ≤ (r−1)b. Moreover V(G_J) = T_J ∪ S: any vertex outside T_J ∪ S lies on no chosen shortest path, so deleting it preserves all terminal distances ≤ r, contradicting minimality.

Every vertex of S is essential: if some w ∈ S could be deleted while preserving all terminal distances ≤ r, we would get a smaller realization, contradicting minimality. Hence each w ∈ S lies on every shortest path of length ≤ r between some pair of terminals (otherwise that pair would still be at distance ≤ r after deleting w). An automorphism of G_J fixing all terminals must then fix each w ∈ S: the distance from the first terminal determines the position of w along that shortest path.

Consequently all s! labellings of S by distinct labels are non-isomorphic as labelled graphs, and different J give disjoint families (the terminal-induced power graph differs). Each labelled realization has m+s vertices, so

  C(C(m,2), b) ≤ Σ_{s=0}^{(r−1)b} C^{m+s} ((m+s)!)^{1+δ} / s!.

Take logarithms. The left side is log C(C(m,2), b) = (1−o(1)) b log b as m → ∞, since b = ⌈m log m⌉ and C(m,2) ~ m²/2. For the right side, the dominant term is at s = (r−1)b, because h(s) = (1+δ)(m+s) log(m+s) − s log s is nondecreasing in s for δ ≥ 0: h′(s) = (1+δ) log(m+s) − log s + δ ≥ δ log s + δ ≥ 0 since m+s ≥ s. Using log((m+s)!) = (m+s) log(m+s) − (m+s) + O(log(m+s)) and s ≤ (r−1)b = O(m log m),

  log(C^{m+s} ((m+s)!)^{1+δ} / s!) ≤ (1+δ)(m+s) log(m+s) − s log s + O(m+s).

With s = (r−1)b and b = Θ(m log m), we have m+s = Θ(m log m) and log(m+s) = (1+o(1)) log b, while s log s = (r−1)b log((r−1)b) = (1+o(1))(r−1)b log b. The sum over s contributes at most a factor (r−1)b+1 = e^{o(b log b)}. Hence the right side has logarithm at most (1+δ)(r−1)b log b − (r−1)b log b + o(b log b) = (δ(r−1) + o(1)) b log b.

Comparing, (1−o(1)) b log b ≤ (δ(r−1) + o(1)) b log b, so δ(r−1) ≥ 1, i.e. δ ≥ 1/(r−1). ∎

In particular r = 2 forces δ ≥ 1, so speed O((n!)^{3/2}) with universal square is impossible. Proposition 9 attains the threshold exactly: taking ℓ = r−1 gives a class of speed O((n!)^{1+1/(r−1)}) whose r-th power is universal. Thus for each fixed r ≥ 2 the sharp threshold is δ = 1/(r−1): Proposition 10 shows no smaller δ works, and Proposition 9 shows δ = 1/(r−1) suffices.

*On a computation in the brief.* The class 𝒮_1 is not small. Fixing a branch vertices and letting each of N−a others choose a distinct pair gives about a^{2(N−a)} graphs up to factors C^N (repeated pairs create parallel edges and leave the simple-graph class, but at a = N/log N the injective fraction is 1 − o(1), so the (N!)^{2−o(1)} lower bound and sharpness for ℓ = 1 are unchanged). With a = N/2 this is only about N^N, but a = N/log N gives (N!)^{2−o(1)}. So the exponent in Proposition 9 is sharp for ℓ = 1.

## 4. Verification and limits

`verify_szz_powers.py` checks finite instances of individual steps in exact arithmetic: the decoding in Lemma 7 for all graphs on 3 to 5 vertices with r = 1, 2; the encoding of Lemma 2 against direct generation for N ≤ 4; Lemma 3 exactly for n = 4; the exponent inequality of Case 1 on a rational grid; the inequality of Case 2 at powers of two; the elementary bounds; the refined branch count (7) of Proposition 9 against direct generation for small N together with its elementary split inequalities on integer grids; the minimal-realization structure of Proposition 10 (deletion-minimality, essentiality, rigidity and the nonterminal bound) for all graphs on at most 5 vertices; and the subprocess result validation rules against synthetic edge cases. **These checks do not prove the asymptotic statements.** The proofs above do, and they have had no independent review.

Limits:

* Theorem 1(a) is probabilistic; no explicit class is given.
* Constants are not optimised, and the case ε ≥ 1 of the lower bound is not treated. (The proof of (b) is valid for all ε ≥ 0.)
* Theorem 5 inherits any error in the main theorem of [SZZ], whose proof we did not re-verify.
* The issue also claims closure of smallness under transformations defined by three-variable first-order formulas. We neither prove nor assess that.
