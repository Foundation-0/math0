# The non-split Brouwer gap at k = 3 and general k

## 0. Definitions and status

All graphs are finite and simple. L(G) is the Laplacian, mu_1 >= mu_2 >= ... >= mu_n = 0 its spectrum, S_k(G) = mu_1 + ... + mu_k for 0 <= k <= n, e(G) the number of edges, and

    gap_k(G) = e(G) + k(k+1)/2 - S_k(G).

Note gap_0(G) = e(G). Brouwer's conjecture is gap_k(G) >= 0. For symmetric M, S_l(M) is the sum of its l largest eigenvalues. Put alpha = 2 - sqrt 2 and

    c_k = inf { gap_k(G) : G non-split, |G| >= k }.

G is split iff V(G) is a clique K plus an independent set; equivalently G has no induced 2K_2, C_4, C_5. Adding isolated vertices preserves splitness, non-splitness, and gap_k.

**Answer in brief.** c_3 <= 2 - sqrt 2 is proved. The merged companion [Math0 #306, pinned at a6218d2](https://github.com/Foundation-0/math0/blob/a6218d2a022f5d57f7b86bc587f6975ffab880f5/studies/nonsplit-brouwer-k2-sharp-gap/README.md) establishes c_2 = 2 - sqrt 2 with nonattainment (computer assisted). Neither c_3 = 2 - sqrt 2 nor unconditional c_3 > 0 is established in this study. The later [Math0 #310, pinned at 36b709b](https://github.com/Foundation-0/math0/blob/36b709bacebdfe5634e572cdfaefcd686d6fd2ec/studies/nonsplit-brouwer-k3-r3-multihub/README.md) lower bound of 1/200 is conditional on unshipped hypotheses, not relied upon here. What is new since Round 1: every limit configuration at k = 3 is controlled by c_2 (Peer 1), and a sharp one-hub inequality with an explicit error is proved (Round 2). The error has order D^(-2) when the boundary is bounded and D + 1 - nu_k stays bounded away from 0.

A bounded boundary alone is not enough (Remark 12d). If c_3 < 2 - sqrt 2, then c_3 is attained by a finite graph (Corollary 10b).

Origin: R1 = Round 1, P1 = Peer 1, R2 = Round 2. "HMT" means two results of Haemers, Mohammadian and Tayfeh-Rezaie (2010): gap_2(G) >= 0 for all G, and S_k(T) <= e(T) + 2k - 1 for every tree T on n vertices and 1 <= k <= n.

| Statement | Origin | Status |
|---|---|---|
| Join, union, complement identities (Section 1) | R1 | proved |
| gap_k >= 1 for non-split cographs, sharp (Section 2) | R1 | proved |
| c_1 = 1 (Section 3) | R1 | proved |
| c_(k+1) <= c_k, and c_k <= 2 - sqrt 2 for k >= 2 with explicit rate (Sections 1, 4) | R1 | proved |
| Compactness: c_k is attained by a finite graph or a limit configuration (Section 6) | R1 | proved |
| Limit configurations with l <= 1 have value >= 2 - sqrt 2 (Section 7) | R1 | proved |
| gap_k > 2 - sqrt 2 for every non-split G with n <= 10 (Section 8) | R1 | finite, exact; n <= 6 is recomputed by the standalone verifier, 7 <= n <= 10 rests on the external log |
| gap_k(G) >= -k^(3/2) for every G, so c_3 >= -3 sqrt 3 (Section 9) | P1 | proved |
| Fourth largest degree below 39 if gap_3(G) < 2 - sqrt 2 (Section 9) | P1 | proved |
| Fourth largest degree below 19 in the same situation | P1 | conditional on gap_3 >= 0 for all graphs |
| Phi_2(H, Delta) > 2 - sqrt 2 for split H (Section 10) | P1 | proved, computer-assisted finite part, exact |
| Every l = 2 limit has value >= min(2 - sqrt 2, c_2) (Section 10) | P1 | proved, uses HMT |
| Multi-hub peeling inequality (Lemma 10.1) | P1 | proved |
| Either c_3 = 2 - sqrt 2, or c_3 < 2 - sqrt 2 and a finite non-split graph attains it (Section 10) | P1, R2 | proved, uses HMT |
| Non-split regular graphs: gap_k >= 3 - sqrt 5, equality only C_5 at k = 2, otherwise >= 1 (Section 11) | P1 | proved |
| Trees: gap_k >= (k-1)(k-2)/2 for k >= 3; non-split trees: gap_k >= 1 for k != 2 (Section 11) | P1 | immediate from HMT, and Section 3 for k = 1 |
| Sharp hub lemma, all k, no hypothesis on the size of G - u (Section 12) | R2 | proved |
| Effective lower bounds at k = 2 and k = 3 near a single hub (Section 12) | R2 | proved, uses HMT and Section 10 where stated |
| Bounded boundary without spectral separation: the loss can be of order 1/D (Remark 12d) | R2 | proved, explicit family |
| Vertex-deletion descent, 1 <= k <= n-1 (Section 13) | R2 | proved |
| No non-split G with gap_2 <= 2 - sqrt 2 for 11 <= n <= 16, or gap_3 <= 2 - sqrt 2 for n = 11, 12 (Section 13) | R2 | **floating-point evidence, not a certificate** |
| c_2 = 2 - sqrt 2 (infimum not attained) | #306 | established in merged companion study (computer assisted) |
| c_3 = 2 - sqrt 2; unconditional c_3 > 0 | | **not established here**; #310 proposes a conditional positive lower bound (Section 14) |

## 1. Exact identities

**Cone.** If |H| = n and 0 <= k <= n-1 then gap_(k+1)(K_1 join H) = gap_k(H).

Proof. The spectrum of K_1 join H is n+1, then mu_i(H)+1 for 1 <= i <= n-1, then 0. Since mu_i(H)+1 <= n+1, S_(k+1) = (n+1) + S_k(H) + k. Also e = e(H)+n. Substituting, the difference of the two gaps is n + (k+1) - (n+1) - k = 0. QED.

By iteration gap_(k+r)(K_r join H) = gap_k(H) for 0 <= k <= n-1. A cone vertex is adjacent to everything, hence lies in no induced 2K_2, C_4 or C_5, so K_r join H is split iff H is. After adding an isolated vertex to H if k = |H|, this gives **c_(k+1) <= c_k**.

**Union.** S_k(A + B) = S_a(A) + S_b(B) for some a + b = k with a <= |A|, b <= |B|, and for that pair

    gap_k(A + B) = gap_a(A) + gap_b(B) + ab.

**Complement.** For 0 <= k <= n-1, gap_(n-1-k)(G^c) = gap_k(G).

Proof. mu_i(G^c) = n - mu_(n-i)(G) for 1 <= i <= n-1, so S_(n-1-k)(G^c) = (n-1-k)n - (2e(G) - S_k(G)). Insert e(G^c) = n(n-1)/2 - e(G) and expand. QED.

At the endpoints, gap_(n-1)(G) = e(G^c) and gap_n(G) = n(n+1)/2 - e(G) >= n.

## 2. Cographs

**Theorem 2.** Let G be a cograph on n vertices. Then gap_k(G) >= 0 for all 0 <= k <= n, and if G is non-split then gap_k(G) >= 1 for all 0 <= k <= n.

Proof. Induct on n; both claims are checked directly for n = 1, where G is split and the gaps are 0 and 1. For n >= 2, G or G^c is a disjoint union of two smaller cographs.

*Union G = A + B.* Take a, b as in the union identity. All three terms are nonnegative, which gives the first claim. Let G be non-split. If a, b >= 1 then ab >= 1. If b = 0 the gap is gap_k(A) + e(B). If e(B) >= 1 we are done. If e(B) = 0 then A is non-split (otherwise G would be split) and k = a <= |A|, so gap_k(A) >= 1 by induction. The case a = 0 is symmetric.

*G^c a union.* For k <= n-1 use the complement identity and the previous case applied to G^c, which is split iff G is. For k = n the gap is at least n >= 1. QED.

The proof uses neither integrality nor any known case of Brouwer's conjecture.

**Sharpness.** gap_1(2K_2) = 2 + 1 - 2 = 1, so K_(k-1) join 2K_2 is a non-split cograph with gap_k = 1 for every k >= 1, and adding isolated vertices realizes this for every n >= k+3. For k = n-2, n >= 4, take the complement of 2K_2 plus n-4 isolated vertices. Thus the minimum is exactly 1 for each 1 <= k <= n-2.

It is not 1 outside that range: a non-split graph and its complement have at least two edges, so gap_0 and gap_(n-1) are at least 2, and gap_n >= n+2.

**Integer spectra.** If the Laplacian spectrum of G is integral, gap_k(G) is an integer; for such G, gap_k(G) >= 0 and gap_k(G) != 0 give gap_k(G) >= 1.

## 3. The case k = 1

**Theorem 3.** c_1 = 1, attained by 2K_2.

Proof. For connected G, mu_1 <= n and e >= n-1, so gap_1 >= 0, with gap_1 >= 1 if e >= n. For G with several components let A be one with mu_1(A) = mu_1(G), B the rest; gap_1(G) = gap_1(A) + e(B). This is >= 1 if e(B) >= 1; otherwise A is non-split. So let G be a non-split tree. Trees that are stars or double stars are split, so the diameter is at least 4 and n >= 5.

Use Merris' bound mu_1 <= max_u (d_u + m_u), where m_u is the average degree of the neighbours of u. In a tree d_u m_u = d_u + #{vertices at distance 2 from u} <= n-1. The maximum degree is at most n-3, since a vertex of degree n-2 forces a double star. If d_u = 1, then d_u + m_u <= n-2.

If 2 <= d_u <= n-3, then d + (n-1)/d is convex in d; at d = 2 it is 2 + (n-1)/2 <= n-1, and at d = n-3 it is n-3 + (n-1)/(n-3) <= n-1, both because n >= 5. So mu_1 <= n-1 and gap_1 >= 1. QED.

## 4. c_k <= 2 - sqrt 2 for every k >= 2

Let G_p be C_4 = h a b c with p >= 1 pendant vertices attached to h. It contains an induced C_4, so it is non-split.

**Theorem 4.** For k >= 2 and p >= 1, the non-split graph K_(k-2) join G_p satisfies

    2 - sqrt 2 < gap_k(K_(k-2) join G_p) <= 2 - sqrt 2 + 2(sqrt 2 - 1)/p.

Proof. By the cone identity it suffices to take k = 2. Here n = e = p+4. The vector supported on a, c with values 1, -1 has eigenvalue 2; vectors on the pendants with sum zero give eigenvalue 1 with multiplicity p-1. On the classes (h, {a,c}, b, pendants) the quotient is

    [[p+2, -2, 0, -p], [-1, 2, -1, 0], [0, -2, 2, 0], [-1, 0, 0, 1]]

with characteristic polynomial x f_p(x), where

    f_p(x) = x^3 - (p+7)x^2 + (4p+14)x - (2p+8) = (x-1)(x-2)(x-4) - p(x^2 - 4x + 2).

Since f_p(0) < 0, f_p(1) = p > 0, f_p(2) = 2p > 0 and f_p(4) = -2p < 0, the roots satisfy 0 < r_3 < 1, 2 < r_2 < 4 < r_1. The remaining eigenvalues are at most 2, so S_2 = r_1 + r_2 = p + 7 - r_3 and

    gap_2(G_p) = (p+4) + 3 - (p+7-r_3) = r_3.

Now alpha^2 - 4 alpha + 2 = 0, so f_p(alpha) = (alpha-1)(alpha-2)(alpha-4) = -2 for every p, hence r_3 > alpha. On [alpha, 1] each factor |x-i| decreases, so (x-1)(x-2)(x-4) >= -2, and -(x^2-4x+2) = (x-alpha)(2+sqrt 2-x) >= (1+sqrt 2)(x-alpha). At x = r_3 this gives 0 >= -2 + p(1+sqrt 2)(r_3-alpha), the claimed rate. QED.

**Corollary.** c_k <= 2 - sqrt 2 for every k >= 2. No member of this family attains it.

## 5. A universal bound with additive constant (superseded by Section 9)

**Theorem 5.** For every graph G and 1 <= k <= n, S_k(G) <= e(G) + 4k(k+1). Hence c_k >= k(k+1)/2 - 4k(k+1) = -7k(k+1)/2.

Proof. Let P be the orthogonal projection onto the span of eigenvectors for the k largest eigenvalues, p_v = P_vv. Then 0 <= p_v <= 1, sum p_v = k, and

    S_k(G) = tr(PL) = sum over edges uv of (p_u + p_v - 2P_uv).

Call x_uv = p_u + p_v - 2P_uv - 1 the excess, so S_k - e = sum x_uv. As |P_uv| <= sqrt(p_u p_v), x_uv <= (sqrt p_u + sqrt p_v)^2 - 1, so positive excess forces max(p_u, p_v) > 1/4. At most 4k vertices have p_u > 1/4. Fix one, with q = 1-p_u. For q > 0, -2P_uv <= P_uv^2/q + q, so x_uv <= p_v + P_uv^2/q. The right side is nonnegative, and P^2 = P gives sum over v != u of P_uv^2 = p_u(1-p_u).

So the positive excesses at u sum to at most k + p_u <= k+1. If q = 0 then all P_uv = 0 and the same bound holds. Summing over at most 4k vertices gives 4k(k+1). QED.

## 6. Limit functional and compactness

A **configuration** C = (t, l, U, H, Delta) has t hubs carrying a graph U, a finite graph H, and for each hub a set of non-neighbours in H; Delta(v) is the number of hubs not adjacent to v. Its blow-ups C_N attach N private pendants to every hub. Whether C_N is split does not depend on N >= 2 (forbidden induced subgraphs use at most two vertices from a class of pairwise nonadjacent twins). Set

    Phi_l(H, Delta) = e(H) + l(l+1)/2 - S_l(L(H) - diag Delta),
    Phi(C) = Phi_l(H, Delta) + t(t-1)/2 - e(U),     l <= |H|.

**Theorem 6a (exact join case).** If H has n vertices, Delta = 0, and U is complete, then with no pendants gap_(t+l)(K_t join H) = Phi_l(H,0) = gap_l(H) for l <= n-1.

**Theorem 6b (limit).** Let k = t+l. Then gap_k(C_N) <= Phi(C) + O(1/N). If G_N are graphs with hub set U of fixed size t, all hub degrees tending to infinity, and G_N - U having bounded maximum degree, then any gap_k(G_N) bounded above satisfies

    gap_k(G_N) >= Phi_l(R_N, Delta_N) + t(t-1)/2 - e(U_N) - o(1),   R_N = G_N - U.

Theorem 6b is a one-sided inequality between a limit of gaps and Phi, not an equality of limits. Example: H = K_2, Delta = (1,1), l = 2 with one hub. The blow-ups have gap 3, while Phi = 4. Compactness (Theorem 6c) is unaffected, because it uses only the inequality in the direction proved here.

Proof. *Upper bound.* For each hub u let f_u be the normalization of e_u - (1/N) sum of its private pendants. These vectors are orthonormal and orthogonal to vectors supported on H. If d_u is the degree, <f_u, L f_u> = [N(1+1/N)^2 + d_u - N]/(1+1/N) = d_u + 1 - O(1/N). Put m = e(U,H) + tN. On H the matrix L is N_H = L(H) + tI - diag Delta. By the variational principle

    S_k(C_N) >= sum d_u + t + S_l(N_H) - O(1/N) = m + 2e(U) + t + lt + S_l(L(H) - diag Delta) - O(1/N).

As e(C_N) = m + e(U) + e(H), and k(k+1)/2 = l(l+1)/2 + lt + t(t+1)/2, subtraction gives the claim.

*Lower bound.* Use P as in Section 5. Edges split into three groups. Let W be the vertices of R_N.

(i) Hub to W edges, m of them. With q_u = 1-p_u, the contribution minus m is sum over uw of (-2P_uw - q_u) + sum over w of p_w (t - Delta(w)). For each u the first sum is at most min(p_u, 2 sqrt(d q_u) - d q_u) with d the number of W-neighbours, by the AM-GM step and Cauchy-Schwarz respectively.

All other contributions to S_k - e are bounded above, while S_k - e is bounded below because the gap is bounded above. Hence d q_u is bounded and q_u -> 0.
(ii) Edges inside U contribute at most 2 each.
(iii) Edges inside W contribute tr(P_WW L(R_N)).

Together S_k - e <= t + e(U) - e(R_N) + tr(P_WW M), where M = L(R_N) + tI - diag Delta has bounded norm. P_WW satisfies 0 <= P_WW <= I and has trace k - sum p_u = l + o(1), so tr(P_WW M) <= S_l(M) + o(1) = lt + S_l(L(R_N) - diag Delta_N) + o(1). Substituting gives the claim. QED.

**Theorem 6c (compactness).** For every k >= 1, either c_k = gap_k(G) for some finite non-split G, or c_k = Phi(C) for a configuration C with non-split blow-ups, 1 <= t <= k, l = k-t. Moreover c_k <= Phi(C) for all such C. In particular c_k is a real algebraic number.

Proof. The last inequality is Theorem 6b. Let G_i be non-split, without superfluous isolated vertices, with gap_k(G_i) -> c_k <= 1, all gaps at most 2. (c_k <= 1 by Theorem 3 and monotonicity.)

*At most k hubs.* Suppose the (k+1)-st largest degree is at least k + (k+1)s. Greedy choice gives a subgraph F = (k+1)K_(1,s) of vertex-disjoint stars centred at the k+1 top vertices. S_k(F) = k(s+1) and e(F) = (k+1)s. By Ky Fan subadditivity S_k(G) <= S_k(F) + S_k(G - E(F)), and Theorem 5 applied to the second graph gives gap_k(G) >= s - k - 4k(k+1) + k(k+1)/2.

Hence s, and therefore the (k+1)-st degree, is bounded by a constant D_k.

*Few edges off hubs.* Remove the t <= k vertices of degree greater than D_k. A star with d edges has S_k <= d+k, so subadditivity and S_k(R) <= 2k D_k give e(R) <= gap_k(G) + k^2 + 2k D_k for the remaining graph R. So R has boundedly many edges.

Pass to a subsequence. Vertices whose degree stays bounded are moved into R, which changes e(R) by a bounded amount. If no hub is left, the G_i have boundedly many edges, hence form finitely many graphs, and c_k is attained. Otherwise t hubs with degrees tending to infinity remain. The graph U, the non-isolated part of R, and its adjacency to U may be taken constant.

The isolated vertices of R fall into at most 2^t twin classes by their neighbourhoods in U. Keep min(class size, l+2) from each. This keeps S_l(L(R) - diag Delta) unchanged, since each class contributes one repeated eigenvalue and at most l of them count, and it keeps non-splitness.

(If fewer than l vertices of a class exist all are kept; |H| >= l since |R| grows.) Only finitely many configurations C arise, so one occurs infinitely often. Its blow-ups contain that non-split graph as an induced subgraph, so are non-split. Theorem 6b gives c_k >= Phi(C), and c_k <= Phi(C) gives equality. Eigenvalues are algebraic, hence so is c_k. QED.

## 7. Limits with at least k-1 hubs

**Theorem 7.** Let C have non-split blow-ups. If l = 0 then Phi(C) >= 1. If l = 1 then Phi(C) >= 2 - sqrt 2, with equality iff U is complete, H is P_3 plus isolated vertices, and Delta = 1 at the centre of P_3 (isolated vertices may have any Delta, end vertices have Delta = 0).

Proof. l = 0: Phi(C) = e(H) + (missing edges of U), an integer; if it were 0 then U would be a clique and the rest independent, a split graph.

l = 1: lowering the diagonal cannot raise eigenvalues, so Phi_1(H,Delta) >= gap_1(H) >= 0 (Section 3). If U is not complete, Phi(C) >= 1. Let U be complete. If H is non-split, Phi >= 1 by Theorem 3. If H has no edge, blow-ups would be split. If H has two components with edges, or a component with a cycle, Section 3 gives gap_1(H) >= 1.

So H is a star or a double star (non-split trees being excluded), plus isolated vertices. The blow-up is split iff some clique K of H with H-K independent has Delta = 0 on K.

*Star K_(1,s), s >= 2.* {centre} is such a clique and every such clique contains the centre, so Delta(centre) >= 1. By monotonicity take Delta to be the indicator of the centre. The quotient of L - diag Delta has polynomial x^2 - sx - 1, with largest root (s + sqrt(s^2+4))/2 >= 1, and the other eigenvalues are 1 (isolated vertices give at most 0).

Hence Phi_1 >= 1 - (sqrt(s^2+4) - s)/2, increasing in s, equal to 2 - sqrt 2 at s = 2 and larger for s >= 3. At s = 2 the top eigenvector is nowhere zero on P_3, so any further increase of Delta on P_3 is strict.
*Star K_(1,1).* Both {a} and {b} are such cliques, so Delta >= 1 on both ends; L(K_2) - I has top eigenvalue 1 and Phi_1 >= 1.

*Double star with a, b >= 1 leaves, n = a+b+2.* Eliminating leaves, the eigenvalues other than 1 above 1 that are not killed by symmetry satisfy A(x)B(x) = 1 with A(x) = x - 1 - a - a/(x-1), B(x) = x - 1 - b - b/(x-1), both increasing for x > 1. At x_0 = n - alpha:
A = b - 1 + sqrt 2 - a/(x_0-1), B = a - 1 + sqrt 2 - b/(x_0-1), and a, b < x_0 - 1 = a+b-1+sqrt 2.

For a = b = 1, A = B = 1. If a, b >= 2, both exceed sqrt 2. If b = 1 and a >= 2 (or symmetrically), A > sqrt 2 - 1 and B >= a - 1 + sqrt 2 - 1/(a + sqrt 2). For a >= 3 the product exceeds 0.41 * 3.18 > 1. For a = 2, A = sqrt 2 - 2/(2+sqrt 2) = 2 sqrt 2 - 2 and B = 1 + sqrt 2 - (2 - sqrt 2)/2 = 3 sqrt 2 / 2, product 6 - 3 sqrt 2 > 1.

So A, B > 0 and AB >= 1 at x_0, hence there is no root beyond x_0, and gap_1(H) >= alpha with equality only for a = b = 1, that is P_4. Finally {centres} is a covering clique, so Delta is nonzero at a centre; the top eigenvector of L(H) on a connected bipartite graph has no zero entry, so lambda_1 drops strictly and Phi_1 > alpha. QED.

**Corollary (attainment dichotomy at k = 2).** Exactly one of the following holds.
- c_2 = 2 - sqrt 2.
- c_2 < 2 - sqrt 2, and c_2 = gap_2(G) for some finite non-split G.

Proof. c_2 <= 2 - sqrt 2 by Section 4. At k = 2 every configuration has l <= 1, so its value is at least 2 - sqrt 2 by Theorem 7. If c_2 is smaller, Theorem 6c leaves only a finite graph. QED.

The merged companion [Math0 #306, pinned at a6218d2](https://github.com/Foundation-0/math0/blob/a6218d2a022f5d57f7b86bc587f6975ffab880f5/studies/nonsplit-brouwer-k2-sharp-gap/README.md) establishes the first alternative and nonattainment. For k = 3, Section 10 treats the one-hub configurations with l = 2; together with this companion result it rules out any limit configuration below 2 - sqrt 2. If gap_k(G) < 2 - sqrt 2 - eps for infinitely many non-split G without isolated vertices, then some configuration with 1 <= t <= k-2 has Phi(C) < 2 - sqrt 2.

## 8. Exact finite certificate (Round 1)

**What is standalone.** The verifier alone, with no other file, recomputes every labelled non-split graph with n <= 6. The range 7 <= n <= 10 and the limit table below rest on the external program and its log. The log is not needed by the verifier and is checked only when passed with `--cert-file`. No theorem in Sections 1 to 7 and 9 to 13 uses the range 7 <= n <= 10.

The program and its log are in `cert/`: `bfs_k3_exact.cpp`, its header `gen.hpp`, and the output `cert_k3_exact.txt`. To regenerate the log:

    g++ -O3 -std=c++20 -Wall -Wextra -Werror -pthread cert/bfs_k3_exact.cpp -o bfs_k3_exact
    for n in 4 5 6 7 8 9 10; do ./bfs_k3_exact graphs $n; done
    for n in 2 3 4 5 6 7 8 9 10; do ./bfs_k3_exact limits $n; done
    echo COMPLETE

Redirect the output of those lines to a file to compare with `cert/cert_k3_exact.txt` (the output has no timings). The `n = 10` runs are large (12,005,168 graphs). The `--cert-file` option of the verifier checks only the summary counts and the index coverage of this log. The C++ program is what recomputes the spectral bounds for `n <= 10`; the verifier does not.

The program uses only integers: characteristic polynomials by Faddeev-LeVerrier with checked divisibility, and Descartes' sign count on the shifted polynomial, exact for real-rooted polynomials. Each eigenvalue is bounded above by a multiple of 1/256, so each printed number divided by 256 is a rigorous lower bound for the gap. The test t/256 > 2 - sqrt 2 is the integer test (512-t)^2 < 2 * 256^2 (or t > 512).

**Graphs.** Every non-split graph with 4 <= n <= 10 vertices, one per isomorphism class (12,005,168 classes in total at n = 10), and every 1 <= k <= floor((n-1)/2). The complement identity covers the other k <= n-2; the endpoints k = n-1, n are covered by Section 2. Result: zero violations of gap_k > 2 - sqrt 2.

Certified lower bounds, times 256 (2 - sqrt 2 is about 149.96):

| n | k=1 | k=2 | k=3 | k=4 |
|---|---|---|---|---|
| 4 | 256 |  |  |  |
| 5 | 256 | 194 |  |  |
| 6 | 256 | 194 |  |  |
| 7 | 256 | 186 | 194 |  |
| 8 | 256 | 179 | 186 |  |
| 9 | 256 | 175 | 179 | 186 |
| 10 | 256 | 172 | 175 | 179 |

**Limit configurations.** Complete hub graph, every H with 2 <= |H| <= 10, every inclusion-minimal Delta in {0,1}^H giving non-split blow-ups, and 1 <= l <= |H|. Larger Delta only increases Phi. Result: zero violations of Phi_l >= 2 - sqrt 2, and equality only for l = 1 at P_3 (proved exactly in Section 7; its rounded entry is 149).

| \|H\| | l=1 | l=2 | l=3 |
|---|---|---|---|
| 2 | 256 | 1024 |  |
| 3 | 149 | 324 | 1279 |
| 4 | 149 | 178 | 368 |
| 5 | 149 | 167 | 195 |
| 6 | 149 | 162 | 178 |
| 7 | 149 | 158 | 169 |
| 8 | 149 | 156 | 165 |
| 9 | 149 | 155 | 161 |
| 10 | 149 | 154 | 159 |

For k = 3 the relevant new column is l = 2.

By the cone identity the graph certificate also covers K_r join G for all r >= 0 and n(G) <= 10. Not covered: non-split graphs with n >= 11 that are not such joins (or such graphs plus isolated vertices), and configurations with |H| >= 11. The enumeration is not a proof for all n.

## 9. The sum-of-squares floor (Peer 1)

**Theorem 9.** For every graph G and 1 <= k <= n, S_k(G) <= e(G) + k(k+1)/2 + k^(3/2). Equivalently gap_k(G) >= -k^(3/2).

Proof. Use P, p_u and x_uv from Section 5. Fix t in [1/2, 1) and put A = 1/t, B = 1/(1-t). For real a, b, c,

    A a b + B c^2 - (a + b - 2c - 1) = A (a-t)(b-t) + B (c + 1 - t)^2.

Let X = {p_u > t}, Y = {p_u <= t}, s_X and s_Y the sums of p over them, so s_X + s_Y = k and |X| <= A s_X. Inside X and inside Y the right side is nonnegative, so with E_X = sum of P_uu'^2 over ordered pairs u != u' in X, and E_Y likewise,

    sum over E(X) of x_uv <= (A/2) s_X^2 + (B/2) E_X,
    sum over E(Y) of x_uv <= (A/2) s_Y^2 + (B/2) s_Y,

the second because E_Y <= sum of p_v(1-p_v) <= s_Y. For u in X put q = 1 - p_u < 1/B. If q > 0 then x_uv = p_v - q - 2P_uv <= p_v + P_uv^2/q. Since the sum of P_uv^2 over v in Y is p_u q minus its part in X, and 1/q > B, the positive parts at u sum to at most s_Y + p_u - B (part of E_X at u); if q = 0 this is trivial. Summing over u in X gives at most |X| s_Y + s_X - B E_X. Add the three bounds.

The E_X terms total at most 0, |X| s_Y <= A s_X s_Y, and s_X + (B/2) s_Y <= (B/2) k as B >= 2. Thus S_k - e <= A k^2/2 + B k/2. Take t = sqrt k/(sqrt k + 1). QED.

**Degree cut at k = 3.** If the fourth largest degree is at least 3 + 4s, the star extraction of Theorem 6c together with Theorem 9 gives gap_3(G) >= s - 3 - 3 sqrt 3. At s = 9 this exceeds 2 - sqrt 2, because (4 + sqrt 2)^2 = 18 + 8 sqrt 2 > 27. So gap_3(G) < 2 - sqrt 2 forces the fourth largest degree to be at most 38.

If Brouwer's inequality held at k = 3 for all graphs, s = 4 would suffice and the bound would be 18. Round 2 did not improve these two numbers.

## 10. Limits with l = 2 (Peer 1, completed in Round 2)

This section is self-contained apart from Theorem 7, HMT and the Grone-Merris theorem. For d > 0 and real C let

    y(d, C) = (sqrt((d-C)^2 + 4d) - (d-C))/2,

the positive root of y^2 + (d-C)y - d = 0. It is increasing in C. It satisfies (y-1)(y+d-C+1) = C-1, so for C >= 1 we have y >= 1 and y is nonincreasing in d. For x > 0,

    y(d, C) - 1 < x   iff   x^2 + (d-C+2)x - (C-1) > 0.                                  (10.0)

### 10.1 The multi-hub peeling inequality

**Lemma 10.1.** Let H be a finite graph, Delta >= 0 integral, 1 <= l <= |H|, and U a set of t <= l vertices. Put W = V(H) - U, R = H[W], d_u = |N(u) cap W|, and assume d_u >= 1 for u in U. For w in W let delta(w) be the number of vertices of U not adjacent to w. Let M' = L(R) - diag(Delta + delta) on W, and let Lambda >= 0 be an upper bound for the (l-t+1)-st eigenvalue of M' (Lambda = 0 if there is none). Then

    Phi_l(H, Delta) >= Phi_(l-t)(R, Delta + delta) + t(t-1)/2 - e(U) + sum over U of Delta(u)
                       - sum over U of (y(d_u, t + Delta(u) + Lambda) - 1).

Proof. Let M = L(H) - diag Delta, let P be an orthogonal projection of rank l with S_l(M) = tr(PM), p_x = P_xx and q_u = 1 - p_u. An edge xy contributes p_x + p_y - 2P_xy to tr(P L(H)).

(i) An edge inside U contributes at most 2, since 0 <= P <= I and |e_x - e_y|^2 = 2.
(ii) An edge uw with u in U, w in W contributes 1 + (-q_u - 2P_uw) + p_w. As P^2 = P, the sum of P_uw^2 over w != u is p_u q_u, so by Cauchy-Schwarz the middle terms at u sum to at most 2 sqrt(d_u p_u q_u) - d_u q_u. The terms p_w sum to the sum over W of p_w (t - delta(w)).

(iii) The edges inside W, the diagonal -Delta on W and the last sum in (ii) together give tr(P_WW (tI + M')).

Here 0 <= P_WW <= I has trace l - t + s with s = sum over U of q_u. By the fractional Ky Fan bound tr(P_WW M') <= S_(l-t)(M') + s Lambda. Since e(H) = e(U) + e(U,W) + e(R) and -Delta(u)p_u = -Delta(u) + Delta(u)q_u, we get

    S_l(M) - e(H) <= e(U) - e(R) + t(l-t) + S_(l-t)(M') - sum Delta(u)
                     + sum over U of [2 sqrt(d_u q_u (1-q_u)) - (d_u - C_u) q_u],   C_u = t + Delta(u) + Lambda.

With q = sin^2(theta) the bracket is sqrt(d) sin(2 theta) - (d-C)(1 - cos(2 theta))/2, whose maximum is y(d, C). Finally l(l+1)/2 - (l-t)(l-t+1)/2 - t(l-t) = t(t-1)/2 + t. Rearranging gives the claim. QED.

### 10.2 Statement and reductions

**Theorem 10.** Let H be split and let Delta be such that the one-hub configuration has non-split blow-ups. Then Phi_2(H, Delta) > 2 - sqrt 2.

Call a clique K of H *covering* if V(H) - K is independent. The blow-ups are split iff Delta = 0 on some covering clique. So Delta is nonzero somewhere on every covering clique. Lowering Delta does not increase Phi_2, so we may take Delta to be the indicator of an inclusion-minimal set meeting all covering cliques; call it a minimal support. H has an edge, since otherwise the empty clique covers.

**Isolated vertices.** H is split with an edge, so it has one nontrivial component H_0, and all covering cliques lie in H_0. Isolated vertices give eigenvalues -Delta <= 0. If the second eigenvalue on H_0 is at most 0, then Phi_2(H, Delta) >= Phi_1(H_0, Delta) + 2 >= 4 - sqrt 2 by Theorem 7. Otherwise they do not enter S_2. So let H be connected.

Let r be the least size of a covering clique K, and I = V(H) - K. Every u in K has a neighbour in I: otherwise K - u would be a smaller covering clique (for r = 1, H would have no edge). So every vertex of K has degree at least r.

**Case r = 1.** H = K_(1,s) has S_2(L(H)) <= s + 2 and e(H) = s, so Phi_2 >= gap_2(H) >= 1.

**Case r >= 4, or r = 3 and some vertex of I has degree at least 3.** Let n_1 be the number of leaves of H; all lie in I. By the Grone-Merris theorem (Bai 2011) S_2(L(H)) <= |H| + (|H| - n_1), the numbers of vertices of degree at least 1 and at least 2. Also e(H) = r(r-1)/2 + 2|I| - n_1 + s, where s is the sum of d_w - 2 over w in I with d_w >= 3. With |H| = r + |I|,

    Phi_2 >= gap_2(H) >= (r-2)(r-3)/2 + s >= 1.

What remains is r = 2 (10.3), and r = 3 with all degrees in I equal to 1 or 2 (10.4).

### 10.3 Case r = 2

H = H(a,b,c): an edge uv, a leaves at u, b leaves at v, c common neighbours, with a + c >= 1 and b + c >= 1. Here e = 1 + a + b + 2c, so Phi_2 = a + b + 2c + 4 - S_2. Exchanging u and v exchanges a and b. Up to this exchange the minimal supports are:

| Range | Minimal supports |
|---|---|
| a = b = 0, c = 1 (K_3) | any two of the three vertices |
| b = 0, c = 1, a >= 1, common neighbour w | {u} and {v, w} |
| every other case | {u} and {v} |

Indeed, for K_3 the covering cliques are the pairs and the triple. For b = 0, c = 1, a >= 1 they are uv, uw and uvw, because a leaf edge at u forces u. In every other case each covering clique contains both u and v: a leaf at u forces u, and so do two common neighbours, since the edges from them to u cannot be covered otherwise; the same holds for v.

**(A0) a = b = 0, c = 1.** L(K_3) - diag(1,1,0) has polynomial (x-2)(x^2-2x-2), so S_2 = 3 + sqrt 3 and Phi_2 = 3 - sqrt 3.

**(A1) b = 0, c = 1, a >= 1, support {v, w}.** The vector odd in v, w has eigenvalue 2, sums zero on leaves give 1, and the even quotient has polynomial f(x) = x^3 - (a+3)x^2 + 2. Now f(0) = 2, f(1) = -a, f(2) = -2 - 4a and f(a+3) = 2. So f has one root in (2, a+3), one in (0,1) and one negative. Hence S_2 < (a+3) + 2 and Phi_2 > (a+6) - (a+5) = 1.

**(A2) b = 0, c = 1, a >= 1, support {u}.** The odd vector has eigenvalue 3 and the even quotient has polynomial (x-1)(x^2-(a+2)x-1). Its largest root exceeds a + 2 >= 3, so with s = a + 2 >= 3,

    Phi_2 = 1 - (sqrt(s^2+4) - s)/2 >= (5 - sqrt 13)/2 > 2 - sqrt 2.                     (10.1)

The expression in (10.1) is increasing in s.

**(B) a = b = 0, c >= 2.** By symmetry the support is {v}. The quotient on (u, v, common neighbours) has polynomial (x-c-2)(x^2-(c+1)x-1), and the other eigenvalues are 2. Here **lambda_1 = c + 2 exactly**; for c = 2 it is 4. So lambda_1 = a + c + 2, and the strict inequality used in (C2) is false at a = 0. The quadratic has a root in (c+1, c+2), which is lambda_2.

So Phi_2 is given by (10.1) with s = c + 1 >= 3, and Phi_2 >= (5 - sqrt 13)/2.

**(C) b = 0, c >= 2, a >= 1.** The eigenvalues outside the quotient on (u, v, leaves, common neighbours) are 1 and 2.
*(C1) Support {u}.* The quotient polynomial is (x-c-2)(x-1)(x^2-(a+c+1)x-1). The top two eigenvalues are c + 2 and the large root of the quadratic, so Phi_2 is given by (10.1) with s = a + c + 1 >= 4, and Phi_2 >= 3 - sqrt 5.
*(C2) Support {v}.* The quotient polynomial is

    p(x) = (x-c-2-a) x (x^2-(c+2)x+c) + (x-c-2).

Let r_- < r_+ be the roots of x^2-(c+2)x+c. Its values at 0, 1, c+1, c+2 are c, -1, -1, c, so 0 < r_- < 1 and c+1 < r_+ < c+2. Then p(0) < 0, p(r_-) = r_- - c - 2 < 0, p(2) = 2c(a+c) - c > 0, p(r_+) = r_+ - c - 2 < 0, and p(a+c+2) = a > 0, where a >= 1 is used. The four roots therefore lie in (-infinity, 0), (r_-, 2), (2, r_+) and (r_+, a+c+2). So lambda_1 < a+c+2 and lambda_2 < r_+, and

    Phi_2 > (a+2c+4) - (a+c+2) - r_+ = c + 2 - r_+ = r_- = (c + 2 - sqrt(c^2+4))/2 >= 2 - sqrt 2.

The last expression is increasing in c and equals 2 - sqrt 2 at c = 2. This is the extremal family.

**(D) c = 0, a, b >= 1 (double stars).** By symmetry the support is {v}. The eigenvalues outside the quotient are 1. The quotient has trace a + b + 3 = e + 2 and polynomial

    p(x) = (x^2-(a+2)x+1)(x^2-(b+1)x) - (x-1)^2.

p(0) = -1, p(1) = ab > 0 and p(b+1) = -b^2 < 0, so there are two roots above 1, one root lambda_3 in (0,1), and one negative root lambda_4. For x = -y with y > 0, p is nondecreasing in a and b, so p(-y) >= y^4 + 5y^3 + 6y^2 - 1. This increases in y and equals sqrt 2 - 1 > 0 at y = sqrt 2 - 1. So lambda_4 > 1 - sqrt 2, and Phi_2 = e + 3 - S_2 = 1 + lambda_3 + lambda_4 > 2 - sqrt 2.

**(E) a, b, c >= 1.** By symmetry the support is {v}. Use Lemma 10.1 with l = 2, t = 1. Note 2 - sqrt 2 < 293/500 = 0.586.

- *Peel u.* d = 1 + a + c. On W there is a star with centre v and b + c leaves, and M' <= L(R), so Lambda <= 1 and C = 2. In M' the b leaves at v and v itself are lowered by 1. With s = b + c >= 2, the quotient polynomial g(x) = x^3 - s x^2 - x + b is increasing for x >= s, and g(s + 1/4) = s^2/4 - 7s/8 - 15/64 + b >= 1/64. So Phi_1 > (s + 1) - (s + 1/4) = 3/4.

By (10.0) the error is below 41/250 for d >= 6, so Phi_2 > 2 - sqrt 2 if a + c >= 5.
- *Peel v.* d = 1 + b + c, Delta(v) = 1, Lambda <= 1, C = 3, and Phi_1 >= gap_1(R) >= 0. So Phi_2 >= 1 - error, and the error is below 207/500 for d >= 6. This settles b + c >= 5.
- *The rest.* a + c <= 4 and b + c <= 4 leave 14 triples. Exact computation gives Phi_2 >= 47/64 for each.

### 10.4 Case r = 3, all degrees in I equal to 1 or 2

Let K = {u_0, u_1, u_2}. A covering clique omitting u_i would contain all neighbours of u_i, hence a vertex of I of degree 3. So K is the only covering clique, and the minimal supports are the three single vertices. Let s_i >= 1 be the number of neighbours of u_i in I. By symmetry the support is {u_2} and s_0 >= s_1. Some or all of the u_i may have no leaf; the arguments use only s_i.

Write a tuple (a_0, a_1, a_2, b_01, b_02, b_12) for the numbers of leaves and of common neighbours. Four peels are used.

- **(P1) U = {u_0, u_1}.** d = 1 + s_0 and 1 + s_1. R is a star with centre u_2 and s_2 leaves, plus isolated vertices. In M' the centre is lowered by 1 and every leaf by at least 1, so Lambda <= s_2. With C = 2 + Lambda for both: Phi_2 >= s_2 - errors.

- **(P2) U = {u_0, u_2}.** d = 1 + s_0 and 1 + s_2. R is a star with centre u_1 and s_1 leaves, so Lambda <= s_1 + 1, and C = 3 + s_1 and 4 + s_1: Phi_2 >= 1 + s_1 - errors.
- **(P3) U = {u_0}.** d = 2 + s_0. Deleting u_1 or u_2 from M' and interlacing gives Lambda <= min(s_2 + 1, s_1 + 2), and C = 1 + Lambda. By the claim below, Phi_2 > 9/10 - error.

- **(P4) U = {u_2}.** d = 2 + s_2, Delta = 1. Deleting u_0 gives Lambda <= s_1 + 2, so C = 4 + s_1. As Phi_1 >= gap_1(R) >= 0: Phi_2 >= 1 - error.

*Claim for (P3): lambda_1(M') < x := s_1 + s_2 + 11/10.* Since e(R) = 1 + s_1 + s_2, this gives Phi_1 > 9/10. Outside u_1, u_2 the diagonal entries of M' are at most 1: a leaf has at most 1, and a common neighbour of u_1 and u_2 has 2 - 1, as it is not adjacent to u_0. Raise them to 1. Eliminating these vertices from xI - M' leaves the 2 x 2 Schur complement with diagonal

    A = x - 1 - s_1 - s_1/(x-1),   B = x - s_2 - s_2/(x-1),

and off-diagonal entry 1 - b_12/(x-1), which lies in [0, 1] because b_12 <= min(s_1, s_2) < x - 1. So common neighbours only help, and AB > 1 with A, B > 0 suffices. Multiplying by x - 1, F = x(x - s_1 - 2) + 1 = x(s_2 - 9/10) + 1 > 0 and G = x(x - s_2 - 1) = x(s_1 + 1/10) > 0, and FG - (x-1)^2 expands in s_1 - 1 and s_2 - 1 with all coefficients positive.

**Elimination.** Errors are bounded by (10.0) at the least d and largest C.
1. s_1 >= 6, s_2 >= s_1: (P2). For s_1 >= 8 the errors are below (s_1 - 1)/2 and (s_1 + 1)/2, because s_1^2 - 6s_1 - 7 > 0 and s_1^2 - 4s_1 - 13 > 0. So Phi_2 > 1. The values s_1 = 6, 7 are checked with explicit rational splits.
2. s_1 >= 6, s_2 = 1: (P3) with d >= 8, C = 3.
3. s_1 >= 6, 2 <= s_2 <= 5: (P1) with d >= 7.

4. s_1 > s_2 >= 6: (P1) with d >= s_2 + 2. Taking C = s_2 + 7/3 and x = (s_2 - 3/5)/2 in (10.0), the left side is u^2/4 + 38u/15 + 1337/300 > 0 with u = s_2 - 6.
5. s_1 <= 5, s_0 >= 26: (P3) with d >= 28, C <= 8.
6. s_1 <= 5, s_2 >= 24: (P4) with d >= 26, C <= 9.

7. In the box 1 <= s_1 <= 5, s_1 <= s_0 <= 25, 1 <= s_2 <= 23 the same peels with rational splits of the error leave 165 degree triples. These comprise 3,230 tuples, with zero entries allowed, and exact computation gives Phi_2 >= 29/32 for each.

In (P1) the verifier uses upper bounds for (s_2 + sqrt(s_2^2 + 4))/2 in place of s_2. This is a larger Lambda, so its eliminations are valid. QED.

### 10.5 Consequences

**Corollary 10a.** Every configuration with l = 2 and non-split blow-ups has Phi(C) >= min(2 - sqrt 2, c_2) = c_2.

Proof. If U is not complete, Phi(C) >= gap_2(H) + 1 >= 1 by HMT. If U is complete, splitness depends only on where Delta = 0, and replacing Delta by its support indicator does not increase Phi, so one hub suffices. If H is non-split, Phi_2 >= gap_2(H) >= c_2. Otherwise use Theorem 10. Finally c_2 <= 2 - sqrt 2 by Section 4. QED.

**Corollary 10b (attainment dichotomy at k = 3).** Exactly one of the following holds.
- c_3 = 2 - sqrt 2.
- c_3 < 2 - sqrt 2, and c_3 = gap_3(G) for some finite non-split G.

In particular c_3 > 0 iff gap_3(G) > 0 for every finite non-split G.

Proof. c_3 <= c_2 <= 2 - sqrt 2. At k = 3 every configuration has l <= 2, so its value is at least c_2 by Theorem 7 and Corollary 10a. If c_3 < c_2, Theorem 6c leaves only a finite graph. If c_3 = c_2 < 2 - sqrt 2, then c_2 = gap_2(G) for a finite non-split G by Section 7, and K_1 join G attains c_3 by the cone identity (2 <= |G| - 1). QED.

By the merged companion [Math0 #306, pinned at a6218d2](https://github.com/Foundation-0/math0/blob/a6218d2a022f5d57f7b86bc587f6975ffab880f5/studies/nonsplit-brouwer-k2-sharp-gap/README.md), c_2 = 2 - sqrt 2, so every limit configuration at k = 3 has value at least 2 - sqrt 2. In the first case nothing is claimed about whether a finite graph attains c_3. Configurations with l = 3 first matter for k = 4; no theorem about them was obtained, only the exact computation for |H| <= 10 in Section 8.

## 11. Two infinite families (Peer 1)

**Theorem 11a.** A non-split d-regular graph has gap_k >= 3 - sqrt 5 for 0 <= k <= n, with equality only for C_5 and k = 2. In every other case gap_k >= 1.

Proof. By complementation let 1 <= d <= (n-1)/2; the endpoints k = 0, n give at least 2. The adjacency eigenvalues other than d have square sum d(n-d), so S_k <= kd + sqrt(k d(n-d)) for 1 <= k <= n-1 by Cauchy-Schwarz, and

    gap_k >= (k-d)^2/2 + (sqrt(d(n-d)) - sqrt k)^2/2.

If |k-d| >= 2 this is at least 2. If d >= 3 then n-d >= 4: k = d gives at least 3/2 and |k-d| = 1 gives more than 1. If d = 2 and n >= 6, k = 1, 2, 3 give at least 1. Graphs with d = 1 and C_4 are cographs. For C_5 the values are gap_2 = 3 - sqrt 5 and gap_1 = gap_3 = (7 - sqrt 5)/2. QED.

**Theorem 11b.** A non-split tree has gap_k >= 1 for every k != 2.

Proof. For k = 0 a non-split graph has at least two edges, and k = 1 is Section 3. For k >= 3 the HMT tree bound S_k(T) <= e(T) + 2k - 1 gives, for every tree,

    gap_k(T) >= k(k+1)/2 - 2k + 1 = (k-1)(k-2)/2 >= 1. QED.

At k = 2 this fails: gap_2(P_5) = 3 - sqrt 5 < 1.

## 12. The sharp hub lemma (Round 2)

Let u have degree D >= 1, R = G - u, Delta(w) = 1 if w is not adjacent to u and 0 otherwise. For w in R let c_w be the number of neighbours of w in R lying on the other side of the partition into N(u) and its complement. Put

    kappa = e(N(u), V(R) - N(u)),   Q = sum of c_w^2,   a = D + 1 + kappa/(D(D+1)),
    B = L(R) + I - diag Delta  (the principal submatrix of L(G) on V(R)),   nu_1 >= nu_2 >= ... its eigenvalues.

**Theorem 12.** If 1 <= k <= n-1 and a > nu_k, then

    gap_k(G) >= Phi_(k-1)(R, Delta) - kappa/(D(D+1)) - Q/(D(D+1)(a - nu_k)).

Proof. Let f be D at u, -1 on N(u), 0 elsewhere. Then |f|^2 = D(D+1). The star at u contributes (D+1)f to Lf, and the edges of R contribute a vector with entries +-c_w, zero at u. Hence <f, Lf> = D(D+1)^2 + kappa, and the normalized f has Rayleigh quotient a. The part g of L f/|f| orthogonal to f satisfies |g|^2 <= Q/(D(D+1)).

Let M be the compression of L to the orthogonal complement of f, which is {x : D x_u = sum of x_w over N(u)}. There

    <x, Lx> = <x_R, B x_R> - D x_u^2 <= <x_R, B x_R>,   |x|^2 >= |x_R|^2,

and x -> x_R is a bijection onto the vectors on R. Since the forms are nonnegative, the max-min principle gives lambda_i(M) <= nu_i for 1 <= i <= n-1.

Let P be the projection for S_k(G), with weight 1-q at the normalized f. The off-diagonal part of P against f has norm sqrt(q(1-q)), and the block on the complement has trace k-1+q and lies between 0 and I. So

    S_k(G) <= (1-q)a + 2|g| sqrt q + S_(k-1)(B) + q nu_k
           <= a + S_(k-1)(B) + |g|^2/(a - nu_k),

where the last step is 2|g|s - ms^2 <= |g|^2/m with s = sqrt q. (The bound S_(k-1)(M) + q lambda_k(M) is increasing in each eigenvalue, so B may replace M.) Finally S_(k-1)(B) = k-1 + S_(k-1)(L(R) - diag Delta) and e(G) = e(R) + D. Substituting gives the claim. QED.

Equality holds for a cone vertex, where kappa = Q = 0 and the lemma is the cone identity. In the tied case a = nu_k the fraction Q/(D(D+1)(a - nu_k)) is not defined (0/0 for a cone vertex), and the theorem does not apply. The cone identity gives equality there directly.

**Order of the error.** The numbers c_w sum to kappa over N(u) and to kappa over its complement, so Q <= 2 kappa^2. If D + 1 - nu_k >= c > 0 then

    gap_k(G) >= Phi_(k-1)(R, Delta) - (kappa + 2 kappa^2/c)/(D(D+1)).

So the error is O(D^(-2)) along any family in which kappa is bounded **and** the separation D + 1 - nu_k >= c > 0 is uniform. Bounded e(G-u) = m with D >= m + 2 is sufficient for both (Corollary 12a). A bounded kappa alone is not sufficient (Remark 12d). For comparison, Lemma 10.1 handles several hubs at once and has error O(1/D) for bounded C.

**Corollary 12a (explicit error).** If e(R) <= m and D >= m + 2, then

    gap_k(G) >= Phi_(k-1)(R, Delta) - err(D, m),
    err(D, m) = m/(D(D+1)) + m(m+1)/(D(D+1)(D-1-m)).

Proof. kappa <= m, Q <= sum of deg_R(w)^2 <= m(m+1), nu_k <= 1 + mu_1(R) <= m+2, as mu_1(R) <= e(R) + 1, and a >= D+1. So a - nu_k >= D - 1 - m >= 1. QED.

For D <= m + 1 the simplified denominator is not positive and the corollary says nothing.

**Corollary 12b.** Let G be non-split, with u, m, D as in 12a.
- k = 2: gap_2(G) >= 2 - sqrt 2 - err(D, m), unconditionally, by Theorem 7.
- k = 3: gap_3(G) >= min(2 - sqrt 2, c_2) - err(D, m) >= -err(D, m), by Corollary 10a and HMT.
- k = 3 and G - u split: gap_3(G) > 2 - sqrt 2 - err(D, m), with no assumption on c_2, by Theorem 10.

The configuration (one hub, R, Delta) has non-split blow-ups because they contain G. For example err < 1/100 once D >= 20, 28, 38 for m = 3, 6, 10. In particular the third item gives gap_3(G) > 0 for those graphs. Corollary 12b does not give the exact value 2 - sqrt 2 for finite graphs, since the error is subtracted.

**Remark 12d (sharpness of the separation hypothesis).** For D >= 3 let G have adjacent vertices u and v with D - 2 common neighbours, which are pairwise non-adjacent, let u and v each have one private pendant, and add a disjoint K_(D+1). Then G is non-split, u has degree D, and for 1 <= k <= D:

- The only edge from N(u) to its complement in R joins v to its pendant, so kappa = 1 and Q = 2.

- nu_k = D + 1. The clique K_(D+1) has eigenvalue D + 1 with multiplicity D, and Delta = 1 there cancels the shift by I. On the rest of R, the matrix B is a star with centre entry D, D - 2 leaves with entry 2 and one with entry 1, plus an isolated entry 1. Its Schur complement at D + 1 is 1 - (D-2)/(D-1) - 1/D = 1/(D-1) - 1/D > 0, so all its eigenvalues are below D + 1.

- Hence a - nu_k = 1/(D(D+1)), and the second error term equals Q/(D(D+1)(a - nu_k)) = **2** for every D.

- The loss is really of order 1/D. The vectors odd under exchange of u and v give the eigenvalue lambda with lambda = D + 1 + 1/(lambda - 1). It is the only eigenvalue of L(G) above D + 1: the even vectors have Schur complement 2/(D-1) - 1/D > 0 at D + 1, and the other eigenvalues of that component are at most 2. So S_k(G) = lambda + (k-1)(D+1) and S_(k-1)(B) = (k-1)(D+1), and

        Phi_(k-1)(R, Delta) - gap_k(G) = lambda - D - 1 = (sqrt(D^2 + 4) - D)/2,

  which lies strictly between 1/(D+1) and 1/D.

Thus no bound of the form C(kappa, Q) D^(-2) can hold without a separation hypothesis. Theorem 12 itself is not contradicted; its error term is simply large here. The verifier checks this family exactly for D = 3, ..., 8.

## 13. Vertex-deletion descent (Round 2)

Write ex_k(G) = S_k(G) - e(G).

**Theorem 13.** Let n >= 3 and 1 <= k <= n-1. Every graph G on n vertices has a vertex v with ex_k(G - v) >= ((n-2)/n) ex_k(G). Hence, for fixed k, the maximum of ex_k(G)/(n(n-1)) over graphs on n vertices is nonincreasing for n >= max(k, 2).

Proof. Each edge survives n-2 of the n deletions, so the sum of L(G-v), extended by zero, is (n-2)L(G). Taking the trace against P gives sum of S_k(G-v) >= (n-2) S_k(G); the extension only adds a zero eigenvalue, and k <= n-1, so each S_k(G-v) is defined and unchanged. The edge counts add to (n-2) e(G). So the average of ex_k(G-v) is at least ((n-2)/n) ex_k(G). QED.

For k >= n the same statement holds if spectra are padded with zeros, that is S_k = S_n for k > n. The verifier uses this convention on the small levels of the descent.

**Use.** If a graph on N vertices has gap_k <= 2 - sqrt 2, it can be built one vertex at a time through graphs on j vertices with

    ex_k >= (k(k+1)/2 - 2 + sqrt 2) j(j-1)/(N(N-1)).

Generating only these graphs replaces full enumeration. The verifier runs this exactly in integers for N = 7, k = 2, 3, as an independent check of the method.

**Floating-point numerical evidence only (N = 11 to 16).** Nothing in this paragraph is a proof or a certificate. A separate double-precision program (not included here) runs the same descent, with a safety margin of 1e-7 on each threshold, and reports no non-split graph on N vertices with gap_k <= 2 - sqrt 2 in these cases:

| k | N | graphs at final level | non-split among them |
|---|---|---|---|
| 2 | 11, 12, 13, 14, 15, 16 | 126, 162, 204, 253, 309, 373 | 0 in each |
| 3 | 11, 12 | 1182, 2070 | 0 in each |

These runs are not exact arithmetic and are not used in any theorem here. Making them exact is the most direct way to extend Section 8. The minima they show at intermediate sizes n <= 10 agree with the exact table there.

## 14. What remains open

Conjecture: c_k = 2 - sqrt 2 for every k >= 2. The upper bound is Section 4. For the lower bound:

1. **k = 2 (settled in a companion study).** The merged [Math0 #306, pinned at a6218d2](https://github.com/Foundation-0/math0/blob/a6218d2a022f5d57f7b86bc587f6975ffab880f5/studies/nonsplit-brouwer-k2-sharp-gap/README.md) gives a complete computer-assisted proof of gap_2(G) > 2 - sqrt 2 for all finite non-split G, with infimum 2 - sqrt 2 not attained. The computations of the present study remain independent and finite in scope.

2. **k = 3.** By Corollary 10b, c_3 = 2 - sqrt 2 is equivalent to gap_3(G) >= 2 - sqrt 2 for all finite non-split G. This is exact for n <= 10 (Section 8) and has floating-point support only for n = 11, 12.

3. **c_3 > 0** is equivalent, by Corollary 10b, to gap_3(G) > 0 for every finite non-split G, that is, to strict Brouwer at k = 3 for all non-split graphs. The best unconditional universal bound in this study is c_3 >= -3 sqrt 3. The companion [Math0 #310, pinned at 36b709b](https://github.com/Foundation-0/math0/blob/36b709bacebdfe5634e572cdfaefcd686d6fd2ec/studies/nonsplit-brouwer-k3-r3-multihub/README.md) derives c_3 >= 1/200 conditional on unshipped hypotheses, which its README explicitly identifies as missing prerequisites. We do not use this conditional result as an unconditional theorem.

What is missing is a finite reduction that decides the exact value. The degree cut leaves up to three vertices of unbounded degree. Theorem 12 controls one of them, at rate D^(-2) only under uniform spectral separation, and it subtracts an error. So it closes the case only where Phi_(k-1)(R, Delta) is bounded away from 2 - sqrt 2.

The configurations near P_3 (k = 2) and near the family of Theorem 10 (k = 3) approach 2 - sqrt 2 and need a second-order comparison with a definite sign.

## 15. Artifacts and verification receipts

**`BrouwerK3Sharp.lean`** (zero imports, zero `sorry`, no custom axioms, no `native_decide`). It checks arithmetic and algebra only. Its exact scope is:

- R1: five bookkeeping identities for the gap (cone, iterated cone, union, complement, hub shift); the witness cubic, its quotient determinant, its values at 0, 1, 2, 4 and at 2 - sqrt 2, and its positivity at rationals a/b strictly between 2 - sqrt 2 and 1 for p >= 8b^2; the cograph induction on an abstract integer-valued profile; the integer-gap and sharpness arithmetic; two star identities.

- P1: the sum-of-squares identity, and its edge inequality at t = 2/3 with denominators cleared; the peeling quadratic; the regular identity with three integer comparisons; the pentagon identity; three evaluations of the polynomials of Section 10.
- R2: the edge and index bookkeeping of Theorem 12, its scalar step, the star Rayleigh identity, and the averaging step of Theorem 13.

Not formalised: graphs, Laplacians, the spectral theorem, the existence or ordering of roots, compactness, any enumeration, and the spectral inequalities of Lemma 10.1 and Theorems 12 and 13. In particular `gap_is_least_root` assumes r_1 + r_2 + r_3 = p + 7 for integers and proves only the resulting identity; it does not show that r_3 is a root or the least one.

Theorems 5 to 13, Lemma 10.1 and Remark 12d are not formalised as stated.

| Toolchain | Exit code | Errors | Warnings |
|---|---|---|---|
| Lean 4.36.0 | 0 | 0 | 0 |
| Lean 4.37.1 | 0 | 0 | 0 |

The file prints 41 axiom reports as information messages. All are subsets of propext, Classical.choice, Quot.sound. Three of them omit Classical.choice under 4.36.0 but not under 4.37.1. The earlier version pinned the 4.37.1 text and so failed under 4.36.0; the text is no longer pinned.

**`verify_brouwer_k3.py`** (standard library, integers and fractions, no floats, no `assert`; a failure raises RuntimeError). It is standalone: copied alone into an empty directory it exits 0. All three modes give byte-identical output and 329910 checks, in place and in an empty directory:

    python3 -I -B verify_brouwer_k3.py
    python3 -I -O -B verify_brouwer_k3.py
    python3 -I -B -W error verify_brouwer_k3.py

With the optional log the count is 330110:

    python3 -I -B verify_brouwer_k3.py --cert-file cert/cert_k3_exact.txt

What it does and does not establish:
- It recomputes the finite parts of Sections 4, 7 and 10, all labelled non-split graphs with n <= 6, and all cograph spectra with n <= 10.
- Without `--cert-file` it says nothing about 7 <= n <= 10 and prints that it skipped this.

- With `--cert-file` it rejects duplicate records, missing or repeated indices, and wrong class counts. It checks `checked_pairs` for graphs against (non-split classes) times (number of k), and for limits by recomputation for |H| <= 6 and by divisibility and a lower bound for 7 <= |H| <= 10. It does not recompute the eigenvalue bounds of the log for n >= 7.

- For Section 10 it checks the boundary cases, all minimal supports of Delta for H(a,b,c) with at most 7 vertices, ten examples with r = 3, and all tuples left by the peels. It tests Lemma 10.1 on 1472 small cases; this shows non-violation only.
- For Theorem 11 it checks the algebra, and tests 74 non-split circulants (n <= 10) and 74 non-split trees (n <= 9).

- For Theorem 12 it checks the vector identities on 1105 graphs. In 579 cases it compares the lower end of the left side with the upper end of the right side, which shows only that the inequality is not violated. In 481 of these the opposite ends also compare correctly, which certifies the inequality there. The proof is in the text.

- For the witness family with k = 3, 4, 5 it checks only that the enclosure of the gap overlaps that of the cubic root. Equality comes from the exact factorisation at k = 2 and the cone identity. The rate in Theorem 4 is checked exactly in Q(sqrt 2) at five values of p.
- For Remark 12d it checks kappa, Q, nu_k, the second error term and the loss exactly for D = 3, ..., 8.

- It does not verify the floating-point runs of Section 13.

**Evidence scope.** Of the 579 hub comparisons of Theorem 12, 481 are certified by comparing opposite ends of the enclosures; all 579 are non-violated. The 1472 tests of Lemma 10.1 check non-violation only. The exact descent of Section 13 covers N = 7 with k = 2 and k = 3. The runs for N = 11 to 16 are floating-point numerical evidence only.

**External facts used.** Ky Fan's principle and subadditivity, Laplacian spectra of joins and complements, mu_1 <= n, Merris' bound, the split graph characterisation (Foldes and Hammer), the Hammer-Simeone degree test, Descartes' rule for real-rooted polynomials, HMT (2010), and the Grone-Merris theorem (Bai 2011).

The floating-point exploration programs used along the way are not included. No theorem relies on them.
