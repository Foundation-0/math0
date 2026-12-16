# Connected swaps reset in n(n+1)/2 − 2 steps, and the pair-LP wall for trifference

Two results that landed in [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) this week are the starting point here. [`results/cerny-two-positions`](https://github.com/1337isnot1337/solved-conjectures/tree/29b87bbb394e/results/cerny-two-positions) proves the Černý bound (n − 1)² for a minimal connected family of transpositions and directed 3-cycles together with one singular letter. [`results/trifference`](https://github.com/1337isnot1337/solved-conjectures/tree/0f77022cb8e5/results/trifference) bounds the weighted fourth moment of a trifferent code with constant 9, and its signed triple sums with constant 5. We found no gap in either proof. What follows asks why each bound lands where it does.

For the swap class the answer is that (n − 1)² is not the right size. A swap letter moves at most one token by one step, whereas the cycle in Černý's automaton moves every token at once and so has to wait a full revolution per merge. Paying only for the distance travelled, the worst case becomes n(n+1)/2 − 2, and on a family of examples that covers the extremal one this is an exact formula for every n. For trifference the fourth-moment constant does move, from 9 towards 10/3, but the rate (3/2)^n cannot move under any argument that sees only distances between pairs of codewords. That second statement is an obstruction rather than a bound, and it explains why the constant is the only thing a sharper row lemma can improve.

## 1. Connected swaps

States are Q = {0, …, n − 1}, letters act on the right, and a word w resets a subset S when |S·w| = 1. Let s_j = (j j+1) for 0 ≤ j ≤ n − 2, and let c be the idempotent with c(0) = 1 and c(x) = x otherwise.

> **Theorem A.** For nonempty S ⊆ Q put Φ(S) = 0 if |S| = 1 and Φ(S) = |S| − 2 + Σ_{x∈S} x otherwise. In the automaton with letters s_0, …, s_{n−2}, c, the shortest word resetting S has length exactly Φ(S). In particular the reset threshold is Φ(Q) = n(n+1)/2 − 2 for every n ≥ 2.

*Proof.* Each letter lowers Φ by at most one. A swap s_j either fixes S or moves one element by ±1. The merge c fixes S unless 0 ∈ S; if 1 ∉ S it moves 0 to 1 and raises Φ, and if 1 ∈ S it deletes 0, which leaves the sum unchanged and lowers |S| by one. So every resetting word has length at least Φ(S). Conversely, from any S with |S| ≥ 2 some letter lowers Φ by exactly one: apply c if 0, 1 ∈ S; otherwise, if the smallest element p₁ is positive, s_{p₁−1} moves it left into an empty cell; otherwise 0 ∈ S and 1 ∉ S, so the second element p₂ ≥ 2 has p₂ − 1 empty and s_{p₂−1} moves it left. Induction on Φ finishes. ∎

From Q the greedy word is c · ∏_{r=1}^{n−2} (s₀ s_r s_{r−1} ⋯ s₁ c), of length 1 + Σ_{r=1}^{n−2} (r + 2). Merges contribute n − 2 and travel contributes Σ x = n(n−1)/2. The quadratic term is half of Černý's because round r costs r + 2 letters, the r + 1 hops of one token plus a merge, rather than a full revolution of n letters. The gap to (n − 1)² is exactly (n − 2)(n − 3)/2.

The same potential works on any connected graph once x is replaced by the distance to the merge source.

> **Theorem B.** Let G be a connected graph on Q, and take as letters the transpositions along its edges together with c: u ↦ w for one edge uw (identity elsewhere). The reset threshold is exactly n − 2 + σ(u), where σ(u) = Σ_x d_G(x, u) is the transmission of u. Hence it is at most n(n+1)/2 − 2, with equality only when G is a path and u is an end.

*Proof.* The lower bound is the argument above with Ψ(S) = |S| − 2 + Σ_{x∈S} d(x, u): a transposition changes the distance sum by at most one, and c either hops u to w (Ψ rises by one) or deletes u, whose distance is zero (Ψ falls by one). For the upper bound take a BFS spanning tree T rooted at u with w a child of u; distances to u are the same in T. Removing uw splits T into T_u ∋ u and T_w ∋ w. Starting from Q the run stays in three kinds of state, and each step lowers Ψ by exactly one. (a) If u, w ∈ S, apply c. (b) If u ∉ S and w ∈ S: when S meets T_u, move its element nearest u one step towards u, into a cell that is empty by minimality; otherwise apply (u w). (c) If u ∈ S, w ∉ S and every other element lies in T_w, move the element nearest w one step towards w, which is also one step towards u. Each move returns to (a), (b) or (c), and Ψ reaches zero after Ψ(Q) steps. Finally σ(u) ≤ 0 + 1 + ⋯ + (n − 1), with equality exactly when every BFS layer from u is a single vertex. ∎

On trees σ(u) is the vertex's share of the Wiener index, so the threshold is a classical graph invariant shifted by n − 2; a star merged from its centre gives the minimum 2n − 3.

**The whole class for n ≤ 7.** Exhaustive search over every S_n-orbit of minimal connected families, with singular letters taken modulo the family's automorphisms, gives the class maximum

| n | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|
| maximum reset threshold | 4 | 8 | 13 | 19 | 26 |
| n(n+1)/2 − 2 | 4 | 8 | 13 | 19 | 26 |
| (n − 1)² | 4 | 9 | 16 | 25 | 36 |
| singular letters searched | all | all | all | rank n − 1 | rank n − 1 |

At n = 7 that is 649,369 labelled families in 210 orbits, every one of which synchronises with every rank-6 letter. The 18 extremal (orbit, letter) pairs lie on four families: the path, and three that replace part of it with 3-cycles. At n = 5 and 6 the maximum is also reached by trees that are not paths and by families with 3-cycles, so the path is the extremal shape only within Theorem B's subclass.

This suggests the conjecture that the class maximum is n(n+1)/2 − 2 for every n. Theorem B proves it for the adjacent-idempotent subclass. Three gaps remain: rank-(n − 1) letters that are not an idempotent along an edge (a non-adjacent merge, or a merge composed with a permutation, such as the letter (0, 1, 3, 2, 4, 2, 6) on the path 6–4–2–0–1–3–5, which is extremal at n = 7); 3-cycle letters with anything but an idempotent merge inside a hyperedge, where Theorem B extends verbatim by reading hyperedges as cliques; and letters of rank n − 2 or less. The natural attack is an amortised potential that charges a non-idempotent letter's extra permutation cost against a matching saving in transmission. We have not found one. In an exploratory search not included here, allowing a 4-cycle already breaks the constant, with 14 > 13 at n = 5, which suggests that the factor one half belongs to letters that move a single token.

**Prior work.** The transpositions along a connected graph generate S_n, so with a letter of rank n − 1 the transition monoid is the full transformation monoid. For that class [Gonze, Gusev, Gerencsér, Jungers and Volkov](https://arxiv.org/abs/1704.04047) prove the upper bound 2n² − 6n + 5 and show that n(n − 1)/2 is attained, and [Zhu (FSTTCS 2024)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol323-fsttcs2024/LIPIcs.FSTTCS.2024.34/LIPIcs.FSTTCS.2024.34.pdf) studies quadratic bounds for transitive permutation groups with letters of rank at least n − 1. [Ananichev, Gusev and Volkov](https://arxiv.org/abs/1302.5793) treat a permutation letter together with a letter fixing all but one state, and the [survey of reset-threshold results](https://arxiv.org/abs/2508.15655) gives the wider picture. A short search did not find Theorem A or Theorem B stated, but it was not exhaustive, and the shape of these statements is the kind that may already be folklore. Corrections are welcome.

## 2. Trifference: what the fourth moment can and cannot move

Write ρ = (1 − t)/(1 + t) for the weight parameter t of the upstream fourth-moment argument.

**The row lemma is sharp at 2ρ.** Upstream bounds the collision term through the box inequality Σ_{y≠x} 2^{−d(x,y)} ≤ 1. Since every distance is at least one, ρ^d = 2^{−d}(2ρ)^d ≤ 2ρ · 2^{−d} for ρ ≤ 1/2, so Σ_{y≠x} ρ^{d(x,y)} ≤ 2ρ. Equality needs all the mass at distance one: two neighbours of x differing from it in the same coordinate, one with each of the other two symbols. Over every trifferent code of length at most 3 the maximum is exactly 2ρ at ρ = 1/2, 1/3, 1/5, 1/7. The row term enters the moment bound as 2(1 + row), so the constant 9 = (1 + √4)² becomes (√(2 + 4ρ) + β_n^{1/2})² with β_n = ((1 + 3t)/(2 + 2t))^n → 0. At t = 1/2 its limit is 10/3, and the upstream 9 is the ρ = 1/2 endpoint (t = 1/3) of the same family. The signed-triple constant goes from 5 to 219/50 for every n.

How much room is left? No constant below 55/18 can hold for every n at t = 1/2, because the full code of length one attains that ratio; it is also the largest ratio on every code checked. So the best constant valid for all n lies in [55/18, 10/3 + o(1)], and since the row term is already tight, whatever remains must come from the other terms.

**The rate cannot move.** The factor (2 + 2t)^n comes from a rank: over F₂ the matrix J − I for q = 3 has Smith form diag(1, 1, 2), rank 2, and its k-fold tensor power has rank 2^k. A matching attains that rank, so a better row lemma, which improves the bound inside one projection, can only rescale. There is a sharper way to say this. Put

M = 1 + (3^n − 1)/(2^n − 1),  A_0 = 1,  A_i = (M − 1) C(n, i) 2^i / (3^n − 1) for i ≥ 1.

Krawtchouk orthogonality, Σ_i C(n, i) 2^i K_k(i) = 3^n [k = 0], makes the k-th Delsarte sum equal to K_k(0)(1 − (M − 1)/(3^n − 1)) ≥ 0, so every Delsarte inequality is slack. The averaged box constraint Σ_{i≥1} A_i 2^{−i} equals (M − 1)(2^n − 1)/(3^n − 1) = 1, so it is tight. This scaled uniform distribution therefore satisfies the Delsarte LP on H(n, 3) together with the box constraint, and no certificate built from those constraints can go below M ~ (3/2)^n. The distribution is what a random code of density 2^{−n} would show to a pair functional, and it knows nothing about triples, while trifference is a condition on triples. An exponential gain needs triple information or an averaging over projections that beats the rank 2^k on average. The two cheap routes to triple information we tried both stop. A sixth moment through a Sidon step needs the B₃ property, which the maximum length-3 code {000, 011, 102, 121, 212, 220} violates. Moving to q ≥ 4, a pairing that detects rainbow triples modulo m lives in a group of order m^q / gcd(q − 1, m), at least 256 at q = 4, by the Smith form diag(1, …, 1, q − 1) of J − I.

Stronger asymptotic bounds for trifferent codes exist. This section concerns the structure of the fourth-moment argument, not the record.

## Scope

| Claim | Status |
|---|---|
| Theorem A, exact distance Φ and reset n(n+1)/2 − 2 for every n | proved above; checked on every subset for n ≤ 14 and by the explicit word for n ≤ 60 |
| Theorem B, reset n − 2 + σ(u) for any connected transposition graph with an idempotent merge along an edge | proved above; checked on every labelled tree for n ≤ 6 and every labelled connected graph for n ≤ 5 |
| Class maximum n(n+1)/2 − 2 | exhaustive for n ≤ 5 (all singular letters) and n = 6, 7 (rank n − 1); proved for the subclass of Theorem B; conjectured in general |
| Novelty of Theorems A and B | not found in a short search; not certified |
| Row lemma Σ ρ^d ≤ 2ρ, constants 9 → 10/3 + o(1) and 5 → 219/50 | sharpening of the upstream constants; rate unchanged |
| Best constant at t = 1/2 in [55/18, 10/3 + o(1)] | lower end from the length-one full code |
| Pair-LP wall at M = 1 + (3^n − 1)/(2^n − 1) for Delsarte plus the averaged box constraint | exact for every n by orthogonality; checked in rationals for n ≤ 16 |
| Krawtchouk orthogonality, Smith form of J − I | classical |

## Replay

Standard library only, tested with CPython 3.12. Run from this directory.

```sh
python3 -I -B verify_cerny_trifference.py   # 15 checks, writes CERT.json, a few minutes
python3 -I -B exhaustive_n7.py              # n = 7 class maximum, about 8 minutes; pass 5 or 6 for seconds
sha256sum -c SHA256SUMS
```

The verifier prints `CHECKS 15/15` and the certificate hash, and rewrites `CERT.json` byte for byte, so `sha256sum -c` still passes afterwards. Its output is identical under `-I -B`, `-I -O -B` and `-I -B -W error`; there are no bare asserts. `exhaustive_n7.py` is kept outside the certificate because of its running time and prints `PASS` when the maximum is 26 and every automaton synchronises.

| File | Contents |
|---|---|
| `verify_cerny_trifference.py` | checks C1–C7 (Theorems A and B, class maxima for n ≤ 6) and A1–A8 (pair-LP wall, orthogonality, row lemma, Smith form, constants, fourth-moment bounds, B₃ witness) |
| `CERT.json` | payload and SHA-256 written by the verifier |
| `exhaustive_n7.py` | the n = 7 rank-6 search behind the last column of the table |
| `SHA256SUMS` | checksums of the files above |
