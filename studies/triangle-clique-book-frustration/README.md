# Exact maximum frustration of arbitrary clique books over a triangle

Every clique book built over a shared triangle,
$$G = K_3 \vee \Bigl(n K_1 \sqcup \bigsqcup_{i=1}^{m} K_{k_i}\Bigr) \qquad (n, m \in \mathbb{N},\; k_1, \dots, k_m \ge 2),$$
has an exact closed-form maximum switching frustration with zero additive slack. Writing $\ell(G, \sigma)$ for the minimum number of negative edges attainable from a signing $\sigma$ under vertex switching, $F(G) = \max_\sigma \ell(G, \sigma)$, and $h(t) = \lfloor (t-1)^2 / 4 \rfloor$, the extremal value is
$$F(G) = \left\lfloor \frac{6 + 3n + \sum_{i=1}^{m} \bigl(4 h(k_i + 3) - 6\bigr)}{4} \right\rfloor.$$

In the two-parameter $K_2$-page specialization ($k_i = 2$), this simplifies to
$$F\bigl(K_3 \vee (n K_1 \sqcup m K_2)\bigr) = \left\lfloor \frac{6 + 3n + 10m}{4} \right\rfloor.$$
Because the all-negative signing on $K_3 \vee m K_2$ ($m \ge 1$) has frustration only $m + 3$, the gap between the all-negative signing and the true maximum frustration grows linearly without bound as $m$ increases, already inside the class of chordal graphs.

## Why the four-state average closes sharply

By global sign-flip symmetry, vertex $0$ of the base triangle $K_3$ can be fixed unswitched, leaving four switching states $s \in S = \mathbb{F}_2^2 = \{A, B, C, D\}$ on the remaining two triangle vertices. Distinct pages share no vertices outside $K_3$, so for any signing $\sigma$ the optimal switching over page vertices splits additively once $s$ is fixed:
$$\ell(G, \sigma) = \min_{s \in S} \Bigl(\mathrm{tri}_\sigma(s) + \sum_{\text{page } i} p_{k_i, \sigma_i}(s)\Bigr).$$

1. **Universal upper bound (`small`, `more`, `step`, `upper`).** Adding a single vertex to a signed clique increases its minimum negative-edge count by at most $\lfloor \text{size}/2 \rfloor$ (`more`). Checking $k = 1$ and $k = 2$ exhaustively (`small`: state sums at most $3$ and $10$) propagates inductively via $h(t + 1) = h(t) + \lfloor (t - 1)/2 \rfloor$ to the per-page state-sum bound
   $$\sum_{s \in S} p_k(f, r, s) \le w(k) = \begin{cases} 3, & k = 1, \\ 4 h(k + 3) - 6, & k \ge 2, \end{cases}$$
   for every page signing $f$. Summing over the base triangle (state sum $6$) and all pages yields $\sum_{s \in S} v(s) \le W$, hence $\min_{s \in S} v(s) \le \lfloor W / 4 \rfloor$.

2. **Matching explicit signing (`lower`, `gain`, `heavy`, `sharp`).** On $K_3$, every bipartition has side sizes either $(3, 0)$ (one state $s = r$, contributing $\binom{3}{2} = 3$ internal edges) or $(2, 1)$ (three states $s \ne r$, contributing $\binom{2}{2} = 1$). Taking an all-negative $K_k$-page ($k \ge 2$) and flipping its edges to $\{1, 2\} \subset K_3$ according to a shift $r \in S$ produces a two-valued lower bound (`gain`):
   $$p_k(Z, r, s) \ge h(k + 3) - \begin{cases} 3, & s = r, \\ 1, & s \ne r, \end{cases}$$
   whose four-state sum equals $4 h(k + 3) - 6 = w(k)$ identically. Grouping thick pages in blocks of four across $(A, B, C, D)$ adds a constant across all four states; handling the $m \bmod 4$ remainder with either the unbalanced (`[3, 1, 1, 1]`) or balanced (`[0, 2, 2, 2]`) base triangle isolates any surplus $W \bmod 4$ on state $A$, and $K_1$-pages (`[0, 1, 1, 1]`) close every residue of $n \bmod 4$ so that $v(s) \ge \lfloor W / 4 \rfloor$ holds for every $s \in S$ (`exactBook`).

Notice why the all-negative signing loses so badly on $K_3 \vee m K_2$: leaving every page unrotated stacks every deficit of $3$ onto the same triangle state, locking the minimum at $m + 3$ instead of balancing the four states to $\lfloor (6 + 10m)/4 \rfloor$.

## Scope and prior art

The Lean 4.36.0 module formalises both extremal directions (`exactBook`) directly in the conditional switching-cost representation (`Book`), matching signed-graph frustration after normalizing vertex $0$ of $K_3$. For prior art on maximum frustration and chordal graphs, see Gadouleau–Zeng ([arXiv:2606.11108](https://arxiv.org/abs/2606.11108)). No prior occurrence of this arbitrary mixed clique-book formula was located; worldwide literature priority remains unconfirmed.

## Verification

- **Lean 4.36.0 (`TriangleCliqueBookFrustration.lean`):** standalone `import Init` proof compiled with `-DwarningAsError=true` and replayed with both `leanchecker -v` and `leanchecker --fresh`. All 14 public theorems (`square`, `bal`, `both`, `more`, `lower`, `small`, `big`, `step`, `upper`, `gain`, `one`, `heavy`, `sharp`, `exactBook`) depend strictly on `[propext, Quot.sound]` (`small` uses `[propext]` and `one` uses zero axioms), with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact integer Python oracle (`verify_triangle_clique_book_frustration.py`):** zero `assert` nodes and zero floating-point literals or calls; byte-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`:
  - exhaustive single-page state-sum maxima verified for $k \in \{1, 2, 3, 4\}$ (`3, 10, 18, 30`),
  - exhaustive cycle-space worst frustration verified directly against the exact formula on small mixed clique books,
  - explicit witness checked against the closed form on $3 \times 24^2 = 1,728$ randomized mixed clique books ($n, m \in [0, 23]$, $k_i \in [2, 9]$),
  - $36$ negative controls confirming that the all-negative signing on $K_3 \vee m K_2$ ($m \in [2, 13]$, 3 seeds) yields $m + 3 < \lfloor (6 + 10m)/4 \rfloor$.

## Reproducing

```bash
lean -DwarningAsError=true -o TriangleCliqueBookFrustration.olean TriangleCliqueBookFrustration.lean
LEAN_PATH=. leanchecker -v TriangleCliqueBookFrustration
LEAN_PATH=. leanchecker --fresh TriangleCliqueBookFrustration
python3 -I -B verify_triangle_clique_book_frustration.py
python3 -I -O -B verify_triangle_clique_book_frustration.py
python3 -I -B -W error verify_triangle_clique_book_frustration.py
sha256sum -c SHA256SUMS
```
