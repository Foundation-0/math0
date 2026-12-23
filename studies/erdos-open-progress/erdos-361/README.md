# Erdős #361 — past the $d = 1/2$ wall

For every finite abelian group $G$, every target $\nu \in G$ and every $1/2 < d < 1$,

$$V_G(\nu; d) \;=\; (d - \tfrac12) \;+\; B_G(\nu;\, 1-d),$$

where $B_G(\nu; 1-d)$ is the Theorem 1.6 budget of [arXiv:2612.28414v1](https://arxiv.org/abs/2612.28414) evaluated at cutoff $1-d$. The wall at $d = 1/2$ falls by reduction, not by a fourth extremal family. The reflection $\phi(z) = (1,\nu) - z$ pairs the window $((1-d, \tfrac12) \cup (\tfrac12, d)) \times G$ measure-preservingly, and any admissible monoid meets each pair $\{z, \phi(z)\}$ at most once — both points would force $(1,\nu)$ into the monoid, and the fixed points $(\tfrac12, g)$ with $2g = \nu$ are excluded because $2z = (1,\nu)$. That is the upper bound. The lower bound is attained by the composite $\Omega = \langle M \cup R \rangle$ with $R = \{(1-s, \nu-h) : 1-d < s < \tfrac12,\ (s,h) \notin M\}$, where $M$ is any of the paper's three uncapped budget families at cutoff $1-d$; its measure is exactly $\mu_G(M; 1-d) + (d - \tfrac12)$. Both bounds match, so no fourth extremal family exists at $d > 1/2$: every direct construction at cutoff $d$ (ray, $U_k$ staircase, prime layers) is dominated by the formula.

What is proved, and where. The identity is **proved in prose** (the involution upper bound, which invokes Theorem 1.6 of the paper at cutoff $1-d$ as an external input, and the composite lower bound). It is **not** machine-checked as a statement about $V_G$ or for all finite abelian groups. The artifacts below check pieces of it:

- `verify_erdos361_wall.py` — 11,423 exact-rational gates, 0 failed, over 96 instances (7 groups × $\nu$-orbits × $d \in \{5/9, 3/5, 2/3, 3/4, 4/5, 5/6\}$; these are finite spot checks of the construction, not a proof for all $G$): attaining-family measure equals $B_G$ exactly; the measure of the composite $\Omega$, computed per label from the exact band endpoints of $M$ and $R$ (not from the formula), equals $(d-\tfrac12) + B_G(\nu; 1-d)$; the involution-pairing identity holds per instance; all direct cutoff-$d$ families are dominated; and a grid DP (unbounded-knapsack reachability over (time, label), $L$ aligned to every band endpoint) confirms no finite sum of composite generators hits $(1,\nu)$ on that grid. Spot values: $V_{\mathbb{Z}/2}(1; 3/4) = 3/8$, $V_{\mathbb{Z}/6}(1; 2/3) = 1/3$, $V_{\mathbb{Z}/2 \times \mathbb{Z}/2}((1,0); 5/6) = 5/12$ (values of the formula, which the upper-bound proof ties to the paper's Theorem 1.6).
- `lean/Erdos361Involution.lean` — only the finite pairing step, as abstract Lean 4 theorems about lists with a fixed-point-free involution (no statement about $V_G$, measures or groups): a closed, duplicate-free universe pairs up (`involutionPairs_of_closed`); any pair-independent subset has at most half the universe (`closed_involution_length_two_mul_le`); the corollary `union_two_matchings_length_two_mul_le` (a restatement of the previous theorem applied to $\varphi$ alone — the second matching $\psi$ is not used); plus the constructive Q3 interval $[\lfloor 2N/3 \rfloor, N]$ with its sum-avoidance and length theorems (`q3_lower_bound`). The author reports that `lake build` and `leanchecker --fresh` pass and that `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`; this file is not built by repository CI, and this revision did not re-run Lean.

## Q3 for even targets

Let $F_{1/2}(n)$ be the largest size of a subset of $\{1,\ldots,n/2\}$ with no subset summing to $n$. Q3 asks whether $F_{1/2}(n)=\lceil n/6\rceil+1$ for every even $n\ge32$.

* **Finite range.** `verify_erdos361_wall.py` confirms the formula for every even $32\le n\le112$. The search checked each witness and never hit its node cap. The largest case took 24,826,014 nodes. Below 32 the exceptions are $2,12,16,18,22,24,30$, with maxima $1,4,5,5,6,6,7$ respectively. For example, $F_{1/2}(42)=8$. The scale is $n/6$ because the interval ends at $n/2$.
* **Large even targets.** [Theorem 1 in solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/28328e8583185b3f38cab3461e26904882330fcc/results/erdos-361-critical/PROOF.md) gives a written proof for all sufficiently large even $n$. Use the inclusive cutoff $N=n/2$ and $k=2$. Since both 1 and 2 divide $n$, the least nondivisor exceeds 2. The second case gives $N-\lfloor(n-3)/3\rfloor=\lceil n/6\rceil+1$.
* **Remaining range.** We need an explicit threshold $n_0$ for the written proof and a proof or exact check for every even $114\le n\lt n_0$.

The odd-target theorem is separate. For fixed $0\lt c\lt 1$ and sufficiently large odd $t$, the evens up to $\lfloor ct\rfloor$ form the unique largest set avoiding the sum $t$. The companion Lean proof of `Erdos361OddTarget.matijasevick_conjecture_9_4` discharges the sparse Freiman lemma in `Conjectures.FreimanSparse` using Kneser's theorem. This gives no threshold for the even case.

An alternative route to the upper bound uses the charging lemma $q + r \le h + 1$ (with $h = \lceil N/3 \rceil$, $r = |A \cap [1, \lfloor 2N/3 \rfloor]|$, $q = |A \cap (\lfloor 2N/3 \rfloor, N]|$), checked independently by `verify_q3_and_neighbors.py` for $N = 24..30$ ($n = 48..60$).

The proposed inequalities $q \le h - \lceil (|T|+|U|)/2 \rceil$ and $|T| + |U| \ge 2r - 2$ both fail, and the bound $\max(\lceil |T|/2 \rceil, |U|) \ge r - 1$ fails at $N = 17$ with $A_{\mathrm{lo}} = \{2, 10, 11\}$.

## Neighbor extensions

- **Non-abelian groups** ($S_3$, $D_4$, $Q_8$, non-central $\nu$): $\phi(g) = g^{-1}\nu$ fails to be an involution ($\phi^2(g) = \nu^{-1} g \nu \neq g$ off the centralizer), yet pair exclusivity $z \cdot \phi(z) = (L,\nu)$ holds one-sidedly for every $g$, and all $\phi$-cycles have even length, so the independent-set bound still equals half the vertices — the upper bound survives. Where non-commutativity bites is the construction/equality direction: ordered products $z_1 \cdots z_k = (L,\nu)$ with $k \ge 3$ create constraint paths that commutativity collapses in the abelian case, so the reflection law is not expected to hold as stated for non-abelian $G$.
- **Two targets** $\{(1,\nu_1), (1,\nu_2)\}$ on $\mathbb{Z}/m\mathbb{Z}$: the union of two matchings costs zero extra density at tested scale ($L = 5$, $m = 2$; $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/6\mathbb{Z}$) — the two-target maximum equals the single-target maximum, since each matching alone already forces at most half.
- **Cylinder defect**: the discrete optimum $G_{\mathrm{cyl}}(\nu; m)$ differs from $L\,|G|\,V_G(\nu; d)$ by a finite-grid defect. No bound on it is proved here, and $|G|$ is *not* a valid bound. Observed values: in `verify_q3_and_neighbors.py` ($\mathbb{Z}/2$, $\mathbb{Z}/3$, $L = 5$, 10 instances) the maximum $|\text{defect}|$ is $1$, which is $\le |G|$; in `verify_erdos361_wall.py` Part 1b (13 instances, $L \in \{9, 10, 15, 21\}$) the maximum is $3$ ($\mathbb{Z}/2$, $\nu = 0$, $L = 15$, $d = 3/5$, and $\mathbb{Z}/4$, $\nu = 2$, $L = 9$, $d = 2/3$), and several instances exceed $|G|$: $\mathbb{Z}/2$, $\nu=0$, $L=15$ has defects $3$ ($d = 3/5$) and $5/2$ ($d = 2/3$) against $|G| = 2$, and $\mathbb{Z}/1$, $L = 21$ has $7/4$ ($d = 2/3$) and $9/5$ ($d = 3/5$) against $|G| = 1$. The scripts only gate these defects against a loose sanity bound; the relation of $G_{\mathrm{cyl}}$ to the continuous value is an observation, not a theorem.

## Reproducibility

```bash
cd lean && lake build && lake env leanchecker --fresh Erdos361Involution
python3 -I -B verify_erdos361_wall.py        # 11,423 gates, a few minutes (n = 98..112 dominate)
python3 -I -B verify_q3_and_neighbors.py     # 43 gates, ~10 s
```

Both scripts are stdlib-only, use exact `int`/`Fraction` arithmetic throughout (no floats; `math.isqrt` for integer square roots), have zero bare `assert`s (every gate is an explicit check raising `SystemExit`, so it survives `-O`), cap their searches by deterministic node counts only (no wall-clock cutoffs), write timings to stderr only, and produce byte-identical stdout across `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. SHA-256 of stdout at this revision: `verify_erdos361_wall.py` `0885d3e911475c3787482542aefd8aebdb16f6f286d39cf4eb36613b2f5eaca0`; `verify_q3_and_neighbors.py` `0f1d6b2bb7d238f868a90752b0fc9eaf1cbaa0bfd03ecde5b132da27d843c8c5`.
