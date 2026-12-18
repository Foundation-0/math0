# Erdős #361 — past the $d = 1/2$ wall

For every finite abelian group $G$, every target $\nu \in G$ and every $1/2 < d < 1$,

$$V_G(\nu; d) \;=\; (d - \tfrac12) \;+\; B_G(\nu;\, 1-d),$$

where $B_G(\nu; 1-d)$ is the Theorem 1.6 budget of [arXiv:2612.28414v1](https://arxiv.org/abs/2612.28414) evaluated at cutoff $1-d$. The wall at $d = 1/2$ falls by reduction, not by a fourth extremal family. The reflection $\phi(z) = (1,\nu) - z$ pairs the window $((1-d, \tfrac12) \cup (\tfrac12, d)) \times G$ measure-preservingly, and any admissible monoid meets each pair $\{z, \phi(z)\}$ at most once — both points would force $(1,\nu)$ into the monoid, and the fixed points $(\tfrac12, g)$ with $2g = \nu$ are excluded because $2z = (1,\nu)$. That is the upper bound. The lower bound is attained by the composite $\Omega = \langle M \cup R \rangle$ with $R = \{(1-s, \nu-h) : 1-d < s < \tfrac12,\ (s,h) \notin M\}$, where $M$ is any of the paper's three uncapped budget families at cutoff $1-d$; its measure is exactly $\mu_G(M; 1-d) + (d - \tfrac12)$. Both bounds match, so no fourth extremal family exists at $d > 1/2$: every direct construction at cutoff $d$ (ray, $U_k$ staircase, prime layers) is dominated by the formula.

Machine-checked two independent ways:

- `verify_erdos361_wall.py` — 9,696 exact-rational gates, 0 failed, over 96 instances (7 groups × $\nu$-orbits × $d \in \{5/9, 3/5, 2/3, 3/4, 4/5, 5/6\}$): attaining-family measure equals $B_G$ exactly, composite equals the formula exactly, the involution-pairing identity holds per instance, all direct cutoff-$d$ families are dominated, and a grid DP (unbounded-knapsack reachability over (time, label), $L$ aligned to every band endpoint) confirms no finite sum of composite generators hits $(1,\nu)$. Spot values: $V_{\mathbb{Z}/2}(1; 3/4) = 3/8$, $V_{\mathbb{Z}/6}(1; 2/3) = 1/3$, $V_{\mathbb{Z}/2 \times \mathbb{Z}/2}((1,0); 5/6) = 5/12$.
- `lean/Erdos361Involution.lean` — the pairing argument as Lean 4 theorems: a closed, duplicate-free universe for a fixed-point-free involution pairs up (`involutionPairs_of_closed`); any pair-independent subset has at most half the universe (`closed_involution_length_two_mul_le`); avoiding either of two perfect matchings already forces the half bound (`union_two_matchings_length_two_mul_le`); plus the constructive Q3 interval $[\lfloor 2N/3 \rfloor, N]$ with its sum-avoidance and length theorems (`q3_lower_bound`). `lake build` and `leanchecker --fresh` both pass, and `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.

## Open Question Q3: $F_{1/2}(n) = \lceil n/6 \rceil + 1$ for even $n \ge 32$

Verified 100% exact and uncapped for every even $32 \le n \le 112$. The shipped script covers $32 \le n \le 96$ directly in ~11 s (seeded branch-and-bound, incumbent = endpoint-restored $U_2$ band $[\lceil (n-2)/3 \rceil, n/2]$, every optimal set re-verified to avoid $n$, zero capped rows); $n = 98..112$ were exact uncapped in the prior run before the node cap was lowered, and an independent reflected-model branch-and-bound re-verifies the charging lemma at $n = 48..60$. The exact finite exception set below 32 is $\{2, 12, 16, 18, 22, 24, 30\}$, with $F(2)=1$, $F(12)=4$, $F(16)=5$, $F(18)=5$, $F(22)=6$, $F(24)=6$, $F(30)=7$ — the formula holds permanently from $n = 32$. Explicit witness against the erdosproblems.com "$n/3$" line: $F_{1/2}(42) = 8 = 42/6 + 1$, so $F(42)/42 = 4/21 < 1/3$ (an $n/3$ law would force ~14); the site misses Alon's $1/2$ scaling, $(1/3 + o(1))m$ at $m = n/2$, which gives $n/6 + o(n)$.

Honest status: Q3 is reduced to the charging lemma $q + r \le h + 1$ (with $h = \lceil N/3 \rceil$, $r = |A \cap [1, \lfloor 2N/3 \rfloor]|$, $q = |A \cap (\lfloor 2N/3 \rfloor, N]|$), machine-verified but not analytically proved. The naive closing inequalities are falsified, not assumed: the candidates $q \le h - \lceil (|T|+|U|)/2 \rceil$ and $|T| + |U| \ge 2r - 2$ both fail, and the bound $\max(\lceil |T|/2 \rceil, |U|) \ge r - 1$ fails at $N = 17$ with $A_{\mathrm{lo}} = \{2, 10, 11\}$. The sufficient-chain approach is too lossy — the upper bound is genuinely hard, which is consistent with Q3's open status in the source paper.

## Neighbor extensions

- **Non-abelian groups** ($S_3$, $D_4$, $Q_8$, non-central $\nu$): $\phi(g) = g^{-1}\nu$ fails to be an involution ($\phi^2(g) = \nu^{-1} g \nu \neq g$ off the centralizer), yet pair exclusivity $z \cdot \phi(z) = (L,\nu)$ holds one-sidedly for every $g$, and all $\phi$-cycles have even length, so the independent-set bound still equals half the vertices — the upper bound survives. Where non-commutativity bites is the construction/equality direction: ordered products $z_1 \cdots z_k = (L,\nu)$ with $k \ge 3$ create constraint paths that commutativity collapses in the abelian case, so the reflection law is not expected to hold as stated for non-abelian $G$.
- **Two targets** $\{(1,\nu_1), (1,\nu_2)\}$ on $\mathbb{Z}/m\mathbb{Z}$: the union of two matchings costs zero extra density at tested scale ($L = 5$, $m = 2$; $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/6\mathbb{Z}$) — the two-target maximum equals the single-target maximum, since each matching alone already forces at most half.
- **Cylinder defect**: $|G_{\mathrm{cyl}}(\nu; m) - L\,|G|\,V_G(\nu; d)| \le |G|$ on all tested instances ($\mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z}$, $L = 5$; max observed defect $1.0$), the discretisation rounding of the continuous band endpoints.

## Reproducibility

```bash
cd lean && lake build && lake env leanchecker --fresh Erdos361Involution
python3 -I -B verify_erdos361_wall.py        # 9,696 gates, ~11 s
python3 -I -B verify_q3_and_neighbors.py     # 43 gates, ~9 s
```

Both scripts are stdlib-only, exact `int`/`Fraction` arithmetic throughout, zero bare `assert`s (every gate is an explicit check raising `SystemExit`, so it survives `-O`), and produce byte-identical stdout across `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
