# Three is the sharp threshold for Taletskii's domination inequality

For every finite simple graph of average degree at most three, the number of 3-dominating sets is at most the number of independent sets. Equality holds exactly for cubic graphs, and the proof extends when the demand varies from vertex to vertex.

## 1. The question and the result

Write $d(v)$ for the degree in $G = (V, E)$ and $i(G)$ for the number of independent vertex sets, including the empty set. Given demands $r : V \to \mathbb{N}$, let $D_r(G)$ count all $D \subseteq V$ such that each $v \notin D$ has at least $r(v)$ neighbors in $D$. Vertices in $D$ carry no condition. For constant demand $k$, write $D_k(G)$.

Taletskii asked whether $2|E| \le k|V|$ implies $D_k(G) \le i(G)$ with equality precisely for $k$-regular graphs ([arXiv:2305.01577, Conjecture 1](https://arxiv.org/pdf/2305.01577#page=14); [Sbornik: Mathematics 214, p. 1628](https://doi.org/10.4213/sm9870e)).

Taletskii proved $k = 1, 2$, and [Jalil's construction](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples/blob/056fd038ff0b2712f703b5aaf914482f72ce6cad/PROOF.md) gives strict failures for every $k \ge 4$. This leaves the positive case $k = 3$.

**Theorem.** Put $t = 11/9$. For $0 \le r(v) \le 3$ at every vertex, with no assumption on the average degree,

$$t^{\sum_v r(v)} D_r(G) \le t^{2|E|} i(G). \tag{1}$$

The inequality is strict if some $d(v) < r(v)$. In particular, if $2|E| \le \sum_v r(v)$, then

$$D_r(G) \le i(G), \qquad D_r(G) = i(G) \iff d(v) = r(v) \text{ for every } v. \tag{2}$$

For positive integers $k$, Taletskii's assertion holds for all graphs if and only if $k \le 3$, and the greatest allowed upper bound on varying demands in (2) is also 3. The constant $t = 11/9$ lies inside the narrow valid window $[(11/5)^{1/4}, (3/2)^{1/2}]$ and is the unique rational with denominator below 49 inside the proof's margin window.

## 2. Local degree allowance

For $X = V \setminus D$, the domination constraint at $v \in X$ is equivalent to

$$d_{G[X]}(v) \le d(v) - r(v).$$

Set $H = \{v : d(v) \ge r(v)\}$ and $L = V \setminus H$, so $X \subseteq H$. Give each $v \in H$ its original allowance $c_v = d(v) - r(v)$. These integers stay fixed when vertices are deleted.

For an induced subgraph $J$, let $F(J)$ count subsets $X \subseteq V(J)$ satisfying $d_{J[X]}(v) \le c_v$ for all $v \in X$, and write $C(J) = \sum_{v \in V(J)} c_v$. With this notation, $D_r(G) = F(G[H])$.

**Weighted counting lemma.** If $c_v \ge 0$ is integral and $d_J(v) \le c_v + 3$ at each vertex, then

$$F(J) \le t^{C(J)} i(J). \tag{3}$$

A neighbor of a deleted vertex keeps its allowance, so the hypothesis $d_J(v) \le c_v + 3$ passes unchanged to every induced subgraph.

## 3. A lower bound for independent sets

For a graph $J$ on $n$ vertices, put $s = \sum_v d_J(v) = 2|E(J)|$. We first show

$$i(J) \ge a^n b^s, \qquad a = \frac{153}{100}, \qquad b = \frac{487}{500}. \tag{4}$$

At $n = 0$ both sides equal 1. Choose a minimum-degree vertex $x$ of degree $d$ and set $R = J - N[x]$, where $N[x]$ is $x$ together with its neighbors. Independent sets omitting or containing $x$ give $i(J) = i(J - x) + i(R)$.

Deleting $x$ reduces $s$ by $2d$, and deleting $N[x]$ reduces $s$ by at least $d(d + 1)$, since each deleted vertex had degree at least $d$ and surviving degrees cannot increase. By induction and $0 < b < 1$, dividing by $a^n b^s$ yields the lower bound

$$\frac{1}{a b^{2d}} + \frac{1}{a^{d+1} b^{d(d+1)}}. \tag{5}$$

This exceeds 1 for all $d \ge 0$. For $d \ge 9$, the first term alone suffices because $a b^{18} < 1$. For $0 \le d \le 8$, the table lists $\lfloor 1000 \cdot (5) \rfloor$ from exact integer arithmetic.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| Floor | 1307 | 1139 | 1053 | 1015 | 1008 | 1022 | 1050 | 1090 | 1141 |

Suppose every allowance is at least 2. Then $C = C(J) \ge 2n$ and $s \le C + 3n$. Since $tb > 1$ and $a b^5 t^2 > 2$, (4) gives

$$t^C i(J) \ge (tb)^C a^n b^{3n} \ge (a b^5 t^2)^n \ge 2^n \ge F(J).$$

This establishes (3) whenever every vertex has allowance at least 2, including $n = 0$.

## 4. Counting at a vertex of small allowance

Proceed by strong induction on $n$. If some vertex $x$ has allowance 0, any counted subset containing $x$ must avoid all its neighbors. With $R = J - N[x]$, we get $F(J) \le F(J - x) + F(R)$. Both weights are at most $t^{C(J)}$, so $i(J) = i(J - x) + i(R)$ closes (3).

Otherwise all allowances are positive and at least one equals 1. Choose $x$ of minimum current degree among vertices of allowance 1. Write $d = d_J(x) \le 4$, $N = N(x)$, and $R = J - N[x]$. Partition $N$ into $U$ (allowance 1) and $B$ (allowance at least 2), with $h = |B|$.

For $u \in N$, let $R_u = R - N(u)$ and set $A = i(J - x)$, $I = i(R)$, and $I_u = i(R_u)$. Then $0 \le I_u \le I$ and

$$i(J) = A + I, \qquad A \ge I + \sum_{u \in N} I_u, \tag{6}$$

counting independent sets in $J - x$ meeting $N$ in zero or one vertex.

A counted subset of $J$ containing $x$ contains at most one neighbor of $x$. With no neighbor, its remainder lies in $R$. With a neighbor $u \in U$, $x$ exhausts $u$'s allowance, forcing the remainder into $R_u$. With $u \in B$, the remainders are bounded by $F(R)$. Hence

$$F(J) \le F(J - x) + (1 + h) F(R) + \sum_{u \in U} F(R_u). \tag{7}$$

Let $W = t^{C(J) - 1}$, $p = t - 1$, and $q = \max\{p, t^{-(d+h)}\}$. Deleting $N$ removes at least $d + h$ units of allowance; if $R_u \ne R$, deleting the extra vertices removes at least one more ($e_u = 1$, else $0$). By induction,

$$\frac{F(J)}{W} \le A + (1 + h) q I + \sum_{u \in U} q t^{-e_u} I_u.$$

Subtracting $A$ from the target $t(A + I)$ and using $pA \ge pI + p \sum_{u \in U} I_u$ from (6), it suffices to verify

$$(1 + h) q I + \sum_{u \in U} (q t^{-e_u} - p) I_u \le (t + p) I. \tag{8}$$

### The two cases where a leaving edge matters

Bounding each summand on the left of (8) by $(q - p)I$ works for all pairs $(d, h)$ except $(2, 0)$ and $(3, 0)$. In those two cases, if any edge leaves $N[x]$, its endpoint $u \in N$ has allowance 1 and $e_u = 1$. Since $q/t > p$, that summand is at most $(q/t - p)I$.

Set $g = q - q/t$ at $(d, h) \in \{(2, 0), (3, 0)\}$ when an edge leaves $N[x]$, and $g = 0$ otherwise. Evaluating $M(d, h) = t + p - (1 + h)q - (d - h)(q - p) + g$ over $0 \le h \le d \le 4$ gives strictly positive rational margins in every row.

| $d$ | Minimum of $M(d, h)$ |
|---|---|
| 0 | $4/9$ |
| 1 | $1/33$ |
| 2 | $28/11979$ |
| 3 | $2617/131769$ |
| 4 | $4072/43923$ |

The Lean lemma `Astra63.rate` checks all fifteen pairs by kernel reduction.

### Closed exceptional neighborhoods

When $d \in \{2, 3\}$, $h = 0$, and no edge leaves $N[x]$, all $d + 1$ vertices in $N[x]$ have allowance 1, so the minimum-degree choice gives every one degree at least $d$ inside $N[x]$. Thus the component is $K_{d+1}$.

In an $m$-clique with unit allowance, admissible subsets have size at most 2 while independent sets have size at most 1. This gives $7/4 < t^3$ for $m = 3$ and $11/5 < t^4$ for $m = 4$. Counts multiply across disjoint components, closing (3) by induction on $R$.

## 5. Restoring deficient vertices

On $G[H]$, $d_{G[H]}(v) \le d(v) = c_v + r(v) \le c_v + 3$, so (3) yields $D_r(G) \le t^P i(G[H])$ with $P = \sum_{v \in H} (d(v) - r(v))$. Set $Q = \sum_{v \in L} (r(v) - d(v))$.

Reinsert the vertices of $L$ one by one. When vertex $v$ of original degree $j \le 2$ returns to the current graph $J$, at most $j$ neighbors lie in $J$. Deleting those neighbors maps independent sets of $J$ onto independent sets avoiding them with at most $2^j$ preimages per image, so $i(J + v) \ge (1 + 2^{-j}) i(J)$.

The three exact inequalities $2 > t^3$, $3/2 > t^2$, and $5/4 > t$ force $1 + 2^{-j} > t^{r(v) - j}$ for all $0 \le j < r(v) \le 3$. Thus $i(G) \ge t^Q i(G[H])$, strictly whenever $L \ne \varnothing$. Since $P - Q = 2|E| - \sum_v r(v)$, (1) follows.

When $2|E| \le \sum_v r(v)$, (1) gives $D_r(G) \le i(G)$. Any vertex with $d(v) \ne r(v)$ forces some $d(u) < r(u)$ and strict inequality. When $d(v) = r(v)$ everywhere, complementation $D \mapsto V \setminus D$ is a bijection between $r$-dominating sets and independent sets, proving (2).

## 6. Exact sharpness and minimal failures

For every $k \ge 4$, $K_{k+2} \sqcup K_2$ has degree sum $(k + 2)(k + 1) + 2 = k(k + 4) + 4 - k \le k(k + 4)$. Both vertices of $K_2$ are forced into every $k$-dominating set, while $K_{k+2}$ permits omitting up to two vertices. Thus

$$D_k = k + 3 + \binom{k + 2}{2}, \qquad i = 3(k + 3), \qquad D_k - i = \frac{k^2 - k - 10}{2} > 0.$$

At $k = 4$, $2|E| = 32 = 4n$ with $D_4 = 22 > 21 = i$. Moreover, no fixed $\varepsilon > 0$ can raise the average-degree ceiling at $k \in \{1, 2, 3\}$: taking $K_{k+2}$ alongside $m$ copies of $K_{k+1}$ keeps $D_k > i$ while the mean degree approaches $k$ from above.

Exhaustive enumeration in `verify_theorem_oracle.py` and `verify_taletskii_independent.py` establishes that no uniform failure occurs on fewer than 8 vertices, and up to isomorphism only two uniform failures exist at $n = 8$:

| $k$ | Graph | Degree sum | $D_k$ | $i$ |
|---|---|---|---|---|
| 4 | $K_6 \sqcup K_2$ | 32 | 22 | 21 |
| 5 | $(K_7 - e) \sqcup K_1$ | 40 | 19 | 18 |

For varying demands bounded by 4, the first false equality occurs at $n = 3$ on $K_3$ with demands $(1, 1, 4)$ (both counts equal 4), and the first strict reversal occurs at $n = 5$ on $K_4 \sqcup K_1$ with demands $(2, 2, 2, 2, 4)$ ($D_r = 11 > 10 = i$).

## 7. Rate window and why the proof takes this shape

Two small witnesses confine any valid exchange rate $t$ for the varying-demand inequality (1) to the interval $[(11/5)^{1/4}, (3/2)^{1/2}] \approx [1.2179, 1.2247]$. On $K_4$ with demand $(2, 2, 2, 2)$, surplus is 4 and $D_r / i = 11/5$, forcing $t^4 \ge 11/5$. On $K_2$ with demand $(1, 3)$, deficit is 2 and $i / D_r = 3/2$, forcing $t^2 \le 3/2$.

Inside the allowance-1 induction, the binding pair $(d, h) = (2, 0)$ with one leaving edge requires $4t^4 - 3t^3 - 2t - 1 > 0$, whose positive root is $r_{2,0} \approx 1.221912$. Without the leaving-edge step, $(2, 0)$ would require $t > 1.239 > \sqrt{3/2}$, so the clique/leaving-edge split cannot be tuned away.

Because $t = 11/9 \approx 1.222222$ is the unique rational with denominator below 49 in $(r_{2,0}, \sqrt{3/2})$ and the unique rational with denominator below 32 in $((11/5)^{1/4}, \sqrt{3/2})$, it cannot be simplified.

## 8. Independent finite verification

The universal theorem uses only the induction and rational inequalities formalized in Lean. The Python scripts (`verify_theorem_oracle.py`, `verify_taletskii_independent.py`, `verify_taletskii_neighbors.py`) certify the minimal-order census, the scalar recurrence (5), the branch inequality (8), the rate window, and the fugacity and neighbor extensions.

All three scripts use exact integer and `Fraction` arithmetic with zero `assert` statements. The independent cross-checker enumerates all 13,598 non-isomorphic graphs on $n \le 8$ vertices (matching OEIS `A000088`) and all 37,925 demand vectors with $r \le 3$ on $n \le 5$ vertices.

## 9. Formal scope

The Lean 4 module `lean/Math0/TaletskiiDomination.lean` (namespace `Astra63`) formalizes the universal theorems for any `G : SimpleGraph V` (`V : Type`) restricted to an arbitrary `S : Finset V`, with `autoImplicit = false` and `relaxedAutoImplicit = false`.

| Result | Declaration in `Astra63` |
|---|---|
| Weighted counting lemma | `high` |
| Exponential estimate and strict deficit | `demand_bound` |
| Variable demands and equality | `demand_comparison` |
| Uniform conjecture through 3 | `taletskii_le_three` |
| Counterexample family for all $k \ge 4$ | `twoCliques_counterexample` |
| Universal cutoffs in both directions | `taletskii_threshold`, `varying_threshold` |
| Concrete minimal witnesses | `order_eight_five`, `unequal_tie`, `varying_reversal` |

The threshold and equality theorems are kernel proofs independent of the Python scripts. The $n \le 8$ minimality census and the fugacity/neighbor results rest on the exact Python oracles and are not replayed in Lean.
