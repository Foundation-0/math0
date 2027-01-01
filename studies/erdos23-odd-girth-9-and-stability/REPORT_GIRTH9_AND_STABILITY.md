# Odd-Girth Bipartization: Why-Peel and Five-Lens Neighbor Excavation

Companion to the odd girth >= 7 result (Foundation-0/math0 pull request 309, commit `1b0c483`).
`D_2(G)` is the least number of edges whose deletion makes the finite simple graph `G` bipartite; `N` is its number of vertices.

**Convention.** For `N = 0` every unnormalized bound reads `0 <= 0`. All probabilities, densities, degree averages and equality statements below assume `N >= 1`. Bipartite graphs have infinite odd girth. Balanced blow-ups have equal classes except for the edit target in Section 3.3, where the sizes may differ by one.

## 0. Headline and status

**The odd girth >= 9 case closes at the conjectured constant: `D_2(G) <= N^2/81`, with no gap.** The bound is sharp on balanced `C_9` blow-ups.

Tags used throughout:

| Tag | Meaning |
|---|---|
| PROVED-LEAN | kernel-checked in the earlier Lean development |
| PROVED-EXACT | integer/rational certificate checked by `probe_erdos23_neighbors.py`, plus the written argument here. The certificates were also rechecked in a blinded audit with separately written exact Python. Not kernel-checked |
| WRITTEN | short written proof in this file. Not machine-checked |
| FINITE-EXACT | exact computation on named finite graphs only |
| NUMERIC | floating-point discovery output. Proves nothing |
| INTERPRETATION | explanation, not a theorem |
| OPEN | not settled here |

| Statement | Status |
|---|---|
| Theorem A: odd girth >= 7 implies `D_2 <= N^2/49` | PROVED-LEAN; second certificate PROVED-EXACT |
| Odd girth >= 9 implies `D_2 <= N^2/81` | PROVED-EXACT, sharp; N2 provisional |
| Triangle-free and `#C_5 <= N^5/50500` implies `D_2 <= N^2/25` | PROVED-EXACT; N1 |
| Triangle-free implies `D_2/N^2 <= 1/49 + (2/5) S` | PROVED-EXACT; N1 |
| Equality forces regularity; stability of the mean square of `deg/N - 2/n` | PROVED-EXACT |
| For `n = 7, 9` and `N >= 1`, equality holds exactly for `C_n` blow-ups with equal classes | PROVED-EXACT plus WRITTEN (Section 3.2) |
| For `n = 7, 9`, at most `K_n eps^(1/3) N^2` edits give a balanced `C_n` blow-up (sizes differ by at most one) | PROVED-EXACT degree bound plus WRITTEN Corollary 2 (Section 3.3) |
| Odd girth >= 11 implies `D_2 <= N^2/121` | OPEN |
| Triangle-free implies `D_2 <= N^2/25` | OPEN |

**Citation boundary.** Theorem A solves the `k = 3` case of Conjecture 14.12 in Furedi and Simonovits (2013, arXiv:1306.5167), attributed there to Erdos: odd girth at least `2k+1` implies `D_2 <= N^2/(2k+1)^2`. The odd girth >= 9 result is the `k = 4` case of the same conjecture. Erdos Problem 23 is the `k = 2`, triangle-free case and **remains OPEN**. Nothing here settles it.

Priority is provisional. The prior-art search (an internal literature note, not shipped) found no proof of any case `k >= 3`. The full text of Erdos, Gyori and Simonovits (1992) has now been read, from a scan with noisy formulas: it treats `k = 2` and 3-chromatic forbidden graphs in a dense range, and has no result for `k >= 3`.

MathSciNet and Google Scholar were not searched, and absence of a hit is not proof of absence.

The survey states the conjecture for `N` divisible by `2k+1`. The bounds here hold for all `N`. The two forms are equivalent, since replacing each vertex by `2k+1` twins preserves the odd-girth hypothesis and scales `D_2` by `(2k+1)^2`.

**Two wording corrections.**

1. The order-6 obstruction is at `k = 2` (triangle-free graphs), not at `k = 3`.
2. The working lift samples **five** points: three roots plus two free points. It is quadratic in the free points. Four-point versions fell short in the numerical runs at `k = 4, 5, 6` (Section 2.4).

## 1. Recursive Why-Peel

### 1.1 Stage A to Stage B: the bare operator

- **Stage A, the phrase.** "Flag algebras with an extra colour prove the odd-girth bound."
- **Stage B, the operator.** Colour each pair by shortest walk length. Sample three roots. Let each other vertex choose a side at random, with probability `0`, `1/2` or `1` determined by its colours to the roots. Average the monochromatic edge count. Add squares. Check finitely many five-point colourings.

With all names removed, one inequality remains. Let `F = D_2/N^2`, `n = 2k+1`, let `phi` be the score of one ordering of the five points, and let `Z(G) = sum over cuts j of lambda_j Pr[root type t_j]`:

`0 >= E[phi] >= E[squares] + 8 Z(G) (n^2 F - 1)`, with `E[squares] >= 0`.

The left inequality comes from the sum of `phi` over all 120 orderings, not from `phi` itself (Section 2.2).

### 1.2 Future-Back Inversion

Assume the sharp theorem is already proved, and ask what its certificate must look like.

- It must be tight on the balanced `C_n` blow-up, so the 120-ordering sum `Phi` is 0 on every five-point pattern of `C_n`.
- The squares must vanish there, so each matrix has the `C_n` density vectors in its kernel.
- The colour rules must exclude `C_(n-2)`, whose blow-up has the larger value `1/(n-2)^2`.

All three requirements are checked:

| Requirement | `k = 3` | `k = 4` |
|---|---|---|
| Zero patterns are exactly the cycle patterns | 32 of 127 | 73 of 777 |
| Cycle density in the kernel of the one-root block | yes, corank one | yes, corank one |
| Previous cycle excluded by the rules | `C_5` by `(1,2,2)` | `C_7` by `(1,3,3)` and `(2,2,3)` |

The `C_5` entry is immediate: in `C_5`, an edge and the opposite vertex have colours `1,2,2`.

### 1.3 Layers

**L0. Why does the bound hold?** Some cut of `G` always has at most `N^2/n^2` monochromatic edges, because a weighted average of explicit random cuts does. If `G` has an edge, then `Z(G) > 0` and rule `j` has weight `lambda_j Pr[t_j] / Z(G)`, with roots sampled conditionally on type `t_j`. These weights sum to 1; the raw `lambda_j` do not. [PROVED-EXACT]

**L1. Why does an average of local cuts suffice?** A cut rule reads only the colours from a vertex to three roots. Its expected cost is therefore a five-point density, and that density is at least `D_2/N^2`. [WRITTEN, Section 2.2]

**L2. Why does the plain order-6 method fail at `k = 2`?** An exact pseudo-distribution blocks its rows. It has 38 positive weights on six-vertex triangle-free graphs.

Its recolouring ratio is at least `3728561333/80150983996 > 93/2000 > 1/25`, so that family cannot prove `93/2000`, and hence cannot prove `1/25`. [exact computation in the companion verifier; the present script rechecks only the comparison of rationals]

- Scope: this is a wall for the implemented row family, not for all order-6 methods and not a statement about graphs.
- The colours there are only edge and non-edge. A non-edge does not record whether its ends share a neighbour. That this blindness is the cause of the wall is INTERPRETATION.

**L3. Why does the lifted algebra work at `k = 3`?** Colour 2 means "joined by a walk of length 2". Excluding triangles and 5-cycles then becomes a three-point rule:

- `(1,1,1)`: closed walk of length 3.
- `(1,2,2)`: closed walk of length 5.
- `(0,1,1)`: contradicts the meaning of colour 0.

So `C_5`-freeness, a five-point condition in the edge language, is a three-point condition in the lifted language. Exactly 127 five-point patterns survive. [PROVED-EXACT]

**L4. What changes at `k = 4`?** The three shortest-walk colours with the `k = 3` rules are no longer enough. `C_7` obeys every three-colour rule and has `D_2/N^2 = 1/49`, so no three-point rule in colours `{0,1,2}` can go below `1/49` (sums at most 6 < 7). A fourth colour, "joined by a shortest walk of length 3", exposes `C_7` through `1+3+3 = 7` and `2+2+3 = 7`.

The sample size stays at five and the pattern count rises from 127 to 777. [PROVED-EXACT]

An earlier note predicted that `k = 4` would need at least seven sampled points. **That prediction was wrong.**

**L5. Why is the constant exactly `1/n^2`?** The balanced blow-up of `C_n`, with parts of size `m`, contains `m^2` edge-disjoint `n`-cycles. For `(a,b)` modulo `m`, use the indices `a,b,a,b,...,a,b,a+b` around the cycle. Any two cyclically consecutive indices determine `(a,b)`. Every cut leaves a monochromatic edge on each cycle, so `D_2 >= m^2 = N^2/n^2`.

Deleting one join attains it. [WRITTEN for odd `n`; PROVED-LEAN for `n = 7`]

**L6, bedrock.** An odd cycle has no proper 2-colouring, and the parity of closed walks composes. The rest is a finite integer check: positive leading minors, plus 127 or 777 inequalities. Asking "why" again returns only integer arithmetic.

**Structural walls.**

| Wall | Exact form | Status |
|---|---|---|
| Two colours, order 6, `k = 2` | no proof at `93/2000` in the implemented family | exact, family-specific |
| Three-point rules with positive colours at most `c`, `3c < 2k-1` | cannot exclude `C_(2k-1)`, so cannot go below `1/(2k-1)^2`; sharp threshold `c_min(k) = ceil((2k-1)/3)`; other encodings are not excluded | exact for `k = 3..10` (checked on the cycle) |
| Hoffman spectral bound on `C_n` | `(1 - cos(pi/n))/(2n) < 1/n^2` | exact for `n = 5, 7, 9` |
| Neighbourhood cuts on `C_n` | `(n-4)/n^2`, tight only at `n = 5` | exact for `n = 5, 7, 9` |
| Triangle-free with many 5-cycles | the range `#C_5 > N^5/50500` | OPEN |

### 1.4 False-bedrock sieve

- **T1**: is the cause computed rather than assumed?
- **T2**: does it survive a change of encoding?
- **T3**: does a known extremal example saturate it?
- **T4**: does it make a testable prediction?

| Candidate bedrock | T1 | T2 | T3 | T4 | Verdict |
|---|---|---|---|---|---|
| Closed-walk parity gives the colour rules | pass, short proof | pass: derived from walk lengths for every `k` | pass: `C_n` obeys them and `C_(n-2)` does not | pass: predicted that `k = 4` needs colour 3 | **bedrock** |
| Finite certificate at `k = 3` | pass | pass: a second certificate with other cuts and ranks gives the same bound | pass: 32 tight patterns | pass: the same method works at `k = 4` | **bedrock** |
| Finite certificate at `k = 4` | pass | pass: one certificate, rechecked by separately written enumeration, elimination and scoring | pass: 73 tight patterns | pass: predicts no counterexample, and none was found among the screened graphs | **certified and replicated in exact Python; kernel check pending** |
| "Order 6 fails because it cannot see common neighbours" | **fail**: inferred | **fail**: known only for one row family | pass: the wall lies above `1/25` | partial | **not bedrock**; INTERPRETATION |
| "More sampled points are the main resource" | fail | fail | n/a | **fail**: five points sufficed at `k = 4` | **false bedrock, rejected** |

## 2. U-1: odd girth >= 9

### 2.1 Result

**Theorem.** If `G` has no odd cycle of length at most 7, then `D_2(G) <= N^2/81`. For `N >= 1`, equality holds exactly for `C_9` blow-ups with equal classes (Section 3.2). [PROVED-EXACT plus WRITTEN]

The best rational bound achieved is `1/81`, which is also the best possible. There is no residual gap at `k = 4`.

| Quantity | `k = 3` | `k = 4` |
|---|---|---|
| Bound | `1/49` | `1/81` |
| Colours | 3 | 4 |
| Sampled points | 5 | 5 |
| Admissible patterns | 127 | 777 |
| Tight patterns | 32 | 73 |
| Largest nonzero `Phi` (sum over 120 orderings) | -4270657376 | -10123179192 |
| Largest single-ordering score `phi` | +416377175897 | +2110568113784 |
| Tight patterns with a positive single ordering | 31 of 32 | 72 of 73 |
| Cut rows, all with positive multipliers | 28 | 79 |
| Raw multiplier sum `L` (not 1) | 5597318920 | 51413414640 |
| Positive definite blocks | 8 | 14 |
| Block ranks | 20, 12, 17, 11, 14, 7, 11, 12 | 39, 21, 30, 36, 20, 23, 26, 34, 11, 17, 18, 27, 28, 25 |
| Constant for the mean square of `deg/N - 2/n` | 650 | 2942 |

Certificate SHA-256:

- `k = 3`: `4ef3c8989d23ac8cb9118ecedacfb469e3c973ea49eb0da34fb7b66214d9f164`
- `k = 4`: `11e5779d38f82521272609b004581db7e711c043ef27fc16d5684c9d8ce10bd8`

The `k = 4` blocks are 13 with three roots and one with one root (the last, rank 25). The `k = 3` certificate here differs from the one formalized earlier.

### 2.2 Proof from the certificate to graphs

**Colours.** For vertices `x, y`, possibly equal, let the colour be the length of a shortest walk of positive length joining them if that length is at most `k-1`, and 0 otherwise. A non-isolated vertex has colour 2 to itself. An isolated vertex has colour 0 to itself. Repeated sample points are allowed throughout.

**Rules.** A triple `(a,b,c)` is forbidden when it creates a closed odd walk of length at most `2k-1`, or when `b` and `c` compose to a walk shorter than colour `a` permits. A closed odd walk contains an odd cycle of no greater length, so odd girth `>= 2k+1` excludes the first kind. The forbidden triples are:

- `k = 3`: `(0,1,1) (1,1,1) (1,2,2)`
- `k = 4`: `(0,1,1) (0,1,2) (1,1,1) (1,1,3) (1,2,2) (1,3,3) (2,2,3)`

**Cuts.** Assume `N >= 1`. Draw `r0, r1, r2, x, y` uniformly with replacement. Given the roots, each graph vertex independently, and once only, goes to side one with probability `s_p/2`, where `p` is its pattern and `s_p` is 0, 1 or 2. An edge between patterns `p` and `q` is monochromatic with probability `(s_p s_q + (2-s_p)(2-s_q))/4`. The expected cost is at least `D_2`.

Ordered sampling counts each edge twice, so with `n = 2k+1` the row

`1[root type] * ( n^2 * 1[xy edge] * (s_p s_q + (2-s_p)(2-s_q)) - 8 )`

has expectation at least `8 Pr[root type] (n^2 D_2/N^2 - 1)`.

**Squares.** Given three roots, `x` and `y` are independent and identically distributed. Given one root, so are the pairs `(r1,r2)` and `(x,y)`. Each positive semidefinite block therefore has nonnegative expectation.

**Normalization.** The raw multipliers `lambda_j` sum to `L`, not to 1. This is harmless, because the inequality is homogeneous. To read it as an average of cuts, divide by `Z(G) = sum lambda_j Pr[t_j]`, which depends on `G` and satisfies `Z(G) <= L`. The normalized costs `n^2 F` are then averaged with weights `lambda_j Pr[t_j] / Z(G)`.

**Symmetrization.** Let `phi` be the positive combination of cuts plus the squares for one ordering of the five points, and let `Phi` be its sum over the 120 orderings. The verifier shows `Phi <= 0` on every admissible pattern. **The single-ordering score `phi` is not pointwise nonpositive**: it is positive for some ordering of 72 of the 73 tight patterns at `k = 4`.

The five samples are exchangeable, so `E Phi = 120 E phi`, and hence `E phi <= 0`.

**Conclusion.** Therefore `0 >= E phi >= E[squares] + 8 Z(G) (n^2 F - 1)`. Suppose `n^2 F > 1`. Then `G` has an edge, so it has a non-isolated vertex `v`, and the roots `(v,v,v)` have type `(2,2,2)` with probability at least `N^(-3)`. That type carries positive weight, so `Z(G) > 0` and the right side is positive, a contradiction. QED

**Positive semidefiniteness.** Each block is `R P R^T` with `P` an integer matrix whose leading principal minors are all positive, computed by fraction-free elimination.

### 2.3 The sharp three-point colour barrier

With positive colours at most `c`, a closed walk through three points has length at most `3c`. So if `3c < 2k-1`, no three-point rule can exclude `C_(2k-1)`. Conversely `3c >= 2k-1` is realised by pair distances on the cycle. The sharp threshold is `c_min(k) = ceil((2k-1)/3)`, checked directly on the cycle for `k = 3..10` by the verifier.

| `k` | Cycle | `c_min = ceil((2k-1)/3)` | Minimal forbidden triple on the cycle | Do `k-2` positive colours already detect it? |
|---|---|---|---|---|
| 3 | `C_5` | 2 | `(1,2,2)` | no |
| 4 | `C_7` | 3 | `(2,2,3)` or `(1,3,3)` | no: `k = 4` needs colour 3 |
| 5 | `C_9` | 3 | `(3,3,3)` | yes |
| 6 | `C_11` | 4 | `(3,4,4)` | yes |

So the `k = 4` barrier survives (colours `{0,1,2}` give sums at most 6 < 7). At `k = 5` the four-colour alphabet `{0,1,2,3}` already forbids `C_9` by `(3,3,3)`, and at `k = 6` the five-colour alphabet `{0,1,2,3,4}` forbids `C_11` by `(3,4,4)`. Whether four colours (rather than five) suffice for `D_2 <= N^2/121` at `k = 5` is open. This concerns three-point rules only, not every possible encoding.

### 2.4 Numerical context, not proof

All items are NUMERIC. A negative margin means the solver did not find a certificate, not that none exists.

- Four-point lift, `k = 4`: margin `+2.97e-4` at `1/60` and `-1.58e-2` at `1/70`.

- Four-point lift, `k = 5`: margin `-1.08e-2` at `1/81`.

- Four-point lift, `k = 6`: margin `-1.43e-2` at `1/121`.

- Five-point lift, `k = 5`: 3632 patterns, 22 blocks, largest block 66. Only the first cut-generation round (83 starting cuts) was logged, with margin about `-2.9e-3` at `1/121`; 49 further cuts were queued but no later result was logged. This is inconclusive, and no `k = 5` certificate exists here.

## 3. U-2: `C_7` and `C_9` stability, sharpness and dual comparison

### 3.1 What the certificate gives at equality

Suppose `N >= 1` and `D_2 = N^2/n^2` for `n = 7` or `9`, under the matching odd-girth hypothesis. Then:

1. Every vertex has degree exactly `2N/n`. [PROVED-EXACT]
2. Every five vertices, repetitions allowed, form a coloured pattern that occurs in `C_n`. This holds because `E Phi = 0`, every ordered five-tuple has positive probability, and the 120-ordering sum `Phi` is negative outside the cycle patterns. [PROVED-EXACT plus WRITTEN]

### 3.2 Equality classification

**Theorem.** Let `n` be 7 or 9, and let `G` have `N >= 1` vertices and odd girth at least `n`. Then `D_2(G) = N^2/n^2` if and only if `G` is a blow-up of `C_n` with all classes equal. In particular, equality needs `n` to divide `N`. [PROVED-EXACT for regularity, WRITTEN for the rest]

**Regularity alone is not enough.** Take two copies of `Z_n` and join `a_i` to `b_i, b_(i+1), b_(i+2), b_(i+3)`. This bipartite graph has `N = 2n` and every degree `4 = 2N/n`, but `D_2 = 0`. The hypothesis `D_2 = N^2/n^2 > 0` excludes it, because it forces `G` to be nonbipartite.

**Proof.** The converse is L5. For the forward direction, `G` is nonbipartite and every degree is `2N/n`.

1. *Shortest odd cycle.* Let `C = c_0 ... c_(l-1)` be a shortest odd cycle, so `l >= n`. It is induced, since a chord would create a shorter odd cycle.

2. *At most two neighbours on `C`.* Let `x` lie outside `C` with two neighbours on `C`. Their odd arc `s` gives an odd cycle of length `s+2 >= l`, so the even arc has length exactly 2. Three neighbours would need indices `0, 2, -2`, but `2` and `-2` are not at cyclic distance 2 for odd `l >= 5`. Cycle vertices have exactly two neighbours on `C` by step 1.

3. *Count.* Counting edges from `C` gives `l * 2N/n <= 2N`, so `l = n`, and every vertex has exactly two neighbours on `C`.

4. *Classes.* Let `A_i` be the set of vertices whose neighbours on `C` are `c_(i-1)` and `c_(i+1)`. These sets partition the vertices, and `c_i` lies in `A_i`. Each is independent, since an edge inside `A_i` would give a triangle.

5. *Edges join consecutive classes.* Let `xy` be an edge with `x` in `A_i` and `y` in `A_j`. The walks `c_(i+-1), x, y, c_(j+-1)` have length 3. Closing each with the even arc of `C` gives a closed odd walk, of length at least `n`. So `j-i`, `j-i-2` and `j-i+2` all lie in `{-3,-1,1,3}` modulo `n`, which forces `j-i = 1` or `-1`.

6. *Balance.* With `a_i = |A_i|`, each vertex of `A_i` gives `2N/n <= a_(i-1) + a_(i+1)`. Summing over `i` gives `2N` on both sides, so all are equalities and all consecutive joins are complete. Then `a_i = a_(i+4)` for all `i`, and `gcd(4,n) = 1` makes all classes equal. QED

### 3.3 Quantitative stability

Let `n = 7` or `9` and assume odd girth at least `n` and `N >= 1`. If `D_2 = (1 - eps) N^2/n^2`, averaging over vertices gives

- `n = 7`: `E(deg/N - 2/7)^2 <= 650 eps`
- `n = 9`: `E(deg/N - 2/9)^2 <= 2942 eps`

[PROVED-EXACT] The constants come from exact linear solves and are rounded up. No optimality is claimed.

This is a mean square about the **target** `2/n`, not a variance about the actual mean. The variance of `deg/N` is at most this quantity, so it obeys the same bounds. For unnormalized degrees, multiply by `N^2`.

To see how the degree bound follows from Section 2.2, fix a uniform root $v$ and let $p_v$ be the distribution of the colours on the root and two independent uniform vertices, sorting the two root colours. For an outcome with $j$ root colours equal to 1, set its entry in the vector $u$ to $nj-4$. Each root colour is 1 with probability $d_G(v)/N$, so $u^Tp_v=2n(d_G(v)/N-2/n)$.

The verifier factors the one-root block as $RPR^T$ with $P$ positive definite. It solves $Rw=u$ and $Pz=w$ exactly. Write $b=w^Tz$. Cauchy-Schwarz in the inner product defined by $P$ gives

$$
(u^Tp_v)^2=(z^TPR^Tp_v)^2\le b\,p_v^TRPR^Tp_v.
$$

Averaging $p_v^TRPR^Tp_v$ gives the one-root contribution to the squares because the two sampled pairs are independent given $v$. The other blocks have nonnegative expectations. Section 2.2 bounds the sum by $8\varepsilon Z(G)\le8\varepsilon L$. Dividing by $4n^2$ gives the mean-square bound with coefficient $2bL/n^2$, which the verifier rounds up to the constants above.

**Corollary 2 (edit-distance stability).** Let $n=7$ or $9$ and let $G$ be a finite simple graph on $N\ge1$ vertices with odd girth at least $n$. Put $\varepsilon=1-n^2D_2(G)/N^2$. Then

$$
\mathrm{ed}(G)\le K_n\varepsilon^{1/3}N^2,
\qquad K_7=864,\quad K_9=2250.
$$

Here $\mathrm{ed}(G)$ counts the fewest edge insertions and deletions needed on the same vertex set to make a balanced blow-up of $C_n$. Its $n$ independent classes have all edges between cyclically consecutive classes and no others. For this target the sizes differ by at most one, with empty classes allowed when $N<n$. [WRITTEN, using the PROVED-EXACT bounds above]

**Proof.** The bipartization bounds and $D_2(G)\ge0$ give $0\le\varepsilon\le1$. At $\varepsilon=0$, Section 3.2 gives equal classes and zero edits. Otherwise $N^2-n^2D_2(G)$ is a positive integer, so $\varepsilon\ge N^{-2}$ and $\varepsilon^{1/3}N\ge N^{1/3}\ge1$.

Write $M$ for the mean-square constant above. Take $(M,d)=(650,9)$ for $n=7$ and $(2942,15)$ for $n=9$. Thus $M\le d^3$ since $9^3=729$ and $15^3=3375$. Set

$$
h=d\varepsilon^{1/3},\qquad \varepsilon_0(n)=(2dn^2)^{-3},
\qquad K_n=3d(n+1)^2/2.
$$

If $\varepsilon>\varepsilon_0(n)$, choose any balanced target. Each unordered pair needs at most one edit, so
$\mathrm{ed}(G)\le N^2/2<n^2hN^2\le K_n\varepsilon^{1/3}N^2$.
This covers $N<n$, since then there is no odd cycle and $\varepsilon=1$. Henceforth $0<\varepsilon\le\varepsilon_0(n)$, so $h\le1/(2n^2)$ and $\varepsilon<1/2$.

**1. Delete vertices with exceptional degrees.** Let $B$ consist of the vertices with $|d_G(v)/N-2/n|>h$. By Chebyshev's inequality,

$$
|B|h^2\le\sum_v(d_G(v)/N-2/n)^2\le M\varepsilon N\le h^3N.
$$

Thus $|B|\le hN$. In $H=G-B$ each remaining vertex has degree at least $(2/n-h)N-|B|\ge(2/n-2h)N$. If $H$ were bipartite, deleting all edges incident to $B$ would leave $H$ and isolated vertices. This would give $D_2(G)\le |B|N$, contradicting

$$
D_2(G)=(1-\varepsilon)N^2/n^2>N^2/(2n^2)\ge hN^2\ge |B|N.
$$

**2. Find a cycle of length $n$.** A graph without odd cycles is bipartite. Indeed, colour by distance parity from a root in each component. A same-colour edge would give a closed odd walk along the two root paths and that edge. Splitting at any repeated vertex other than the closing repetition leaves a shorter odd closed walk in one piece. Iterating gives an odd cycle of at most the original length.

Take a shortest odd cycle $C=c_0\dots c_{\ell-1}$ of $H$, with $\ell\ge n$. A chord would split it into two shorter cycles of total length $\ell+2$, one odd. Thus each cycle vertex has exactly two neighbours on $C$.

For a vertex outside $C$ in $H$, any two neighbours on $C$ cut it into an odd arc of length $s$ and a positive even arc of length $\ell-s$. The odd arc and the two edges to the outside vertex give an odd cycle of length $s+2\ge\ell$. Hence $\ell-s=2$. Three neighbours would have indices $0,2,-2$ after rotating, but $4\not\equiv\pm2\pmod\ell$ for $\ell\ge7$.

Consequently distinct cycle vertices have disjoint neighbourhoods in $H$ unless their indices differ by $\pm2$, and no vertex lies in three such neighbourhoods. Write $r(x)$ for the number of neighbours of $x$ on $C$. Counting incidences gives

$$
\ell(2/n-2h)N\le\sum_{c\in C}d_H(c)=\sum_{x\in H}r(x)\le2|V(H)|\le2N.
$$

If $\ell\ge n+2$, then $2h\ge 2/n-2/\ell\ge4/(n(n+2))$, whereas $2h\le1/n^2<4/(n(n+2))$. Both lengths are odd, so $\ell=n$. This makes $C$ a shortest odd cycle in $G$ too. The same arc argument gives $r(x)\le2$ even for $x\in B$.

**3. Partition by the two cycle neighbours.** Let $E$ consist of the vertices of $H$ with $r(x)<2$. The incidence count now gives

$$
|E|\le\sum_{x\in H}(2-r(x))
=2|V(H)|-\sum_{c\in C}d_H(c)
\le 2N-n(2/n-2h)N=2nhN.
$$

Put $T=B\cup E$ and $J=G-T$. Thus $|T|\le(2n+1)hN$ and $C$ survives in $J$. In indices modulo $n$, let $A_i$ consist of the vertices in $J$ whose neighbours on $C$ are $c_{i-1},c_{i+1}$. Each pair at distance two has a unique middle vertex, so these sets partition $J$, with $c_i\in A_i$. Each set is independent since its vertices share a neighbour and triangles are forbidden.

Suppose $xy$ is an edge of $J$ with $x\in A_i$ and $y\in A_j$. For every $\sigma,\tau\in\lbrace -1,1\rbrace$ there is a walk $c_{i+\sigma},x,y,c_{j+\tau}$. Close it along the even arc of $C$ of length $e$, taking $e=0$ for equal endpoints. The closed odd walk has length $3+e\ge n$ by step 2, even if vertices repeat.

The endpoints are therefore distinct and the other arc has odd length $n-e\le3$. Thus $j-i$ and both $j-i\pm2$ belong to $\lbrace\pm1,\pm3\rbrace$ modulo $n$. The value $3$ would require $5$ and $-3$ would require $-5$. Neither residue belongs to the set for $n=7$ or $9$. Hence only consecutive classes can be joined.

Write $a_i=|A_i|$ and $q_i=a_{i-1}+a_{i+1}$. The definition of the classes gives $q_i=d_J(c_i)$ exactly. Since $c_i\notin B$, we have $q_i\le(2/n+h)N$. Each $x\in A_i$ has $d_J(x)\ge(2/n-h)N-|T|\ge(2/n-(2n+2)h)N$. The number of missing edges from $x$ to the two adjacent classes is $q_i-d_J(x)\le(2n+3)hN$.

Summing counts each missing pair twice. Completing the joins therefore costs at most $(2n+3)hN^2/2$ insertions and no deletions. Within the completed graph on $V(J)$, vertices in each class are twins, meaning they have identical neighbourhoods.

**4. Rebalance the classes.** Each $q_i$ differs from $d_G(c_i)$ by the number of neighbours of $c_i$ in $T$. Each vertex of $B$ accounts for at most two such incidences and each vertex of $E$ for at most one. Hence

$$
\sum_i |q_i-2N/n|\le nhN+2|B|+|E|\le(3n+2)hN.
$$

For each $i$, take the alternating sum

$$
\sum_{k=0}^{n-1}(-1)^k q_{i+1+2k}
=\sum_{k=0}^{n-1}(-1)^k(a_{i+2k}+a_{i+2k+2})=2a_i.
$$

The interior terms cancel and both end terms equal $+a_i$ since $n$ is odd. The indices on the left visit every class once since $\gcd(2,n)=1$. The signs sum to one, so subtracting $2N/n$ and applying the preceding bound gives $|a_i-N/n|\le(3n+2)hN/2$.

Write $N=nu+r$ with $0\le r<n$. Choose target sizes $s_i=u+1$ for $r$ classes and $s_i=u$ for the rest. These are the ceiling and floor of $N/n$ when $r>0$. Since $|s_i-N/n|\le1\le hN$, we have $|s_i-a_i|\le(3n+4)hN/2$.

Keep $\min(a_i,s_i)$ vertices in each class. The unassigned vertices include all of $T$ and every surplus vertex. Their number equals the total deficit because $\sum_i s_i=N$.

$$
m=N-\sum_i\min(a_i,s_i)=\sum_i\max(s_i-a_i,0)\le n(3n+4)hN/2.
$$

Fill the deficits with these vertices. Every pair of kept vertices already agrees with the target after step 3. At most $mN$ pairs have a reassigned endpoint, including all possible extra edges. Thus

$$
\mathrm{ed}(G)\le\frac{2n+3}{2}hN^2+mN
\le\frac{3(n+1)^2}{2}hN^2
=K_n\varepsilon^{1/3}N^2.
$$

This gives $3\cdot9\cdot8^2/2=864$ and $3\cdot15\cdot10^2/2=2250$. QED

The exponent $1/3$ comes from balancing the degree tolerance $h$ against the exceptional fraction $M\varepsilon/h^2$. The stronger rates with exponents $1/2$ and $1$ (linear) remain open here.

### 3.4 Invariants and comparison

**Parameter-free invariants.** For the balanced blow-up of `C_n`, the ratio `D_2/N^2 = 1/n^2`, relative degree `2/n` and the set of tight five-point patterns do not depend on the part size.

**Comparison of bounds on the cycle.** Spectral values are rational lower brackets with error below `1e-6`.

| Cycle | Hoffman spectral lower bound on `D_2/N^2` | Truth | Neighbourhood-cut average (upper) |
|---|---|---|---|
| `C_5` | `19098/1000000` | `1/25` | `1/25` |
| `C_7` | `7073/1000000` | `1/49` | `3/49` |
| `C_9` | `3350/1000000` | `1/81` | `5/81` |

The spectral bound is strictly below the truth in all three cases. The simple neighbourhood cut is tight only for `C_5`. The lifted certificate meets the truth at `n = 7` and `n = 9`. The analogous unconditional statement at `n = 5` is exactly the open problem. These comparisons concern one least-eigenvalue bound. They do not exclude other spectral methods.

## 4. U-3: Theorem B amplification and trade-off

### 4.1 Larger five-cycle threshold

**Theorem.** If `G` is triangle-free and `#C_5 <= N^5/50500`, then `D_2(G) <= N^2/25`. [PROVED-EXACT] For `N >= 1` the certificate gives the strict inequality `D_2(G) < N^2/25`.

- Previous constant: `1/60000` (PROVED-LEAN). The gain is the exact factor `120/101`, about 1.19. **This is a modest gain, not an order of magnitude.**

- All 279 triangle-free patterns have a strictly negative 120-ordering sum; the largest `Phi` is `-2736240`. Single orderings can be positive (largest `+5181527096`).

- Normalization: a triangle-free graph has 10 ordered closed 5-walks per 5-cycle, so ordered density at most `1/5050` is the same as `#C_5 <= N^5/50500`.

- Certificate SHA-256: `58ea1e9d85678491261f3fd299e5f0b9332af4a284f4d5edb52950ed87fc7a4a`

- The balanced `C_5` blow-up has `#C_5 = N^5/3125`. The certified threshold is `25/404` of that value, about 6.2 percent.

- NUMERIC: with ordered closed 5-walk density, the margin is `+1.4e-5` at `1/5050` and `-2.0e-6` at `1/5000`. This row family appears to saturate near `#C_5 = N^5/50000`.

### 4.2 Trade-off curve

Let `S` be the probability that, for independent uniform `x, y, z`, `xy` is an edge and `z` has a common neighbour with `x` and with `y`.

**Theorem.** Every triangle-free graph satisfies `D_2/N^2 <= 1/49 + (2/5) S`. [PROVED-EXACT]

**Sign case.** If `F <= 1/49`, the claim is immediate because `S >= 0`. Otherwise `49F - 1 > 0`, so `Z(G)` may be replaced by its certified positive lower bound, and the certificate gives the claim.

- Certificate SHA-256: `4cebfd551b1f3ee2d70af7a8d52b8058ca8322faa6d9bc8e9062dda78039b9e8`

- `S = 0` exactly when `G` has no 5-cycle, so the curve recovers `1/49` at its left end.

- `S <= 12/245` implies `D_2 <= N^2/25`.

- The balanced `C_5` blow-up has `S = 2/25`, so any valid linear slope is at least `(1/25 - 1/49)/(2/25) = 12/49`.

- The certified slope `2/5` is `49/30` times that floor.

- NUMERIC: the row family was infeasible at slope `0.332` and feasible at `0.3495`. The floor `12/49` was not reached.

**Limit of the statement.** `S` is not `#C_5`. Since a closed 5-walk contributes to `S`, `10 #C_5/N^5 <= S`, but no useful upper bound on `S` in terms of `#C_5` is proved. This is therefore not an interpolation in `#C_5` itself.

## 5. U-4: dual form, antipodes and obstructions

### 5.1 Max-cut dual

`D_2(G) = |E| - MaxCut(G)`. This is the frustration index of the signed graph with every edge negative. In Ising form, let `H(s) = sum over edges uv of s_u s_v` with spins `+1` and `-1`. Then `H = 2 (monochromatic edges) - |E|`, so `D_2(G) = (min H + |E|)/2`. Thus `D_2` is a shifted and halved ground-state energy, not the raw energy. The identity is immediate from the definitions.

It was also checked on all 64 labelled graphs on four vertices.

### 5.2 Screened graphs

Every `D_2` value is an exact minimum. "Ratio" is `D_2/n^2` divided by `1/(odd girth)^2`. [FINITE-EXACT]

| Graph | `n` | Odd girth | `D_2` | `D_2/n^2` | Ratio |
|---|---|---|---|---|---|
| `C_5` | 5 | 5 | 1 | 1/25 | 1 |
| Petersen | 10 | 5 | 3 | 3/100 | 3/4 |
| Clebsch | 16 | 5 | 8 | 1/32 | 25/32 |
| Mobius ladder `M_8` | 8 | 5 | 2 | 1/32 | 25/32 |
| Circulant `C_13(1,5)` | 13 | 5 | 6 | 6/169 | 150/169 |
| `C_7` | 7 | 7 | 1 | 1/49 | 1 |
| `GP(7,2)` | 14 | 5 | 4 | 1/49 | 25/49 |
| Mobius ladder `M_12` | 12 | 7 | 2 | 1/72 | 49/72 |
| Circulant `C_17(1,4)` | 17 | 5 | 8 | 8/289 | 200/289 |
| Coxeter | 28 | 7 | 6 | 3/392 | 3/8 |
| Kneser `KG(7,3)` | 35 | 7 | 10 | 2/245 | 2/5 |
| `C_9` | 9 | 9 | 1 | 1/81 | 1 |
| Mobius ladder `M_16` | 16 | 9 | 2 | 1/128 | 81/128 |
| Circulant `C_21(1,8)` | 21 | 7 | 6 | 2/147 | 2/3 |
| Circulant `C_25(1,7)` | 25 | 7 | 8 | 8/625 | 392/625 |
| `GP(9,2)` | 18 | 5 | 5 | 5/324 | 125/324 |
| `GP(13,5)` | 26 | 7 | 6 | 3/338 | 147/338 |
| `C_11` | 11 | 11 | 1 | 1/121 | 1 |
| Mobius ladder `M_20` | 20 | 11 | 2 | 1/200 | 121/200 |

Only the odd cycles reach ratio 1. The closest other graph is `C_13(1,5)`, at `150/169`.

**Not covered.** Hoffman-Singleton, `KG(9,4)`, and optimal non-uniform vertex weights were not computed. The table concerns uniform weights only.

### 5.3 Falsified hypotheses

1. "`k-2` positive colours cannot exclude `C_(2k-1)` at `k = 5, 6`." False: `(3,3,3)` on `C_9` (vertices 0, 3, 6) and `(3,4,4)` on `C_11` (vertices 0, 3, 7) are forbidden already. Only positive colours at most `c` with `3c < 2k-1` are blocked (see 2.3).

2. "The four-colour five-point lift stops short of `1/81`." False: it is exact.

3. "The least-eigenvalue (Hoffman) bound is tight on odd cycles." False for `n = 5, 7, 9`.

4. "Neighbourhood-cut averaging is tight beyond `k = 2`." False: it gives `(n-4)/n^2` on `C_n`.

5. "A non-cycle graph in the screened list reaches `1/(odd girth)^2`." False.

### 5.4 Historical check

The one historical link used is the documented attribution of the general conjecture to Erdos in the 2013 survey. No older theorem is claimed as a hidden source of the lift. The hypergraph version was not investigated and no claim is made about it.

## 6. U-5: next strikes and cross-pillar audit

### 6.1 Depth-2 strikes with Stage-1 kill gates

| Strike | Stage-1 kill gate |
|---|---|
| Formalize the `k = 4` certificate in Lean | Stop if kernel checking of the 777 patterns is infeasible with the structure used for 127 |
| `k = 5` five-point, five-colour certificate for `1/121` | Stop if an exact dual pseudo-distribution on the 3632 patterns blocks the full cut family |
| Improve the exponent `1/3` in Section 3.3 for `n = 7, 9` | Rule out a proposed exponent `p` if `ed(G)/(eps^p N^2)` is unbounded for fixed `n` and positive `eps` tending to zero |
| Lower the trade-off slope from `2/5` towards `12/49` | Stop if an exact dual object blocks the family above `12/49`; then a new row type is needed |
| Raise the threshold past `N^5/50000` | Stop if six-point, three-colour rows give no positive margin at `1/5000` ordered density |

### 6.2 Cross-pillar audit

| Target | Tag | What transfers, what fails |
|---|---|---|
| MaxCut and all-negative signed graphs | EXACT_ISOMORPHISM | The objective transfers exactly: `D_2 = abs(E) - MaxCut` is the frustration index. Bounds transfer only to graphs meeting the odd-girth hypothesis |
| Brouwer spectral gap, `k = 3` | STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION | Both use quadratic-form certificates. No theorem transfers: on odd cycles the spectral bound is `(1 - cos(pi/n))/(2n) < 1/n^2`, so this eigenvalue bound does not recover `D_2` |
| Binary or ternary weight quantization | REJECTED_VOCAB_SMUGGLING | The states 0, 1, 2 encode side probabilities 0, 1/2, 1, not quantized weights. No objective-preserving map is known |

The two uses of `k = 3` in this file are unrelated: in the Brouwer row it is a spectral parameter, elsewhere it indexes odd girth.

The earlier uniqueness gate, a twin-free graph with all patterns in the cycle list, was logically insufficient and is withdrawn: `K_2` passes it with `D_2 = 0`.

### 6.3 Falsifiable open questions

1. Does odd girth >= 11 imply `D_2 <= N^2/121`? Falsifier: one weighted graph of odd girth >= 11 above `1/121`.

2. Do `k` colours and five points suffice (at `k = 5` four colours `{0,1,2,3}` already forbid `C_9`, so four versus five is open) for every `k >= 3`? Falsifier for a given row family: an exact pseudo-distribution at `k = 5` that blocks that family. Negative numerical margins do not count.

3. Section 3.3 proves the exponent `1/3` for `n = 7, 9`. Can the bound hold with exponent `p = 1/2` or even `p = 1`, allowing a new constant? A counterexample for a given `p` would be a sequence at fixed `n` with odd girth at least `n`, positive `eps` tending to zero and `ed(G)/(eps^p N^2)` tending to infinity.

4. Is `12/49` the true slope in Section 4.2? Falsifier: a triangle-free graph with `D_2/N^2 > 1/49 + (12/49) S`.

5. Does the `N^2/25` bound hold for all triangle-free graphs? This is Erdos Problem 23, OPEN. Falsifier: any triangle-free graph with `D_2 > N^2/25`.

## 7. Verification receipt

**Exactness audit.** A syntax-tree scan found no `assert` statements, no floating-point literals and no calls to `float`, `round`, `math.sqrt` or `math.log`. Failed checks raise `RuntimeError`. Certificate and receipt JSON is decoded strictly: decimals, exponents, `NaN`, infinities, duplicate keys and booleans in place of integers are rejected.

| Run, in each of `-I -B`, `-I -O -B`, `-I -B -W error` | Exit code | Standard error | SHA-256 of standard output, same in all three |
|---|---|---|---|
| no option | 0 | empty | `4a7cd7bcad099e838bba178ae1ed84e27f9ca468d9c21a9058c7feda0e150531` |
| `--check-only` | 0 | empty | `4a7cd7bcad099e838bba178ae1ed84e27f9ca468d9c21a9058c7feda0e150531` |
| `--self-test` | 0 | empty | `c42abd0edcde0cb33155152d4a0ecdfd1c9c4a2b47c608a529c03a5bb32a4c75` |

| File | SHA-256 |
|---|---|
| `probe_erdos23_neighbors.py` | `bd969f16f62327684c96e929b52b91279c248867257eff58fd6aa32e03af01db` |
| `ERDOS23_NEIGHBORS_CERT.json` | `f9c071eb5f8baacfbff3a9734a401fd57ef956f83948a254e85d8a53372cc947` |

The JSON file is a receipt; the certificates are embedded in the script. Only `--write-cert` writes the receipt. The other modes are read-only.

**Tamper tests.** `--self-test` rejected 57 of 57 altered inputs. They include float and exponent JSON numbers, a negative pentagon multiplier, wrong digests, missing or short matrix rows, rank-deficient bases, a negated diagonal entry, a diagonal entry raised by `10^9`, scaled multipliers that break the slack, and altered receipts.

Digests were recomputed except in the digest cases, so the structural and arithmetic checks did the rejecting. A diagonal entry raised by 1 with a new digest is accepted, correctly: it is a different valid certificate.

**Who checked what.**

| Layer | Coverage |
|---|---|
| Lean kernel, earlier development | Theorem A, `C_7` sharpness, and the `1/60000` form of Theorem B only. Not rebuilt for this note or by the audit |
| Blinded audit, separate exact Python | all four certificates, 59417 labelled colourings and 777 patterns at `k = 4`, the 73 tight patterns, constants 650 and 2942, all 19 screened graphs |
| Written proof only | the passage from certificates to graphs, the equality classification in Section 3.2 and the edit bound in Section 3.3 |
| Neither | numerical discovery logs, and the order-6 pseudo-distribution behind wall L2 |

The audit examined the previous script version. The four certificate digests are unchanged, but the added validation code has not been separately audited.

**Lens numbering.** The script and this file use the same numbering: U-1 the `k = 4` bound, U-2 equality, stability and dual comparison, U-3 five-cycle threshold and trade-off, U-4 max-cut form and screening, U-5 cross-pillar audit.

**Limits.** No statement about `n = 9`, the constant `1/50500`, the trade-off curve, the equality classification or the edit bound is Lean-checked.
