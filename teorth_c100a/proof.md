# A unit-pair perturbation for triangle avoidance

Write $d$ for the density of a periodic measurable set avoiding all triples of points at pairwise distance one. The argument will give

$$
d^2+93545443012d-51104240995\le 0.
$$

This suffices for upper Banach density. Choose squares of side lengths $L_j\to\infty$ whose area fractions tend to the upper Banach density, approximating the supremum over translations within $1/j$. Cut out each square, take it half-open and repeat its intersection with the set on the square lattice of period $L_j+2$. Points in distinct copies have distance at least two, so avoidance persists. The extra factor $L_j^2/(L_j+2)^2$ tends to one. Continuity gives the same weak polynomial inequality in the limit.

## The finite scores

A vertex $(a,b,c,e)$ represents the point

$$
\frac1{36}\big(a+b\sqrt{33},\sqrt3(c+e\sqrt{33})\big).
$$

For a difference vector in this notation, 1296 times the squared distance has coefficients $(a^2+33b^2+3c^2+99e^2,2ab+6ce)$ in the basis $1,\sqrt{33}$. Unit edges have coefficients $(1296,0)$. A binary occupation mask is admissible if it contains no complete triangle of unit edges. Two occupied endpoints of a unit edge are allowed.

Each probe has a score consisting of singleton weights times the corresponding bits, pair weights times the products of the bits, and signed table lookups. The low bit of a table index corresponds to the first vertex in the ordered copy. An omitted entry is zero. For each transfer add `w_u` times its table on each copy in `u_list` and subtract `w_v` times the same table on each copy in `v_list`. The data give 360 such transfers with 183,332 nonzero entries.

| Probe | Vertices | Unit edges | Unit triangles | Attaining mask | Maximum |
|---|---:|---:|---:|---:|---:|
| X36 | 36 | 104 | 48 | 64619385785 | 17526406012 |
| D36 | 36 | 109 | 46 | 48836857963 | 17469176851 |
| D19_refl33 | 33 | 99 | 38 | 8352277983 | 16108658132 |

The independent search partitions the vertices into a centre and two wings of sizes $(14,11,11)$, $(10,13,13)$ and $(5,14,14)$ respectively. It checks that no score term meets both wings. Assign centre-only terms to the left. For each fixed centre mask, enumerate each wing separately and discard occupations violating a triangle contained in that wing and the centre. For each triangle meeting both wings, give each of the three blocks a bit indicating whether all its vertices in that triangle are occupied. This bit is one for an empty intersection. The three bit strings have bitwise AND zero exactly when every remaining triangle is avoided.

Keeping the largest score at each wing signature therefore preserves the maximum when compatible signatures are joined. This checks the upper bound on each score. Direct substitution of the three masks checks attainment. The integer accumulator is protected by summing the largest absolute entry in each local table, including singleton and pair terms, before enumeration.

## Averaging

Let $f$ be the periodic indicator. Place each finite configuration by a Haar-uniform orthogonal map, including reflections, followed by a uniform translation modulo the period lattice. A fixed translation of the configuration before placement is absorbed by the uniform translation conditional on the orthogonal map. A fixed rotation or reflection is absorbed by Haar invariance. These averages are well defined for Lebesgue-measurable sets, since a null change in $f$ affects any one of the finitely many sampled vertices on a set of placement measure zero.

Each transfer has identical ordered squared-distance matrices across all its copies. Subtracting the first point gives equal Gram matrices by polarisation, so an isometry carries one ordered copy to any other, even if the points are collinear. The two multiplicities times their numbers of copies agree. Thus every transfer has mean zero. The new tables use six matchings within X36, thirteen within D36, five within D19_refl33 and seven between D36 and D19_refl33. Their arities range from 12 to 15. The old tables have arity at most 11.

Write $F(r)$ for the expected product of bits at distance $r$. Each singleton has mean $d$. A further score is obtained from signs $b_i$ and $S=\sum_i b_i X_i$ by taking

$$
\frac{S(1-S)}{2}
=-\sum_{i:b_i=-1}X_i-\sum_{i<j} b_i b_j X_iX_j\le 0.
$$

The sign follows from integrality of $S$. Both verifiers also check the expansion exhaustively on all 111,920 assignments across the nineteen rows. Eleven are alternating arithmetic progressions. The other eight use a centre and two concentric, equally oriented equilateral triangles, in that order with signs $+,-,-,-,+,+,+$. Their coordinates in the basis $(1,\exp(2\pi i/3))$ are the origin and the multiples of $(1,0),(0,1),(-1,-1)$ at each listed radius. The squared norm in these coordinates is $x^2-xy+y^2$.

Add these inequalities with the positive integer multipliers in [patch.json](patch.json). Averaging gives

$$
Kd+\sum_r W_r F(r)\le B,\qquad G=\sum_r W_r.
$$

| Contribution | $K$ | $G$ | $B$ |
|---|---:|---:|---:|
| Finite probes | 102982223634 | -9436780621 | 51104240995 |
| Auxiliary rows | -5600739952 | 5600739952 | 0 |
| Total | 97381483682 | -3836040669 | 51104240995 |

## How the weights were chosen

The predecessor's $K+G$ was 93483544013. Since each sign vector sums to one, setting all bits to one in the auxiliary identity gives zero. The auxiliary weights can change the shape of the spectral function without changing $K+G$. This suggests searching for room to raise $W_1$ and spending that room on the finite scores.

The discovery search used numerical linear programming to select a small support and candidate frequencies. For reproducibility, [basis.py](basis.py) solves the restricted programme again over the rationals. Define the cost of a pair column $w$ at $t$ by

$$
C_t(w)=\sum_r w_r(1-J_0(rt)).
$$

Use the original finite pair column $w^0$, the nineteen auxiliary pair columns $w^j$ at multiplier one and a last column supported at radius one with coefficient one. For nonnegative variables $x_j$, maximise the last variable subject to

$$
\sum_j C_t(w^j)x_j\le -C_t(w^0)
$$

at the nineteen rational frequencies `cuts` divided by $10^9$. The last constraint uses the cost $\sum_r(w_r+|w_r|/\sqrt{8192r})$ on each column, with the unit charge increased to $1013/1000$ and the right side decreased by 30,000,000. This bounds the tail by the triangle inequality. After multiplication by $10^{12}$, round costs up and right sides down with Arb.

For the resulting matrix $M$, right side $h$ and last coordinate vector $e$, solve $Mx=h$ and $M^Ty=e$ exactly. Both solutions are positive and $e^Tx=h^Ty$, proving optimality for this restricted programme. Rounding each component down gives the stored auxiliary multipliers and a unit increment of 61,939,350. The actual increment is 61,899,000, or 219,500 per existing unit pair in the finite score lists. Rounding alone gives no proof of spectral feasibility. The final check below uses the actual integer weights throughout.

Within each probe, a search over nearly maximising masks redistributed singleton and pair coefficients while preserving the resulting sums by distance. Each edit in `delta` is a triple of two indices and a signed integer increment. Equal indices indicate a singleton. An exact enumeration of overlaps matched ordered segments with the same length and compared the dot products and signed areas of each further point relative to the segment, allowing either common orientation. The seven-point Moser spindle already has full embeddings in D36 and D19_refl33, so I kept the three probes. The search added transfer entries on larger overlaps and removed entries when deletion preserved the score bound. The 31 new tables retain 261 entries and reduce the sum of maxima from 51104256748 to 51104240995. Only the final scores and the full maximisation enter the proof. No optimality over all probes or transfers is assumed.

## The spectral inequality

Use normalised area on the period torus with reciprocal frequencies $\xi$ in radians per unit length. Parseval applied to translates of the real indicator gives the autocorrelation Fourier series with coefficients $|\widehat f(\xi)|^2$. Their sum is $d$, so averaging the series term by term over directions is justified. The angular mean of $\exp(i r|\xi|\cos\theta)$ is $J_0(r|\xi|)$. The zero frequency has weight $d^2$. Consequently, with $H(t)=\sum_r W_r J_0(rt)$ and $A=-3836040670$,

$$
\sum_r W_r F(r)=Gd^2+\sum_{\xi\ne 0}|\widehat f(\xi)|^2 H(|\xi|)
\ge Gd^2+A(d-d^2)
$$

provided $H(t)\ge A$ for all nonnegative $t$.

Here is the bound used by the independent checker. Differentiating the angular integral gives $|J_0'|\le 1$ and $|J_0''|\le 1/2$. The Bessel equation gives $u''+p u=0$ for $u(x)=\sqrt{x}J_0(x)$ and $p(x)=1+1/(4x^2)$. Hence

$$
(u'^2+p u^2)'=p'u^2\le 0.
$$

At one the energy is $(J_0(1)/2-J_1(1))^2+5J_0(1)^2/4<1$, checked in Arb. Thus $|J_0(x)|\le x^{-1/2}$ for $x\ge1$. For the tail, every $8192r$ is at least one, giving

$$
H(t)\ge-\sum_r\frac{|W_r|}{\sqrt{8192r}}>-3781924429>A
\qquad(t\ge8192).
$$

On a block starting at $a$, bound $|H''|$ by summing $|W_r|r^2/2$. Whenever $ar>1$, the equation $J_0''=-J_0-J_0'/x$ allows replacing the factor $1/2$ by the smaller of $1/2$ and $(ar)^{-1/2}+(ar)^{-1}$. Call the resulting bound $M_a$. On a subinterval of length $h$, the error of the linear interpolant is at most $M_a h^2/8$. Subtract this from the smaller lower endpoint enclosure and bisect until the result exceeds $A$. The 144-bit Arb check covers $[0,8192]$ with 8,055 subintervals and every resulting lower bound exceeds $-3836040669.524$.

## Clearing the bound

Substitution gives $(G-A)d^2+(K+A)d\le B$. The left side is strictly increasing on $[0,1]$. Write $q=546303906949/10^{12}$. The value of $10^{24}(q^2+93545443012q-51104240995)$ is

$$
29078249135741650488601>0.
$$

The polynomial is negative at $q-10^{-12}$. Wright's polynomial $1027q^2+93483542986q-51089706654$ is also negative at $q$, so the improvement holds against the earlier exact positive root.
