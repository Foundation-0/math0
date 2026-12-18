# How many sums have exactly $j$ representations?

If two edges in Cinna Davis's construction have the same sum, assigning them different slots separates their lifted sums. What happens if they share a slot? Each edge then fills almost the entire **same** set of integers. We can therefore prescribe how many times a sum is represented, in distribution, and still make the difference set negligible.

[Davis's proof candidate](https://github.com/1337isnot1337/solved-conjectures/tree/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-819-quasi-sidon/sharp) gives the matching construction for [Erdős 840](https://www.erdosproblems.com/840) and a [variational formula](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-819-quasi-sidon/sharp/curve.md) for the largest total number of sums in [Pikhurko's Problem 11](https://pikhurko.github.io/E/Pikhurko06dm.pdf#page=9). Here the distribution of the summands and the distribution of each finite multiplicity are simultaneous constraints. The construction assumes Davis's sparse difference lemma. The [source review](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-819-quasi-sidon/sharp/REVIEW.md) describes the verification status. The necessity argument is independent.

## The two inequalities

Fix $c>0$. For $A\subseteq\{1,\ldots,N\}$ of size $k\sim c\sqrt N$ let $r(s)$ count pairs $a\le b$ in $A$ with $a+b=s$. Set

$$
 \mu_N=\frac1k\sum_{a\in A}\delta_{a/N},\qquad
 \nu_{j,N}=\frac1N\sum_{r(s)=j}\delta_{s/N}\quad(j\ge1).
$$

**Claim.** A probability measure $\mu$ on $[0,1]$ and finite positive measures $\nu_j$ on $[0,2]$ occur as simultaneous weak limits along all large integers $N$ if and only if

$$
 \sum_{j\ge1}\nu_j\le dx,\qquad
 \sum_{j\ge1}j\nu_j\le \frac{c^2}2\,\mu*\mu. \tag{1}
$$

Zero measures are allowed. One can also require $|A-A|=o(N)$, and prescribe any sequence of cardinalities $k\sim c\sqrt N$.

For necessity, sum up to any fixed index. Each integer contributes to at most one class, and the measure of all unordered pairs is exactly

$$
 \sum_{j\ge1}j\nu_{j,N}
 =\frac{k^2}{2N}\mu_N*\mu_N+\frac1{2N}\sum_{a\in A}\delta_{2a/N}.
$$

Test against nonnegative continuous functions, pass to the limit and then increase the index. This proves (1). In the unweighted sum the tail beyond $J$ has mass at most $k(k+1)/(2N(J+1))$, so the distinct sums converge to $\sum_j\nu_j$. In the weighted sum, the difference between the two sides of the second inequality is exactly the weak limit of the pairs on sums of multiplicity greater than $J$, taking $N\to\infty$ first and then $J\to\infty$.

For example take $c=2$, $\mu$ uniform, $\tau(x)=\min(x,2-x)$ on $[0,2]$, and $\nu_1=\nu_2=\tau(x)\,dx/2$ with all higher limits zero. The construction gives $N+o(N)$ distinct sums. Half have one representation and half have two, up to $o(N)$ errors, yet a quarter of the pairs concentrate on sums of unbounded multiplicity in the iterated limit.

For a quasi-Sidon family the deficit $\binom{k+1}{2}-|A+A|$ is $o(N)$. Since $j\le2(j-1)$ for $j\ge2$, all but $o(N)$ pairs have a unique sum. Thus a prescribed $\mu$ is attainable in this regime exactly when

$$
 \frac{c^2}2\mu*\mu\le dx.
$$

Sufficiency takes $\nu_1=(c^2/2)\mu*\mu$ and the remaining measures zero. This recovers the measure constraint behind [Johnson's upper bound](https://doi.org/10.5281/zenodo.24760300) and Davis's coefficient, and allows a prescribed limiting distribution even if it is singular. The conclusion concerns averages on the scale of the whole interval. It gives no uniform bound on the exceptional multiplicities. [Nathanson's inverse problem](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2004-104.pdf) instead prescribes the values at individual integers for an infinite basis.

## Reduction to finitely many continuous targets

It suffices to approximate the first $J$ measures against finitely many continuous tests to arbitrary accuracy. Use successively larger finite portions of a countable uniformly dense family of tests on the two compact intervals and increasing thresholds for $N$. All measures have bounded mass.

Discard the targets beyond $J$. Smooth $\mu$ by a continuous probability density $u$ supported in $[0,\epsilon]$ and each $\nu_j$ by $u*u$. Push all these measures forward by $x\mapsto x/(1+\epsilon)$ and divide the pushed sum measures by $1+\epsilon$. The factor cancels the dilation of Lebesgue density in (1), and only decreases the weighted side relative to the convolution square. This preserves (1), gives continuous densities and tends weakly to the original data.

Replace the smoothed point density by its averages $\rho$ on $L$ equal intervals. The point density converges uniformly up to endpoint conventions, so the new pair density $a=(c^2/2)\rho*\rho$ converges uniformly to the former one $a_0$. Multiply each smoothed sum density by $\min(1,a/a_0)$ where $a_0>0$ and take zero elsewhere. These functions are continuous even at zeros of $a_0$, since the original densities there are bounded by $a_0$. The weighted loss is at most $\|a-a_0\|_\infty$ pointwise. We may now fix $L$, step masses $w_i$ for $0\le i<L$, and nonnegative continuous targets $h_j$ with

$$
 \sum_{j=1}^J h_j\le1,\qquad \sum_{j=1}^J jh_j\le a.
$$

## Placing the summands

We use the following input from [Davis's sparse difference lemma](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-819-quasi-sidon/sharp/sparse.md). For each fixed $t\ge4$ there are arbitrarily large $Q$ and $t$ labelled subsets $D_i$ of $\mathbb Z/Q\mathbb Z$, each of size $n\sim\sqrt Q$. For distinct labels all but $o(Q)$ pairs in $D_i\times D_l$ have a unique sum within that product. For every pair of labels, including equal ones, $|D_i-D_l|=o(\varphi(Q))$. This is the only external construction lemma assumed here.

Follow [Davis's placement](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-819-quasi-sidon/sharp/packing.md) and retain the multiplicities before capping. With $M=LQ$, put

$$
 g=\left\lceil\frac{t^2}{Lc^2}\right\rceil,\qquad
 H_{i,x}=Qd_i+[Ux+b_i]_Q\quad(x\in D_i).
$$

Here $U$ is a uniform unit modulo $Q$, the $b_i$ are uniform residues, the $d_i$ have law $w$, and all choices are independent. Brackets choose representatives from zero to $Q-1$. A mark $H_{i,x}$ labels one vertex. Join the unique pairs from distinct labels, with $e_0\sim\binom t2 Q$ edges for fixed $t$. Let $Z_s$ count edges of integer mark sum $s$ and $x_s=(s+1)/M$ for $0\le s\le2M-2$.

Conditional on $U$, two marks in an edge are independent discrete samples of the step law on the grid. The $r+1$ ways for two residues to sum to $r$ and $Q-1-r$ ways to sum to $Q+r$ interpolate the adjacent convolution values linearly. Hence

$$
 \mathbb E(Z_s\mid U)=\frac{e_0}M(\rho*\rho)(x_s),
 \qquad \operatorname{Var}(Z_s\mid U)=O(t^3).
$$

Indeed each label pair contributes at most one by modular uniqueness, and disjoint label pairs give independent contributions. The variance counts only pairs of contributions sharing a label. Thus the expected value of

$$
 \frac1M\sum_s |Z_s/g-a(x_s)| \tag{2}
$$

tends to zero by taking $t$ large and then $Q$ sufficiently large. The fluctuation costs $O(t^{3/2}/g)$ and $e_0/(Mg)$ approaches $c^2/2$ in this choice of parameters. The mean of any fixed continuous test over $H_{i,x}/M$ also has conditional variance $O(1/t)$ by independence across labels. Its expectation is the grid average under the step law.

Partition mark sums into consecutive buckets of $B\ge2$ integers with uniformly random origin modulo $B$. Delete edges with sums last in a bucket, losing $e_0/B$ in expectation. Also delete an edge $vw$ if two edges $vz',wv'$ have sums differing by less than $B$ unless both equal $vw$. For clarity, the latter deletion costs $o_{t,B}(Q)$ in expectation. Write $v=(i,x),w=(l,y)$ and let $i',l'$ be the labels of $v',z'$. The condition implies for some $|\delta|<B$

$$
 U(x-y)+b_i-b_l-\delta\in U(D_{i'}-D_{l'})+b_{i'}-b_{l'}\pmod Q.
$$

For a changed ordered label pair a nonzero translation coefficient of magnitude at most two bounds the probability by $2|D_{i'}-D_{l'}|/Q$. For unchanged labels and $\delta\ne0$, the random $U^{-1}\delta$ has point probabilities at most $|\delta|/\varphi(Q)$. For unchanged labels and zero shift, uniqueness of the two other sums forces both edges to equal $vw$. There are only finitely many label and shift choices for fixed $t,B$. Consequently each remaining bucket is a matching and the endpoints of any edge share only its own bucket among their incident buckets.

Delete all vertices in mark collisions. The expected number is $O(t^2)$ because two different labels give coincidence probability at most $1/Q$ and each label has distinct marks. Remove isolated vertices as well. The total number of absent edges relative to the original complete graph is $o((tn)^2)$ for suitable choices as $t,B$ increase and then $Q$ is sufficiently large. This includes pairs within a label. Thus only $o(tn)$ vertices are lost. The same choices give the test estimates and (2) with the surviving counts $Z'_s$, since every lost edge changes (2) by at most $1/(Mg)$ and $Mg\asymp(tn)^2$. Formally, minimize the sum of the nonnegative errors in the finitely many tests, (2), and the fraction of missing edges, using the expectation estimates.

## Reusing a slot

Here is the modification of [Davis's integer lift](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-819-quasi-sidon/sharp/lifting.md). Freeze the graph and assign **any** slot $\ell\in\{0,\ldots,g-1\}$ to each edge, allowing repeats at a given $s$. Orient every edge. We give the construction because the usual injective conclusion alone would not justify sharing slots.

Pad the list of incident buckets to $b\ge2|V|+2$ buckets and use $2b+1$ rows, two per bucket and a final row. At vertex $v$ take $b$ integer variables $X_v=(T_v,Z_{v,1},\ldots,Z_{v,b-1})^t$. In a matrix $U_v$ with these columns put the zero form in the slot row of each incident bucket, and $T_v$ or zero in its position row according as $v$ is left or right. The matching condition makes this consistent. Other bucket rows are free. Make the last row bring the sum of all rows to $T_v$.

For each edge $vw$ delete its slot row from $[U_v\ U_w]$, giving a square matrix $W$. These matrices can all be made nonsingular at once. For one edge the position row and the sum of rows recover both $T$ coordinates. The other $2b-2$ bucket rows on the remaining columns admit a permutation matrix. Indeed no other bucket is incident to both vertices, and at most $2(|V|-1)\le b-1$ rows are forced to use either particular side. Place those first and complete arbitrarily. Thus each determinant is a nonzero polynomial and their product is nonzero somewhere on the integer lattice by the univariate root bound applied successively.

Index rows by $i=0,\ldots,2b$. Choose a positive common multiple $D$ of $(2b+1)!$ and all absolute determinants. As $p\equiv1\pmod D$ grows, set $m_i=p+iD$, $P=\prod_i m_i$, $q=\lfloor\sqrt{p/g}\rfloor$. A common prime divisor of two moduli would divide $D$, hence they are pairwise coprime. For each $W$ let $\Lambda$ be diagonal with the retained moduli. Then

$$
 \ker(X\mapsto WX\bmod\Lambda)
 =W^{-1}\Lambda W\mathbb Z^{2b}=(pI+J_W)\mathbb Z^{2b}.
$$

In fact $J_W=W^{-1}\operatorname{diag}(iD)W$ on the retained indices is integral by divisibility. The displayed lattice lies in the kernel and has index $\det\Lambda$. The residue map is onto by invertibility of $W$ modulo every retained modulus and the Chinese remainder theorem, giving equality. Every nonzero kernel vector has sup norm at least $p-H$, where $H$ is the largest absolute row sum among the $J_W$.

Give each vertex an extra variable $0\le r_v<q$. In each incident slot row add the offset $r_v$ on the left or $\ell q^2+qr_v$ on the right. Balance the sum of offsets to zero in the final row and use zero elsewhere. Denote the resulting vector by $Y_v=U_vX_v+O_v(r_v)$. Take the integer

$$
 L_v=PH_v+\sum_i(P/m_i)Y_{v,i}.
$$

For $X_v\in[0,p)^b$ the entries of $Y_v$ are $O(p)$, with constants depending on the fixed graph and matrices. Their sum is $T_v$, so $|L_v/P-H_v-T_v/p|\le K/p$ for a fixed $K$. Restrict every component of $X_v$ to $[C_0,p-C_0)$ for an integer $C_0>2K+H+2$. Each vertex supplies

$$
 F=q(p-2C_0)^b\sim\sqrt{P/g}
$$

inputs in its own marked interval $[PH_v,P(H_v+1))$.

Given the sum $S=L_v+L_w$ of an oriented edge, $\lfloor S/P\rfloor$ identifies the bucket, since the exact mark sum $s$ avoids its last position. Reduce $S$ modulo each modulus and divide by the corresponding unit $P/m_i$ to read the row residues. The slot and position rows, indexed by $u,z$, give respectively

$$
 \ell q^2+r_v+qr_w <gq^2\le m_u,\qquad T_v<m_z.
$$

These determine the slot, both extra variables and $s=\lfloor S/P-T_v/p\rfloor$, since $T_w$ stays clear of the endpoints. Given the edge as well, subtract both offsets. The kernel bound recovers the remaining inputs. Thus each edge produces $F^2$ distinct sums and each vertex gives $F$ distinct points by using any incident edge. Marks are distinct, so the point sets are disjoint.

The crucial count is now exact. Fix a mark sum $s$ away from the last position of its bucket and a slot $\ell$. For each of $q^2$ choices of the extra variables and $p$ possible values $0\le T_v<p$, impose the two row residues and

$$
 P(s+T_v/p)\le S<P(s+1+T_v/p).
$$

The interval has length $P$. The residue conditions specify one class modulo $m_u m_z$. Consequently the set of allowed integers has size

$$
 R_{s,\ell}=q^2p\,\frac{P}{m_u m_z}=(1+o(1))F^2. \tag{3}
$$

The choices are disjoint by the two residues. These sets for different $(s,\ell)$ are also disjoint by the bucket and floor rules. Every edge assigned to this slot fills exactly $F^2$ of the allowed integers. For a group of $j$ edges at least $R_{s,\ell}-j(R_{s,\ell}-F^2)$ integers occur on all $j$ edges. This is why sharing a slot controls multiplicity even though the endpoints of different edges use different matrices.

## Assigning multiplicities

For each $s$, request $d_{s,j}=\lfloor(g-1)h_j(x_s)\rfloor$ slots with $j$ edges apiece. There are at most $g-1$ requested slots. If too few edges are available, drop whole slots until the demand fits. The number dropped is at most

$$
 \left(\sum_j j d_{s,j}-Z'_s\right)_+\le |g a(x_s)-Z'_s|
$$

because each drop removes at least one unit of integer excess. Assign the requested groups that remain and put **all** surplus edges at $s$ into the one reserved slot. For each fixed $j$ the resulting number of requested groups divided by $g$ approximates $h_j(x_s)$ in mean absolute error over the grid, by (2) and rounding. The reserved slots together affect at most $O(MF^2)$ integers by (3), regardless of the number of edges in them.

Translate all points by one into $[1,MP]$. Each group of $j$ edges gives $(1+o(1))F^2$ sums of multiplicity $j$ among graph edges, up to $o(F^2)$ exceptions by (3) as $p$ grows with graph fixed. Missing edges and within-vertex pairs can affect at most $o((tn)^2)F^2$ sums as the graph errors vanish. Each sum from $s$ lies within $O(1/M)$ of $x_s$ after scaling by $MP$. Since $F^2/(MP)\sim1/(Mg)$, the reserved slots cost $O(1/g)$ in normalized measure. Continuous testing therefore gives the Riemann sums for $h_j\,dx$ up to errors tending to zero. The point tests are preserved for the same reason and the point count divided by $\sqrt{MP}$ is asymptotic to $tn/\sqrt{Mg}$, approaching $c$.

For fixed $t,B,L$, the mark differences occupy at most $2\sum_{i,l}|D_i-D_l|=o(Q)$ integers, since each residue difference has at most two lifts within a given label pair. Each such integer gives fewer than $2P$ possible point differences. Choosing $Q$ sufficiently large therefore ensures $|A-A|/(MP)$ is arbitrarily small.

Finally $P$ on the progression for $p$ has successive ratios tending to one. For each fixed graph choose the largest $P$ with $MP\le N$, so $MP/N\to1$. Choose the graph for each tolerance before choosing its threshold for $N$. The diagonal choice described above now gives all the required limits. Adjusting the cardinality by $o(\sqrt N)$ changes $o(N)$ pairs and differences and preserves every limit. This proves the claim subject to the stated sparse difference input.

## A finite example with two adjacent sums

[The finite check](profiles.py) uses one bucket and eight disjoint edges. Here the two columns of the retained matrix are already the coordinate vectors, so no padding is needed. Take the pairwise coprime moduli $37,39,41$ and $g=4$, $q=3$. For an edge from mark $a$ to mark $b$ with slot $\ell$, the three rows are

$$
 (r,T,-r),\qquad (u,0,T'-u),\qquad u=9\ell+3r'.
$$

Each extra variable ranges from zero through two and each position from two through 34. The check verifies the location and carry bounds directly. For mark sum 18 the four slots receive $1,2,3,0$ edges and for 19 they receive $0,1,0,1$. All edges within any one slot at one sum fill the same 9,801 integers out of 13,653 allowed by (3).

The edge pairs give 49,005 distinct sums and defect 29,403. Including every pair of the 1,584 points gives 411,152 distinct sums and defect 844,168. The difference matters because a matching alone loses many pairs. The asymptotic proof uses a graph missing a vanishing fraction of all edges. The independent check scans the allowed residue classes and squares the point polynomial by separating offsets from position variables.

## A sharp price for singles and triples

For instance, suppose $k\sim\sqrt{8N}$ and the empirical point law tends to the uniform distribution. Give a sum one point for a single unordered representation, two for exactly three, and zero otherwise. Then

$$
 \limsup_{N\to\infty}\frac{\#\{s:r(s)=1\}+2\#\{s:r(s)=3\}}N
 \le \frac{11}{4}.
$$

This upper bound is unconditional. It is attained in the limit using the sparse difference input above. Indeed, take a subsequence realising the limsup and extract weak limits of the two sum measures by compactness. Their densities $u,v$ satisfy $u+v\le1$ and $u+3v\le a$ almost everywhere by (1), with $a=4\min(x,2-x)$. For any nonnegative prices $p,q$ satisfying $p+q\ge1$ and $p+3q\ge2$,

$$
 u+2v\le p(u+v)+q(u+3v)\le p+qa.
$$

The three price pairs $(0,1),(1/2,1/2),(2,0)$ give the envelope $\min(a,(1+a)/2,2)$. Linear interpolation of $(a,u,v)$ through $(0,0,0),(1,1,0),(3,0,1),(4,0,1)$ attains it. Set all other finite multiplicity densities to zero, so that the remaining pair mass on $a>3$ goes to unbounded multiplicities. Integration over the two halves gives $\tfrac12\int_0^4\min(a,(1+a)/2,2)\,da=11/4$. [The rational check](defect.py) verifies primal and dual feasibility and equality at both ends of every segment, then independently enumerates the feasible vertices at the four unit interval midpoints.
