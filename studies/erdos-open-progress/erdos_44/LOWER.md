# Extending every fixed prefix beyond the separated-block bound

Fix a Sidon set $A\subseteq[1,N]$ of size $k$. Write $F_A(M)$ for the maximum size of a Sidon extension in $[1,M]$ agreeing with $A$ through $N$, with $N$ implicit. All limits below keep $N,A$ fixed.

## Results

For $k\le 2$ there are extensions with $F_A(M)\ge (1-o(1))\sqrt M$ along an unbounded sequence. For $k\ge 3$, put $r=k-2$. For every fixed $0<\delta<1$,

$$
\limsup_{M\to\infty}\frac{F_A(M)}{\sqrt M}
\ \ge\ \frac{1-D_r(\delta)}{\sqrt{2-\delta}},
\qquad
D_r(\delta)=\int_0^{\delta/2}
 \left[1-\left(1-u-\frac{1-(1-u)^r}{r}\right)^r\right]du.
$$

In particular, at $\delta=1/(2r)$ the bound is at least

$$
\frac{1+1/(16r)}{\sqrt 2}.
$$

The same bounds hold for the new elements alone. This improves the coefficient $1/\sqrt 2$ from separating the old and new sums by a full block length. The gain here tends to zero as the prefix grows.

We give two proofs with different strengths. The first, elementary, gives $(1+1/(16k))/\sqrt2$ for every $k\ge1$. The second uses two prescribed points in the modular construction and a two-stage choice of deletions. The latter uses a standard Weil character sum estimate.

## Preliminaries

A set is Sidon exactly when each nonzero ordered difference of two elements occurs at most once. Rearrange a sum equality into a difference equality, or reverse this operation. This equivalence includes pairs with repeated summands.

For a prime $p$, put $m=p(p-1)$, fix a primitive element $g$ of $\mathbb F_p^\times$, and use the Chinese remainder isomorphism

$$
n\bmod m\longmapsto(n\bmod p,g^n)
\in \mathbb F_p\times \mathbb F_p^\times,
$$

where the group operations are addition and multiplication, respectively. The preimage $S$ of the diagonal $(t,t)$, $t\ne0$, is a modular Sidon set of size $q=p-1$. Indeed a nonzero group difference $(t-v,t/v)$ of two diagonal points determines both because $t/v\ne1$. This is the Ruzsa construction. Adding a constant in the first coordinate and multiplying by a nonzero constant in the second always gives another isomorphism followed by translation, so its diagonal preimage remains modular Sidon.

Set $T=\lfloor(1-\delta)m\rfloor$, $M=T+m-1$. For large $p$, $T>2N$. Use a modular Sidon set of size $q$ lifted into the block $[T,T+m-1]$. Sums of two old elements are smaller than any sum involving a new element. For each positive difference in $A-A$ there is at most one pair in the lifted block with that difference. Deleting one endpoint of each such pair costs at most $\binom{k}{2}$ elements and prevents every nontrivial equality between two mixed sums. The only other conflicts have the form

$$
(T+x)+(T+y)=(T+z)+a,\qquad a\in A,\quad x,y,z\in[0,m-1].
\tag{1}
$$

Given a modular solution, (1) holds in the integers exactly when $x+y<m-T+a$. The lower endpoint constraint holds automatically as $T>a$.

## Elementary averaging

Take $S$ as above, represented in $[0,m-1]$. The points $s/m$ for $s\in S$ become uniformly distributed modulo one. In fact, for every fixed nonzero integer $h$ and $m>|h|$, the squared modulus of $\sum_{s\in S}\exp(2\pi i h s/m)$ is at most $q-1+(m-1-q(q-1))$. Expand the square, count the $q$ zero differences, and subtract the missing nonzero differences from the full nonzero character sum $-1$. The bound is $O(q)$, so the Fourier criterion for equidistribution applies. Independent samples converge jointly to independent uniform points by the same criterion, since their Fourier coefficients multiply.

Choose a uniform shift $c$ modulo $m$ and use the lift $T+[S+c]_m$, where brackets denote least nonnegative representatives. For $a\in A$ and an ordered triple $s,t,v\in S$, exactly one $c$ makes the corresponding $x,y,z$ solve (1) modulo $m$. It gives

$$
c\equiv a-T+v-s-t,\quad
x=[a-T+v-t]_m,\quad y=[a-T+v-s]_m.
$$

As the triple varies, $(x/m,y/m)$ tends to independent uniform coordinates on the two-dimensional torus. This follows by taking the indicated linear images of the product distribution, or by conditioning on the limiting value of $v/m$. The changing translation $(a-T)/m$ has a limit. The boundary of the limiting triangle has area zero, so the fraction with $x+y<m-T+a$ tends to $\delta^2/2$. The expected ordered count per $a$ is therefore $(\delta^2/2+o(1))q^3/m$. Terms with $s=t$ contribute at most $q^2/m=O(1)$ in expectation. Passing to unordered summands, the expected number of conflicts per $a$ is $(\delta^2/4+o(1))q$.

Take a shift with at most the average total and delete one vertex per conflict, in addition to the bounded difference deletions. Since $M/m\to 2-\delta$ and $q/\sqrt m\to1$, this proves

$$
\limsup_{M\to\infty}\frac{F_A(M)}{\sqrt M}
\ge \frac{1-k\delta^2/4}{\sqrt{2-\delta}}.
\tag{2}
$$

For $k\ge1$, the right side is maximized on $[0,1]$ at $\delta=(4-2\sqrt{4-3/k})/3$ by differentiation. The simpler $\delta=1/(2k)$ gives the stated improvement. Indeed, putting $b=1/(16k)$, the bound times $\sqrt 2$ equals $(1-b)/\sqrt{1-4b}\ge 1+b$, since $(1-b)^2-(1+b)^2(1-4b)=8b^2+4b^3$.

## Anchoring two prescribed elements

For $k\ge2$ write $a_0=\min A$, $L=\max A-a_0$ and $I=\{a-a_0:a\in A\}\setminus\{0,L\}$. Take $p>N+2$ and use the affine identification

$$
n\longmapsto (n-a_0+C, Cg^{n-a_0}),\qquad C=\frac{L}{g^L-1}\in\mathbb F_p^\times.
\tag{3}
$$

Both extremes map to the diagonal, by $C+L=Cg^L$. For $k\le2$ one can lift the diagonal preimage to $[1,m]$ and remove all elements through $N$ except those in $A$. If $k=1$ use $a_0$ equal to its sole element and $C=1$ in (3). For $k=0$ use the original isomorphism. This proves the first assertion.

Now $k\ge3$. Lift the diagonal preimage to $[T,T+m-1]$ and first remove any representatives of residues in $A$ at cost at most $k$. An old point mapping to the diagonal cannot cause (1) because modular Sidonicity would force its residue among the remaining new points. For $i\in I$, let

$$
b_i=i+C,\qquad c_i=Cg^i.
$$

We will choose $g$ so that $b_i\ne c_i$ for every $i\in I$. These are the coordinates of $a_0+i$ under (3). A summand with diagonal parameter $t$ in a modular solution to (1) has a unique possible partner with parameter

$$
f_i(t)=\frac{c_i(t-b_i)}{t-c_i}
      =c_i+\frac{c_i(c_i-b_i)}{t-c_i}.
$$

Indeed, if the partner has parameter $v$, the output parameter of $T+z$ must satisfy $t+v-b_i=tv/c_i$. This yields the formula, and $f_i$ is a nonconstant involution on the projective line. At a pole or zero no such partner exists. For any other nonzero $t$ the nonzero output exists. We analyze the full block before bounded removals and only need to cover conflicts labeled by $I$.

## Independence of partners out to distance two

Here the relevant family of rational functions of $t$ consists of

$$
t,\qquad f_i(t)\ (i\in I),\qquad
f_j(f_i(t))\ (i,j\in I,\ i\ne j).
\tag{4}
$$

For all sufficiently large $p$ one can choose a primitive $g$ so that all these fractional linear functions have distinct poles on $\mathbb P^1$. To see this first regard $g$ as an indeterminate over $\mathbb Q$. We have $c_i\to 0$ and $b_i\to i$ as $g\to +\infty$, so $b_i-c_i$ is not identically zero. The poles in (4) are respectively infinity, the distinct $c_i$, and

$$
f_i(c_j)=\frac{c_j-b_i}{g^{j-i}-1}.
$$

For $j<i$ this last expression tends to $i$, and different $j$ for the same $i$ give distinct values by injectivity. For $j>i$ its leading term is $-i g^{i-j}$, distinguishing all those ordered pairs and separating them from the eventually positive $c_i$. Thus only finitely many nonzero integer polynomials need to stay nonzero after clearing denominators. Apart from finitely many primes, they exclude a bounded number of field elements. There are $\varphi(p-1)$ primitive choices, tending to infinity. For instance $\varphi(n)^2/n\ge 1/2$ by factoring over prime powers.

For a diagonal parameter $t$, let $X(t)$ be $(n-T)/m$ for the unique representative $n$ in the block mapped to $(t,t)$. As $t$ runs uniformly through $\mathbb F_p$, omitting the bounded set of zeros and poles of (4), all the coordinates $X(F(t))$ for $F$ in (4) become jointly uniform on the unit cube.

Here are details of the character sum input. We use the standard mixed Weil bound on the projective line, as in [Perel'muter, Mathematical Notes 5 (1969), 223–227](https://doi.org/10.1007/BF01388632). In the case used here, a sum of $\psi(R(t))\chi(Q(t))$ over the affine line away from zeros and poles of the multiplicative argument and poles of the additive argument is $O(\sqrt p)$ for bounded-degree rational functions, with nontrivial additive character $\psi$, multiplicative character $\chi$, and an additive argument having a simple pole. The simple pole excludes $R=H^p-H+\mathrm{constant}$. The implied constant depends only on degree bounds. The single-partner Ruzsa argument in [Cinna Davis, Erdős–Krückeberg research log](https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/) uses this estimate as well.

Indeed $\exp(2\pi i X(t))$ is a constant of modulus one times $\psi(t)\chi(t)$ for generating characters of the two factors in (3), by the Chinese remainder isomorphism. At fixed nonzero frequency vector $(h_F)_F$ we thus have

$$
R=\sum_F h_F F,\qquad Q=\prod_F F^{h_F}.
$$

For all large primes at least one nonzero $h_F$ remains nonzero in the field, and its unique pole persists in $R$ as a simple pole. The character sum estimate and the Fourier criterion prove the assertion. Discarding any further bounded number of exceptional parameters changes the limiting distribution by zero.

## Two stages of deletions

Regard each conflict (1) labeled by $i\in I$ as an edge between its two summands. Hitting the edges suffices. A diagonal edge requires deleting its sole summand. Per label there are at most two such edges because $f_i$ is a nonidentity fractional linear map. They can be handled separately at bounded cost, or included by using weak inequalities below.

Call an offset $x$ high if $x\ge (m-T+N)/2$ and low otherwise. A conflict cannot have two high summands. Carry out the following operations on the full block for the labels in $I$.

1. Mark every low summand with a high partner in a conflict.
2. Among edges with both endpoints low and unmarked after step 1, mark each smaller summand, including the sole summand of any loop. Compute all these marks simultaneously.

Removing the marked vertices covers every edge. Now apply the bounded removals specified earlier. We count the marks in the limit. The normalized height threshold tends to $\delta/2$, and each normalized conflict condition tends to $X+Y<\delta$, where $X$ is the first coordinate in (4) after applying $X(\cdot)$ and $Y$ the corresponding partner coordinate. Every limiting comparison used here has a null boundary under joint uniform measure, so the limiting probabilities count the actual proportions up to $o(1)$.

Fix the first limiting coordinate $x\in[0,\delta/2)$, and put $u=\delta/2-x$. For each label $i$ its partner coordinate $y$ triggers a mark at $x$ by step 1 if $\delta/2\le y<\delta-x$, of probability $u$. For step 2 consider the candidate event that $x\le y<\delta/2$ and $y$ had no high partner. The reverse $i$-partner of $y$ is $x$, hence low. For each of the other $r-1$ labels the high-partner interval at $y$ has length $\delta/2-y$. Conditional independence in the limiting cube gives candidate probability

$$
\int_x^{\delta/2}(1-\delta/2+y)^{r-1}\,dy
=\frac{1-(1-u)^r}{r}.
$$

The two events for a fixed $i$ are disjoint. Their unions over $i$ describe exactly the condition to be marked, since a step 2 candidate at a vertex already marked in step 1 does not change the union. Conditional on $x$, the different labels use disjoint coordinate groups from (4). Thus the probability of a mark is $1-(1-u-(1-(1-u)^r)/r)^r$. Integrating over low $x$ proves the formula for $D_r(\delta)$.

Finally, $1-(1-u)^r\le ru$, so the marking probability is at most $2ru$ and $D_r(\delta)\le r\delta^2/4$. Substituting $r$ for $k$ in the elementary numerical calculation following (2) proves the explicit gap claimed above. For $r>1$ the two-stage formula gives a strictly smaller loss than that quadratic estimate.

## Finite checks

Run `python3 -I -B lower_check.py` from this directory. The program compares the translation count with explicit shifts for 12 prime and target combinations. It checks the two-stage edge formula by direct summation and tests the finished extensions for three prefixes, three primes and two shifts each. Across the 18 runs it counts 1,912 labeled unordered conflicts and 9,385 retained new elements in total. For $1\le r\le6$ it integrates the displayed marking polynomial by independent Newton and multinomial expansions with rational arithmetic. These checks test finite identities and examples. The asymptotic assertions rely on the proofs above.

## Anchoring three points and using overlaps

One can improve the explicit bound by combining [TRIPLES.md](TRIPLES.md) with the conflict forest in [ANALYSIS.md](ANALYSIS.md). Here $k\ge4$, $r'=k-3$, and $0<\delta\le1$. Put
\[
  E(\delta)=\delta^2/4-(2\delta-1)_+^3/24+(3\delta-2)_+^4/192.
\]
Then
\[
  \limsup_{M\to\infty} F_A(M)/\sqrt M
       \ \ge\ \frac{1-r'E(\delta)}{\sqrt{2-\delta}}.                 \tag{5}
\]
In particular $\delta=1$ gives $151/192$ for **every four-point prefix**, and $\delta=1/(2r')$ gives $(1+1/(16r'))/\sqrt2$ for every $k\ge4$. Also one may take $\delta=(4-2\sqrt{4-3/r'})/3$ to optimize the weaker version with $E(\delta)$ replaced by $\delta^2/4$.

Choose three points of $A$. Use an affine Singer set of odd prime order $q$ whose standard representatives agree with those three points through $N$, for arbitrarily large $q$. Here $m=q^2+q+1$. Lift the same residues to $[T,T+m)$ with $T=\lfloor(1-\delta)m\rfloor$. First discard all values at most $2N$ and all representatives of old residues. The three chosen points cause no conflicts by modular Sidonicity. Handle mixed-pair coincidences at bounded cost as before. Each other old point $a$ is a modular outsider, so its entire modular conflict family has bounded incidence at each vertex. Bounded deletions change the counts of edges, contacts and paths of length two in its intersection graph by $O_N(1)$.

We need the following joint version of the single-point Singer estimate. Use the coordinates of [UPPER.md, Sections 4–5](UPPER.md), with the translation $T$ absorbed into the index map. For the outsider $d=d_a$ let $P=P_d$ and $F=F_d$. The boundary tests on a single point always hold here. Indeed $P(p_i)=p_j$ for $i\ne j$ is impossible since one nonzero term survives in the pairing. A fixed boundary point would force all three to be fixed by Frobenius conjugation and $P$ would be the identity. In odd characteristic a nonsingular symmetric form cannot vanish on every diagonal by polarization. Thus $F$ has degree two, fixes each $p_i$, and sends $P(p_i)$ to $p_i$.

As $X$ runs over the line, the four normalized offset coordinates corresponding to
\[
                    X,\quad P(X),\quad P(F(X)),\quad P(F^2(X))
\]
are jointly equidistributed on the unit cube of dimension four. Indeed the inverse images of the boundary for these maps are respectively the boundary itself, its $P$-image, and the first and second inverse images under $F$ of that $P$-image. They are pairwise disjoint because one forward step from the $P$-image enters the fixed boundary. All maps are nonconstant of degree at most four. At a preimage of $p_1$ for a map with nonzero frequency, the local order of vanishing is between one and four. The tame character argument of Section 5 thus gives nontrivial monodromy for large $m$ and square-root cancellation, uniformly in the choices. This proves the asserted joint distribution.

For this one outsider let $e$ be the number of integer conflict edges, $c$ the number of adjacencies of these edges, and $l$ the number of directed paths of two steps in the intersection forest, oriented toward larger output. Writing $\theta=1-\delta$, one obtains
\[
 \frac{e}{q}\to\frac{(1-\theta)^2}{4},\qquad
 \frac{c}{q}\to\frac{(1-2\theta)_+^3}{12},\qquad
 \frac{l}{q}\to\frac{(1-3\theta)_+^4}{48}.
\]
Indeed the first edge has the first two coordinates as summands. Each subsequent edge takes the last output and the next displayed coordinate as summands. After $j$ edges its output offset divided by $m$ is the sum of the first $j+1$ coordinates plus $j(T-a)/m$ if all carries are correct. With nonnegative limiting increments, requiring all intermediate and final outputs to lie in the block gives in the limit the simplex of coordinate sum below $1-j\theta$. Its volume is $(1-j\theta)_+^{j+1}/(j+1)!$. Boundary hyperplanes have zero limiting measure. After the initial discards, genuine outputs increase strictly and every such directed path arises in this way. Divide by two for the ordering of the initial summands. There are at most two doubled initial summands since $P$ is a nonidentity involution. Later partners are uniquely determined.

The intersection forest has maximum degree three. Every vertex of degree three has two incoming edges and one outgoing edge, accounting for two distinct directed paths of length two. There are at most $l/2$ such vertices. A vertex cover of this ordinary forest therefore has size at least $(c-l/2)/2$ by summing degrees. Its minimum size equals the matching number by the forest argument in ANALYSIS.md. The actual number of points to delete to hit the original conflicts is at most $e-c/2+l/4$. This yields $E(\delta)q+o(q)$ deletions per outsider. Taking the union of the deletion sets proves (5), since $M=T+m$ works and $q/\sqrt M\to1/\sqrt{2-\delta}$.
