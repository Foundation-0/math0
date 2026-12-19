# Simultaneous extensions inside classical Sidon sets

This restricted result for Erdős #44 uses standard results on curves over finite fields. It makes no classification assumption about dense integer Sidon sets.

## 1. Statements

Use any of these cyclic Sidon sets, allowing an arbitrary unit multiplier and translation modulo $m$.

| Family | Modulus $m$ | Size | Set inside cyclic group |
|---|---:|---:|---|
| Singer | $q^2+q+1$ | $q+1$ | projective line in $\mathbb F_{q^3}^*/\mathbb F_q^*$ |
| Bose–Chowla | $q^2-1$ | $q$ | $\vartheta+\mathbb F_q$ in $\mathbb F_{q^2}^*$, $\vartheta\notin\mathbb F_q$ |
| Ruzsa | $q(q-1)$ | $q-1$ | $(t,t)$, $t\ne0$, in $\mathbb F_q^+\times\mathbb F_q^*$, $q$ prime |

Use discrete logarithms with any generator. The first two families allow all prime powers. Write $D\subset[0,m)$ for the resulting integer representatives.

For a fixed nonempty finite Sidon set $A\subset[1,N]$, let $R(A)$ be the limsup as $q\to\infty$ of the best ratio
\[
 \frac{|A|+|B|}{\sqrt{T+m}},\quad
 T\in\mathbb Z_{\ge0},\quad B\subset(T+D)\cap(N,\infty),\quad A\cup B\text{ Sidon}.
\]
Optimize over families and affine choices as well. The definition is independent of the particular fixed $N\ge\max A$ by bounded deletion. The denominator uses the whole block. Put $R_k=\inf_{|A|=k}R(A)$ over these prefixes.

**Theorem 1.** As $k\to\infty$,
\[
                         R_k=1/\sqrt2+\Theta(1/k).
\]
The lower bound is the translate average in [LOWER.md](LOWER.md). The upper bound holds even if the block is truncated to $T+[0,L)$ with $L/m$ bounded below by a fixed positive number, $L\le m$, using $\sqrt{T+L}$ as denominator. The implied upper constant is absolute. The prefix giving the upper bound is obtained by existence independently of the family, modulus and affine choices.

**Theorem 2.** Let $S$ be any infinite Sidon set of positive integers. For any sequence of these blocks with $q\to\infty$, $T/m\to\theta\ge0$ finite, $L/m\to\lambda\in(0,1]$,
\[
 \limsup\frac{|S\cap (T+(D\cap[0,L)))|}{q}
 \le \lambda-\frac{(\lambda-\theta)_+}{3}.
 \tag{1}
\]
Thus the agreement divided by $\sqrt{T+L}$ is at most $1/\sqrt2+o(1)$. This permits arbitrary deletions. The latter bound is attained in the limit by taking successive full blocks with $T=m+2N$ where $N$ is the previous endpoint, deleting new differences at most $N$ and taking $N^2/m\to0$. Indeed the mixed differences then exceed $m$, the old and new internal differences are separated, and no two distinct mixed differences coincide. Each block loses at most $N$ points.

For a more flexible lift, allow all positive integers below $L$ with residue in $D$, even when $L>m$. If $L/m\to\lambda\in(0,\infty)$, then
\[
 \limsup\frac{|\{s\in S:s<L,\ s\bmod m\in D\}|}{\sqrt L}
 \le\min\left\{\frac23\sqrt\lambda,\frac1{\sqrt\lambda}\right\}
 \le\sqrt{2/3}.
 \tag{2}
\]
Agreement bounds also allow $o(q)$ extra points when bounding a prefix made mostly from the indicated candidates.

**Context.** [Cinna Davis's research log](https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/) gives a single-outsider bound of $1/8-o(1)$ deleted from a full unshifted block, a recurrence obstruction and an analysis of shifts. Here we use two different old points at once. In particular, the distribution at a shared output requires a separate calculation on a curve. Existence of a modular representation gives no guarantee that it has the right integer carry.

## 2. Modular statistics needed for the proof

Let $a$ be an old point, $r=a-T$ in $\mathbb Z/m$, and consider
\[
                 x+y=z+r\pmod m,\qquad x,y,z\in D.             \tag{3}
\]
The model point representing $r$ under the affine coordinates is denoted by $d_a$. Thus if the model index map is $n\mapsto Cg^n$ in multiplicative notation, $d_a=Cg^{a-T}$. The common translation cancels because each side has two terms.

We will select $h\ge2$ old points such that for each distinct pair $a,b$ among them the following asymptotics hold. Use mass $1/q$ per ordered solution. All recorded integer coordinates are divided by $m$.

* **Common summand.** Record $(x,y_a,y_b)$ for simultaneous solutions of (3) with common $x$. Their measure converges weakly to Lebesgue measure on the unit cube. For each selected $a$, all but $O(1)$ choices of $x$ give exactly one solution and the rest give at most one.
* **Common output.** Record $(z,x_a,x_b)$ for simultaneous solutions with common $z$, counting all ordered choices. Their measure likewise converges to Lebesgue measure on the cube. There are at most two choices per $a$ at any $z$.
* For one point, $(x,y)$ and $(z,x)$ in (3) separately have limiting unit square measure, and $D/m$ has limiting uniform measure.

These are limits for fixed $h$ as $q\to\infty$. The selected indices may vary within a fixed finite prefix. The common-output measure counts both orders of a distinct pair. It includes no mass for an output with no representations.

## 3. Turning the statistics into deletions

Suppose $0\le\theta<\lambda\le1$ and put $\delta=\lambda-\theta$. Work on the template in $[T,T+L)$. The genuine integer equation is
\[
     (T+x)+(T+y)=a+(T+z),\qquad z=x+y+T-a.
\]
Set $s=u+v$ for $u=x/m,\ v=y/m$. Give each ordered genuine solution weight $s$ and average over the $h$ old points. The limit region is $u,v\ge0$, $s<\delta$. Moving any boundaries by $o(1)$ changes normalized sums by $o(1)$ by the stated weak convergence and the fact that lines have zero area. Normalizing by $q$, total weight tends to
\[
                          \int_0^\delta s^2\,ds=\delta^3/3.
\]
Discard any vertex that is itself one of the selected old points at bounded cost, so trivial identical-pair equalities cause no issue.

Count the load at a vertex once for each role in a triple, so a double summand is counted twice. With $u$ now the coordinate of the vertex, the limiting mean profiles for the two summand roles together and the output role are
\[
     P(u)=(\delta^2-u^2)_+,\qquad Q(u)=(u-\theta)_+^2
                           \quad(0\le u\le\lambda).
\]
Indeed the first mean is $2\int_0^{(\delta-u)_+}(u+v)\,dv$. For the second, at output $u\ge\theta$ the first summand must be in $[0,u-\theta]$ to give the right carry. Its interval length multiplies the weight $u-\theta$. For $u<\theta$ there is no such solution. We have $P+Q\le\delta^2$ everywhere.

Let $\|\cdot\|_j$ be the $L^j$ norm with vertex mass $1/q$. Write $P_a,Q_a$ for the actual loads for a single $a$. For distinct $a,b$ the common-summand assertion gives
$\langle P_a-P,P_b-P\rangle=o(1)$ by integrating the two independent mate coordinates with $u$ held fixed. The common-output assertion gives $\langle Q_a-Q,Q_b-Q\rangle=o(1)$ by integrating over the two first summands, using the correct carry for **each**. Mixed terms with the profiles use the one-point assertions. All functions used here are bounded with discontinuities on sets of limiting measure zero.
The diagonal terms satisfy
\[
 \|P_a-P\|_2^2\le 4\int_0^\delta s^3\,ds+o(1)=\delta^4+o(1),
 \qquad \|Q_a-Q\|_2^2\le 2\int_0^\delta s^3\,ds+o(1).
\]
The first uses uniqueness given a summand. For the second apply $(w_1+w_2)^2\le2(w_1^2+w_2^2)$ to the possible two orders at an output. Subtracting the mean profile reduces the limiting second moment in each case. Each difference is supported in an interval of length $\delta+o(1)$, respectively at the bottom and top of the window. Cauchy–Schwarz gives
\[
 \left\|h^{-1}\sum_a(P_a+Q_a)-P-Q\right\|_1
                    \le 2\delta^{5/2}/\sqrt h+o(1).
\]
If $dq$ vertices are deleted, their load must cover the total weight. Thus
\[
             d\ \ge\ \delta/3-2\sqrt{\delta/h}-o(1).                 \tag{4}
\]
This also holds for fractional covers with vertex weights in $[0,1]$. When $\theta\ge\lambda$ the trivial count $\lambda q+o(q)$ suffices.

Divide the bound on retained size by $\sqrt{\lambda+\theta}$ after normalizing by $q$. If $\lambda\le1/2$ the trivial bound suffices. Otherwise for $0\le t=\theta/\lambda\le1$, concavity gives
\[
  \sqrt{(1+t)/2}-(2+t)/3\ge(1-t)(1/\sqrt2-2/3)\ge(1-t)/25.
\]
Consequently the excess over $1/\sqrt2$ is at most
\[
 \frac{-\delta/25+2\sqrt{\delta/h}}{\sqrt{\lambda+\theta}}+o(1)
                 \le 25\sqrt2/h+o(1)
\]
by completing the square. If $T/m\to\infty$ the ratio tends to zero. Taking subsequences to make the ratios converge proves the quantitative part once $h\gg k$ points can be selected in a worst-case prefix. In the infinite case let $h$ tend to infinity **after** taking the limsup in $q$.

For (2), consider all lifted vertices in $[0,L)$ with residue in $D$. With $\theta=0$ the same argument works for fixed $\lambda>1$ and $h$ arbitrarily large. Expand sums over lifts of each coordinate in finitely many unit intervals. Given a lifted summand and a choice of lift of the mate, the lifted output is determined by integer equality. Given a lifted output and a lift of the first summand, the other summand is determined. Integrating over these unit intervals reconstructs Lebesgue measure on the whole triangle, including for the two mates independently in a cross term. The diagonal second moments are now $O_\lambda(1)$ since the number of lifts is bounded. The error in the load estimate is $O_\lambda(h^{-1/2})+o(1)$, which vanishes in the iterated limit. Thus at most $2\lambda q/3+o(q)$ can be kept. Also at most $|D|+O_\lambda(1)$ can be kept, since each nonzero difference $jm$ can occur only once. These are the two bounds in (2).

## 4. Maps of the parameter line and exceptional conditions

Here and below, an exceptional condition means the vanishing of a **nonzero polynomial of degree at most two** in the two coordinates of $d_a$ specified below. Coefficients may be in an algebraic closure. There will be a bounded number per index and per previously chosen index.

### Singer and Bose–Chowla

Set $K=\mathbb F_q$. Work in $E=\mathbb F_{q^3}$ for Singer and $E=\mathbb F_{q^2}\times K$ for Bose–Chowla, and projectivize the unit group by $K^*$. In the latter model the quotient map is $(w,v)\mapsto w/v$. Take the two-dimensional subspace $V$ defining the Singer line or the span of $(\vartheta,1),(1,0)$ in the Bose model. Every Singer line is a scalar multiple of the trace-zero plane by nondegeneracy of the trace pairing, so use that plane. Over an algebraic closure, the three embeddings split the algebra into three scalar factors. In these coordinates $V$ has equation
\[
                        \ell(X)=\ell_1 X_1+\ell_2 X_2+\ell_3 X_3=0
\]
with all coefficients nonzero. For Bose this follows from $\vartheta\ne\vartheta^q$. Let $p_i$ on $\mathbb P(V)$ have $X_i=0$. These three distinct boundary points are the only nonunits. The two coordinates of $d=d_a$ are $d_1/d_3,d_2/d_3$.

The line's unit points form a Sidon set. For a given unit ratio different from the identity, the two corresponding lines intersect in at most one point, since a diagonal matrix preserving $\ell=0$ must be scalar. This proves uniqueness of nonzero differences.

Exclude $d\in\mathbb P(V)$. For $X\in\mathbb P(V)$, the partner $Y=P_d(X)$ is defined by
\[
                           \sum_i\ell_i X_i Y_i/d_i=0 .
\]
The symmetric pairing on $V$ is nonsingular since any radical vector would be proportional to $d$. Thus $P_d$ is a projective involution (possibly the identity before further exclusions). Require the three points $P_d(p_i)$ to avoid all $p_j$ and the three images for every earlier choice. Each forbidden equality $P_d(p_i)=v$ imposes a nonzero linear equation after clearing the two denominators indexed by $j\ne i$. Indeed $v$ has at most one zero coordinate. These tests also exclude the identity.

The output
\[
                        F_d(X)=X P_d(X)/d\in\mathbb P(V)
\]
uses coordinatewise products. Its three quadratic coordinates have no common zero by the boundary tests. The fiber over $p_i$ is exactly $p_i,P_d(p_i)$ with distinct simple points. Hence this is a separable degree-two morphism in every characteristic. On units with unit partner these formulas describe exactly (3). Only boundedly many parameter values are lost.

Require the branch values of $F_d$ to be disjoint from those for every earlier choice. A separable quadratic map of projective lines has at least one and at most two geometric branch values by Riemann–Hurwitz, also with wild ramification. For any earlier branch value $Z$ all its coordinates are nonzero. If $Z$ is a branch value for $d$, then $d Z$ is a projective square of a point in $V$. In fact the two partners map to the same output, and a ramified fiber contains a single point. The map
\[
 \operatorname{Sym}^2(V)\longrightarrow \overline K^3,\qquad X Y\mapsto (X_i Y_i)_i
\]
in split coordinates is a linear isomorphism. The three coordinate forms on $V$ are pairwise nonproportional, so the matrix on a basis $e^2,ef,f^2$ has rows $(e_i^2,e_i f_i,f_i^2)$ and is invertible by the degree-two Vandermonde determinant. In these basis coordinates the square locus satisfies $B^2-4AC=0$ for $Ae^2+Bef+Cf^2$. This remains a nonzero equation in characteristic two. Multiplication by the fixed $Z$ is invertible, so excluding this locus costs one more nonzero polynomial of degree at most two. The maps were defined over $K$ by the algebra structure and $V$, even though the boundary calculation used split coordinates.

### Ruzsa

Use coordinates $d=(b,c)$ with $c\ne0$. The diagonal difference $(t-v,t/v)$ determines $t,v$ when $t\ne v$. Exclude $b=c$. In diagonal parameters the partner and output are
\[
                  P_d(t)=c(t-b)/(t-c),\qquad F_d(t)=t(t-b)/(t-c).
\]
These follow from $t+P_d(t)-b=t P_d(t)/c$. The partner is an involution. The output is a degree-two map unramified at the two points $\infty,c$ over infinity. Exclude collisions of $c$ with earlier $c$'s. For an earlier finite branch value $z$ exclude $(b+z)^2-4cz=0$, a nonzero polynomial, by the quadratic equation for the fiber. We only need primes $q>2$ here. Omit zeros, poles and invalid unit parameters at bounded cost.

In each model the total number of exclusions when choosing the next point after $j$ choices is at most $12(1+j)$. Previously selected indices may also just be removed.

## 5. Proof of the modular statistics

For two good choices $d,e$ the common-summand parameter curve is the projective line with three coordinate maps $X,P_d(X),P_e(X)$. For a common output use
\[
             C=\{(X,Y): F_d(X)=F_e(Y)\}\subset\mathbb P^1\times\mathbb P^1
\]
with maps $Z=F_d(X)=F_e(Y),X,Y$. This is a smooth geometrically integral curve of genus one. Indeed the two separable quadratic extensions of the geometric rational function field have disjoint nonempty branch loci, hence are distinct and linearly disjoint. The fiber product is smooth because at each pair at least one map is étale. It is finite flat over the base so has no further components. Its bidegree is $(2,2)$, giving genus $(2-1)(2-1)=1$ by adjunction. The rational points after bounded omissions count the desired simultaneous ordered solutions exactly. For just one old point use the line with maps $X,P_d(X)$ or $F_d(X),X$.

We detail the analytic input to avoid an independence assumption. We use the standard Weil bound for rank-one character sheaves on curves, as in [Katz, *An estimate for character sums*, pp. 2–4 of the PDF](https://web.math.princeton.edu/~nmk/old/estcharsums.pdf) for the Lang torsor and splitting method. On a smooth geometrically connected projective curve of bounded genus with a bounded nonempty set of geometric points removed, a lisse rank-one finite-order sheaf, geometrically nontrivial and of bounded total Swan conductor, has trace sum $O(\sqrt q)$. Indeed compactly supported $H^0,H^2$ vanish by affineness and geometric nontriviality respectively. The Euler characteristic formula bounds the dimension of $H_c^1$ by $2g-2+$ the number of punctures $+$ total Swan conductor (in fact equality), and the weight bound and trace formula give the estimate. This argument allows the order of the character to vary. The point counts at zero frequency are $q+O(\sqrt q)$ by Hasse–Weil.

For Weyl's criterion fix a nonzero integer frequency vector. The character at any recorded parameter is the character giving $\exp(2\pi i n/m)$ from its index $n$, raised to the corresponding frequency. There is an irrelevant constant for translation. The unit multiplier preserves generator order.

* For Singer and Bose use the character of $E^*$ trivial on scalars, via the Lang torsor. It has order $m$ on $\mathbb F_{q^3}^*$ for Singer and on the $\mathbb F_{q^2}^*$ factor for Bose. Choose the boundary $p_1$ for one of these field coordinates. In split coordinates a simple visit to $p_1$ gives local tame monodromy of order $m$. To see this explicitly, on a factor of degree $j$ the geometric Lang equations have cyclic form $w_{i-1}^q/w_i=f_i$ for the split coordinates $f_i$ of a representative. Eliminating all but one variable gives a Kummer equation of exponent $q^j-1$ with right side the product of the $f_i$ raised to permuted powers $1,q,\ldots,q^{j-1}$. A single simple zero therefore acts through a generator since $q$ is coprime to $q^j-1$. The resulting character has the asserted order. Local representatives may be rescaled freely since the restriction to scalars is trivial. Elsewhere off the boundary the sheaf is unramified, and all ramification is tame.
* For Ruzsa the character on a diagonal point is a product of a nontrivial additive and a multiplicative character in the parameter. A simple pole with nonzero coefficient in the additive argument gives wild ramification of Swan conductor one by the Artin–Schreier description. Tame factors cannot cancel it. We use the boundary $\infty$. All poles here are simple before summation. A fixed nonzero frequency stays nonzero modulo the increasing prime.

In the common-summand case the three inverse images of the chosen boundary are distinct. In the torus cases all inverse images of **any** boundary for one map avoid all those for the others. A nonzero frequency thus gives nontrivial local monodromy for large $q$.

In the common-output case over $Z=p_1$ we can independently choose $X=p_1$ or $P_d(p_1)$, and $Y=p_1$ or $P_e(p_1)$. All four points are unramified over $Z$. At the point where both inputs are away from the boundary, only the output contributes monodromy. If its frequency is zero, take just the input with nonzero frequency on the boundary, leaving the other off it. For Ruzsa the same test uses the two preimages $\infty,c$ for each map, and checks only the additive poles. Each selected pole is simple since all maps to the relevant parameter lines are unramified there. The same tests with one input prove the one-point assertions. Projection from a one-point distribution gives the distribution of $D$.

There are boundedly many punctures and total Swan conductor is bounded, since the maps have bounded degrees. All nonzero fixed Fourier coefficients normalized by $q$ tend to zero. This proves Section 2, uniformly for choices passing the tests in Section 4.

## 6. A worst-case prefix of size $k$

In the Singer and Bose cases the two split coordinates have the form
$(C_1 u^a,C_2 v^a)$ with nonzero constants, for the two component ratios of a generator relative to the third. For Singer take the third embedding as the identity, so $u=g^{q-1},v=g^{q^2-1}$ for a representative of a generator. Then $u$ has order $m$ and $v=u^{q+1}$. For Bose, $u$ has order $m$ and $v=u^q$. Consequently the six bases $u^i v^j$, $i+j\le2$, have pairwise ratios of order tending to infinity. Indeed any fixed nonzero exponent difference gives a nonzero linear polynomial in $q$ for large $q$, of magnitude $O(q)$ against $m\asymp q^2$. For Ruzsa the coordinates are $(b_0+b_1 a,Cg^a)$ with $b_1 C\ne0$ and $g$ primitive.

Thus the value of any nonzero exclusion polynomial is a nonzero exponential polynomial in $a$ of the form
\[
       f(a)=\sum_j P_j(a) w_j^a,\qquad \sum_j (1+\deg P_j)\le6.       \tag{5}
\]
In the torus cases the $P_j$ are constants. In the Ruzsa case the three potential bases $1,g,g^2$ allow degrees $2,1,0$ respectively. We omit zero terms. For any **fixed** $n$ and all sufficiently large $q$, every ratio of distinct bases has order greater than $n$, and in the case with nonconstant coefficients the characteristic exceeds $n+2$.

**Short-interval zeros.** Under these conditions (5) has at most $O(n^{1-1/32})$ zeros in $[1,n]$ with an absolute constant. More generally for total order $l$ the exponent is $1-2^{1-l}$. Order one has no zeros. If there are $Z$ zeros, some positive lag $t<n$ occurs between at least $Z(Z-1)/(2n)$ pairs, unless $Z\le1$. Take
$f(a+t)-w_1^t f(a)$. It has order $l-1$ since the first polynomial drops degree by one or vanishes if constant, and all others retain their leading terms. The degree drop uses $t\deg P_1\ne0$ in the field when applicable. The induction bound for the new expression proves the claim.

**Counting the possible patterns of zeros.** We give details of the all-fields argument of [Nelson, §2](https://arxiv.org/pdf/1605.04288). Here the number of patterns is polynomial in $n$ even allowing unbounded moduli. Use the following two lists of $n$ integer polynomials in at most eight variables indexed by $1\le a\le n$,
\[
 \sum_{i+j\le2} c_{ij} U^{ia}V^{ja},
 \qquad
 \sum_{i+j\le2} c_{ij} a^i G^{ja}.
\]
Constants and the affine change in the additive coordinate have been absorbed into the six $c_{ij}$. For one list $f_1,\ldots,f_n$ let $\mathcal F$ be the family of realizable **nonzero** supports over any fields, $r=|\mathcal F|$. The polynomials $G_I=\prod_{a\in I} f_a$ for $I\in\mathcal F$ have distinct subset sums over $\mathbb Z$. Otherwise cancel common terms and specialize at a realization of a remaining $I$ of minimum size. Only $G_I$ survives and has coefficient $\pm1$, a contradiction.

Each product has degree at most $3n^2$, at most $(3n^2+1)^8$ possible monomials, and coefficient norm at most $(6n^2)^n$ by the sum of absolute coefficients. Since $r\le2^n$,
\[
       2^r\le(1+2^{n+1}(6n^2)^n)^{(3n^2+1)^8}.
\]
Thus $r=O(n^{18})$. Taking complements and the union for both lists gives the same bound for all zero patterns.

For fixed $k$ draw $k$ independent integers uniformly from $[1,n]$. Repetitions or a nontrivial sum coincidence have probability $O_k(1/n)$ by fixing all but one variable in a nonzero integer linear equation. The probability that some pattern of size at most $C n^{1-1/32}$ contains at least $640$ sample positions is at most
\[
                   O(n^{18})\binom{k}{640}(C n^{-1/32})^{640}=o(1).
\]
Here $C$ is the absolute zero-count constant. Fix a successful sample $A$ at sufficiently large finite $n$. For every sufficiently large $q$, each exclusion in Section 4 then costs fewer than 640 points of $A$, simultaneously for all affine choices. With $j$ points already chosen at most $12(1+j)\cdot640+j$ points are forbidden, including repetitions. Greedy selection supplies $h\gg k$ points for all sufficiently large $k$. This proves Theorem 1.

## 7. Selection from an infinite set

If $|S\cap[1,x]|=o(\sqrt x)$, Theorem 2 is immediate. Otherwise fix $h$. We claim some fixed finite prefix suffices for all sufficiently large $q$. If not, there are prefixes through $n_i\to\infty$ and instances $q_i\to\infty$ on which greedy selection stops before $h$. Pass to a fixed model. Multiply all current exclusion polynomials and include linear factors vanishing at the already selected parameters. This gives a nonzero polynomial of degree bounded in terms of $h$ vanishing at every parameter for $a\in S\cap[1,n_i]$. The argument of Section 6 for general fixed degree gives an expression like (5) with bounded order depending on $h$, with bases of pairwise ratio orders tending to infinity. The nonconstant polynomial case has characteristic tending to infinity.

We recall the compactness argument used for recurrences in [Davis's log](https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/). Pass to fixed numbers and degrees of nonzero terms. Treat all coefficients and bases as variables, and diagonally pass to a subsequence on which each integer polynomial in them either vanishes eventually or is eventually nonzero. The eventually vanishing polynomials form a prime ideal by the field property. In the fraction field of the quotient we get an exponential polynomial with the same nonzero leading coefficients, nonzero bases and no root-of-unity ratios. Every $a\in S$ is a zero.

There is no infinite arithmetic progression of zeros. Along such a progression the new bases remain distinct, and any nonconstant coefficient polynomials keep their degrees because the limiting characteristic is then zero. Isolate a term by applying powers of the forward shift minus each other base, with exponent one more than its polynomial degree. The isolated term retains its nonzero leading coefficient up to nonzero factors and cannot vanish identically. In characteristic zero the Skolem–Mahler–Lech theorem now gives finitely many zeros. In positive characteristic [Derksen, Corollary 1.11](https://arxiv.org/pdf/math/0510583#page=5) gives at most polylogarithmically many up to $x$ (one can take the recurrence order at least two). Both contradict the assumed growth. This proves the selection claim, hence Theorem 2 by Section 3.

## Scope

Neither result addresses a general integer Sidon set with low agreement with every such block. In particular the agreement bounds are not an upper bound on the size of that integer set. The estimates concern comparable block lengths and moduli. They impose no claim for lifting a vanishing fraction of a much larger modulus.
