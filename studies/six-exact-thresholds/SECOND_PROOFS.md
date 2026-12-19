# Four questions about the last step in a bound

## 1. One well for each of the consecutive triangles

For every integer $N\ge3$ there is a strictly convex polygon with $N$ unit charges and at least $N-2$ strict local minima of $U(z)=\sum_a|z-a|^{-\alpha}$ for **each $\alpha\ge7/4$**. For each fixed $N$ this also holds throughout some interval $0<\alpha<\alpha_N$. The sites may depend on the exponent. Both assertions allow integer vertices.

### The strip

Start with consecutive sites $a_i=(\sqrt3\,i/2,y_i/2)$, where $y_i=2$ for even $i$ and $-1$ for odd $i$. The consecutive triples triangulate their strip with disjoint interiors. Each triple is equilateral with circumradius one. Translate and reflect so that the chosen triple has indices $-1,0,1$. Work in its homothetic copy of ratio $1/3$ about zero. The scaled triangle is strictly inside the original.

On the face opposite $a_j$ the unit inward normal is $a_j$. Put $s=\alpha+2$. The sign we need is

$$
g_j(z)=\sum_i \langle a_i-z,a_j\rangle |a_i-z|^{-s}<0,
$$

since this is the inward derivative divided by $\alpha$. The central numerator for $i=j$ is $7/6$, and the other two are $-1/3$. The distances of the latter two are at most $D=|a_j-z|$, directly by taking dot products on the face. Every outside site is at distance at least $2-1/3>D$ since $D\le4/3$.

Keep the three central terms and add **all positive** outside terms of the doubly infinite strip. This dominates every finite strip containing the triple. Multiply by $D^s$. The positive central term is constant, the two negative terms are nonincreasing and at least one decreases strictly. Every added term decreases. So one endpoint check covers the entire half-line.

Here are the details of the endpoint check in `strip`. Reflection leaves $j=0,1$. Subdivide the straight face into 256 equal pieces. The numerator is affine, so take its larger endpoint. Drop a nonpositive outside contribution. For a positive upper numerator bound the distance below by the distance to the containing coordinate rectangle. For a negative one bound it above by the larger endpoint distance. For a squared distance $r$, bound $r^{-15/8}$ by adjacent multiples of $10^{-12}$ using integer eighth roots. For $|i|\ge27$ the distance exceeds $4|i|/5$. Bounding the absolute summand by distance to power $-11/4$ and integrating the weaker tail of exponent $8/3$ costs at most

$$
2(5/4)^3\frac{3}{5\cdot26\,(29/10)^2}=\frac{1875}{174928}.
$$

Even including that tail the two upper bounds are less than $-4/100$ and $-15/1000$ respectively. This test has an actual obstruction at smaller exponents. At $3/2$, using indices $-1$ through 26, the midpoint of face 1 gives a derivative divided by $\alpha$ greater than $7/100$. More precisely the maximum of the scaled positive-tail bounds over the faces is continuous and strictly decreasing for $s\ge7/2$ by uniform convergence and compactness. Its unique zero defines the sharp threshold for this particular strict sign test, with exponent in $(3/2,7/4)$. The test says nothing about the loss of the minima themselves below it.

On the relative interior of a face there is a descent direction into the triangle. At a corner the sum of the two inward normals points strictly inside and is also a descent direction. The minimum is therefore attained in the interior. Here is why at least one such minimum is strict. The minimum set is compact and the Laplacian is $\alpha^2\sum_a |z-a|^{-\alpha-2}>0$. At each minimum there is a direction of positive second derivative. Solve the derivative in that direction for its coordinate by the analytic implicit function theorem. Locally the minimum set is either a point or an analytic arc without endpoints, by the identity theorem in the other coordinate. An accumulation point of minima thus lies on a component which is a compact one-dimensional manifold without boundary, hence a simple closed curve. Its interior lies in the triangle, where the strict maximum principle forces values smaller than the minimum. This is impossible. In particular the argument needs no assumption of a nonsingular Hessian in the strip.

For fixed $N,\alpha$ the strict inequalities on the finitely many compact faces persist under small changes of the sites, keeping the test triangles fixed. Bend the upper row by adding $-\epsilon x^2$ to its heights and the lower by adding $+\epsilon x^2$. For small positive $\epsilon$ each row is strictly exposed by its tangent lines and the opposite row stays strictly behind them. Rational approximation preserves the inequalities and strict convexity. Dilation clears denominators. The $N-2$ triangles account for the count without giving an upper bound.

### Near zero

A different construction gives the same count with all wells near the centre. Let $d=N-1$, let $f$ be a monic real polynomial with $d$ distinct real roots, and take $P(Z)=Z+i\eta f(Z)$ for small fixed $\eta>0$. Read a complex field as horizontal derivative minus $i$ times vertical derivative. The field $\bar Z-P(Z)$ is a gradient in this convention. With $Z=x+iy$ its vertical component is $2y+\eta\Re f(Z)$. Solve this equation near the real axis,

$$
y=-\eta f(x)/2+O(\eta^2),\qquad
\eta^{-2}\Re(\bar Z-P(Z))=-f(x)f'(x)/2+O(\eta).
$$

The estimates hold with first derivatives on compact intervals by analyticity. Between every two successive roots is one simple critical point of $f$, and $f f''<0$ there. Thus the reduced horizontal derivative has a simple zero of positive slope in each gap for small $\eta$. The transverse curvature tends to two. The reduced slope is the Schur complement, giving $d-1$ positive definite zeros.

To realise the field, put $u_i=1/a_i$, $\alpha=2\delta^{d-1}/\eta$ and start at the $N$ roots of $u^N=-i$. Keep one fixed. Write $p_k=[Z^k]P$ and prescribe

$$
M_{k+1}=\frac1N\sum_i|u_i|^\alpha u_i^{k+1}
=-p_k\delta^{d-k}/\eta,\qquad 0\le k<d.
$$

At $\delta=0$ these moments vanish and their derivative in the moving sites is a Vandermonde matrix with nonzero row factors. Real implicit inversion gives smooth nearby sites with $M_N\to-i$. The complex gradient divided by $N\alpha$ is the average of

$$
|u_i|^\alpha u_i(1-u_i z)^{-1-\alpha/2}
(1-\bar u_i\bar z)^{-\alpha/2}.
$$

At $z=\delta Z$ multiply by $\eta/\delta^d$. The pure terms through degree $d$ tend to $-P$, including the leading $-i\eta Z^d$. The coefficient of $\bar Z$ tends to one. Every other term involving $\bar Z$ has an $\alpha$ factor and total degree at least two, hence vanishes in the limit. The power series and their first derivatives converge uniformly on bounded sets for small $\delta$. The positive definite zeros persist, and strict convexity follows by proximity to a regular polygon. Rational approximation and dilation again suffice. This gives a neighbourhood depending on $N$, with no uniform lower bound on its width asserted.

### Rational examples at the two specified exponents

Read the following clockwise coordinates in hundredths. Each row is a separate polygon.

| $N$ | $\alpha$ | Vertices | Wells |
|---:|---:|---|---:|
|8|1|$(-250,93),(-50,115),(150,113),(350,75),(250,-93),(50,-115),(-150,-113),(-350,-75)$|6|
|8|2|$(-250,93),(-50,95),(150,93),(350,85),(250,-93),(50,-95),(-150,-93),(-350,-85)$|6|
|9|1|$(-390,75),(-200,103),(0,106),(200,103),(390,75),(300,-88),(100,-105),(-100,-105),(-300,-88)$|7|
|9|2|$(-400,85),(-200,93),(0,96),(200,93),(400,85),(300,-93),(100,-95),(-100,-95),(-300,-93)$|7|

`polygons` checks all centres in trillionths with square radius $\rho=10^{-8}$. A half-turn supplies the other three centres at eight, a reflection at nine. For clarity the test is given here. Put $v=a-z$, $R=v^Tv$, $w=R^{-s/2}$. At the centre form $g=\sum wv$ and $J=\sum w(svv^T/R-I)$ with weights rounded down in units of $10^{-36}$, enclosing each by squaring. The field error per entry is bounded by $E=10^{-36}\sum\|v\|_1$. For $\ell=R-2\rho\|v\|_1>0$ a common error for Jacobian entries throughout the square is

$$
L=\sum_a\big((s+1)10^{-36}+2\rho s(s+5)\max(1,\ell^{-4})\big),
$$

by differentiating the summands ($s=3,4$). For $J$ with entries $A,B,B,C$, require $A,C>L$ and $(A-L)(C-L)>(|B|+L)^2$. For each adjugate row $b$, require

$$
|b\cdot g|+\|b\|_1(E+2\rho L)<\rho\det J.
$$

The map subtracting $J^{-1}$ times the exact field is then a contraction into the square. The largest certified ratio of left to right is below $1/4000$. The verifier checks strict orientation, interior containment, separation and all 26 inclusions. The general intermediate range, in particular exponent one for arbitrary $N$, remains open here.

## 2. The two orders both require dimension 558

Count two anchors and $n$ unit atoms. At radius $1/2$ write $s=2u=x+iy$ in the closed unit disk, $R_j+iI_j=s^j$. The required sums for $1\le j<d$ are zero at odd $j$ and $-2^{j+1}$ at even $j$. We can pad any smaller list by zeros. I will exclude **555** atoms through degree eight, then construct **556** strictly interior atoms through degree nine.

### Count both sides of the cut

On the circle the nonnegative polynomial

$$
H=(137+72R_2+40R_4+64R_6+128R_8)/1024
=(R_2-5/8)^2(R_2+3/4)^2
$$

has two double contacts as a polynomial in $R_2$. Use the harmonic expression on the disk. Its sum on a hypothetical list is just $451/1024$. This small sum controls the errors of polynomial approximations to integer counts.

Let $e$ indicate $4R_2+|I_2|\ge1$, and let $l,t$ be the signs of $x,y$, with positive signs at zero. The crucial change is to retain the other three signs on the complement as well. Put

$$
C=(e,le,te,lte,l(1-e),t(1-e),lt(1-e)).
$$

Define seven harmonic polynomials $P$ by the seven integer coefficient rows `ROWS` in the verifier, divided by $10^{12}$. Their ordered bases are

1. $(1,R_2,R_4,R_6)$,
2. $(R_1,R_3,R_5,R_7)$,
3. $(I_1,I_3,I_5,I_7)$,
4. $(I_2,I_4,I_6,I_8)$,

then bases 2 through 4 again. These rows come from prescribing values and zero angular derivatives at the two contacts in the first quadrant. The proof uses the displayed integer data in the file, including all rounding errors. For $E=C-P$ the following finite inequalities hold everywhere,

$$
|E_i|\le b_iH+10^{-6},\qquad b=(5,6,7,7,10,8,10),
\qquad w\cdot E\le cH+1/10.
$$

The last inequality uses each row $(w,c)$ below and all coordinatewise products of $w$ with $(1,u,v,uv,u,v,uv)$ for signs $u,v$.

| $w$ | $c$ | First exclusions |
|---|---:|---:|
| $(-2235,26267,15952,-14616,7838,7586,-3153)$ |103500|506|
| $(23669,5367,6405,-2353,10217,24803,-9905)$ |103500|77|
| $(-12944,10592,-5822,20468,5381,-4906,3326)$ |103500|20|
| $(-4876,6279,17407,-2987,9132,-4237,3811)$ |101166|7|
| $(-14558,33,21139,-18,18,6155,-12)$ |103500|4|
| $(-22217,3970,2272,-2571,2266,1223,-1127)$ |103500|3|
| $(-18499,-478,11796,10898,-2994,3913,2702)$ |103500|2|
| $(-17607,12581,10338,4795,3874,1977,-1203)$ |103500|1|

For reproducibility, a way to find a separating row is to take an integer tuple still allowed by the component bounds, subtract the prescribed polynomial sums and maximise the pairing against that vector, constraining the row on rational boundary samples with cost $H+10^{-6}$. Round and allow slack. The following independent inequalities on complete arcs are the certificate.

**Boundary verification.** Reflection reduces the inequalities to the first quadrant, checking both limits at the cut and all sign variants. On each region with fixed labels the differences are harmonic. Use the axes, the circle $(1-z^2,2z)/(1+z^2)$ for $0\le z\le1$, and the separating conic. The line $x=1/2+zy$ gives the conic parametrisation

$$
(x,y)=\frac{(2+2z^2,1+4z)}{4-2z-4z^2}.
$$

For $y>0$ the positive root in $x$ lies between $1/2-y/4$ and $1/2+y$ by substitution, so both signs of $z$ with $|z|\le1$ suffice. Clear the eighth power of the denominator and keep the nonnegative denominator, quadrant, disk and side conditions. A zero denominator on the conic fails the disk condition. The check uses degree 16 Bernstein coefficients for every resulting polynomial. For power coefficients $p_j$ the coefficient at $k$, multiplied by $16!$, is $\sum_{j\le k} p_j\binom kj j!(16-j)!$. Subdivision by midpoint averaging uses a common positive power of two to clear denominators. Reject a piece if one constraint has strictly negative upper bound, accept if the desired difference has strictly positive lower bound. All 1,675 leaves close by depth 11. The harmonic minimum principle completes the proof.

**Integer verification.** The only nonzero polynomial sum is the first, $F_0=298094665665644/10^{12}$. Write the seven integer sums of $C$ as $(m,a,b,g,A,B,G)$. The component bounds give $|m-F_0|\le 5\cdot451/1024+555/10^6$ and absolute limits $(2,3,3,4,3,4)$ for the rest. Both

$$
m+ua+vb+uvg,\qquad 555-m+uA+vB+uvG
$$

must be divisible by four for every sign pair. This is just inversion to the eight sector populations. Even allowing any such integers, `disk` finds only 620 tuples up to simultaneous sign changes. This reduction is algebraic because the inequalities themselves contain the sign orbit, independent of how ties on axes were assigned. In the order of the table every tuple violates at least one summed inequality

$$
w\cdot(m-F_0,a,b,g,A,B,G)\le c\cdot451/1024+555/10.
$$

The last column records the first failing row. This rules out arbitrary lists including boundary atoms and repetitions.

### Attainment and the next even degree

In $v=s^2$ take 74 conjugate pairs of radius $9999/10000$ at cosine $623/1000$ and 63 at cosine $-943/1250$. Write $P(z)=\prod(1-vz)$. Let $f$ be the degree-four truncation of $1/((1-4z)P(z))$. Append four values of $v$ which are the roots of $X^4f(1/X)$. To check they lie strictly inside the disk, take the descending coefficient vector of that polynomial. At each step with leading and trailing coefficients $a,b$, the verifier checks $a>|b|$, subtracts $b$ times the reversed vector from $a$ times the original, and drops the final zero. The four strict gaps certify interior roots by induction. Indeed a boundary zero would persist, and in its absence the first multiple dominates on the circle, so the number of interior zeros decreases by one upon division by $X$.

Now $(1-4z)P(z)f(z)=1+O(z^5)$, so formal logarithms give sums $-4^j$ for $1\le j\le4$. Take both square roots of every $v$. This doubles the even sums and kills all odd ones. There are $2(274+4)=556$ strictly interior atoms. The same list works on a common interval immediately below half radius, while the exclusion on the closed disk still applies. Thus $D^*_{\rm int}(9)=D^*_{\rm int}(10)=558$ throughout that interval including its right endpoint.

Order ten adds an odd moment which the pairing supplies for free. Order eleven forces the sum of the tenth powers to be $-2048$. The unit bound alone gives dimension at least 2050. Keeping the preceding moments gives **at least 2195**. Indeed, harmonically extend $|\sum_{j=0}^5 y_j v^j|^2$ from the unit circle to the disk. Nonnegativity and the prescribed sums in $v=s^2$ imply

$$
n\ge\frac{\sum_{i\ne j}2\cdot4^{|i-j|}y_i y_j}{\sum y_i^2}
=\frac{6574528}{2999}>2192
$$

for $y=(1025,260,80,80,260,1025)$. This is the next principal block of the moment matrix. The jump comes from the new even constraint and its interaction with the earlier ones.

## 3. The fourth moment and the last possible column profile

A ternary code is trifferent when every triple of distinct words uses all three letters in some coordinate. Let $T(n)$ be the largest size at length $n$. Identify the letters with the three nonzero elements of $\mathbb F_2^2$. Use the product characters $\chi_v$ and complex weights with $\sum p_x=1$, $p_x=|a_x|^2$. Write

$$
F=3^{-n}\sum_v 2^{-|\operatorname{supp}v|}\left|\sum_x a_x\chi_v(x)\right|^4.
$$

### Which coefficient is sharp?

The leading coefficient is **2** for the following recursive use of the projection and clique estimate. Allow partition into subcodes, combining fourth roots by the triangle inequality. At a leaf take either the elementary cardinality estimate or the projection bound after the two Cauchy steps below, charging the diagonal and cross terms separately. At a leaf of squared mass $q$ multiply the normalised fourth moment bound by $q^2$. The leading coefficient means the infimum $C$ for which these rules give $F\le C+o(1)$ uniformly. This specification matters. The calculation does not determine the true asymptotic supremum of $F$, or the best coefficient if the entire error is required to be $3(5/6)^n$.

Here is the projection bound in enough detail to specify the operator. Retain a set $I$ independently with probability $1/2$ per coordinate, $k=n-|I|$. Put $B=\sum_x a_x^2$ and $R_v=\sum_{x\ne y,\ x_I+y_I=v}a_xa_y$ over ordered pairs. Orthogonality gives

$$
F=3^{-n}\mathbb E\,4^{|I|}\sum_v|R_v+[v=0]B|^2.
$$

At fixed $v$ make the contributing pairs edges. For an edge and any third incident vertex, no retained coordinate can be rainbow. The endpoints agree where $v$ vanishes and all incident vertices use only two letters elsewhere. On omitted coordinates choose a forbidden letter avoiding both endpoints. The resulting avoidance column picks out exactly those endpoints among the incident vertices by trifference. Over $\mathbb F_2$ the matrix of inequality on three symbols has rank two, so these columns have rank at most $2^k$ by tensoring. Forest columns are independent by leaf deletion. Hence $\sum_H(|H|-1)\le2^k$ over nontrivial components.

Apply Cauchy to component sums with costs $|H|-1$, then inside each component to its ordered pairs. In $2^{-k}|R_v|^2$ the resulting coefficient $c_{xy}$ on $p_xp_y$ is $2ab/(a+b-1)$ for two distinct projected fibres of sizes $a,b$ forming a complete bipartite component, and $a$ for a clique on one fibre of size $a$. Thus

$$
2\le c_{xy}\le2+(L_x+L_y-2)/2,
$$

where $L_x$ is the size of the fibre containing $x$. For distinct fibres the upper gap is $((a-b)^2+a+b-2)/(2(a+b-1))$. The averaging weight $3^{-n}4^{|I|}2^k$ changes the omission probability to $1/3$. The other terms cost at most $3(5/6)^n$. Indeed their omission probability becomes $1/5$, $|B|\le1$, and $\mathbb E|R_0|\le1$ by $2|a_xa_y|\le p_x+p_y$ and the box row $\sum_{y\ne x}2^{-d(x,y)}\le1$. To see this row, forbid one of the two other letters at each coordinate of $x$. At most one more word survives.

**The short pairs.** A pair at distance $j$ specifies its $j$ differing positions and the missing letter in each. Any third word has to use one of those prescribed letters in its prescribed position. Thus the record identifies the pair uniquely. For $r=\lfloor n/128\rfloor$ put every endpoint of every pair at distance at most $r$ into $S$. Then

$$
|S|\le 2\sum_{j=1}^r\binom nj3^j\le2\cdot384^r(129/128)^n.
$$

For unit squared mass on $S$, the trivial estimate on each character sum gives $F_S\le |S|^2(5/6)^n\le4(19/20)^n$. The verifier raises the rate comparison to power 128. On the complementary code every row has

$$
\mathbb E(L_x-1)=\sum_{y\ne x}3^{-d(x,y)}
\le (2/3)^{r+1}
$$

by the same box row. Put $A_n=2+(2/3)^{r+1}+3(5/6)^n$. Minkowski followed by Cauchy on the two square roots of the masses gives the explicit bound

$$
\boxed{F\le\big(\sqrt{A_n}+2(19/20)^{n/2}\big)^2.}
$$

The earlier finite bound $190/81+3(5/6)^n$ is conditional on an unproved step in PROOFS.md (the probability that exactly one fibre grows), so it is not offered here as a bound to cite. The bound above does not use it. The improvement in the limit comes from removing an entire small subcode before the component estimate.

**Lower bound for the partition estimate.** There are trifferent codes of size $m\ge(10/9)^n$ for all sufficiently large $n$. Take $\lceil2(10/9)^n\rceil$ independent uniform ternary words. For each triple of indices the failure probability is $(7/9)^n$. Since $(10/9)^2(7/9)<1$, deleting one index per failing triple costs $o((10/9)^n)$ for some choice. Repeated words cannot remain once there are at least three. Take positive uniform weights on such a code. Flatten any recursive partition into its leaves. For a cardinality leaf of size $b$ the fourth-root cost is $b(5/6)^{n/4}/\sqrt m$. For a projection leaf of size $b\ge2$ it is at least

$$
(2b(b-1)/m^2)^{1/4}\ge (2(1-1/m))^{1/4}\,b/m
$$

because $(b-1)/b^3$ decreases for $b\ge2$. A singleton costs at least the cardinality value from its diagonal. The total fourth-root cost is at least the smaller of $(2(1-1/m))^{1/4}$ and $\sqrt m(5/6)^{n/4}$. The latter diverges since $(10/9)^2(5/6)>1$. This proves sharpness for the specified rules, even with adaptive partitioning.

There is a real distinction if one forbids partitioning. Take arbitrarily many pairs. Give each pair a private coordinate with letters 0 and 1, assigning 2 there to every other pair. Append a common tag to each pair, using distinct words of a trifferent code as tags. Triples from three pairs are separated by the tags, and those with a repeated pair by its private coordinate. For endpoints from different pairs both private coordinates disappear with probability $1/9$ under the tilted projection. When the two tags are still distinct, both fibres have size at least two and $c_{xy}\ge8/3$. Repeating each tag many times makes tag collision negligible. With uniform weights this gives a lower barrier $2+2/27$ for the unpartitioned component majorant. Its precise optimum remains open.

### What would a 21-set have to look like?

Every column of a length-eight 21-set would have to be **exactly $7,7,7$**. The present result is $20\le T(8)\le21$. A balanced 21-set remains open. The lower witness in the first certificate is checked again here and passes every triple test. For the new exclusion use the following independent enumeration.

Delete a smallest class of size $k$ and puncture the column. The retained base $B$ is trifferent and injective whenever at least three words survive, since no surviving triple could use that column. In particular $T(1)=3$ and $2T(n)\le3T(n-1)$ give the starting bounds $4,6,9$ through length four. For a proposed split of $B$ into two classes, intersect the sets of suffixes trifferent with each pair in the same class. Two candidate suffixes conflict if some member of $B$ fails to be rainbow with them. A partition into fewer than $k$ conflict cliques excludes even a fractional solution of the clique inequalities. To build actual codes, impose every internal triple in the new class too.

`balanced_test` starts with all length-three codes of sizes 4 through 6 containing the zero word up to relabelling. It constructs the following lists. For an extension to size $m$ a base has size at least $\lceil2m/3\rceil$ and at most the preceding bound. The first word is fixed on one side of the split to quotient the interchange. `norm` only permutes coordinates and independently permutes letters within columns. It can safely leave duplicates. Bit intersections implement the triple tests.

| Length | Sizes needed | Choice of column |
|---:|---|---|
|4|5 through 9|Lexicographically greatest sorted profile|
|5|7 through 10|Same|
|6|11 through 13|Same|
|6|10|Lexicographically least sorted profile, handling absent letters separately|
|7|15|Globally smallest class|
|7|16|Lexicographically greatest sorted profile|

At each greatest profile a class is nonempty because some column witnesses a triple. Excluding sizes 11, 14 and 17 by clique covers at lengths 5, 6 and 7 supplies the successive upper bounds. The extra size ten at length six is essential for the balanced size-15 case at length seven. If that ten-set has a missing letter, puncturing leaves a length-five ten-set. Only profile $0,5,5$ can fit inside a balanced 15-set, so all binary splits $5,5$ are restored, fixing one side by the first word. A class already at five cannot receive another letter. This accounts for the absent-letter case without relying on a positive deletion.

The size-15 list contains 2,151 unbalanced and 13 balanced representatives. There are three size-16 representatives. In a 21-set a class smaller than five contradicts $T(7)\le16$. Deleting a smallest class of five or six now leads to one of the listed bases. Every split with enough candidates has a cover of size at most three for $k=5$ and at most five for $k=6$. Thus no such class exists. This also excludes 22 by heredity, since deleting words with different letters in one column cannot give balanced 21-sets in both cases. For a $7,7,7$ column the base has size 14. Those bases are outside this exclusion. In particular the old second-moment argument at size 22, which marks a distinguished class of eight, has no such class to mark here.

## 4. The second carry digit

For an odd prime $p$, $3\le s\le p$, $X=p^h$, $h\ge1$, put

$$
\Delta(X)=4-2\binom{X-1+s}{s}
+\sum_{j=0}^p(-4)^{p-j}\binom pj\binom{2j}j
\binom{p(X-1)+sj}{sj}.
$$

Use $q=(2^{p-1}-1)/p$, $k=\lfloor(p-1)/s\rfloor$, $w_j=\binom{2j}j/(j4^{j-1})$, $H_b=\sum_{i=1}^b1/i$, $J_b=\sum_{i=1}^b1/i^2$. All harmonic subscripts below are smaller than $p$. Put

$$
S=\sum_{j=1}^k w_j,\quad L=\sum_{j=1}^k w_j(H_{j-1}+H_{sj}),\quad
U=\tfrac12\sum_{j=1}^k w_j\big((H_{j-1}+H_{sj})^2-J_{j-1}-J_{sj}\big).
$$

### The numerator and the height correction

For $s<p$, $A=\Delta(0)$ satisfies

$$
A/p\equiv S-8q+p(2qS-4q^2-L)+p^2(q^2S-2qL+U)\pmod {p^3}.
$$

In fact let $P_b=\prod_{i=1}^b(1-p/i)$. At zero all terms with $sj\ge p$ vanish. Substituting $\binom pj=(-1)^{j-1}(p/j)P_{j-1}$ in the remaining terms gives

$$
A/p=-8q-4pq^2+(1+pq)^2\sum_{j=1}^k w_jP_{j-1}P_{sj}.
$$

Expanding the two products gives exactly the stated three coefficients. In particular first require $S\equiv8q\bmod p$. On that locus set

$$
D=(S-8q)/p+2qS-4q^2-L,\qquad
B=\sum_{j=k+1}^{(p-1)/2}\frac{w_j}{\lfloor sj/p\rfloor}.
$$

Then the necessary and sufficient condition for $v_p(\Delta(p^h))\ge3$ is

$$
\boxed{D+[h=1]B\equiv0\pmod p.}
$$

In the first quotient use $S$ and $q$ through **two digits**. The first digit alone does not determine it.

To see the height dependence, factor $\prod_{i=1}^{sj}(1+p(X-1)/i)$ at the multiples of $p$. Those multiples give $\binom{X-1+b}{b}$ for $b=\lfloor sj/p\rfloor$. The other factors are one modulo $p$ coefficientwise. At $j=p$ their product is one modulo $p^2$, since every complete block of unit inverses sums to zero modulo $p$. Likewise $\binom{2p}p\equiv2\bmod p^2$, so the separate term cancels coefficientwise through that modulus. For $p/2<j<p$ the coefficient already contains two factors of $p$. All remaining $j>0$ have coefficient $p w_j$ modulo $p^2$. For $b>0$ the linear coefficient of the binomial is $1/b$ and for $b=0$ it vanishes. Thus $\Delta$ has all coefficients divisible by $p$ and linear coefficient $pB\bmod p^2$. Consequently

$$
\Delta(p^h)\equiv A+p^{h+1}B\pmod{p^{h+2}}.
$$

For $s=p$ the first test still works directly at $X=p^h$. The complete blocks cancel at $j=p$ as values times the integral binomial, and the smaller positive $j$ have a carry. This empty prefix never hits in the range checked. The derivative formula above needs only $s<p$.

### Replaying the 49 exceptions

The verifier computes the first prefix by a modular recurrence. On each hit it compares the full harmonic expansion with the integer binomial value of $A$, then evaluates the original sum modulo $p^5$ at every $1\le h\le a=v_p(A)$. The divisions at multiples of $p$ cancel a factor of $p$ before inversion. For $h\ge a$ the constant term decides because $\Delta(p^h)-A$ is divisible by $p^{h+1}$. In the certificate each hit records $p,s,k,L\bmod p,D\bmod p,B\bmod p,A/p\bmod p^3,a,A/p^a\bmod p$, then the orders and units at the checked heights.

| $(p,s)$ | $k$ | $L\bmod p$ | $D\bmod p$ | $B\bmod p$ | $v_p(\Delta(p^h))$ |
|---|---:|---:|---:|---:|---|
| $(7,4)$ |1|3|0|0|3|
| $(17,10)$ |1|10|0|5|$\min(h+1,4)$|
| $(29,8)$ |3|27|0|8|$\min(h+1,3)$|

These are the only three vanishing second digits of the constant term among 49 first hits in 75,791 pairs. At seven the slope vanishes as well. At the other two primes it prevents a third factor at height one. The other 46 hits all have order two.

### What the gap after 29 can tell us

At a fixed prefix the next test for $h\ge2$ asks whether $L$ hits the single target $(S-8q)/p+2qS-4q^2\bmod p$. For instance $(17,9)$ and $(17,14)$ have equal $L$ modulo 17, hence identical second tests. On stepping from $s$ to $s+1$ within one prefix the change in $L$ is $\sum_{j=1}^k w_j\sum_{i=sj+1}^{(s+1)j}1/i$. This gives an exact finite obstruction by comparing a target with an image set. For $31\le p\le1000$ all 36 first hits miss the target, including all 23 new hits above 199.

For scale only, under a model assigning two uniform quotient digits per prime, any fixed nonempty step requires one first digit and then one second digit. That costs $1/p^2$ per step. Summing over $3\le s<p$ gives $(p-3)/p^2$ per prime, of order $1/p$. The sum over the primes from 31 through 1,000 lies between $643/1000$ and $644/1000$.

One can condition on the actual first digits instead. Replacing $q$ by $q+pt$ translates every $D$ at that prime by $-8t$. If these translations were independent and uniform across primes, with $e_p$ first hits and $r_p$ distinct second residues, the conditional mean would be $\sum e_p/p$ between $207/1000$ and $208/1000$, and the no-hit probability would be exactly

$$
\prod_{31\le p\le1000}(1-r_p/p)
=\frac{213952310902278805996339200}{262268327051899200427852241}.
$$

This is a calculation in a finite comparison model. No randomness of Fermat quotients is assumed in the divisibility proof. The shared shifts preclude independent step trials in that model. Neither an exact Poisson law nor a universal cutoff at 29 follows.
