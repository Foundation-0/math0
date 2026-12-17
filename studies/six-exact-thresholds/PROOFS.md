# What determines the threshold?

This is the first calculation. The [second proofs](SECOND_PROOFS.md) resolve the disk interval and extend the polygon, trifference and carry results. Statements about remaining questions below describe this first stage.

## 1. Planar unit charges

Let $U(p)=\sum_{a\in S}|p-a|^{-\alpha}$. Each row is a separate example. Divide the vertices by 100 and read clockwise. All the charges are one.

| $\alpha$ | Vertices | Certified minima |
|---|---|---:|
| 1 | $(-81,0),(-14,10),(55,-3),(81,-69),(14,-79),(-55,-66)$ | 4 |
| 2 | $(-147,0),(-29,24),(81,17),(147,-75),(29,-99),(-81,-92)$ | 4 |
| 1 | $(-96,0),(-26,10),(26,10),(96,0),(67,-62),(0,-85),(-67,-62)$ | 4 |
| 2 | $(-125,35),(-45,41),(45,41),(125,35),(80,-35),(0,-36),(-80,-35)$ | 4 |
| 1 | $(-118,0),(-43,26),(43,26),(118,0),(79,-69),(0,-71),(-79,-69)$ | 5 |
| 2 | $(-145,0),(-44,13),(44,13),(145,0),(102,-74),(0,-96),(-102,-74)$ | 5 |
| 1 | $(-132,0),(-47,8),(47,8),(132,0),(106,-76),(26,-104),(-26,-104),(-106,-76)$ | 5 |
| 2 | $(-167,0),(-63,14),(63,14),(167,0),(110,-101),(18,-112),(-18,-112),(-110,-101)$ | 5 |

The two horizontal rows of sites are staggered. A point can balance several nearby charges that also participate in the balance at the next point. The exact local condition makes clear why counting two fresh sites for every additional minimum can overestimate the cost. Write $v=a-p$, $R=v^Tv$, $s=\alpha+2$ and $w=R^{-s/2}$. Then

$$
G=\nabla U/\alpha=\sum wv,\qquad J=DG=\sum w(svv^T/R-I).
$$

At a zero the weighted barycentre is $p$. The second test is whether the least eigenvalue of the weighted mean of $vv^T/R$ exceeds $1/s$. Both tests reuse every site. A half-turn duplicates two positive tests in the hexagons. In the last four examples reflection duplicates two and fixes a fifth. Thus $2m-1$ fails as a necessary count at $m=4$, and even $2m-2$ fails at $m=5$. Two instances of $m+2$ give no general formula.

### Certifying a well

The integer centres in `polygons` are in units of $10^{-15}$. Use closed squares of radius $\rho=10^{-10}$ in the maximum norm. All nonincident vertices and the entire squares lie strictly to the right of every directed edge, and the squares within a row are disjoint.

At each centre round $w$ down to a multiple of $10^{-36}$ by integer square root and check both bounds by squaring. Call the resulting field and matrix $g,J_0$. Let $E$ bound each field error. Every partial derivative of a single matrix entry is bounded by $s(s+5)R^{-(s+1)/2}$ by the product rule. With $l=R-2\rho\|v\|_1>0$ at the centre we can therefore use the common entrywise error

$$
L=\sum_a ((s+1)10^{-36}+2\rho s(s+5)\max(1,l^{-4})).
$$

For $J_0$ with rows $(A,B),(B,C)$ the checks give $A,C>L$ and $(A-L)(C-L)>(|B|+L)^2$. For each row $(u,v)$ of its adjugate the verifier bounds

$$
\frac{|ug_1+vg_2|+(|u|+|v|)(E+2\rho L)}{\rho\det J_0}<1.
$$

This is a strict Krawczyk inclusion. The derivative bound alone makes $p\mapsto p-J_0^{-1}G(p)$ a contraction, and the residual puts its image inside the square. Each of the 36 zeros is unique there with positive definite Hessian. Even the largest upper bound on this ratio is below $6/10^5$.

### Where a four-site construction fails

I tried to split one axial minimum into two and keep another below the horizontal pair. Here is a restricted obstruction to that mechanism. Use equal sites at $(\pm1,0)$, an upper pole at $(0,1+h)$ and a lower pole receding to infinity with a finite downward force. Work at the proposed splitting point $(0,1)$, with the combined effective side weight normalised to one. Put $d=(\alpha+2)/2$. Vanishing horizontal curvature fixes the effective upper weight $W=d-1$. Force balance fixes the limiting downward force $Wh-1$, which must be nonnegative. The lower pole contributes no limiting curvature or higher derivatives, since each further derivative costs an inverse distance.

The vertical curvature in these units is $2(d-1)d>0$. Along $(x,1+c x^2)$ expand $U/\alpha$ and minimise the quartic over $c$. In the expansion of $(1+u)^{1-d}/\alpha$ the quadratic through quartic coefficients are $e_2=d/4,e_3=-d(d+1)/12,e_4=d(d+1)(d+2)/48$. The squared-distance increments divided by initial squared distance are $\mp x+(1+2c)x^2/2+c^2x^4/2$ at the sides and $(1-2hc)x^2/h^2+c^2x^4/h^2$ at the top. Multiply by the initial squared distances and effective weights, and add the limiting lower pole term $-(Wh-1)c x^2$. The quadratic cancels. Completing the square in the quartic gives

$$
K=2(e_2/4+3e_3/2+e_4)+We_2/h^2-
\frac{[2(e_2+3e_3)-4e_2W/h]^2}{4Wd}
=\frac{d q(d)}{48(d-1)}-\frac{d^2}{4h},
\quad q(d)=2d^3-11d^2+4d+2.
$$

For $1<d\le5$, $q<0$ by checking the endpoints and the single interior turning point, a minimum. For $5<d\le6$,

$$31d(d-1)-15q(d)=(6-d)(30d^2-16d-5)\ge0.$$

So $K\ge0$ requires $h\ge180/31>5$. But the vertical field at $z<0$ in units of twice the raw side charge is

$$
\frac{1-Wh[1-(h/(h+1-z))^{2d-1}]}{2^d}-\frac{z}{(1+z^2)^d}.
$$

The first term is at most $-[20(1-(5/6)^9)-1]/64<-1/5$ because $h[1-(h/(h+a))^b]$ increases with $h$ for $a,b>0$ by differentiation and Bernoulli's inequality. The positive second term is at most $(9/10)^5/3<1/5$ by maximising at $d=5$. Thus through exponent 10 either the reduced quartic is negative or there is no lower axial zero. A negative quartic gives descent and excludes a continuous local splitting into stable wells at an ordinary quartic bifurcation. Changing the splitting ordinate, retaining a finite lower pole or breaking the reflection removes assumptions used here. A universal barrier at 10 remains unproved.

## 2. The scalar disk and the missing integer

Count two anchors and $n$ middle atoms $u$, with $s=2u$ in the unit disk at half radius. Require $\sum s^j=0$ for odd $j$ and $-2^{j+1}$ for even $j$, $1\le j<d$. The dimension is $n+2$. The following lower bound allows completely arbitrary complex lists, including boundary points and repeated points.

### Why 554 middle atoms fail

Pad a shorter list by zeros. The earlier count at 553 split the outer region into four caps of capacity 74 when at least 297 points were needed, giving $D\ge556$. One extra atom removes that rounding contradiction. I kept three signed counts so that rounding in one quadrant constrains the other three.

Write $s=x+iy$, $R_j=\Re s^j$, $I_j=\Im s^j$. Put $e=1$ on $4R_2+|I_2|\ge1$ and zero elsewhere. Write $l,t$ for the signs of $x,y$, assigning a positive sign at zero. Use these five harmonic polynomials.

$$
H=(137+72R_2+40R_4+64R_6+128R_8)/1024,\quad
F=(660+672R_2-96R_4-256R_6)/1331,
$$

$$
10^9 A=780805523R_1+166701786R_3-208761930R_5-129258000R_7,
$$
$$
10^9 B=396756608I_1+615377597I_3+291494651I_5-18507596I_7,
$$
$$
10^9 G=589120081I_2+490012078I_4+105820497I_6-36326439I_8.
$$

On the circle put $X=R_2$ and $u=(X+3/4)/(5/8+3/4)$. Then $H=(X-5/8)^2(X+3/4)^2$ and $F=u^2(3-2u)$. The two double contacts explain the choice of signed rows. Interpolate the corresponding signs with zero angular derivative at the first contact and value and derivative zero at the second, in the odd cosine, odd sine and even sine bases. Only the displayed integers and the inequalities below are needed.

Put $(f,a,b,g)=(e-F,le-A,te-B,lte-G)$ and $\eta=10^{-6}$. Throughout the closed disk,

$$
|f|\le 9H/2+\eta,\qquad \max(|a|,|b|,|g|)\le13H/2+\eta,
$$
$$
ua+vb+uvg-2f\le13H+\eta\qquad (u,v\in\{-1,1\}).
$$

Here is how to verify the inequalities without a mesh assumption. Reflection reduces them to the first quadrant since the last four inequalities permute. On either side of the cut each difference is harmonic. Check the two axes, the circle with coordinates $(1-t^2,2t)/(1+t^2)$, and the separating conic $4(x^2-y^2)+2xy=1$. For the conic substitute $x=1/2+ty$, giving

$$
(x,y)=\frac{(2+2t^2,1+4t)}{4-2t-4t^2}.
$$

For $y>0$ the positive root lies between $1/2-y/4$ and $1/2+y$, so the two signs of $t$ with $|t|\le1$ cover the required arc. Clear the eighth power of the common denominator and keep the nonnegative denominator, quadrant, disk and side constraints. A zero denominator on this conic cannot pass the disk test. Check both limits along the cut.

`moment_cuts` forms these polynomials directly. For degree $N$ and power coefficients $p_j$, Bernstein coefficient $i$ is $\sum_{j\le i}p_j\binom ij/\binom Nj$. Halve the interval by averaging adjacent coefficients recursively. A negative upper bound on a constraint discards a piece. A strictly positive lower bound for the target settles it. The 453 leaves close by depth 11. The harmonic minimum principle finishes each region.

Now the moment equations give $\sum H=157/512$, $\sum F=396104/1331$ and zero sums for $A,B,G$. The integer $m=\sum e$ can only be 297 or 298, and $a_0=\sum le,b_0=\sum te,g_0=\sum lte$ have absolute value less than two. The four quadrant counts are

$$
(m+ua_0+vb_0+uvg_0)/4.
$$

At 298 the three even differences must vanish and the counts are half-integral. At 297 each difference is a sign and divisibility forces $g_0=a_0b_0$. Take $(u,v)=(a_0,b_0)$ in the last inequality. It would give

$$
3-2(297-396104/1331)\le13\cdot157/512+554/10^6,
$$

which is false. The product of the signs is the extra information.

### Construction and change of order

In $v=s^2$ use 74 conjugate pairs of radius $r=9999/10000$ at cosine $623/1000$ and 63 at cosine $-943/1250$. Write $P(z)=\prod(1-vz)$. Append four nodes with product polynomial equal to the degree-four truncation of $1/((1-4z)P(z))$. The descending coefficient list of their monic root polynomial is that truncation in ascending order. At each step its leading coefficient exceeds the absolute last coefficient. Subtract the last coefficient times the reversed list from the leading coefficient times the list and drop the final zero. The four positive gaps in the certificate imply strict disk stability by comparison on the circle. A boundary root would persist, and away from boundary roots the leading multiple dominates the reversed term, preserving the interior count before dropping the zero.

Taking formal logarithms gives power sums $-4^j$ through four. Opposite square roots double these and kill every odd moment. This supplies 556 interior atoms, so both orders lie in **557 through 558** on a common interval ending at half radius. Order ten adds just the ninth, odd, constraint. Equality of the two optima does not follow. At $d\ge11$ the tenth power alone forces $n\ge2048$ by the triangle inequality. More generally $n\ge2^{2\lfloor(d-1)/2\rfloor+1}$. The window cannot stabilise.

### The pole behind the expansion

Let $t=\varepsilon^2\in(0,1)$, $z=t^M$, $A=1-t^2$. In the real-mass relaxation the normalised squared moments are $-2t^{-j}$ through $M$. Thus $WI-2C$ must be positive semidefinite, with $C_{ii}=0$, $C_{ij}=t^{-|i-j|}$ for $0\le i,j\le M$ off diagonal. Necessity follows by harmonically extending squared polynomial moduli from the circle. Conversely factor the matrix as a Gram matrix. Shifting the first $M$ vectors onto the last $M$ preserves inner products and extends to a unitary. Its spectral masses at the first vector give the circle measure. Lift equally to opposite square roots. Consequently $W^*=2\lambda_{\max}(C)$.

Choose $0<u<t$ solving $t-u=u^{M+1}(1-tu)$ by the endpoint signs. With $q=1/t$, summing the geometric series for $u^i$ gives a multiple of $u^i$ and the two end terms $-q^{i+1}/(u-q)-q^{M-i+1}u^{M+1}/(1-qu)$. Adding the reflected vector cancels these terms. Positivity identifies the top eigenvalue. For $e=1-u/t$ its value is

$$
\frac q{u-q}+\frac{qu}{1-qu}=\frac1e-1-\frac1{A+t^2e}.
$$

Thus the simple pole has residue one in $e$. The boundary equation gives $e=z(1-e)^{M+1}(A+t^2e)$ and $0<e\le z$. Remove the pole before expanding,

$$
zW^*/2=\frac{(1-e)^{-M-1}-z}{A+t^2e}-z.
$$

Substitute $e=Az+A(t^2-(M+1)A)z^2+O_t(M^2z^3)$ from the boundary equation. The first three coefficients of the inverse power are $1,M+1,\binom{M+2}2$. Division gives

$$
\frac{zW^*}2=\frac1A+\left(M-\frac{1+t^2}A\right)z+
\left((M+1)t^2+\frac{t^2}A-\frac{AM(M+1)}2\right)z^2+O_t(M^3z^3).
$$

For fixed $t$, $Mz\to0$, so $(1-z)^{-M-4}$ stays bounded. The third derivative of the inverse power is then $O_t(M^3)$ throughout the substitution interval. The positive power in the equation for $e$ needs only a second derivative bound $O(M^2)$. This argument is specific to fixed $t$.

## 3. How much does one more state cost?

The letters are the edge transpositions of a connected undirected graph and one map $f$ of rank $n-1$. A reset word sends the full set to a singleton. Adding edges can only shorten a shortest word, so representative trees suffice for computing the maximum. Put $L(n)=n(n+1)/2-2$.

### A prefix and an arbitrarily long tail

Number a path from zero. Fix every state beyond the displayed prefix of length $k$.

```text
(1,1)
(2,2,1)
(3,3,1,2)    (3,3,2,1)
(4,4,2,1,3)  (4,4,2,3,1)
```

The first application of $f$ to a full prefix leaves precisely 0 vacant there. If the first remaining tail token is at $i$, shift the occupancy of sites $1,\ldots,i$ one step left by swapping in increasing edge order. This uses $i$ swaps and restores the full prefix, leaving the earlier tail vacancies and one more at $i$. The finite prefix distances are $1,4,8,13$ for lengths 2 through 5. Thus the complete word has cost $L(k)+\sum_{i=k}^{n-1}(i+1)=L(n)$.

Why must every word pay this much? Put a price $i+1$ on each occupied tail site and a single price $p(S)$ on the occupied prefix mask, with bit zero at vertex zero. If the last bit is absent, swapping across the interface changes the total price by at most one precisely when

$$k\le p(S\cup\{k-1\})-p(S)\le k+2.$$

Internal letters impose $p(S)\le1+p(gS)$. The finite system has a solution normalised by $p(\{k-1\})=0$ with full price $L(k)$. `path_proof` constructs it by repeated relaxation, then checks every inequality including both ends of the interval. For example the four-state table, indexed from mask zero, is

```text
-4 -1 0 1 0 2 3 4 0 3 4 5 4 6 7 8
```

All tables are in the certificate. Tail swaps cost at most one in price. The first singleton can only be the doubled image $k-1$. The initial price is $L(n)$ and every step decreases it by at most one, proving equality for all $n\ge k$. In particular the connected maximum is at least $L(n)$ for every $n\ge2$.

The exact number of these families available at size $n$ is
$1+[n\ge3]+2[n\ge4]+2[n\ge5]$ for $n\ge2$, up to reversal. All six persist. They exhaust the families with a fixed prefix of length at most eight that attain $L(n)$ from their prefix length onwards, up to orientation. Indeed the size-eight census forces one of these maps or its reversal there. A reversed candidate with no fixed tail can only enter at length eight, and at length nine its collision is internal if the new fixed vertex is added on that side. To see why that orientation fails, first apply the letter on the old eight sites. Its only vacancy there is the right endpoint. Swap the new token into that vacancy and reset the full eight in 34 steps, for a total of 36, strictly below 43.

### The finite census and two branching ties

| $n$ | Tree shapes | Maximum | Attaining maps on the path | On branching representatives |
|---:|---:|---:|---:|---:|
| 4 | 2 | 8 | 8 | 0 |
| 5 | 3 | 13 | 16 | 2 |
| 6 | 6 | 19 | 18 | 2 |
| 7 | 11 | 26 | 12 | 0 |
| 8 | 23 | 34 | 12 | 0 |

These counts use one labelling per shape. At five the edges $01,12,13,34$ and map $(2,3,1,0,0)$ attain 13. Add edge $45$ and take $(2,4,1,3,0,0)$ to attain 19. For example, number the singular letter 0 and the edges in the order given from 1. Reset words are `0431043104130` and `0540534005340052340`. The tree symmetry interchanges two leaves, and the singular map can undo a gain in distance by moving several occupied sites simultaneously. Diameter alone misses both ties.

To reproduce the count adjoin a leaf in every position, encode each rooted tree by recursively sorted parentheses and minimise over roots. Removing a leaf proves completeness by induction. A map is determined by its collision pair, doubled and omitted images, and a bijection of the rest. This gives $\binom n2 n!$ choices per tree. For each pair, breadth-first search by swaps from all subsets containing it gives the exact preparation cost $d(S)$. After a merge, $S$ contains the doubled image and omits the missing image. Maximise $d$ on these sets of each size $j$ to obtain $M_j$. Then $n-1+\sum_{j=2}^{n-1}M_j$ is an upper bound. At eight this disposes of 24,954,480 of 25,966,080 cases strictly below 34. For the remaining 1,011,600, follow one shortest preparation at each step, pruning only when the cost used plus the remaining upper bound is strictly below 34. Otherwise search all subset images forward by levels. This proves the table.

For clarity, an exact finite counting expression for the unrestricted path problem at any $n$ is available even without a classification. Let $B_f$ be the nonempty-subset adjacency matrix counting letters, including loops, and $c_j(f)$ the sum of the full-set row of $B_f^j$ over singleton columns. The number of reversal classes at length exactly $L$ is

$$
\frac12\sum_{f:\,|\mathrm{im} f|=n-1}
\left([c_{L-1}(f)=0]-[c_L(f)=0]\right).
$$

A singleton stays a singleton. A reversal-invariant map would fix both exceptional image labels under reversal, which has at most one fixed site. This explains the factor two. A closed classification for unrestricted prefixes beyond the census remains open.

### Where one-step induction breaks

With $h$ holes, a guaranteed occupied collision endpoint permits the next merge in at most $h+2$ letters. The radius $h+1$ ball about the other endpoint has at least $h+2$ sites. Some token besides the reserved one is available. Move a vacancy to that token along a shortest path by filling the holes in reverse order, restoring intermediate occupancies. The total distance telescopes. This proves $1+\sum_{h=1}^{n-2}(h+2)=L(n)$ as an upper bound whenever the doubled image belongs to the collision pair.

For $(2,2,1,3)$ on four states, $\{2,3\}$ can occur after a merge. Reaching $\{0,1\}$ costs at least four further steps because the index sum must fall from five to one and every nonmerging letter saves at most one. Then a merge costs one more, exceeding $h+2=4$. Earlier savings can pay for this overrun. The missing universal argument is an amortised bound along reachable sets, including transport by nonmerging letters.

## 4. Trifference

A ternary code is trifferent if every three distinct words use all three letters somewhere in one coordinate. Let $T(n)$ be the largest size at length $n$.

### The pair bound and its missing condition

For a fixed word $x$, independently forbid one of the two other letters in every coordinate. At most one more word survives. Thus $R_b(x)=\sum_{y\ne x}b^{-d(x,y)}$ satisfies $R_2\le1$. For the average ordered distance distribution per word $A_i$, the pair programme maximises $1+\sum_{i>0} A_i$ subject to nonnegativity, $A_0=1$, the averaged box row and $\sum A_i K_j(i)\ge0$. Here $K_j(i)$ is coefficient $j$ of $(1-z)^i(1+2z)^{n-i}$, from summing ternary characters of weight $j$. The inequality follows by summing squared character sums.

At five the positive-distance primal is $(0,0,22/5,36/5,0)$, and at six it is $(0,0,4,348,0,48)/23$. Negate the positive-degree character rows and place the box row last. Dual multipliers are $(1,0,0,0,0,48)/5$ and $(31,5,0,0,0,0,1728)/138$. Feasibility and equal objectives give $63/5$ and $423/23$. A distance distribution loses the identity of the third word that invalidates a pair of proposed extensions.

### Condition on the surviving words

Delete one smallest symbol class of size $k$ in a column of an $m$-set and puncture. The two remaining classes $A,D$ give a code $B$ of size $m-k$ whenever at least three survive. No surviving triple could use that column, so a collapsed pair is impossible. In particular $T(1)\le3$ gives $T(2),T(3),T(4)\le4,6,9$ successively.

A possible deleted suffix must be rainbow with each pair within $A$ or within $D$. Two candidates conflict when some member of $B$ fails to be rainbow with them. In the conditional linear programme maximise $\sum x_v$ with $x_v\ge0$ and $\sum_{v\in J}x_v\le1$ on every conflict clique. Partitioning the candidates into fewer than $k$ cliques proves exclusion even for fractional variables. In constructing actual codes we also check triples internal to the deleted class.

| Length | Excluded | Base sizes | Splits with at least $k$ candidates | Largest cover used | Attained |
|---:|---:|---|---:|---:|---:|
| 5 | 11 | 8,9 | 16 | 2 | 10 |
| 6 | 14 | 10 | 269 | 3 | 13 |
| 7 | 17 | 12,13 | 11,865 | 4 | 16 |
| 8 | 22 | 15,16 with the qualification below | 159,327 | 5 | 20 |

The first three exclusions need covers smaller than the particular $k$ in each split, as checked individually. The certificate keys give $k$ followed by the number of blocks. The smaller split counts compared with enumerating all partitions reflect immediate rejection by the singleton inequalities when fewer than $k$ candidates remain.

`base` starts at length three with sizes 4 through 6 containing the zero word after relabelling. `extend` grows codes by one coordinate. The retained counts by increasing size are 10 in total initially, then $(25,3,2,1)$ at sizes 6 through 9, $(269,55,5)$ at 8 through 10, $(4832,93,3)$ at 11 through 13, and $(2151,3)$ at 15 and 16 with the restriction below. At each stage choose a column maximising its sorted class sizes lexicographically. Some column is rainbow, so the deleted part is nonempty. The base is at least $\lceil2m/3\rceil$ and bounded by the preceding exclusion. The split places the first word on one prescribed side to remove the exchange of the two labels. Normalisation only permutes columns and relabels letters within each. Bit intersections impose exactly the necessary triple tests.

For length seven and size 15 choose instead a column with globally smallest class and retain the codes with some class of size at most four. They require bases of size 11 through 13. This skips the perfectly balanced codes with every column $5,5,5$. Here is why the omission is legitimate for the exclusion at 22.

If a column of the 22-set has a class of six, use the full size-16 list. A smaller class is impossible by $T(7)=16$. Otherwise every column is $7,7,8$. Delete any seven-class. If any resulting base is unbalanced it is in the list. If every deletion gives a balanced base, every seven-class meets each other column in sizes $2,2,3$, with the three in the eight-class. The eight-classes of any two columns therefore meet in two. Counting membership in eight-classes per word gives sum 64 and sum of squares $64+4\binom82=176$. This contradicts $64^2\le22\cdot176$. Thus all possibilities are covered. The 20 words in the certificate pass all $\binom{20}3$ triple tests. The calculation does not exclude 21.

### Fourth moment and simultaneous fibre growth

Identify the letters with the three nonzero elements of $\mathbb F_2^2$. Use the product characters $\chi_v$ and complex weights with $p_x=|a_x|^2$ summing to one. Write

$$
F=3^{-n}\sum_v 2^{-|\mathrm{supp}(v)|}\left|\sum_x a_x\chi_v(x)\right|^4.
$$

The distinction between a uniform constant and a leading coefficient matters. At length one the three letters with equal weights already give $(81+3/2)/27=55/18$. The smaller coefficients below allow an additive error decaying with length.

Retain a random set $I$ of coordinates independently with probability $1/2$, put $k=n-|I|$, and write $B=\sum a_x^2$, $R_v=\sum_{x\ne y,\ x_I+y_I=v} a_xa_y$ over ordered pairs. Squaring and using character orthogonality gives

$$
 F=3^{-n}\mathbb E\,4^{|I|}\sum_v|R_v+[v=0]B|^2.
$$

At fixed $v$ join the pairs contributing to $R_v$. No retained coordinate can make an edge and any third incident vertex rainbow. For $v_j=0$ the endpoints agree, and elsewhere all incident letters are drawn from the same two possibilities. For each edge choose a forbidden letter avoiding both endpoints at every omitted coordinate. Among incident vertices this avoidance column picks exactly the edge, since a third survivor would violate trifference. Over $\mathbb F_2$ the three-letter inequality matrix has rank two, hence its $k$-fold tensor power has rank $2^k$. Forest edge columns are independent by deleting leaves. Consequently $\sum_H(|H|-1)\le2^k$ over nontrivial components.

Apply Cauchy with weights $|H|-1$ to the component sums, then to each component's ordered pairs. In $2^{-k}|R_v|^2$ this gives coefficient $2ab/(a+b-1)$ on $p_xp_y$ for two distinct fibres of sizes $a,b$ forming a complete bipartite component. A single fibre of size $a$ gives coefficient $a$. The averaging weight $3^{-n}4^{|I|}2^k$ changes the omission probability to $1/3$. The diagonal and cross terms instead have total factor $(5/6)^n$ and omission probability $1/5$. Their cost is at most $(5/6)^n(1+2\max R_5(x))$ by $|B|\le1$ and $2|a_xa_y|\le p_x+p_y$.

For code size $m\ge4$ a word has at most one distance-one neighbour. Two would complete a ternary line and no fourth word works with every pair on that line. With one such neighbour every other word must have the third symbol in that column. Delete the neighbour and puncture the column. Trifference and distinctness persist, with all distances from the distinguished word reduced by one. Thus $R_3$ is bounded by $r_m=1/2+1/(6\cdot3^{m-3})$ for $m\ge3$ by induction from $2/3$, using $(1+r_{m-1})/3$ or $4/9$ without a close neighbour. The same box argument gives $R_5\le s_m=7/25$ at $m\ge4$, using $1/5+(2/5)^2/2$. For smaller sizes use $r_m=(m-1)/3$, $s_m=(m-1)/5$.

The linear estimate $2+(a+b-2)/2$ gives the leading bound $5/2$ since $\sum_{x\ne y}p_xp_y\le1-1/m$ absorbs the small correction. A shared fibre saves one, giving the finite bound $(2+r_m-3^{-n})(1-1/m)+(5/6)^n(1+2s_m)$. For $n=1,\ldots,7$ direct maximisation over $1\le m\le3,4,6,9,13,19,28$ respectively gives $55/18$ at one and less than three thereafter. For $n\ge8$ use $5/2+(9/5)(5/6)^n<3$.

Put $u=a-1,v=b-1$. For distinct fibres the exact gap from the linear estimate is

$$\frac{(u-v)^2+u+v}{2(u+v+1)}.$$

For positive integral $u+v$ it is at least $1/3$, and when exactly one is positive it is at least $1/2$. Charge $1/6$ for each growing endpoint. The expected coefficient is bounded by $2+(h_x+h_y)/2$ where $h_x=R_3(x)-\Pr(L_x>1)/3$ and $L_x$ is the projected fibre size. At distance one growth occurs exactly when the separating coordinate is omitted. This gives $h_x\le7/18+1/(6\cdot3^{m-3})$, the source of $43/18$.

We can save more. Take $m\ge6$.

* If the nearest neighbour is at distance at least two, the number $j$ at distance two is at most three by the box row. Then $R_3\le j/9+(1-j/4)8/27$. At $j=1,2$ subtract at least $1/27$ for growth. At $j=3$ there must be two different supports of size two, since three neighbours on identical support would themselves use only two letters at each coordinate. Their omission events have union probability at least $2/9-1/27=5/27$. Subtract $5/81$. Including $j=0$, we get $h_x\le28/81$.
* Exactly one growing fibre saves a further $1/3$ beyond the endpoint charges. For two different distance-one pairs the growth coordinates differ, so the two partner events occur with probability $4/9$ for exactly one of them. For partners the shared fibre saves a further $2/3$ with probability $1/3$.
  **The $4/9$ step is not proved.** A fibre can also grow through another neighbour, so the partner events alone do not bound the probability that exactly one fibre grows. A conditional union bound, as in the next bullet, would be needed.
* Suppose only $x$ has a distance-one partner, and $y$ has none. Condition on omitting the partner column. A collision of $y$ with either partner is the same event on the remaining coordinates. If both distances equal $d\ge2$, this replaces their combined row contribution $2\cdot3^{-d}$ by $3^{1-d}$. All other distances from $y$ stay unchanged. By the union bound the conditional probability of growth at $y$ is at most $4/9+1/9=5/9$. Thus $x$ alone grows with probability at least $4/27$.

The mixed coefficient above two is therefore at most $(7/18+28/81)/2-4/81$ plus the row correction. Two close endpoints from different pairs give at most $7/18-4/27$ plus that correction, but only if the unproved step above holds.

Without that step this case gives $7/18$, the source of $43/18$. Both cases are below $28/81$ before the correction only under that step.

Multiplying by $1-1/m$ absorbs $1/(6\cdot3^{m-3})$ since $m-1\le6\cdot3^{m-3}$. At $m\le5$ the crude $(8/3)(1-1/m)$ suffices. Hence, **conditional on the unproved step in the second bullet,**

$$\boxed{F\le190/81+3(5/6)^n.}$$

This bound is not proved. The finite bound with leading coefficient $5/2$ is derived earlier in this section, before that step.

The improvement uses the same projection and rank argument. The events for the two endpoints cannot always be maximised separately. Sharpness of the new coefficient remains open.

## 5. Where the carries stop

For an odd prime $p$, step $s\ge3$ and $X=p^h$, $h\ge1$, take

$$
\Delta(X)=4-2\binom{X-1+s}{s}+\sum_{j=0}^p c_j\binom{p(X-1)+sj}{sj},
\qquad c_j=(-4)^{p-j}\binom pj\binom{2j}j.
$$

The table gives every step with $v_p(\Delta)>1$ for $3\le s\le p$ through 1,000. The first seven rows account for 26 of 4,135 pairs through 199. The full count is 49 out of 75,791. The order is **two** unless the last column gives a different value.

| $p$ | $s$ | Higher order |
|---:|---|---|
| 7 | 4–6 | 3 at 4 |
| 17 | 9–16 | $\min(h+1,4)$ at 10 |
| 29 | 8,9 | $\min(h+1,3)$ at 8 |
| 47 | 8,9 | |
| 79 | 8 | |
| 83 | 5 | |
| 127 | 19–21, 26–31 | |
| 211 | 16 | |
| 233 | 26–29, 34–38 | |
| 277 | 9 | |
| 283 | 21 | |
| 373 | 7 | |
| 419 | 13 | |
| 613 | 62–68 | |
| 853 | 41,42 | |

### The first digit is constant on whole intervals of steps

Split the product $\prod_{i=1}^{sj}(1+p(X-1)/i)$ at multiples of $p$. Those multiples give $\binom{X-1+b}{b}$ with $b=\lfloor sj/p\rfloor$. For $0<b<X$ this vanishes modulo $p$ by the carry in $(X-1)+b$. At $j=p$ all unit factors come in complete blocks, each one modulo $p^2$ since the inverses of a full set of nonzero residues sum to zero modulo $p$. The same calculation gives $\binom{2p}p\equiv2\bmod p^2$, cancelling the separate binomial term. For $p/2<j<p$ both binomials in $c_j$ contain a factor $p$.

Thus with $q=(2^{p-1}-1)/p$, $w_j=\binom{2j}j/(j4^{j-1})$ and $k=\lfloor(p-1)/s\rfloor$,

$$
\Delta(p^h)/p\equiv -8q+\sum_{j=1}^k w_j\pmod p.
$$

The surviving terms have $sj<p$ and $\binom pj/p\equiv(-1)^{j-1}/j$. The carry condition above holds throughout the scan and more generally when $X>\lfloor s(p-1)/(2p)\rfloor$. For $k>0$ an entire interval $(p-1)/(k+1)<s\le(p-1)/k$ is selected by a single prefix hit. Empty prefixes give none in this range of primes. `scan_primes` computes the central binomial recurrence modulo $p$ once per prime, then tests every step. This characterises the prime list by arithmetic rather than by a fitted residue class.

### What separates the three higher lifts?

For $s<p$ the factors at multiples of $p$ have unit denominators after cancellation, so $\Delta$ is a polynomial over $\mathbb Z_p$. Its coefficients vanish modulo $p$ by the same cancellation at $j=p$, now coefficientwise. Consequently $\Delta(p^h)\equiv A=\Delta(0)\pmod{p^{h+1}}$.

Set $P_b=\prod_{i=1}^b(1-p/i)$. Terms with $sj\ge p$ vanish at zero by the factor at $i=p$. Substituting $\binom pj=(-1)^{j-1}(p/j)P_{j-1}$ gives the exact identity

$$
A/p=-8q-4pq^2+(1+pq)^2\sum_{j=1}^k w_j P_{j-1}P_{sj}.
$$

Vanishing modulo $p^2$ and $p^3$ on the right distinguishes orders at least three and four of the constant term. When $k=1$, put $H=\sum_{i\le s}1/i$ and $J=\sum_{i\le s}1/i^2$. The same test becomes

$$
A/p\equiv 2-8q+p(4q-4q^2-2H)+p^2(2q^2-4qH+H^2-J)\pmod{p^3}.
$$

At 17, $q=3855$ and $1-4q=-17\cdot907$. The next digit requires $H\equiv5\bmod17$, selecting 10 among 9 through 16. The following digit vanishes too. At $(29,8)$ the prefix length is three, so substituting a one-term harmonic expression would lose two contributions.

| Pair | $A/p\bmod p^3$ | $a=v_p(A)$ | $A/p^a\bmod p$ | Orders at $h=1,\ldots,a$ | Corresponding units |
|---|---:|---:|---:|---|---|
| $(7,4)$ | 147 | 3 | 3 | 3,3,3 | 6,3,3 |
| $(17,10)$ | 0 | 4 | 9 | 2,3,4,4 | 5,5,14,9 |
| $(29,8)$ | 6728 | 3 | 8 | 2,3,3 | 8,16,8 |

At $h\ge a$ the constant term decides the order. The exceptional height at seven is a reason to check $h<a$ separately. The verifier takes $A$ from integer binomials, compares its first digits with the product identity, and independently evaluates the original difference modulo $p^6$ at each height through $a$, dividing out the factor $p$ in each multiple before inversion. Every retained residue is nonzero. This also verifies the 23 ordinary exceptions in the initial range and all 23 additional ones.

## 6. Multiplicity in two Hessians

For $N$ equal charges of common radius $R$ centred at zero in dimension $D\ge3$, let $M$ be the average of $aa^T/R^2$. Its trace is one. The Hessian is $N\alpha R^{-\alpha-2}((\alpha+2)M-I)$. This is exactly the direction matrix in the planar problem with all radial weights equal.

Take $k$ unscaled axes, $1\le k<D$, and relative squared scale $H>0$ on the others, meaning the spectrum of $M$ is $1/T,H/T$ with multiplicities $k,D-k$, where $T=k+(D-k)H$. Then the positive-definiteness threshold is

$$
\alpha_*=\frac{T}{\min(1,H)}-2
=\max\{k-2+(D-k)H,\ D-k-2+k/H\}.
$$

The difference of the branches times $H$ is $((D-k)H+k)(H-1)$. The only positive crossing is at $H=1$, giving $D-2$. At $k=2$ this is precisely $\max((D-2)H,D-4+2/H)$. At threshold the nullity is $k$ for $H>1$, $D-k$ for $H<1$ and $D$ at equality. A negative direction precludes a minimum below threshold. Isotropy at equality gives a harmonic potential away from the sites, excluding a strict minimum.

There is a geometrical qualification. Rescaling an arbitrary set of axes of a centred polytope need not preserve the radii. In the cyclic construction, take complete real sine and cosine pairs at distinct positive frequencies below half the orbit size, with the alternating column at half frequency if the orbit size is even. Give that column amplitude $1/\sqrt2$ times its block scale. Finite geometric sums give orthogonality, zero means and the required column norms. Full pairs have constant squared length. A lone sine or cosine generally loses that property. Two odd blocks cannot both use the unique alternating column in this construction.

An explicit realisation for **every** $k$ uses all sign choices of $(1,\ldots,1,\sqrt H,\ldots,\sqrt H)$. The common squared radius is $T$, and independent sign changes kill off-diagonal terms. This also resolves strictness at equality for these examples. More generally suppose the weak projections of the normalised sites have constant squared norm $m/s$ where $m$ is the weak multiplicity and $s=\alpha_*+2$. For $H\ne1$ take the dot product $b$ with a unit weak direction. Averaging over sites and directions gives $\mathbb E b^2=1/s$ and $\mathbb E b^4=3m/((m+2)s^2)$. Indeed rotation by 45 degrees gives the fourth coordinate moment three times the mixed square moment, and expanding the squared sum of coordinate squares determines both. In dimension one the fourth moment is one directly.

Expand $(1-2br+r^2)^{-\alpha/2}$ along the weak line and average over the two signs of $r$ to remove odd terms. The quadratic vanishes. Up to a positive multiplier the mean quartic is

$$
3s^2-6s(s+2)+3(s+2)(s+4)m/(m+2)
=6(s+4)(m-s)/(m+2)<0.
$$

Some direction therefore descends on at least one side. This proves strict local minimality exactly above the threshold under the projection hypothesis. The spectrum alone fixes the quadratic test. Variable projected lengths alter the fourth moment.

### One distinguished edge

For the lossless fixed-voltage angle equations, remove a reference row from the oriented incidence matrix $B$. The grounded Hessian is $B\operatorname{diag}(K_e\cos(\theta_i-\theta_j))B^T$. Treat these stiffnesses as parameters. Give one edge stiffness $-t$ and all others one. The common rotation has already been removed.

Ground one endpoint and keep the other as the first variable. With the distinguished edge deleted the interior Dirichlet block is positive definite since each remaining component touches an endpoint. Completing the square leaves that block and the scalar $c_{\rm eff}-t$, where $c_{\rm eff}$ is the minimum remaining energy for unit endpoint difference. This is series conductance on the path left by deleting a ring edge, zero for the broken star, and $(n-2)/2$ on the complete graph since all interior voltages are $1/2$.

| Graph | Interior determinant | Grounded determinant | Critical $t$ |
|---|---:|---:|---:|
| Ring | $n-1$ | $1-(n-1)t$ | $1/(n-1)$ |
| Star | $1$ | $-t$ | $0$ |
| Complete | $2n^{n-3}$ | $n^{n-3}(n-2-2t)$ | $(n-2)/2$ |

The path tridiagonal determinant satisfies $d_j=2d_{j-1}-d_{j-2}$ with $d_0=1,d_1=2$. The star interior is the identity. The complete interior is $nI-\mathbf1\mathbf1^T$ of size $n-2$, with eigenvalue **two** on constants and $n$ on their complement. This factor two matters in passing from conductance to determinant. `thresholds` checks the interior minor and the full determinant at offsets $0,\pm2^{-60}$ through 13 vertices. Relative variation of the positive weights by at most $\rho<1$ puts conductance in $[(1-\rho)c_{\rm eff},(1+\rho)c_{\rm eff}]$ by minimisation, with both ends attained by scaling.

## Which identifications survive?

The planar and centroid Hessians agree exactly after normalising by the positive total radial weight and $\alpha$. The three signed counts and their total in the disk proof are the four characters of the two-sign group. The inverse transform is the same four-character orthogonality used in one coordinate of the code calculation. Requiring integral inverse counts adds the congruence modulo four. The code's conflict graph has its own extra constraints.

The grounded problem has exactly one zero direction at its threshold. At isotropy the Riesz operator has $D$. An invertible congruence preserves nullity, so the two full operators cannot be identified there. On a single simple mode both reduce to an affine scalar after normalisation and orientation of the parameter. The path prices concern shortest words under subset images, and the carry prefixes concern divisibility of integer products. Neither is determined by agreement of a few threshold values with a spectral calculation.
