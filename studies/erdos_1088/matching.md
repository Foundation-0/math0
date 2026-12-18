# How many points can the complete layer accommodate?

Let $X$ be the centred weight-five layer in $H=\mathbf 1^\perp\subset\mathbb R^D$. Write $M(D)$ for the maximum number of points of $H\setminus X$ that can be added simultaneously without creating four points with six distinct distances.

**Theorem.** For all sufficiently large $D$,

$$
2D\le M(D)\le 2D+13.
$$

The two simplex shells give the lower bound. The upper bound uses the [one-point classification](extensions.md). Its dependence on the complete layer matters. We can control the linear term here because every five-set is available when we test two new points.

## Repeated scales

Take $D\ge122$. Apart from the origin, every additional point has the form $t_i=t(e_i-\mathbf 1/D)$ with $t\ne0$. Call the scale $t$ repeated when it occurs at two or more indices. We will show that, outside a finite set of dimensions, each index supports at most two repeated scales.

Multiply squared distances by $D/(D-1)$ and put

$$
b=\frac1{D-1},\quad L=2+2b,\quad c=5-20b,\quad A_j=10b-jL.
$$

The two possible labels from $t_i$ to $X$ are

$$
P_j(t)=t^2+A_jt+c,\qquad j=0,1,
$$

where $j$ records membership of $i$ in the five-set. Write $P(t)=\{P_0(t),P_1(t)\}$. The labels between $t_i$ and $r_k$ are

$$
C_0=(t-r)^2\quad(i=k),\qquad C_1=t^2+r^2+2btr\quad(i\ne k).
$$

For either choice of indices, the four entries of $P(t),P(r)$ and the applicable $C_\delta$ must contain a repetition. Indeed, we can choose two five-sets separating both indices, and prescribe their own label freely among $L,2L,3L,4L,5L$. To obtain $aL$, put one index in each of the two private parts, using a spare index if $i=k$, and complete the sets with $5-a$ common positions and $a-1$ further private positions each. If the five entries were distinct, they would have to exhaust all five labels of $X$ to preclude a rainbow quadruple.

In fact no nonzero scale can have both entries in that list. Their difference $Lt$ would force $t$ to be an integer with $1\le |t|\le4$. Writing $P_0(t)=mL$ gives

$$
t^2+5-2m=b(20+2m-10t).
$$

The right side has absolute value below one, so both sides must vanish. This requires $10t=20+2m$, hence $m=5$ and $t=3$, which fails $t^2+5=2m$. Thus the repetition is necessary.

For a fixed nonzero $t$ the condition allows at most fourteen scales $r$ at a different index. Four equations $P_a(t)=P_j(r)$ each allow at most two roots, two equations $C_1=P_a(t)$ at most two each, and two equations $C_1=P_j(r)$ at most one each. The last two are linear and could vanish identically only if $t^2=c$ and $2bt=A_j$, which would give $t=5$ or $4-1/b$. At the same index the count also holds, since the corresponding identity would require $t^2=c$ and $-2t=A_j$, again impossible.

If no scale repeats, choosing any point bounds the total number of nonzero scales by $28$. If a scale repeats, every scale occurs at an index different from at least one occurrence of it, so there are at most fourteen in total. With at most one repeated scale we have at most $D+13$ nonzero points. With two or more repeated scales there are at most twelve single occurrences, so the claimed bound follows once we show that repeated scales contribute at most $2D$ points. We allow one more point for the origin throughout.

## The equations for two repeated scales

Suppose distinct repeated scales $t,r$ occur at a common index. Both choices of $C_\delta$ must pass the repetition test.

* If $P(t)$ and $P(r)$ are disjoint, both $C_0$ and $C_1$ must belong to their union.
* Otherwise the two sets share exactly one value. Sharing both would force $t=-r$ by the differences, and then $A_0+A_1=0$ by the sums, impossible here. If either $C_\delta$ belongs to the union we have a second equality.
* In the remaining case both $Lt^2$ and $Lr^2$ must lie in $P(t)\cup P(r)\cup\{C_0,C_1\}$. Indeed, take $t_i,r_i,t_k$ with $k\ne i$, and choose a five-set separating $i,k$ which sees $r_i$ at its unshared label. The three labels to the five-set are all distinct. Also $C_0,C_1$ are distinct because $Ltr\ne0$. With both outside the union, only $Lt^2$ can give a repetition. Interchanging the scales gives the other condition.

We eliminate $r$ from these cases. The following specifies the products in [matching.py](matching.py). They are polynomials in $t$ with coefficients in $\mathbb Z[b]$. For two equations $f=g=0$ use the determinant of the Sylvester matrix in $r$, padding to the indicated total degrees in $(t,r)$. A common root annihilates this determinant. Two different roots at the same $t$ make the determinant vanish to order at least two, since the two evaluation vectors of powers of $r$ are independent null vectors and all cofactors vanish.

Form a product $U$ of the following 36 factors.

1. For a shared value take $P_i(t)=P_j(r)$ with $i,j\in\{0,1\}$. When $i=j$, cancel $t-r$, giving $f=t+r+A_i$. Otherwise use $f=P_i(t)-P_j(r)$. Pair this with $g=E-C_\delta$, where $E$ runs over $P_0(t),P_1(t),P_{1-j}(r)$ and $\delta$ over $0,1$. This gives 24 determinants.
2. If the two cross labels belong to different sets, pair $P_i(t)-C_\delta$ with $P_j(r)-C_{1-\delta}$, giving eight more determinants.
3. If both cross labels belong to $P(t)$, write $C_0=P_i(t)$ and $C_1=P_{1-i}(t)$. Subtraction forces $r=2i-1$, so include the factor $P_i(t)-(t-(2i-1))^2$. For both labels in $P(r)$ include $t-(2i-1)$ instead. In this case $r$ is unique because $P_i(r)-(t-r)^2$ has linear coefficient $A_i+2t\ne0$ at this $t$. This accounts for the last four factors.

The third case of the repetition test gives two further products $V,W$. For each of the four shared-value equations $f$ in step 1, pair it with $E-Lt^2$ for $V$, and with $E-Lr^2$ for $W$, where $E$ runs through all four entries of the sets and both cross labels. For $E=C_1$ cancel the nonzero difference of scales, taking $r+(1+2b)t$ and $t+(1+2b)r$, respectively. Each product has 24 determinants.

## Why one finite calculation suffices

A determinant for degrees $p,q$ has degree at most $pq$ in $t$. In the Sylvester expansion each term uses $q$ coefficients of the first equation and $p$ of the second. Their powers of $r$ sum to $pq$ by the column indices and row shifts, leaving at most $pq$ degrees in $t$. This gives degree bounds $108,66,66$ for $U,V,W$.

Both $V,W$ are divisible by $t^6$. For each of the two choices $i\ne j$, the first equation vanishes at $(0,0)$ and the second equation for $C_0$ or $C_1$ is homogeneous of degree two or one respectively after cancellation. Factoring the homogeneous polynomial into linear factors over an algebraic closure of $\mathbb Q(b)$ shows that the determinant has a factor $t$ per linear factor, since substituting $r=\lambda t$ into the first equation gives zero at $t=0$. All these linear factors have nonzero coefficient of $r$ over that field.

At $b=7$ modulo the prime $65537$ the two independent calculations give the full degrees and

$$
\gcd(U,\partial_t U)=1,\qquad \gcd(V/t^6,W/t^6)=1.
$$

The first calculation interpolates each small determinant separately and uses Euclidean division. [The second](matching_oracle.py) evaluates the products directly with Sylvester matrices, interpolates the three products and checks nonsingularity of the two larger Sylvester matrices. Run both from this directory to compare all 243 coefficients in ascending order.

```sh
python3 -I -B matching.py
python3 -I -B matching_oracle.py
```

Thus the leading coefficients and the two resultants in $t$ are nonzero polynomials in $b$ over the integers. Their product can vanish for only finitely many values $b=1/(D-1)$. In fact each small determinant has degree at most four in $b$, because its entries are affine in $b$. The three products have degrees at most $144,96,96$ in $b$, so at most $144+96+96+215\cdot144+120\cdot96=42816$ dimensions above the initial cutoff need be excluded by this argument.

In every other dimension the third case is impossible for nonzero $t$ by the second coprimality check. In the first two cases $U(t)=0$. Its simple roots allow only one factor to vanish and only one partner $r$ within that factor. Hence no index can support three distinct repeated scales, as required.
