# Periodic states of the greedy metallic clock

For each positive integer $q$, the greedy metallic clock has exactly $q^2$ periodic states in $q^{-1}\mathbb Z[\beta]\cap[0,1)$. Conjugation identifies those states by two rectangles. The earlier torus Smith-factor count then applies to the greedy periodic states via their unique residue representatives.

## The clock and exact order

Fix an integer $m\ge1$. Let $\beta=(m+\sqrt{m^2+4})/2$ be the positive root of $X^2-mX-1$, and put $R=\mathbb Z[\beta]$. The other root is $\bar\beta=m-\beta=-1/\beta$. Write $c=\beta-m=1/\beta$, so $0<c<1$ and $m<\beta<m+1$. In particular $\beta$ is a unit of $R$, with inverse $c\in R$.

The discriminant $\Delta=m^2+4$ is between $m^2$ and $(m+1)^2$ for $m\ge2$. For $m=1$ it is between $2^2$ and $3^2$. Irrationality of $\beta$ gives a unique pair $(a,b)\in\mathbb Z^2$ for each element $(a+b\beta)/q$ of $q^{-1}R$ at fixed $q\ge1$.

Conjugation preserves addition and multiplication because both roots satisfy the same quadratic equation. In coordinates it sends $(a,b)$ to $(a+mb,-b)$.

For exact ordering, twice the numerator $a+b\beta$ is $t+b\sqrt\Delta$, where $t=2a+mb$. When $t$ and $b$ have the same sign or either is zero, the sign is that of $t+b$.

When the signs differ, compare $t^2$ with $b^2\Delta$. If $t^2>b^2\Delta$, take the sign of $t$. Otherwise take the sign of $b$. Equality in this second case would make $\Delta$ a rational square, which for an integer $\Delta$ would make it an integer square.

The same comparison orders two represented elements by subtraction. The integer floor has a direct formula. For $b\ge0$ use $s=\operatorname{isqrt}(b^2\Delta)$, the greatest integer with square at most $b^2\Delta$. For $b<0$ use $s=-\operatorname{isqrt}(b^2\Delta)-1$. Then $s\le b\sqrt\Delta<s+1$, so

$$
\left\lfloor\frac{a+b\beta}{q}\right\rfloor
=\left\lfloor\frac{2a+mb+s}{2q}\right\rfloor .
$$

Indeed, after division by $2q$ an integer numerator has remainder between $0$ and $2q-1$. Adding the fractional part of $b\sqrt\Delta$ preserves the floor.

Write $x=(a+b\beta)/q$ and $y=(a+b\bar\beta)/q$. For $0\le x<1$ the greedy map $T(x)=\beta x-\lfloor\beta x\rfloor$ uses a digit $d\in\{0,\ldots,m\}$. Its action on the two embeddings and on the integer pair is

$$
(x,y)\longmapsto (\beta x-d,-cy-d),\qquad
(a,b)\longmapsto (b-qd,a+mb).
$$

This gives a self-map of $q^{-1}R\cap[0,1)$.

## Theorem 1. The periodic domain

A state is purely periodic if $T^n(x)=x$ for some $n\ge1$. Define

$$
D_m=([0,c)\times(-\beta,1))\ \cup\ ([c,1)\times(1-\beta,1)).
$$

The purely periodic states are exactly the points $(x,y)\in D_m$ with $x\in q^{-1}R$ and $y=\bar x$. The greedy map permutes these points, and every orbit starting in $q^{-1}R\cap[0,1)$ enters this set.

### Every orbit reaches a cycle in the domain

Let $J=[-\beta,1]$. The affine map $y\mapsto-cy-d$ sends $J$ to $[-c-d,1-d]\subseteq J$ for every allowed digit. If $r$ is the point of $J$ nearest $y$, its image belongs to $J$. Therefore the distance of the next conjugate to $J$ is at most $c|y-r|$. All conjugates along an orbit are bounded. The real coordinates stay in $[0,1)$.

A bounded set in these two coordinates contains finitely many states at fixed $q$. In fact

$$
b=\frac{q(x-y)}{\beta+c},\qquad a=qx-b\beta ,
$$

so both integer coefficients are bounded. Some state therefore repeats and all subsequent states lie on a cycle. If a cycle has length $n$, the distance at any state is at most $c^n$ times itself, so it is zero. Each cycle is in $[0,1)\times J$.

On such a cycle $y=1$ would force $x=1$ by conjugation. The value $y=-\beta$ would require its predecessor to have $y=1$ and digit $m$, since $-c-m=-\beta$. Thus both edges of $J$ are strict on a cycle.

If the image real coordinate is $u\ge c$, the preceding digit is at most $m-1$ because digit $m$ gives $u=\beta x-m<c$. With preceding $y<1$, the image conjugate satisfies $-cy-d>-c-(m-1)=1-\beta$. This proves that every cycle lies in $D_m$.

### The inverse on the embedded lattice

For a proposed image $(u,v)$ and digit $d$, the candidate predecessor is

$$
(x,y)=\bigl(c(u+d),-\beta(v+d)\bigr).
$$

For $0\le u<1$, digit $0$ places $x$ in $[0,c)$. Each digit $1\le d\le m-1$ places $x$ in $[c,1)$. Digit $m$ places $x$ there exactly when $u<c$, since $c\beta=1$. In every allowed case $\beta x=u+d$, so the greedy digit is $d$.

For digit $0$, the condition $-\beta<y<1$ becomes $-c<v<1$. For an allowed positive digit, $1-\beta<y<1$ becomes $-c-d<v<1-c-d$. These open intervals are disjoint. The upper endpoint for $d+1$ equals the lower endpoint for $d$. When $u<c$ their union covers $(-\beta,1)$ apart from the internal cuts. When $u\ge c$ it covers $(1-\beta,1)$ apart from the internal cuts.

A cut $v=-c-j$ has conjugate $u=\beta-j$ for an integer $j$ with $0\le j\le m$. For $j<m$ this gives $u\ge1+c$. For $j=m$ it gives $(u,v)=(c,-\beta)$, outside $D_m$. Thus every embedded lattice point of $D_m$ lies in one of the intervals and has a unique digit. Its predecessor is also in the lattice because $c\in R$. In numerator coordinates $(a,b)$ for the image, the inverse returns $(b-m(a+qd),a+qd)$.

Conversely, the same interval computation puts the image of each domain point inside $D_m$. This proves bijectivity on the embedded lattice. The set is finite by the coefficient bounds above, so its points all lie on cycles. Together with eventual entry into a cycle, this proves the characterization.

The lattice points on the supporting lines are determined by a single coordinate. The line $x=0$ gives $(0,0)$ and $x=1$ or $y=1$ gives $(1,1)$. Both $x=c$ and $y=-\beta$ give $(c,-\beta)$, which reaches zero after one step. The line $y=1-\beta$ gives $x=1+c$. The inverse cuts are accounted for above.

## Theorem 2. One periodic state per residue class

Fix integers $m\ge1$ and $q\ge1$. Each class of $q^{-1}R$ modulo $R$ contains exactly one purely periodic state, so there are $q^2$ periodic states in $q^{-1}R\cap[0,1)$.

Embed $q^{-1}R$ into the plane by $x\mapsto(x,\bar x)$. Fix a class modulo $R$ and choose any representative $e\in q^{-1}R$. For each integer $j$, use the representative

$$
x_j=e+j\beta-\lfloor e+j\beta\rfloor,\qquad
y_j=\bar e+j\bar\beta-\lfloor e+j\beta\rfloor .
$$

These enumerate the representatives in $0\le x<1$, since adding $j\beta$ fixes the coefficient of $\beta$ and there is just one integer translate in that strip.

As $j$ increases by one, the change in the subtracted integer is $m$ or $m+1$. In the first case $x_j=x_{j-1}+c\ge c$ and $y_j=y_{j-1}-\beta$. In the second case $x_j=x_{j-1}+c-1<c$ and $y_j=y_{j-1}-\beta-1$. The real coordinate of the new point thus determines the change in its conjugate.

In both cases the lower bound for $y_j$ in $D_m$ says exactly that $y_{j-1}>1$. The upper bound says $y_j<1$. The conjugate coordinate decreases by at least $\beta$ at each step, so it tends to opposite infinities at the two ends of the integer sequence. No $y_j$ equals $1$, as that would force $x_j=1$.

There is one crossing of height $1$, and it gives one domain point in the class.

The coefficients $(a,b)$ taken modulo $q$ identify $q^{-1}R/R$ with $(\mathbb Z/q\mathbb Z)^2$. Each of the $q^2$ classes therefore contributes one periodic state, including when $q=1$ or $q$ shares a factor with $m$.

## Theorem 3. Returns and the two Smith factors

The factors and torus q-grid count are restated from [golden-return-grids, Theorem 1](https://github.com/Foundation-0/math0/blob/3f7be5a3eba6655e9cc560b4da05e2cf33c0263f/studies/golden-return-grids/FINDINGS.md), [its greedy-return report](https://github.com/Foundation-0/math0/blob/3f7be5a3eba6655e9cc560b4da05e2cf33c0263f/studies/golden-return-grids/REPORT.md), and the [Lean rational period law](https://github.com/Foundation-0/math0/blob/3f7be5a3eba6655e9cc560b4da05e2cf33c0263f/studies/eim1-exact-certificates/lean/Eim1Cert/PeriodLaw.lean). The earlier greedy argument concerns rational starting points. The extension here is the correspondence between the return kernel and all purely periodic states in the quadratic denominator lattice, by Theorems 1–2.

Fix integers $m\ge1$, $n\ge1$ and $q\ge1$. The states in $q^{-1}R\cap[0,1)$ that return after $n$ steps number $\gcd(q,\delta_1)\gcd(q,\delta_2)$, where $\delta_1,\delta_2$ are the Smith factors of the return matrix $M^n-I$ defined below.

Use column coordinates in the basis $1,\beta$. Multiplication by $\beta$ is given by

$$
M=\begin{pmatrix}0&1\\1&m\end{pmatrix}.
$$

Put $U_0=0$, $U_1=1$ and $U_{k+1}=mU_k+U_{k-1}$ for $k\ge1$. For $n\ge1$,

$$
M^n=\begin{pmatrix}U_{n-1}&U_n\\U_n&U_{n+1}\end{pmatrix}.
$$

This holds for $n=1$, and multiplication by $M$ advances the indices by the recurrence. The trace $L_n=U_{n-1}+U_{n+1}$ is also $\beta^n+\bar\beta^n$, since the two eigenvalues of $M$ are the distinct roots of $X^2-mX-1$. The determinant of $M^n$ is $(-1)^n$.

Write $A=M^n-I$. The two-by-two determinant identity $\det(A)=\det(M^n)-\operatorname{tr}(M^n)+1$ gives $\det(A)=1+(-1)^n-L_n$. For odd $n$ this is $-L_n<0$ since $L_n=\beta^n-c^n>0$. For even $n$ it is $2-L_n<0$ since $\beta^n+c^n-2=(\beta^n-1)^2/\beta^n>0$. Hence $A$ has rank two throughout.

### Integer diagonal reduction

Row swaps, column swaps, sign changes, and integer multiples of one row or column added to the other have integer inverses. They preserve the gcd of all entries and the absolute determinant. They implement a Smith reduction, which means changing the integer bases of the domain and range to get a diagonal matrix with positive entries in divisibility order.

For completeness, move a nonzero entry to the top left. Divide the entry below the pivot by it and use a row addition to replace the entry below by the remainder. If that remainder is nonzero, swap rows to lower the absolute pivot. Do the corresponding column operation on the entry to the right.

Repeat until the pivot divides both entries and they are cleared, using each nonzero remainder to lower the absolute pivot.

When the matrix is diagonal, if the pivot fails to divide the second entry, add the second row to the first. The entry to the right now has a nonzero remainder upon division by the pivot, so the column step again lowers the absolute pivot. Descent in the positive integers terminates. Changing signs gives $P A Q=\operatorname{diag}(\delta_1,\delta_2)$ with $P,Q$ invertible over $\mathbb Z$ and $\delta_1\mid\delta_2$.

The gcd of the two diagonal entries is then $\delta_1$. In $A$, the last diagonal entry is $(U_{n-1}-1)+mU_n$, so the gcd of all four entries is $\gcd(U_n,U_{n-1}-1)$. The product of the two diagonal entries is the absolute determinant. Thus

$$
\delta_1=g_n=\gcd(U_n,U_{n-1}-1),\qquad
\delta_2=\frac{L_n-1-(-1)^n}{\delta_1}.
$$

### Returning classes and their sublattice

Theorem 2 identifies each periodic point with one residue class. On these classes the greedy digit is an integer and the induced action is multiplication by $M$ modulo $q$. A class returns after $n$ steps exactly when $Az\equiv0\pmod q$ for its column $z=(a,b)^\mathsf{T}$.

The unique domain representative then returns as well. Every state fixed by $T^n$ is periodic, so this accounts for all fixed points in the interval.

Set $h_i=\gcd(q,\delta_i)$ for $i=1,2$. The matrices $P$ and $Q$ are invertible modulo $q$. Writing $z=Qw$, the return condition becomes $\delta_iw_i\equiv0\pmod q$ in each coordinate. Dividing by $h_i$ leaves coprime factors, so this condition is equivalent to $w_i$ being a multiple of $q/h_i$. In integer numerator coordinates the full return sublattice is

$$
\Lambda_{m,n,q}
=Q\operatorname{diag}(q/h_1,q/h_2)\mathbb Z^2,
\qquad [\mathbb Z^2:\Lambda_{m,n,q}]=\frac{q^2}{h_1h_2}.
$$

The returning classes are $\Lambda_{m,n,q}/q\mathbb Z^2$, isomorphic to $\mathbb Z/h_1\mathbb Z\oplus\mathbb Z/h_2\mathbb Z$. In particular

$$
\big|\operatorname{Fix}(T^n)\cap q^{-1}R\cap[0,1)\big|
=\gcd(q,\delta_1)\gcd(q,\delta_2).
$$

These are counts for periods dividing $n$. For least periods, subtract the counts of points of least period $f$ for all proper positive divisors $f$ of $n$. Each cycle of least period $n$ consists of $n$ such points.

### The rational grid and period one

Every rational point $p/q$ in $[0,1)$ belongs to $D_m$, since its conjugate equals itself. Its column is $(p,0)^\mathsf{T}$. The two return congruences are $q\mid p(U_{n-1}-1)$ and $q\mid pU_n$. By Bézout's identity these are equivalent to $q\mid p g_n$. The rational points that return are $j/\gcd(q,g_n)$ for $0\le j<\gcd(q,g_n)$.

If $p/q$ is reduced, the condition is $q\mid g_n$: a reduced fraction returns after $n$ steps exactly when its denominator divides $g_n$. Zero has reduced denominator one and returns after every positive number of steps.

At period one the equation $\beta x-d=x$ gives $x=d/(\beta-1)=d(1-m+\beta)/m$. The interval $0\le x<1$ is equivalent to $0\le d\le m-1$. Such a point is in $q^{-1}R$ exactly when $m\mid qd$. There are $\gcd(q,m)$ choices, in agreement with $\delta_1=1$ and $\delta_2=m$. Zero is the only rational one. The boundary point $c$ maps to zero and is outside the fixed set.

For $m=1$, $n=4$ and $q=5$, the factors $(1,5)$ give five fixed points, one rational. For $m=1$ and $n=24$, the recurrence gives $U_{23}=28657$, $U_{24}=46368$, $U_{25}=75025$, and $L_{24}=103682$. The factors are $(144,720)$. On the grid $q=16$ all $256$ periodic states return after $24$ steps, of which $16$ are rational.

## Prior work and what is new

Schmidt proved that for a Pisot base the **eventually** periodic points in $[0,1)$ are precisely the elements of $\mathbb Q(\beta)$ in that interval (K. Schmidt, *On periodic expansions of Pisot numbers and Salem numbers*, Bull. London Math. Soc. 12 (1980), 269–278, [DOI](https://doi.org/10.1112/blms/12.4.269); primary abstract). This includes points with a preperiod: $c=1/\beta$ maps directly to zero. For the metallic units satisfying $\beta^2=m\beta+1$, Schmidt also establishes pure periodicity of rational starting points in $[0,1)$, as reported in Section 1 by Zuzana Masáková and Edita Pelantová, [*Periodicity and pure periodicity in alternate base systems*](https://doi.org/10.1007/s40993-024-00542-5), Research in Number Theory 10, article 55 (2024). The full Schmidt paper was not accessible during this source check; the eventual-periodicity statement is confirmed by its primary abstract.

Hama and Imahashi determined the periodic $\beta$-expansions for certain classes of Pisot numbers (M. Hama and T. Imahashi, Periodic $\beta$-expansions for certain classes of Pisot numbers, Comment. Math. Univ. St. Paul. 46 (1997), 103-116).

Ito and Rao described purely periodic expansions with a Pisot unit base (S. Ito and H. Rao, Purely periodic $\beta$-expansions with Pisot unit base, Proc. Amer. Math. Soc. 133 (2005), 953-964).

The metallic roots are Pisot units, so Theorem 1 is a self-contained derivation in known natural-extension theory, not a claim of priority for the two-rectangle domain. Relative to the merged repository work cited in Theorem 3, this bundle extends the rational greedy-return interpretation to all of $q^{-1}R$: it establishes a unique purely periodic representative for every class modulo $R$ (Theorem 2), including when $\gcd(q,m)>1$, and identifies the fixed set of the greedy map on that lattice with the existing torus kernel count. The Smith factors, torus q-grid count and rational period law are reused, not new. Hama–Imahashi and Ito–Rao are contextual references; their full texts were not checked during this comparison. No external priority is claimed.

## What the exact replay covers

The primary verifier builds the domain by testing integer coefficient pairs. It checks the inverse at every enumerated state, iterates the greedy map, enumerates the full residue kernel behind each return count, and compares that count with the determinant and entry gcd formula.

On the domain $|x-y|<1+\beta<2(\beta+c)$, so it suffices to enumerate $|b|<2q$. For each such $b$, the real interval allows exactly $q$ consecutive integers $a$, starting at $-\lfloor b\beta\rfloor$.

The oracle builds its representatives by crossing the conjugate height of $1$. It uses a root polynomial sign test, walks each cycle once, and reduces matrices by row and column operations with tracked integer basis changes.

The full orbit grid uses $1\le m\le6$ and $1\le q\le12$, with extra golden grids at $q=16,18,24,48,72,144$. All use $1\le n\le24$. Both programs test the rectangle edges and, for $q\le4$, additional starts outside the periodic domain.

Both programs enumerate the complete residue kernel for every return count on the orbit grid. At the golden moduli $180,240,720,1440$ and age $24$ they enumerate all $q^2$ residue pairs and compare the kernel size with the two-factor count.
