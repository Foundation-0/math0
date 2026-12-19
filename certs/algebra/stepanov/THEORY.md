# Why the multiplicity buys a square root

On $Y^2=X^5+X$ over $\mathbb F_{25}$, consider

$$
\begin{aligned}
\Phi={}&X^2+3X^6+3X^{10}+(X+3X^5)X^{25}+X^{50}\\
       &+(X+2X^5+X^{25})Y^{26}.
\end{aligned}
$$

Its total degree is 51. On the curve $Y^{26}=(X^5+X)^{13}$, so it
reduces to a monic polynomial of degree 90 in $X$. The norm down to
the $X$ line is its square, of degree 180. Each rational point in the
affine chart costs at least four zeros of this norm, counting with
multiplicity. Thus there are at most 45 affine points and one point at
infinity. The [certificate](certificates/jets-25-g2-m4.json) includes
the other twist. Its upper bound gives a lower bound of six here.
The two actual counts are 46 and six.

Where did those nine terms come from? Imposing four equations at each
of the 45 points presupposes much of the information we want to bound.
The constructor instead solves a system of polynomial identities that
applies to every rational point at once.

## 1. Why count local coefficients?

For a polynomial in any number of variables, write

$$
D^{(\beta)}P(X)=[T^\beta]P(X+T),\qquad
D^{(\beta)}X^\alpha=\binom{\alpha}{\beta}X^{\alpha-\beta}.
$$

The binomial is a product over coordinates. Its image in the prime
subfield gives the coefficient. A jet of order below $m$ is the list
of coefficients with $|\beta|<m$. Their simultaneous vanishing means
membership in the $m$th power of the point ideal. No division by a
factorial is involved. In particular $D^{(p)}X^p=1$ even in
characteristic $p$.

On a smooth curve there is just one local parameter. We check ordinary
Taylor coefficients in that parameter, hence $m$ conditions per point.
Taking partial derivatives while holding $Y$ fixed generally gives the
wrong test. At a simple branch point $P=(a,0)$ of a double cover
$Y^2=F(X)$, the parameter is $Y$ and $X-a$ has order two. If the reduced
auxiliary is $A(X)+YB(X)$ its order is

$$
\min\{2\operatorname{ord}_a A,\ 1+2\operatorname{ord}_a B\}.
$$

The parities preclude cancellation. Python uses this formula. C solves
$F(X(T))=T^2$ recursively using $F'(a)\ne0$. Elsewhere on our charts
$X-a$ is a parameter and the equation gives $Y(T)$ uniquely.

## 2. Why can a nonzero auxiliary survive the curve equation?

Let $q=p^r$. We use the following smooth projective models, always
counting on the normalisation.

| Chart | $h$ | Conditions | Genus | Points outside chart $b$ |
|---|---:|---|---:|---:|
| $Y^2=F(X)$ | 2 | odd characteristic, squarefree $F$ of odd degree $d$ | $(d-1)/2$ | 1 |
| $Y^p-Y=F(X)$ | $p$ | polynomial of degree $d$ prime to $p$ | $(p-1)(d-1)/2$ | 1 |
| $Y^p-Y=aX+t+c/X$ | $p$ | $ac\ne0$, $d=1$, $X\ne0$ | $p-1$ | 2 |

At infinity the base pole has order $d$. A valuation above it with
ramification index $e$ must satisfy $h\operatorname{ord}(Y)=-de$.
Thus $h$ divides $e$. The monic equation has degree $h$, forcing
degree and ramification index both $h$, also after extension of the
constant field. This gives geometric irreducibility and a unique
rational point above infinity. The same argument works at the extra
simple pole $X=0$. For the genus comparison use Riemann–Hurwitz.
The double cover has $d+1$ simple branch points over the algebraic
closure. An Artin–Schreier pole of order $s$ prime to $p$ contributes
$(s+1)(p-1)$ to the different, with no contribution away from poles.
See [Bucur, David, Feigon and Lalín, §2](https://arxiv.org/abs/1304.7876).
The genus serves the audit and is unnecessary for checking a particular
norm bound.

The pole weight of $X^iY^j$ is $w(i,j)=hi+dj$. Work with $0\le j<h$.
These weights are distinct since $\gcd(h,d)=1$. Choose a low monomial
$a=X^iY^j$ with $w(a)<q$ and a high monomial $b'=X^uY^v$ in the
same normal basis. Our columns represent

$$
a(b')^q = X^{i+qu}Y^{j+qv},\qquad
w(a(b')^q)=w(a)+qw(b').
$$

Reducing the weight modulo $q$ recovers the low monomial and then
the high one. In any nonempty sum of distinct columns with nonzero
coefficients the unique largest pole survives. This proves linear
independence **in the function field**. Both checkers require strictly
increasing weights and final coefficient one. The norm supplies a
second nonvanishing check.

## 3. Why do the equations get cheaper?

In any local expansion $b'(T)^q=b'(0)^q+O(T^q)$, since Frobenius
raises every exponent by a factor of $q$. At a rational point
$b'(0)^q=b'(0)$. For $m\le q$, take the first $m$ coefficients of the
low factor and multiply each by the **unraised** high factor. After
summing with unknown coefficients, force each resulting rational
function to be zero identically. Only at this stage may the high
factor be replaced. Replacing it before differentiation would change
the equations.

For a double cover away from $F=0$, expand

$$
Y(X+T)=Y\sum_{k\ge0}G_k(X)T^k/F^k,\qquad G_0=1,
$$

$$
2G_k=F^{k-1}D^{(k)}F-\sum_{0<l<k} G_lG_{k-l}.
$$

The equation of order $k$ is cleared by $F^k$. Above a root of
$F$, all terms with $v>0$ already vanish to order at least $q$.
For each $j=0,1$ and $2k+j<m$, separately impose that

$$
\sum_{i,u} c_{ij u0}\binom{i}{k}X^{i-k+u}
\equiv 0 \pmod F,
$$

omitting $i<k$. Evaluating at rational roots suffices, so this
divisibility condition may impose more rows than necessary.

For Artin–Schreier write $Y(X+T)=Y+\sum_{k>0}H_kT^k$. With $F$ now
denoting the entire right hand side, including any Laurent term,

$$
H_k=\mathbf1_{p\mid k} H_{k/p}^p-D^{(k)}F.
$$

The first term is omitted when $p\nmid k$. Laurent coefficients use
$\binom{-a}{k}=(-1)^k\binom{a+k-1}{k}$. Multiply truncated series to
obtain the jets of every low monomial. For the two-pole chart omit
high monomials with $u=0,v>0$ so the high factor is regular at zero.

After reduction to $Y$-degree below $h$, each coefficient in each
identity is one field-linear row. [The constructor](stepanov/construct.py)
performs sparse column elimination, carrying the expression of every
pivot in the original basis. The first dependence gives $\Phi$.
The search has no list of rational points as input. The checkers can
accept any sound witness in the format, independently of how it was found.

## 4. Why a square root, and when is it sharp?

Here is a dimension estimate for the mathematical construction as
$q$ varies with fixed $h,d$. The executable profile has separate size
limits. Take low weights through $A=q-1$ and high weights through $B$.
The number of normal monomials of weight at most $R$ is at least
$R+1-G$, where $G=(h-1)(d-1)/2$. Indeed the first weight in each
residue class modulo $h$ is $dj$, $0\le j<h$, so the number of
missing nonnegative weights is $\sum_j\lfloor dj/h\rfloor=G$.
This elementary count plays the role of Riemann–Roch. The two-pole
omission costs at most another $h-1$ columns per low monomial.

Consequently, for large $q,B$, we have at least
$(q-G)(B+1-G-(h-1))$ columns. An upper bound for the number of rows is

$$
m(q+B) + C\binom m2 + dm,
$$

where $C=2(d-1)$ for a double cover, $p(d-1)$ for a polynomial
Artin–Schreier cover and $2p$ for the two-pole case. To see this,

- $\deg G_k\le k(d-1)$, so the cleared order-$k$ identity has weight
  at most $A+B+2k(d-1)$. The extra branch rows cost at most $dm$.
- For polynomial $F$, $\deg H_k\le k(d-1)$ by induction. The
  order-$k$ weight is at most $A+B+pk(d-1)$.
- At a simple Laurent pole, $H_k$ has exponents between $-2k$ and zero.
  Reducing $Y^{j+v}$ can introduce at most one extra factor of $F$,
  whose denominator is paid by $X^u$ if $v>0$. Multiplication by
  $X^{2k}$ therefore clears the equation at a cost of $2pk$ in weight.

A cleared identity of weight $W$ has at most $W+1$ normal coefficients.
Set $m=\lfloor\sqrt q\rfloor$ and $B=m+K$. The leading $qm$ cancels.
Columns minus rows is bounded below by
$(K+1-G-(h-1)-1-C/2)q-O_{h,d,K}(\sqrt q)$.
For example $K=G+h+C+2$ suffices eventually. The pole budget is
$A+qB$. At the extra pole, the low factor costs at most $h-1$ more.
Dividing by $m$ gives $q+O_{h,d}(\sqrt q)$. The balance is between a
$q/m$ cost from the low space and an order-$m$ cost from growing
the equations. Raising the multiplicity alone gives no cancellation.

**A square-field comparison.** When $q=s^2$, a Bombieri-style
restriction takes $a^s(b')^q$ with $w(a)<s$ and $m=s$. All positive
jets below $s$ vanish automatically. Solve just $\sum c a^s b'=0$.
Reduction of $a^s$ gives the same certificate format. For the odd
double covers take $B=s+2g$. If $s>(g+1)^2$, the column count
$(s-g)(s+g+1)$ exceeds the $s^2+g+1$ possible normal coefficients
through weight $s(s-1)+B$. Thus the projective bound is at most
$q+(2g+1)s$. Smaller parameters can still give a dependence.

This restricted space and the full jet space give different finite
answers. For $Y^2=X^{2g+1}+X$ over $\mathbb F_{49}$ the restricted
upper bounds are $67,83,99$. Full jets at $m=7$ give $65,79,93$.
At $m=6$ they give $64,78,92$, all attained and all equal to
$q+1+2g\sqrt q$. Over $\mathbb F_{29}$ the separate elliptic sweep
goes $59,46,41,44$ at $m=1,2,4,8$. Higher multiplicity can lose ground.
The [full ledger](AUDIT.md) retains every comparison.

The classical sharpening from a uniform estimate over extensions to
the sharp Hasse–Weil constant uses further reasoning about the zeta
function. See [Kedlaya, §5.1](https://kskedlaya.org/weil-cohom/Weil-cohom-7.html)
and [Tao's account](https://terrytao.wordpress.com/2014/05/02/the-bombieri-stepanov-proof-of-the-hasse-weil-bound/).
Our finite computations do not implement that amplification.

## 5. Why does degree count points, even above the same abscissa?

Form the norm of $\Phi$ over $\mathbb F_q(X)$. Python multiplies the
conjugates under $Y\mapsto -Y$ or $Y\mapsto Y+i$ for $i\in\mathbb F_p$.
C takes the determinant of multiplication on $1,Y,\ldots,Y^{h-1}$.
At infinity its largest exponent is the pole weight of $\Phi$.
For a polynomial chart use the norm as is. On the punctured line divide
by $X^e$ where $e$ is its least Laurent exponent, possibly negative.
Let $P(X)$ denote this nonzero polynomial and $D=\deg P$.

At a split fibre the norm multiplies one series per sheet. At a branch
of the double cover the two conjugate factors have equal $Y$-order,
and $X-a$ has order two. Thus for $r_a$ rational points over $a$,

$$
(X-a)^{mr_a}\mid P,\qquad
m\sum_a r_a\le D,\qquad N\le U=b+\lfloor D/m\rfloor .
$$

Both programs additionally consume these factors by exact division,
which checks all the univariate Hasse conditions together. This is the
degree-versus-intersection count behind the construction. Points over
poles are counted separately. Vanishing is required only on the chart
where the auxiliary is regular.

## 6. How do lower bounds and character sums follow?

For a nonsquare $\nu$, the two equations $Y^2=F$ and $Y^2=\nu F$
have two affine solutions in total over every $X$, even at a zero.
Including infinity, $N+N'=2(q+1)$ and $N\ge2(q+1)-U'$.

The image of $y\mapsto y^p-y$ is the trace-zero hyperplane, since
its kernel has size $p$ and the field trace is surjective. Use shifts
of traces $t=0,\ldots,p-1$. Put $M=q+1-b$. With $a_t$ the number
of inputs satisfying $\operatorname{Tr}(F(x))=-t$, we have
$N_t=b+pa_t$ and $\sum a_t=M$. Hence

$$
u_t=\min(M,\lfloor(U_t-b)/p\rfloor),\qquad
l_t=\max(0,M-\sum_{i\ne t}u_i),\qquad N_t\ge b+pl_t .
$$

The standard character sum is $S=\sum_t a_t\exp(-2\pi it/p)$.
For fixed $p,d$ the point bounds give $a_t=M/p+O_{p,d}(\sqrt q)$.
The uniform part cancels. The finite bound maximises $|S|^2$ on the
box $[l,u]$ cut by the sum constraint. This is convex, hence some
vertex attains the maximum. At most one coordinate there is free,
and it too is integral by the sum constraint. Checking those vertices
is exact for the available information. It need not be sharp for the
particular curve.

For $C_j=\sum_i a_i a_{i+j\bmod p}$, $|S|^2=C_0-C_1$ at $p=2,3$.
At $p=5$,

$$
2|S|^2=2C_0-C_1-C_2+(C_1-C_2)\sqrt5.
$$

Signs and integer squares compare these real algebraic numbers exactly.
Taking $F=X+c/X$ gives Kloosterman sums on $\mathbb F_q^\times$.

## 7. What transfers to the other problems?

The common operation is the kernel of a linear map to truncated local
expansions, followed by a proof that a surviving polynomial cannot
vanish too much. For [Kakeya sets](KAKEYA.md), $n$ independent
coordinates cost $\binom{n+m-1}{n}$ rows per point. Restriction to a
line returns to one variable. Frobenius enters the grid basis through
$X_i^q-X_i$ and its first nonzero jet. Curve pole weights are replaced
by a triangular basis on a projective chart. The shared code implements
the binomial map and elimination.

For [progression-free sets](SLICE_RANK.md) the degree budget survives
but the obstruction changes. A zero indicator has low slice complexity
in the ambient space and large diagonal rank on the set. There is no
claim that a high-multiplicity kernel proves the diagonal lemma.
