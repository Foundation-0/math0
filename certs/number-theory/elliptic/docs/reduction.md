# How to read a local reduction certificate

At 2 the equation $y^2=x^3+4x$ has $v_2(\Delta)=12$. Divisibility by
$2^{12}$ alone leaves open the possibility of a better model. Tate's
algorithm finds a fiber of type $I_3^*$ and proves that this equation is
already minimal. The resulting eight geometric components give
$f_2=12+1-8=5$ by the Ogg–Saito conductor formula.

## Record and scope

Each line uses the following fields in order.

~~~text
tate name p a1 a2 a3 a4 a6 symbol splitting v v_min c_p m_p f_p
~~~

The five coefficients describe
$y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6$.
Here $v$ is the input discriminant valuation, $v_{\min}$ is its value
after minimization, $c_p$ is the order of the rational component group
and $m_p$ counts geometric irreducible components of the special fiber
of the minimal regular model. The final field is $v_{\min}+1-m_p$.
The splitting column reports how the decisive quadratic
factors over $\mathbb F_p$, or the number of rational roots of the
decisive cubic. A dash means that no such distinction is needed.

Both implementations factor the discriminants of the eight named
equations and check minimality at every prime divisor. Good reduction
at every other prime gives exponent zero. The product of $p^{f_p}$
recovers the conductor in each name.

| Equation | Prime | Fiber | Splitting | $v_{\min}$ | $c_p$ | $m_p$ | $f_p$ |
|---|---:|---|---|---:|---:|---:|---:|
| 11a1 | 11 | $I_5$ | split | 5 | 5 | 5 | 1 |
| 32a1 | 2 | $I_3^*$ | split | 12 | 4 | 8 | 5 |
| 32a2 | 2 | III | – | 6 | 2 | 2 | 5 |
| 27a1 | 3 | $\mathrm{IV}^*$ | split | 9 | 3 | 7 | 3 |
| 36a1 | 2 | IV | split | 4 | 3 | 3 | 2 |
| 36a1 | 3 | III | – | 3 | 2 | 2 | 2 |
| 37a1 | 37 | $I_1$ | nonsplit | 1 | 1 | 1 | 1 |
| 389a1 | 389 | $I_1$ | split | 1 | 1 | 1 | 1 |
| 5077a1 | 5077 | $I_1$ | nonsplit | 1 | 1 | 1 | 1 |

Another 22 rows cover every bad prime on the eleven additional
[CM models](cm.md) named `cm-7` through `cm-163`. The first two CM
models already appear as `36a1` and `32a2`. The equations for
discriminants $-7$ and $-28$ both have $I_4^*$ at 2. Their Tamagawa
numbers are 4 and 2 respectively because the last quadratic splits
only for the first equation.

Nineteen further records are local examples at 5. They include all
three possible rational root counts for $I_0^*$, four successive
indices for $I_n^*$ and both splitting possibilities for IV and
$\mathrm{IV}^*$. The translated equation called **scaled** has
$v=12$ and $v_{\min}=0$. It exercises the change of scale and restart.

## Decisions in the algorithm

The arithmetic below uses the classification and component formulas of
J. Tate, *Algorithm for determining the type of a singular fiber in an
elliptic pencil* (1975). Each quotient in a residue polynomial is taken
in the integers before reduction. Coordinates and coefficients always
refer to the current equation.

1. A unit discriminant gives $I_0$. Otherwise translate the singular
   point to the origin. The tangent slopes solve $T^2+a_1T-a_2=0$.
   Distinct geometric slopes give type $I_v$. Rational slopes give
   $c_p=v$. In the nonsplit case the order is 1 for odd $v$ and 2
   for even $v$.
2. For a repeated slope, test $p^2\nmid a_6$ for II and then
   $p^3\nmid b_8$ for III. The next polynomial is
   $T^2+(a_3/p)T-a_6/p^2$. If separable it gives IV. Otherwise
   shear by the repeated tangent slope and translate $y$ by $p$
   times the repeated root. The coefficients now have valuations
   at least $(1,1,2,2,3)$.
3. Inspect $T^3+(a_2/p)T^2+(a_4/p^2)T+a_6/p^3$. A separable
   cubic gives $I_0^*$ with $c_p$ equal to one plus its number of
   rational roots. For a multiple root $r$, shift $x$ by $pr$.
4. A double root leads to the $I_n^*$ loop. Start with $n=1$ and
   put $q=p^{\lfloor(n+3)/2\rfloor}$. At odd $n$ test
   $T^2+(a_3/q)T-a_6/q^2$. At even $n$ test
   $(a_2/p)T^2+(a_4/(pq))T+a_6/(pq^2)$.
   A repeated root $r$ calls for a shift by $qr$ in $y$ for odd $n$
   or in $x$ for even $n$, then increment $n$. The first separable
   polynomial gives $I_n^*$ with $c_p=4$ if split and 2 otherwise.
   The geometric component count $n+5$ and $f_p\ge 2$ give $n\le v-6$.
5. A triple root in step 3 leads instead to
   $T^2+(a_3/p^2)T-a_6/p^4$. Separability gives $\mathrm{IV}^*$.
   Otherwise shift $y$ by $p^2$ times the repeated root. Then
   $p^4\nmid a_4$ gives $\mathrm{III}^*$ and, failing that,
   $p^6\nmid a_6$ gives $\mathrm{II}^*$. If neither test succeeds,
   each $a_i$ is divisible by $p^i$. Divide by these powers, check
   the discriminant ratio $p^{12}$ and restart.

The remaining pairs $(m_p,c_p)$ are $(1,1)$ for good reduction and
II, $(2,2)$ for III, $(8,2)$ for $\mathrm{III}^*$ and $(9,1)$ for
$\mathrm{II}^*$. Types IV and $\mathrm{IV}^*$ have 3 and 7 components
respectively. Both have $c_p=3$ when split and 1 otherwise.

### The wild example at 2

For $y^2=x^3+4x$ the singular point is already at the origin. The
auxiliary cubic is $T^3+T=T(T+1)^2$ over $\mathbb F_2$. Shifting
$x$ by 2 gives $(a_2,a_4,a_6)=(6,16,16)$. The odd test at $n=1$
gives $T^2-1$, so shift $y$ by 4. The even test at $n=2$ gives
$3T^2+2T$, with repeated root zero. At $n=3$ the polynomial
$T^2+T$ has both roots rational and distinct. This explains the
split $I_3^*$ and $c_2=4$. Replacing the conductor exponent by a
uniform tame value of 2 would lose a factor of 8 in this conductor.

## Independent checks

Python locates the singular point at odd primes by solving for the
repeated root of the completed cubic. It uses discriminants for
quadratics at odd primes and a separate binary rule at 2. C enumerates
residue candidates and measures the multiplicity of a cubic root from
the translated coefficients. The C arithmetic is scoped to the fixed
catalogue. Its largest prime is 5077, and the largest prime entering an
additive branch is 163.

The positive test in **tests/reduction.py** checks 10,560 changes of
coordinates. It takes all 50 records and every nonsingular equation
with coefficients from $-2$ through 2 at each bad prime among
$2,3,5,7$. For each pair of equation and prime it scales $a_i$ by
$p^{ki}$ with $k=0,1,2$ and applies integral translations and a shear.
The test recovers the resulting coefficients by evaluating the
polynomial at five points. The input discriminant must scale by
$p^{12k}$ while the minimal valuation, splitting, fiber, component
counts and conductor exponent stay fixed.
