# Why local size and global height meet

The number 109 contributes one prime to the radical of
$2\cdot(3^{10}109)\cdot23^5$. The prime 3 also contributes one,
although it occurs ten times. For the associated elliptic curve those
ten occurrences contribute **twenty** to the discriminant valuation
and **one** to the conductor valuation. What forces a relation between
these very different ways of counting?

## 1. What changing coordinates can hide

Use $|p|_p=p^{-1}$ and ordinary absolute value at infinity. If
$x=\pm\prod_p p^{n_p}\in\mathbb Q^\times$, unique factorization gives

$$
\prod_v|x|_v=1,\qquad \sum_v\log|x|_v=0.
$$

In particular a nonzero integer divisible by $M$ has absolute value at
least $M$. This simple obstruction survives changes of coordinates.
The projective height
$h([u:v])=\sum_w\log\max(|u|_w,|v|_w)$ is unchanged if we multiply
both entries by the same nonzero rational. In primitive integral
coordinates it is $\log\max(|u|,|v|)$. Over a number field each
local term is weighted by its local degree divided by the global degree.

The formula counts **multiplicities**. It puts no general bound on
their size in terms of the **support** of the factorization. Even
$2^n$ demonstrates the loss of information. Any argument that replaces
a valuation by a yes-or-no test needs a further reason.

## 2. Why approximation has a critical exponent

For a nonsquare $D$, the norm

$$
(p-q\sqrt D)(p+q\sqrt D)=p^2-Dq^2
$$

is a nonzero integer. If $p/q$ approaches $\sqrt D$, a small factor
must be paid for by the conjugate of size comparable to $q$. This
forces an error of order at least $q^{-2}$. Units attain the smallest
possible nonzero norm. To get the *first* unit requires the additional
ordering of continued fractions. To get the limiting sharp constant
one must control every phase of the period.

The complementary existence argument is geometric. For simultaneous
approximation, the vectors $(q,q\alpha_1-p_1,\ldots,q\alpha_d-p_d)$
form a real lattice of determinant magnitude one. The symmetric box
$|q|\le Q^d$, $|q\alpha_j-p_j|\le1/Q$ has volume $2^{d+1}$.
Enlarge it slightly and apply Minkowski's convex body theorem. By
discreteness the closed box contains a nonzero vector, with $q\ne0$
for $Q>1$. Volume alone does not select a vector. LLL searches in a
scaled integer lattice, preserving its index by unimodular operations.
The proof of each reported bound returns to the original radicals.
For example the rounded residual for the $(\sqrt3,\sqrt5)$ vector
vanishes while its true maximum error is at least $1/59$.

For an algebraic number of degree $d$ the elementary norm argument
generally gives only a $q^{-d}$ lower bound. Roth's theorem reaches
finiteness at exponent $2+\varepsilon$ for every algebraic irrational.
Its proof needs auxiliary polynomials with high vanishing at several
approximations, a height bound for coefficients and a nonvanishing
argument controlling the index of a derivative. The product formula
can contradict simultaneous smallness **after** nonvanishing is known.
A small lattice vector alone supplies none of those index estimates.

## 3. Why the radical and the conductor appear together

Let $a+b=c$ be primitive and positive. The three linear forms
$X,Y,X+Y$ at $[a:b]$ vanish at disjoint sets of finite primes.
Their full finite contribution is $\log(abc)$, whereas truncating
every positive valuation to one gives $\log R$. The Masser–Oesterlé
ABC conjecture asks for

$$
\log c\le (1+\varepsilon)\log R+O_\varepsilon(1).
$$

The hard step is to exploit the additive relation after truncation.
The two families in the [prime proof notes](docs/abc.md) even make
$c/R$ unbounded. They leave the positive $\varepsilon$ question open.

For this Frey curve the [local calculation](docs/abc.md#the-local-calculation)
gives, with bounded corrections at 2,

$$
\log|\Delta_{\min}|=2\log(abc)+O(1),\qquad
\log N=\log R+O(1).
$$

At an odd collision the discriminant measures the squared separation
of two roots, while multiplicative reduction contributes one conductor
power. At 2 wild ramification and the choice of integral equation
matter. For example $1+15=16$ gives $\Delta_{\min}=225$ and $N=15$.
Using the displayed cubic discriminant without minimization would
inflate it by a factor of 4096.

Since $abc\le c^3$, ABC implies the expected Szpiro upper bound
$(6+\varepsilon)\log N+O_\varepsilon(1)$ for **this family**, by
starting with $\varepsilon/6$. In the reverse direction, $a$ can be
tiny compared with $c$. Reversing that inequality would lose control
of the exponent. Stronger height statements can retain the fourth
invariant, which has size comparable to $c^2$ before bounded scaling.
These finite ratios neither establish an equivalence of conjectures
nor settle a uniform bound. A single ratio above six is consistent
with a constant depending on $\varepsilon$.

## 4. Where arithmetic geometry enters

For a short elliptic equation the tangent denominator $2y$ makes
local divisibility visible. At a good prime, a point in the reduction
kernel has a parameter of positive valuation. Multiplication by a
unit has a nonzero linear term of strictly smaller valuation than the
higher terms. Thus prime-to-characteristic torsion survives reduction.
Two suitable finite fields bound all the torsion in each example.
Integrality and the square-divisor test alone can leave points of
infinite order. The [addition tables](docs/torsion.md) establish exact
orders and independence, including the second generator in four groups.

Height also appears in the Mordell–Weil theorem. The canonical height
is quadratic under multiplication, equals zero on torsion, and on a
fixed curve differs from half the logarithmic height of the abscissa
by a bounded amount. Descent uses the finiteness of the quotient by
multiplication and the finiteness of bounded-height rational points.
These inputs go beyond a local product identity.

For the Mordell equation $y^2=x^3+B$, the discriminant is $-432B^2$.
Bounding integral points as $B$ varies requires control of cancellation
between a square and a cube. For the Mordell conjecture, the statement
is different again. Faltings proved finiteness of rational points on
a fixed smooth projective curve of genus greater than one over a
number field. His argument uses deep finiteness results for abelian
varieties and a passage from curves to families with controlled bad
reduction. A product identity does not imply that finiteness.

Mazur's classification concerns **all** rational elliptic curves.
Rational points of specified order impose Galois constraints on
division points and give rational points on modular curves such as
$X_1(n)$. Genus bounds separate different geometric regimes. Even
finiteness in high genus would leave the problem of excluding individual
noncuspidal rational points. The arithmetic of modular Jacobians and
Galois representations supplies further obstructions. The fifteen
examples here prove realization and maximality curve by curve.

## 5. What is established here

**N0.** All mathematical assertions use classical results or elementary
deductions. The finite computations certify the supplied instances.
The gap below $1/3$ has a direct digit proof. The longer list of
exclusions above $1/3$ uses the classical Markov classification.
Tate's algorithm, Ogg's formula, the elliptic group law and the good
reduction theorem are mathematical inputs.

**N1, engineering scope only.** The contribution of this repository
is a reproducible set of witnesses, two separately written readers,
and negative tests for both the data and the implementations.
No research priority is claimed. No general conjecture is proved and
the source has no proof-assistant verification.
