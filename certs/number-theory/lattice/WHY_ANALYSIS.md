# Why do both kissing bounds close?

Start with equality in the spherical bound. It requires two facts about a
finite set of points. Every distinct pair must meet at a zero of one
polynomial, and every harmonic degree used by that polynomial must average
to zero. The first condition limits the distances. The second limits the
moments. We can check both conditions without assuming optimality or any
transitivity of a symmetry group.

## Why can a polynomial bound every configuration?

The centers of congruent spheres touching a central sphere give unit vectors
after translation and rescaling. Disjoint interiors give
$\|x-y\|^2\ge1$, or $x\cdot y\le1/2$, for distinct points. Conversely these
unit vectors yield such a configuration.

Write $C_k=C_k^{(n/2-1)}$, with the convention
$\sum_{k\ge0} C_k(t)z^k=(1-2tz+z^2)^{1-n/2}$. For any set $X$ of $N$ points
on the unit sphere the spherical harmonic addition formula makes
$\sum_{x,y\in X} C_k(x\cdot y)$ a positive multiple of a sum of squares of
harmonic sums. Thus if $f=\sum c_k C_k$ has $c_0=1$, $c_k\ge0$ and
$f\le0$ on $[-1,1/2]$, then

$$
N^2 \ \le\ \sum_{x,y\in X} f(x\cdot y)\ \le\ N f(1).
$$

The left inequality discards nonnegative degrees above zero. The right
discards nonpositive off-diagonal terms. Equality forces each discarded
term to vanish.

## Why precisely degrees six and ten?

For a lattice with squared minimum $r$, both $x+y$ and $x-y$ have squared
length at least $r$ unless one vanishes. Integrality of the Gram matrix
puts $x\cdot y$ in $\mathbb Z$. Hence a distinct, non-antipodal pair on the
unit shell can have only $j/r$ with $|j|\le r/2$. All these values occur for
the two unimodular lattices. Their non-diagonal sets are

$$
S_8=\{-1,-1/2,0,1/2\},\qquad S_{24}=S_8\cup\{-1/4,1/4\}.
$$

A polynomial that remains nonpositive through an interior zero has even
multiplicity there. Simple endpoint factors and double interior factors
therefore give the least possible degrees for equality. Put

$$
P(t)=(t+1)(t-1/2)(t+1/2)^2 t^2.
$$

The normalized Odlyzko–Sloane polynomials used here are

$$
f_8(t)=\frac{320}{3}P(t),\qquad
f_{24}(t)=\frac{1490944}{15}P(t)(t-1/4)^2(t+1/4)^2.
$$

The product signs hold throughout the interval, including its endpoints.
The Gegenbauer coefficients, in order from zero up, are

| $k$ | $n=8$ | $n=24$ |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | $4/3$ | $12/11$ |
| 2 | $25/21$ | $13/17$ |
| 3 | $13/14$ | $203/374$ |
| 4 | $19/36$ | $2309/7480$ |
| 5 | $5/21$ | $163/935$ |
| 6 | $5/84$ | $17747/225720$ |
| 7 | — | $609/17765$ |
| 8 | — | $56/5049$ |
| 9 | — | $56/17765$ |
| 10 | — | $28/53295$ |

[Python](lattice_certs/harmonics.py) builds the basis by recurrence and
performs exact synthetic divisions on the supplied expansion.
[C](csrc/lattice_cert.c) uses binomial coefficients from the generating
function and compares the whole product after clearing denominators.
Evaluation gives $f_8(1)=240$ and $f_{24}(1)=196560$. These upper bounds use
only harmonic positivity and the angle constraint.

## Why trust the configurations and minima?

Store each basis as $B=R/\sqrt{s}$ with integer row numerators. Then
$G=RR^\top/s$. The integral, even-diagonal test suffices since every
off-diagonal term in a squared norm appears twice. Positive leading minors
certify positive definiteness. Bareiss elimination uses exact divisions.
The dual basis is $G^{-1}B$ in the span of the rows. Python verifies its
pairings by rational inversion and C checks the integral adjugate identity.
For determinant one both inclusions give $L=L^*$.

The $A_2$ basis consists of successive differences in three coordinates.
Its root Gram has diagonal 2, off-diagonal $-1$ and determinant 3.
Dividing the Gram by two divides the determinant by four. This explains
why the unit scale can never certify evenness. The dimensionless ratio
$r^n/\det G$ survives either choice.

$D_4$ is the integer even-sum lattice. In doubled coordinates, $E_8$ has
one common parity and sum divisible by four. The residue classes modulo
four give index $4^8/(2\cdot2^7)=256$. The program checks the basis
inclusion and this index, so the coordinates exhaust the lattice.

For the three smaller lattices [Python](lattice_certs/gram.py) writes
$G=L D L^\top$ with rational unit lower triangular $L$. Clearing
denominators gives a positive sum of weighted integer squares in triangular
linear forms. Once higher coefficients are fixed, the next form is
$pz+h$ with known $p>0,h$. For budget $b$ and cost $a$, every allowable
integer $z$ satisfies

$$
-\lfloor\sqrt{\lfloor b/a\rfloor}\rfloor
\le pz+h\le\lfloor\sqrt{\lfloor b/a\rfloor}\rfloor.
$$

Both endpoints are included. [C](csrc/lattices.h) instead searches the
ambient coordinates with a sum-of-squares cutoff and residue filters.
Both find one origin and 240 roots of squared norm two in $E_8$, with no
shorter nonzero vectors.

## Why does the Leech construction lose its roots?

Extend the twelve shifts of the binary polynomial with bit mask `0xae3` by
an even parity bit at position 23. Distinct lowest bits prove rank twelve.
Orthogonality over $\mathbb F_2$ proves self-duality at this rank.
Enumerating every word gives weights $0,8,12,16,24$ with multiplicities
$1,759,2576,759,1$. In particular the dual distance is eight.

Ordinary binary Construction A retains roots. Here we use the twisted
construction. Write $\Lambda_{24}=\{y/\sqrt8\}$ with $y\in\mathbb Z^{24}$
satisfying, for one $m\in\{0,1\}$ and codeword $c$,

$$
y_i\equiv m+2c_i\pmod4,\qquad \sum_i y_i\equiv4m\pmod8.
$$

The all-ones word absorbs the carry on adding two odd vectors.
The residues modulo eight leave 23 free high bits for each $(m,c)$.
Thus the index is $8^{24}/(2\cdot4096\cdot2^{23})=2^{36}$. With positions
numbered from zero, a triangular basis consists of $(1^{23},-3)$,
twice generator rows 1 through 11, $4(e_i-e_{23})$ for $12\le i\le22$
and $8e_{23}$. Its determinant before scaling is exactly this index.
Membership of the rows therefore suffices for equality.

A root would need raw square sum 16. Odd coordinates cost at least 24.
For even coordinates, a nonzero word costs at least $8\cdot4=32$.
The zero word allows a single $\pm4$ only if the sum constraint is
discarded. This rules out every root. At raw square sum 32 the alternatives
are disjoint and exhaustive.

* The zero word permits two entries $\pm4$, giving $4\binom{24}2=1104$.
* An octad permits eight entries $\pm2$ with an even number of minus signs,
  giving $759\cdot128=97152$.
* In the odd coset take $s_i=1-2c_i$ and change one $s_j$ to $-3s_j$.
  The residue determines the word and the large coordinate determines $j$.
  This gives $4096\cdot24=98304$.

The programs generate every candidate and check membership and norm.
Python also stores distinct packed vectors. A separate count by squared
length and residue confirms completeness.

## Why do only two moments determine every Leech row?

Sign changes supported on a codeword preserve the shell. For octads this
uses orthogonality, for odd vectors it uses addition of codewords. Any
monomial of degree at most four with an odd exponent has a nonempty odd
support of size at most four. That support lies outside the dual code, so
some sign change reverses the monomial. Its sum is zero.

Each coordinate occurs in 253 octads and each pair in 77 by direct counting.
Adding the three shape contributions gives, for $i\ne j$,

$$
\sum_y y_i^2=262080,\qquad
\sum_y y_i^4=967680=3\sum_y y_i^2 y_j^2.
$$

For every fixed raw contact $x$ with $\|x\|^2=32$, expanding
$t=x\cdot y/32$ now gives $\sum t^2=8190$ and $\sum t^4=945$. Subtract the
two antipodal endpoints and use sign symmetry. The counts $a,b$ at
$1/4,1/2$ obey $a+4b=65504$ and $a+16b=120704$. Thus $a=47104$, $b=4600$
and 93150 partners are orthogonal. The argument covers **every** row.
Each run also computes the row for the supplied point by direct dot products.

For each shell the verifiers compare the row averages with the sphere's
odd moments zero and even moments
$\prod_{i=1}^j(2i-1)/(n+2i-2)$ at degree $2j$. They match through degrees
5, 5, 7 and 11 respectively and fail at the next degree. Summing over
rows gives zero double sums for every nonconstant Gegenbauer polynomial
through that degree. By the addition formula all corresponding harmonic
sums vanish individually. This is the spherical design criterion.

The $E_8$ and Leech strengths exceed the required polynomial degrees.
Both inequalities at the start are equalities. The four-dimensional
shell has the same angles as $E_8$ but strength five, below six.
[An all-degree dual witness](FOUR.md) rules out closing that gap by choosing
a higher degree in the same LP.

## Why are the theta coefficients forced?

Use $q=e^{\pi i z}$ for $\operatorname{Im}z>0$, $Q=q^2$, and
$\Theta_L(z)=\sum_{x\in L}q^{\|x\|^2}$. Evenness gives invariance under
$z\mapsto z+1$. Poisson summation for the Gaussian gives

$$
\Theta_L(-1/z)=(z/i)^{n/2}(\det G)^{-1/2}\Theta_{L^*}(z).
$$

For these unimodular lattices the dual pairing, determinant and rank
divisible by eight give the exact transformation of weight $n/2$. As a
finite phase check the programs evaluate
$\sum_{v\bmod 2}(-1)^{v^\top Gv/2}$ by splitting the alternating pairing
modulo two into symplectic planes. Each plane contributes $2$ or $-2$.
The sums are $16$ and $4096$, both $2^{n/2}$. This checks consistency
without evaluating an infinite series numerically.

The classical level-one structure theorem for modular forms gives
$M_4=\langle E_4\rangle$ and $M_{12}=\langle E_4^3,\Delta\rangle$,
where $E_4=1+240\sum_{m\ge1}\sigma_3(m)Q^m$ and
$\Delta=Q\prod_{m\ge1}(1-Q^m)^{24}$. The constant term one fixes the
Eisenstein contribution. The missing Leech roots force the correction
$-720\Delta$ because $[Q]E_4^3=720$ and $[Q]\Delta=1$.

Through $Q^5$, [Python](lattice_certs/modular.py) multiplies the truncated
product and checks the Hecke relations for all $mn\le5$. C uses the
logarithmic derivative
$(m-1)\tau(m)=-24\sum_{j=1}^{m-1}\sigma_1(j)\tau(m-j)$.
Both verify $E_4^3-E_6^2=1728\Delta$. The independent Leech counts convolve
coordinate choices up to raw cost 80, grouped by codeword weight. Python
retains the sum modulo eight. C retains the parity of the lift by multiples
of four. The two series agree coefficient by coefficient with enumeration.

## Integer ranges in the independent verifier

For the fixed integral bases the product of diagonal Gram entries is at
most $2^{49}$. Gram minor bounds by Cauchy–Schwarz also cover the minors
that remain after expanding identity columns. Each fraction-free numerator
therefore fits in signed 128 bits. There are at most five coordinate choices
at each Leech counting step, giving at most $5^{24}$ paths per residue
pattern before the weighted accumulation in the wider type.

In the two sharp polynomial checks, the input limits bound a scaled
Gegenbauer coefficient by $10^{15}$. Each binomial term has magnitude
below $2^{36}$ and at most eleven terms enter one monomial. The product
of the linear factors with roots in quarters has coefficient sum in
absolute value at most $8^{10}$. Cross products therefore fit in the same
signed type. The separate dimension-four interval bounds are given in
[the proof of the gap](FOUR.md).

## Scope and provenance

**N0.** The lattices, design properties, modular identities and sharp
kissing bounds are classical. The infinite-series statements use Poisson
summation and the structure theorem. The kissing argument uses the
spherical harmonic addition formula. Those analytic results are inputs to
the proofs. The programs check their finite hypotheses and consequences.

**N1, implementation only.** The delivered contribution is a reproducible
witness, paired independent checkers, an explicit rational enclosure of the
four-dimensional LP and adversarial tests. No priority for a mathematical
result, new density theorem or improvement of a record is claimed.

For background see J. H. Conway and N. J. A. Sloane, *Sphere Packings,
Lattices and Groups*, A. M. Odlyzko and N. J. A. Sloane, *New bounds on
the number of unit spheres that can touch a unit sphere in n dimensions*,
and J.-P. Serre, *A Course in Arithmetic*.
