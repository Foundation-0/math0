# Why the coefficients are forced

A list of matching coefficients leaves a question open. What would prevent
the next coefficient from changing? At level one and weight 12, the answer
is that a nonzero holomorphic form cannot vanish twice at infinity. This
explains both the discriminant identity and the unusual role of 691.

The executable work is finite. The arguments below state the classical
theorems that allow conclusions beyond the computed ranges. Write
$q=e^{2\pi i z}$, with $z$ in the upper half-plane, and
$\sigma_s(n)=\sum_{d\mid n} d^s$.

## Why the fundamental domain needs a sign convention

Left multiplication by $S^{-1}T^{-u}$ sends the first column $(a,c)^t$
to $(c,uc-a)^t$. For $c\ne0$ take $u=\lfloor a/c\rfloor$. The absolute
value of the new lower entry is strictly smaller than $|c|$, including
when $c<0$. At termination $a=d=\pm1$, so the residual matrix is
$aI\,T^{ab}$. Reintroducing the peeled factors $T^uS$ reconstructs the
word. The equalities $S^2=(ST)^3=-I$ matter because $-I$ fixes every
point of the upper half-plane while changing the matrix.

For $F=[a,b,c]$ with $a>0$ and $D=b^2-4ac<0$, the root
$z_F=(-b+i\sqrt{|D|})/(2a)$ satisfies
$\operatorname{Re} z_F=-b/(2a)$ and $|z_F|^2=c/a$.
A substitution $F\mid M$ acts on the root by $M^{-1}$. Reduction can
therefore test the strip and the exterior of the unit disk using integers
alone. Center $b$ in $(-a,a]$ by a translation. If $a>c$, use $S$ to
replace the form by $[c,-b,a]$ and strictly decrease the leading
coefficient. At $a=c$ a final swap, if necessary, selects $b\ge0$.

Without the boundary rule, $[1,-1,1]$ and $[1,1,1]$ would be counted
twice in a single class. Conversely $[2,-1,3]$ and $[2,1,3]$ for $D=-23$
are distinct proper classes. Allowing determinant $-1$ would conflate them.
The classical fundamental-domain theorem, equivalently Gauss reduction
for proper equivalence, supplies uniqueness with the paired edges resolved.
For primitive forms the resulting count is the order class number. The bound
$|D|=4ac-b^2\ge3a^2$ makes enumeration complete. Checking nine instances
of class number one does not classify all imaginary quadratic fields.

## Why just two coefficients suffice at weight 12

Use the modularity and holomorphy of normalized even Eisenstein series
of weights at least four, and the level-one valence formula. For a nonzero
holomorphic form of weight $k$ the formula reads

$$
v_\infty(f)+\tfrac12 v_i(f)+\tfrac13 v_\rho(f)
+\sum_{z\ne i,\rho} v_z(f)=k/12,\qquad \rho=e^{2\pi i/3},
$$

where the sum runs over the remaining interior orbits, including paired
boundary points once. Every term is nonnegative. Thus a zero constant
coefficient forces a form of weight 8 or 10 to vanish identically. Matching
the constant 1 gives $E_4^2=E_8$ and $E_4 E_6=E_{10}$.

At weight 12 the map $f\mapsto(a_0,a_1)$ is injective. The two columns
$(1,720)^t$ and $(1,-1008)^t$ of $E_4^3$ and $E_6^2$ are independent,
so $\dim M_{12}=2$. Setting $a_0=0$ cuts out $\dim S_{12}=1$.
The eta transformation law makes
$\Delta=\eta^{24}=q\prod_{m\ge1}(1-q^m)^{24}$ a weight-12 cusp form.
Its first coefficient is 1. The difference of the columns gives

$$
E_4^3-E_6^2=(720+1008)\Delta=1728\Delta.
$$

This argument needs the modularity of the product. Comparing three
formal power series up to a cutoff cannot supply that analytic input.

### Why the coefficient ring matters

The valence formula gives $\Delta$ no zeros in the upper half-plane.
At each even weight $k\ge4$ there is a monomial $E_4^a E_6^b$ of weight
$k$ with constant 1. Subtract a multiple to kill the constant and divide
by $\Delta$ to lower weight by 12 while preserving holomorphy. Weight zero
gives constants, negative weights give zero, and weight two is impossible
because $S$ forces a zero at $i$ contributing at least $1/2>2/12$.
Odd weights vanish by $-I$. This proves generation over $\mathbb Q$
for forms with rational Fourier coefficients. At fixed weight the monomials
are independent since consecutive admissible pairs of exponents differ by
$(3,-2)$ and $E_4^3/E_6^2$ is nonconstant. A relation would make this
nonconstant function satisfy a nonzero polynomial with constant coefficients.

Thus the graded rational ring is $\mathbb Q[E_4,E_6]$. The distinction
from integral Fourier coefficients is essential. An integral weight-12
polynomial in the two generators with zero constant has first coefficient
divisible by 1728, whereas the integral series $\Delta$ starts with 1.

## Why every Hecke operator has the same eigenvector

The required Hecke input is preservation of cusp forms by the level-one
operators and their normalized Fourier formula. At weight 12,

$$
[q^m]T_n f=\sum_{d\mid(m,n)} d^{11} a_{mn/d^2}(f),\qquad m\ge1.
$$

Every endomorphism of a line acts by a scalar. For $f=\Delta$, the
coefficient at $m=1$ identifies that scalar as $\tau(n)$. Consequently
$\tau(n)\tau(m)$ equals the displayed sum with $a_j=\tau(j)$.
For coprime indices only $d=1$ occurs. Taking $n=p$, $m=p^r$ gives

$$
\tau(p^{r+1})=\tau(p)\tau(p^r)-p^{11}\tau(p^{r-1})\quad(r\ge1).
$$

The lower-index term is already necessary at $p=m=2$.
Here $\tau(4)=-1472$ while $\tau(2)^2=576$. The gap is $-2^{11}$.
The verifier also checks the prime operator directly at all 40 indices
for each of 2, 3, 5 and 7. Index 40 for the last prime consumes $\tau(280)$.
The numerical bound $\tau(p)^2\le4p^{11}$ is tested at each prime up to
37. A general bound on these scalars requires additional theory beyond
the one-dimensionality argument.

## Why 691 appears and how to rule out a larger modulus

The Bernoulli normalization is
$E_k=1-(2k/B_k)\sum_{n\ge1}\sigma_{k-1}(n)q^n$.
At weight 12, $B_{12}=-691/2730$ puts the numerator prime in the
**denominator** of the multiplier $65520/691$. The Bernoulli denominator
2730 contributes factors to the multiplier's numerator. Interchanging the
two roles gives the wrong congruence. Clear denominators before reducing.
The column $(691,65520)^t$ is exactly $441(1,720)^t+250(1,-1008)^t$.
The weight-12 argument now gives

$$
691 E_{12}=441 E_4^3+250 E_6^2=691 E_4^3-432000\Delta.
$$

If $C_n=[q^n]E_4^3$, comparison at $n\ge1$ yields

$$
65520\big(\sigma_{11}(n)-\tau(n)\big)=691\big(C_n-720\tau(n)\big).
$$

All quantities here are integers. Since $65520\equiv566\pmod{691}$
is a unit, the claimed congruence follows. This is a congruence of
normalized nonconstant coefficients. Directly reducing $E_{12}$ with
its rational multiplier would require inverting 691 modulo itself.

There is a two-index check on sharpness. The differences $\tau(n)-\sigma_{11}(n)$
at $n=2,3$ are $-3\cdot691$ and $-256\cdot691$. Their gcd is 691.
Hence the finite interval already excludes every larger common modulus.

## Why three Delta algorithms and a Laurent product check

The first calculation expands the binomial factors directly. The second uses
Jacobi's triangular-number identity

$$
\prod_{m\ge1}(1-q^m)^3=\sum_{r\ge0}(-1)^r(2r+1)q^{r(r+1)/2}.
$$

Raise the right side to the eighth power and multiply by $q$. A third route
in C logarithmically differentiates the defining product. With $\tau(1)=1$,

$$
(n-1)\tau(n)=-24\sum_{k=1}^{n-1}\sigma_1(k)\tau(n-k)\qquad(n\ge2).
$$

The recurrence checks exact divisibility before each quotient. This route
avoids using the weight-12 identity to create the series that tests it.

For $j=E_4^3/\Delta$, divide by the unit $\Delta/q$ to find $qj$.
The term $[q^{40}]j$ requires the numerator through degree 41 and Delta
through degree 42. Multiplication back through 41 checks the pole as well.
The dimension sums $196884=196883+1$ and $21493760=21296876+196883+1$
are arithmetic checks. A group action or a moonshine theorem cannot be
deduced from those sums.

## Why a progression can fail immediately

Euler's pentagonal theorem gives the inverse of the partition generating
series. Set $p(0)=1$, set negative indices to zero and for $n>0$ use

$$
p(n)=\sum_{k\ge1}(-1)^{k+1}
\left(p(n-k(3k-1)/2)+p(n-k(3k+1)/2)\right).
$$

Counting partitions by largest allowed part gives an independent check.
The three progressions survive all tests through 150. Testing only the
first index can mislead. For example, $p(8)=22$ is divisible by 11 but
$p(19)=490$ has remainder 6. For modulus 13 the first indices suffice
to disprove **every** proposed universal progression. The residues of
$p(0),\ldots,p(12)$ are

$$
1,1,2,3,5,7,11,2,9,4,3,4,12.
$$

Thus for each $r$ there exists a counterexample at $k=0$. This leaves
open divisibility at individual later terms. The positive tests through
150 provide finite evidence only.

## Scope and stopping point

**N0** covers the classical mathematics, coefficient values, congruences,
and elementary counterexamples. **N1** describes the engineering work
of hardening the finite certificate with different arithmetic routes,
alternative valid witnesses, indexed faults and rejection tests. No new
theorem or priority claim is made. The analytic stopping points are the
fundamental-domain theorem, modularity of the series, the valence formula
and the Hecke action. The programs certify the stated finite consequences
without formalizing these inputs.
