# Stepanov and Padé auxiliary polynomials

The [tables](RESULTS.md) give effective irrationality measures for twelve
positive real roots and compare point bounds on 69 square covers and three
Artin–Schreier curves. The study uses Python 3.11+ and the standard library.
The proofs below and in [CURVES.md](CURVES.md) accompany executable checks.
These computational results rely on cited theorems and have not undergone
peer review or formal verification.

From this directory, run

```sh
export CUDA_VISIBLE_DEVICES="" WEIGHTS=0
out=$(mktemp -d)
python3 -I -B run.py --check > "$out/standard.json"
python3 -I -O -B run.py --check > "$out/optimized.json"
python3 -I -B -W error run.py --check > "$out/warnings.json"
cmp "$out/standard.json" "$out/optimized.json"
cmp "$out/standard.json" "$out/warnings.json"
```

`--check` runs the tests, compares the regenerated Markdown and prints all
witnesses. `--json` runs just the verified sweep. `--table` renders the tables.
The JSON represents rationals as strings and polynomials in ascending degree.
For a different squarefree quintic, use the Python API from this directory.

```python
import curves, curvecheck, frontier
row = frontier.annotate(curves.square(11, 2, [1, 0, 3, 0, 0, 1]))
print(row["optimized"], curvecheck.verify(row))
```

## What changes the bounds

* Every optimized interval is narrower than the fixed raw choice. The search
  improves on the unshifted interval in 60 cases. In 65 cases the width is
  below both integer Hasse–Weil and Serre widths. These bounds depend on
  the specific curves. No uniform improvement follows.
* For $y^2=x^5-x$ over $\mathbb F_{89}$ the positive witness has normalized
  Hasse Wronskian 81 and degree budget 682. Specialization and removal of
  branch factors leave degree 376 at multiplicity 11. The negative
  specialization of this relation is zero. A different relation on that
  twist certifies the lower endpoint 54, attained by the exhaustive count.
* The rational search tests 1 and both neighbours of $v\alpha$ divided
  by $v$ for $1\le v\le64$. The table keeps the unit seed and any strict
  exponent improvement. For $\sqrt[3]{2}$ the seed $5/4$ gives $609/250$.
  For $\sqrt[3]{17}$ the seed $18/7$ gives $2201/1000$. Constants here are
  conservative. [Voutier's historical comparison and Table 1](https://arxiv.org/pdf/0802.1266)
  give Baker's 1964 exponent 2.955, Chudnovsky's asymptotic
  $2.4297\ldots+\epsilon$, Bennett's 2.45 and Voutier's effective
  2.4325 for $\sqrt[3]{2}$. Liouville gives 3.

## From Padé forms to all denominators

Let $\lambda=1/k$, $k=3,4$, and $\alpha=r^{1/k}$ for positive rational $r$.
Reject rational roots. Write $z=r/(u/v)^k-1$ for a positive rational seed.
The polynomials $P_n,Q_n$ are the terminating hypergeometric series
$\,{}_2F_1(-n,-n\mp\lambda;-2n;-z)$ respectively, normalized at zero.
[Euler's transformation](https://dlmf.nist.gov/15.8.E1) gives
$P_n-Q_n(1+z)^\lambda=O(z^{2n+1})$. Apply it with a generic lower
parameter and take the limit to $-2n$ coefficientwise through degree $2n$,
where all denominators are nonzero.

Write $p_n,q_n$ for the two leading coefficients and $W=P_n'Q_n-P_nQ_n'$.
The polynomial $(1+z)W-\lambda P_nQ_n$ vanishes through degree $2n-1$.
Its top coefficient is $-\lambda p_nq_n$. This determines the first
error term and hence the entire consecutive determinant by degree,

$$
P_n Q_{n+1}-Q_n P_{n+1}
= -\lambda p_n q_n z^{2n+1}/(2n+1).
$$

The determinant is nonzero for every $n$ at a nonzero seed displacement.
The driver also checks the ordinary Wronskian at each specialization.
`padecheck.py` solves the Taylor equations independently and evaluates
both determinants by coefficient sums.

### The theorem input and the exact comparison

We use [Voutier, Theorems 2.1 and 2.2(a), Table 1](https://arxiv.org/pdf/2111.01044v3)
with $m=1$ and integers in the imaginary quadratic field $\mathbb Q(i)$.
These published hypergeometric estimates supply uniform control over all
orders. The code checks their application, including the rounding of the
exponential constants. It does not reprove the denominator estimates.

Reduce $1+z$ or its reciprocal to $a/b>1$, put $d=a-b$,
$S=(\sqrt a+\sqrt b)^2$ and use

| k | B | Published log D | Upper D used | $H^2$ |
|---|---|---|---|---|
| 3 | $2\cdot10^{14}$ | 0.916 | $5/2$ | $\gcd(d^2,27)$ |
| 4 | $3\cdot10^{26}$ | 1.579 | $243/50$ | $\gcd(d^2,64)$ |

Here $B=C_{1,k}$ and $H=\mathcal N_{d^2,k}$ in the paper's notation.
Set $Q=DS/H$, $E=HS/(Dd^2)$. Since $Q/E=(Dd/H)^2>1$ and $Q>1$,
the test $E^n\ge Q^m$ for $n>m>0$ ensures $E>1$ and
$\kappa=\log Q/\log E\le n/m$. The search finds the least thousandth
$\mu=1+n/m$ below $k$ meeting this test. Squaring gives an exact comparison
in $\mathbb Z[\sqrt{ab}]$ after clearing denominators. The checker brackets
the square roots with rational endpoints and uses a Taylor tail majorant
for each exponential.

For $h=\lceil\mu-1\rceil$ take

$$
c=3aB(20B)^h\max(k,\lceil H\rceil^h),\qquad
C=1/(a v (2u)^h c).
$$

Voutier gives $|\beta-P/Q'|>1/(c(Q')^\mu)$ for
$\beta=(a/b)^{1/k}$ and all integers $P,Q'$ with $Q'>0$. For
$\alpha=u\beta/v$ apply this to $vp/(uq)$ and rescale. For
$\alpha=u/(v\beta)$ and $0<p/q<2u/v$, apply it to $uq/(vp)$
and multiply the error by $p/(q\beta)$. Use $\beta\le a$ and
$vp<2uq$. Outside this range the distance is at least $u/(av)$.
Thus in either orientation, for all integers $p,q$ with $q>0$,

$$
|\alpha-p/q|> C q^{-\mu}.
$$

If the search fails, use $\mu=k$ and
$C^{-1}=k\,\mathrm{den}(r)(1+\lceil r\rceil)^{k-1}$.
For errors below one, factor the nonzero difference $r-(p/q)^k$ and
bound each term of the other factor using $|p/q|<1+\lceil r\rceil$.
Larger errors satisfy the claim immediately. Independently, exact
integer comparisons generate 66 continued-fraction convergents per row.
The next convergent on the same side gives a strict lower bound on
the distance for each of the first 64. This is a regression check.

### Where the seed matters

Rounding $v\alpha$ already gives $|\alpha-u/v|\le1/(2v)$ for every
real $\alpha$. The exact obstruction for **this estimate** at a target
$t>2$ is $E^{t-1}\le Q$. It depends on the reduced height and the
prime factors of the gap. For unit-seed $r=1\pm1/N$, success is equivalent to
$S>D^{t/(t-2)}$. Since $S+1/S=4N\pm2$, the crossover follows by a
rational comparison for the listed targets. The tests check the grid
boundary separately. For the cubic at $N=20$, $S<78<(5/2)^5$,
so this method misses $5/2$. The first cubic below $5/2$ occurs at 25
before rounding and 26 on the grid. The continuous exponent tends to 2
as $N$ grows, with the algebraic number changing at every step.
The quartic Liouville benchmark is 4. We also test the stronger target 3.

## Simultaneous approximation and the two-variable index

`indices.py` constructs a common quartic denominator for $(1-z)^{1/3}$,
$\log(1-z)$, $(1+z)^{1/4}$ and $\log(1+z)$. The four errors vanish
through degree five. The five polynomials have constant Wronskian
$-23168683200000000000000000$. The checker uses powers, logarithmic
derivatives and a permutation determinant. For common-denominator
approximation of the two roots the larger error is bounded below by
the maximum of their two individual lower bounds. The log jets certify
local approximation only.

For bidegree $(6,2)$ impose vanishing of the jets with $i+3j<6t$ at
the three pairs $(x,x)$ with $x^3=2$ and at $(5/4,63/50)$.
At $t=2/3$ there are 20 conditions on 21 coefficients. The exact
kernel is one-dimensional. At $5/6$ its dimension is zero.
The checker substitutes the kernel vector over the rationals and
splits the cubic modulo 31 to prove ranks 20 and 21 independently.

This is a sharp instance of [Dyson's lemma, exercise 10](https://www.dpmms.cam.ac.uk/~pv270/diophantine-example-sheet-2.pdf).
At $5/6$ the volume $4(5/6)^2/2=25/18$ exceeds the allowance
$1+(4-2)\cdot2/(2\cdot6)=4/3$. A direct proof uses the coefficient
span of $P=A(X)+B(X)Y+C(X)Y^2$. At rank three its Wronskian has
degree at most $6+5+4-3=12$ after degree elimination. At each site
use the basis $P(X,y),P_Y(X,y),C(X)$ with vanishing orders at least
$5,2,0$. The Wronskian has order at least four there, impossible at
four distinct sites. At rank two at most one specialization can vanish
identically, so three sites each cost at least four in a Wronskian of
degree at most ten. At rank one two sites each cost five in degree six.

These finite constraints explain a failure of one choice of auxiliary
space. They imply neither that every effective method needs such a seed
nor that a universal effective Roth bound is impossible. The study makes
no general nonvanishing or effectivity claim for arbitrary algebraic numbers.

Implemented and checked with OpenAI GPT-6 (Codex).
