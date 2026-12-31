# Spans of powerful triples and common factor differences

## [Erdős 364](https://www.erdosproblems.com/364) · The spacing conjecture

If $u_k$ is the $k$th powerful number, then for some absolute $c>0$,
$$u_{k+2}-u_k>u_k^c \qquad\text{for every } k.$$
The gaps need not be equal. In fact, for $0<a<b$ it suffices that
$M=n(n+a)(n+b)$ be powerful to conclude $b>n^c$. For instance, $2,3,6$
have powerful product although none of the three is powerful.

[Erdos364.lean](Erdos364.lean) proves this in three steps.

1. **Erdos364.joint_radical** gives, for $n\ge1$ and an absolute $K>0$,
   $$\tfrac{15}{8}\log n\le\log\operatorname{rad}(M)+K\log b.$$
   Put $x=n/a$ and $y=b/a$. At any finite prime outside the support of
   $ab\operatorname{rad}(M)$, the four numbers $x,y,x+1,x+y$ are units.
   For the three reciprocals $U=1/x$, $V=1/(x+1)$ and $W=1/(x+y)$ we have
   $$x^2=\frac{-yV+y^2W}{(y-1)U-yV+W}.$$
   The denominator is $y(y-1)/(x(x+1)(x+y))$. Hence the projective height
   of $(U:V:W)$ controls twice the height of $x$, up to the cost of $y$.

   The logarithmic Jacobian bound supplies three minors proportional to
   $U,V,W$, with a common bound at each place. When $x,y$ have no small
   polynomial relation, take each of $x,x+1,x+y$ together with $y$. The
   common multiplier is $1/y$. If there is a relation, either it bounds
   the height of $x$ in terms of that of $y$, or $y$ itself has bounded
   height. In the latter case a second application in one variable suffices
   unless $x$ also has bounded height. The height error costs at most
   $\tfrac18 h(x)$ plus a constant times $h(y)+1$. This accounts for
   $2-\tfrac18=\tfrac{15}{8}$ and keeps $K$ independent of both gaps.
2. **Erdos364.powerful_span** uses $\operatorname{rad}(M)^2\mid M$.
   For $n\ge2$ we have $M\le n^3b^2$, so
   $\tfrac38\log n\le (K+1)\log b$. Taking $c=1/(4(K+1))$ makes the
   inequality strict. The cases $n=0,1$ follow from $b\ge2$.
3. **Erdos364.erdos_364.variants.strong** applies this to the increasing
   enumeration. The prime factor definition includes zero, which accounts
   for the initial index. Omitting zero gives the same bound for the
   sequence of positive powerful numbers.

Erdős asked this in 1976 (p. 31). The [conditional spacing argument](https://hexagonmath.org/pdf/2612.02694v1)
uses a moving forms inequality. Its [revision](https://hexagonmath.org/pdf/2612.02694v2)
gives stronger exponents under a joint radical hypothesis. Here the radical
estimate is proved from the logarithmic Jacobian theorem with no conjecture
as an input. The exponent obtained here is small. The conclusion allows
finitely many triples of consecutive integers and does not settle the
separate assertion that there are none.

## [Erdős 885](https://www.erdosproblems.com/885) · Two sharp thresholds

Write $D(n)=\{|a-b|:ab=n,\ a,b\in\mathbb N\}$ for $n>0$. The universal
question already has a [negative proof by Max Guillabert](https://github.com/max-otc/crx-erdos-885/tree/ca54c7ea50fbadb27f6ada2d808367d736ee0b03).
The point here is to determine how many integers, or how many differences,
one must specify before a uniform bound holds in the other direction.

| Fixed data | What is bounded | Where uniformity fails |
| --- | --- | --- |
| Three distinct positive integers | The number of common differences | Two integers, even in the ratio $25:81$ |
| Four distinct non-negative differences | The number of positive integers realising all four | Three differences, even for square integers |

[Erdos885.lean](Erdos885.lean) proves the two upper bounds in
**Erdos885.common_differences** and **Erdos885.four_differences**.
In each case the bound is $B=\operatorname{ack}(9,7)$, using Mathlib's
Ackermann function. The thresholds are sharp. No claim of optimality
is made for $B$.

If $d\in D(n)$, then $d^2+4n$ is a square. For three distinct positive
$n_i$, each common $d$ gives a rational point with $X=d$ on
$$Y^2=\prod_{i=1}^3(X^2+4n_i).$$
Conversely, for four given differences, take $X$ to be a square root of
$d_0^2+4n$ and replace the three constants $4n_i$ by $d_i^2-d_0^2$.
Different $n$ give different $X$. In either case the three shifts are
nonzero and pairwise distinct. The sextic is squarefree, so the uniform
point bound applies. **Erdos885.not_erdos_885** takes $k=B+3$.
This gives no decision for $k=5$.

[Sharpness.lean](Sharpness.lean) gives both lower constructions from
$$x^2+(5q)^2=y^2,\qquad x^2+(9q)^2=z^2.$$
Start with $(q,x,y,z)=(4680,18711,29961,46089)$. Put $t=2xyz$, multiply
$q$ and all previous legs by $t$, then append $|x^4-2025q^4|$. The
identities in the proof supply the two new hypotenuses. The new leg is
odd and every rescaled leg is even, so the set grows at each step.
Factoring differences of squares gives both **Erdos885.two_rows_unbounded**
and **Erdos885.three_columns_unbounded**. The latter uses $0,10q,18q$.
[Jiménez-Urroz](https://erdosproblems.ai/wiki/problems/divisors/E0885/claims/1999_09_01_jimenez_urroz)
had already proved that arbitrarily many integers can share three differences.

## Reproduction

The statements follow Formal Conjectures at
`60dd0304d3e9e7d560af31db24091e2caacd1ab5`, files 364 and 885. The definitions
and statements are adapted from the Formal Conjectures Authors' work
under the Apache Licence, version 2.0.
The definitions are included locally so the proofs can be checked with
Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The arithmetic dependency is [the development of Alpöge et al. in Sernau’s presentation](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16).
The uniform superelliptic lemma is adapted from `UniformHyperelliptic.lean`
and included in full.

In a checkout of that arithmetic dependency at the linked revision, set
`study` to the absolute path of this directory and run

```sh
lake exe cache get
lake build New.Vojta.Inequality.LogJacobianBound New.WittVanishing.Interpolant.Subrings \
  Lib.Elimination.Arithmetic.Height Lib.Height.Combination Theorems.Bridge.Radical \
  Lib.Curve.PlaneModel.Genus Lib.Pluricanonical.Curve New.GeneralType.UniformBounds.Points
lake env bash "$study/verify.sh"
```

[verify.sh](verify.sh) compiles the three files with warnings as errors,
checks the reported axioms, and replays each module both with its imports
and from an empty environment. The latter checks the dependency closure
and can take considerably longer. Build products go to a temporary directory.

[oracle.py](oracle.py) cross-checks the powerful numbers through 100,000 by
two enumerations, the reciprocal identity on 10,500 pairs, 600 complete
factor-difference sets, two known examples and six stages of the
construction. It uses exact integers and rationals. The finite exponent
test is a benchmark, separate from the proof of existence of $c$.
