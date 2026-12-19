# A sharp degree bound for one direction of support containment

Let \(P(n)\) be the set of prime factors of a positive integer. Let \(f,g\in\mathbb Z[T]\) be distinct with \(d=\deg g\ge1\). Consider integer parameters \(t\) with positive values and
\[
 P(g(t)+i)\subseteq P(f(t)+i)\quad(0\le i\le2).\tag{1}
\]
If there are infinitely many such parameters then **\(\deg f\ge 2d\)**. Below that degree the set is effectively finite. The factor 2 is sharp for containment. In particular two distinct nonconstant polynomials cannot give infinitely many matches with equality of supports, even on a sparse parameter sequence.

The [prior fixed-curve theorem](https://itsdavis.com/solved-conjectures/docs/erdos-woods-research/) treats equality much more generally. The point here is a sharp boundary for containment in just one direction. We give the argument independently of the finite-start sieve.

## Proof

Let \(R\) be the monic squarefree part in \(\mathbb Q[T]\) of \(H=g(g+1)(g+2)\), with each root counted once. The sets of roots of the three factors are disjoint. A root of multiplicity \(m\) in any of them consumes \(m-1\) zeros of \(g'\) with multiplicity. Therefore
\[
 \deg R\ge3d-(d-1)=2d+1.
\]

Color a root \(a\) of \(g+i\) exceptional if \(f(a)+i\ne0\). Every nonexceptional root is a zero of \(f-g\). We claim that two different exceptional roots imply effective finiteness in (1).

Indeed take the splitting field of \(H\). For each exceptional root \(a\) of \(g+i\), away from an effectively fixed finite set of places, all roots are integral and \(f(a)+i\) is a unit. If \(t-a\) has positive valuation there then \(g(t)+i\) reduces to zero, but \(f(t)+i\) reduces to a unit. This contradicts (1) at the underlying rational prime. Hence \(t-a\) is an \(S\)-unit, with \(S\) independent of \(t\). Include the infinite places and the places of nonzero valuation of \(b-a\) for a second exceptional root \(b\). We obtain
\[
 \frac{t-a}{b-a}+\frac{b-t}{b-a}=1
\]
in \(S\)-units. The [effective unit equation theorem](https://arxiv.org/abs/1107.5756) bounds the possibilities, and either summand recovers \(t\).

Thus infinitely many parameters require at most one exceptional root. The nonzero polynomial \(f-g\) then has at least \(2d\) distinct roots. This proves the degree claim. For \(\deg f=2d\), infinitely many parameters require exactly one exceptional root \(a\), necessarily rational by Galois invariance. They also require \(\deg R=2d+1\), so every critical value of \(g\) belongs to \(\{0,-1,-2\}\), and
\[
 f=g+cR/(T-a)\qquad(c\in\mathbb Q^\times).
\]

## Sharpness

For every \(d\ge1\) take \(g=T^d\), \(f=g+(g+1)(g+2)\) and \(t=2^k\), \(k\ge1\). The only prime of \(g(t)\) is 2 and \(f(t)\) is even. For each of the other two shifts the corresponding value of \(g+i\) divides \(f+i\). This proves (1) with \(\deg f=2d\). It cannot be a witness to #850 since \(f+1=(g+1)(g+3)\) and \(g+3\) is odd and coprime to \(g+1\) on these parameters.

For an equality family, apply the bound with \(g\) the polynomial of larger degree. This argument neither rules out a single specialization nor gives a uniform height bound over varying polynomials.
