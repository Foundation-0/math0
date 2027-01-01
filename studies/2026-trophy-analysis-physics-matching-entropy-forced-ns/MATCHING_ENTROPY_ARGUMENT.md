# The matching entropy gap

The statement is from openai/math, MatchingEntropy.lean lines 11-63. We prove
the result with 3 in place of 8. All logarithms are natural. This is an
independent argument. No priority claim is intended.

Let $n=2m$, where $m\ge1$. Write $X(M)$ for the edge indicator of a perfect
matching, $P$ for the convex hull of the finitely many such indicators,
$H(y)=-\sum_e y_e\log y_e$, and $J(y)$ for the maximum entropy of a probability
law with mean $y$. Use $0\log0=0$. The finite simplex and its fibers are compact.
Membership of $y$ in $P$ says exactly that its fiber is nonempty, by
collecting coefficients in a convex combination. Continuity gives a maximum
equal to the real supremum in the statement. Each matching uses $m$ edges,
by counting incidences, since each edge has two distinct endpoints. Thus
$\sum y_e=m$, $0\le y_e\le1$, and $H,J\ge0$. All counts distinguish parallel
edges.

## A dimension bound by contraction

A cut $\delta S$ consists of the edges with just one endpoint in $S$.
Write $x(A)=\sum_{e\in A}x_e$. We first establish
\[
 P=\{x\ge0: x(\delta\{v\})=1\ (\text{all }v),\
                 x(\delta S)\ge1\ (|S|\text{ odd})\}.
\]
Necessity follows by parity. For sufficiency, induct on even $n\ge2$, allowing
graphs without matchings. It suffices to check vertices of the indicated
bounded polyhedron. Indeed, if a feasible point is not a vertex, extend a
nontrivial feasible segment through it in both directions to the endpoints.
At each endpoint another inequality becomes active. Recursion terminates
since the list is finite.

If an odd cut is tight and each shore has at least three vertices, contract
each shore in turn to a vertex, deleting loops and preserving labels on
surviving edges. The two restricted vectors are feasible. The degree of the
new vertex comes from tightness. Any odd cut lifts to an odd cut because the
replacement for one vertex has odd size. The smaller even graphs therefore
have laws with these marginals. Every matching on either graph uses exactly
one crossing edge. Couple the two laws by drawing this common edge $e$ with
probability $x_e$, then drawing each matching independently conditional on
that choice. Only positive probabilities are used. Keep both sets of internal
edges and one copy of $e$. This covers each original vertex once and has
exactly the original marginals.

Otherwise the only active conditions on the positive edges are the degree
equations, since a cut of a singleton or its complement repeats such an
equation. At a vertex the positive columns of the unsigned incidence matrix
are independent. A dependence gives a small perturbation in both signs
preserving all equalities and strictly slack inequalities. A vertex of
support degree one is paired by an edge of weight one and forms an isolated
pair in the support graph. Each other connected component has minimum degree
two and, by column independence, at most as many edges as vertices. It is
therefore a cycle, including the possibility of two parallel edges. An even
cycle gives an alternating dependence. The vertex set of an odd cycle has
cut mass zero, also impossible. Thus only isolated pairs remain. This covers
$n=2$ as well.

For $y\in P$ let $d$ count positive coordinates and $k$ denote the dimension
of the smallest face containing $y$. Its translation space $L$ consists of
directions allowing a sufficiently small displacement in both signs. This
follows by imposing equality at every active inequality and using strict
slack at all others. Hence $y$ is in the relative interior of that face.
We claim
\[
             d-k\le 3n/2-2.
\]
For two vertices the positive coordinates form the support of a simplex
point, giving $d-k=1$. Without a nontrivial tight odd cut and for $n\ge4$
the degree equations have rank at most $n\le 3n/2-2$. Otherwise use the same
two contractions as above, writing subscripts $1,2$ for their data. Both
sizes are smaller, $n_1+n_2=n+2$. There are $c\ge1$ common positive crossing
coordinates, so $d=d_1+d_2-c$. A direction in each contracted face has
crossing sum zero by the new vertex equation. Equating the two crossing
restrictions on $L_1\times L_2$ costs at most $c-1$ dimensions. The resulting
subspace maps injectively to original edge directions because the two edge
lists together cover all original edges. Small displacements in both signs
give feasible points by the coupling above, so its image lies in $L$.
Thus
\[
 k\ge k_1+k_2-c+1,\qquad d-k\le(d_1-k_1)+(d_2-k_2)-1
                \le 3(n+2)/2-5=3n/2-2 .
\]

## Why a positive maximum would need too many directions

Put $\phi(u)=u-3m(1-\exp(-u/m))$. Maximize $G=\phi(H)-J$ on $P$.
Here $J$ is lower semicontinuous even on the boundary. For a fixed point
$y$, choose a ball of radius $r>0$ about it in which every inactive inequality
stays satisfied. For $z\in P$ with $0<\|z-y\|<r/2$, extend the ray to
$w=y+(r/2)(z-y)/\|z-y\|$. Active inequalities stay satisfied by linearity,
as do the degree equations. With $b=2\|z-y\|/r$ we have $z=(1-b)y+bw$.
Mixing an optimal law at $y$ with any law at $w$ and using concavity of
entropy gives $J(z)\ge(1-b)J(y)$. Hence $G$ attains a maximum by compactness.

Suppose that maximum is positive and fix a maximizing $y$. Write $s=H(y)/m$.
For $0\le s\le 2$ we have
\[
           3(1-e^{-s})\ge 3s/(1+s)\ge s
\]
by $e^s\ge 1+s$. Thus $s>2>\log 3$ and
$\alpha=\phi'(H(y))=1-3e^{-s}>0$. On the $d$ positive coordinates the
probabilities $y_e/m$ have entropy at most $\log d$, by Jensen applied to
the logarithm of their reciprocals. Consequently $s\le\log(d/m)$, so
$d>3m$.

Restrict all edge coordinates to this support and all matchings to the
smallest face $F$ of $y$. Every law giving a mean in $F$ is supported there,
by averaging the nonnegative slacks of its defining constraints.
For each matching in $F$ a short extension from its indicator through $y$
still lies in $F$ by relative interior. This gives a representation of $y$
using that matching with positive weight, also immediate if its indicator
equals $y$. Averaging these laws yields a law positive on every matching
in $F$. An optimal law $p$ at $y$ must itself be positive there. If it had
zero entries, mixing a fraction $t$ of the positive law into it would gain
$-b t\log t+O(t)$ with $b>0$ the mass added per unit fraction on the zeros,
while changes on positive entries are $O(t)$. For small positive $t$ this
contradicts optimality.

Write $X=X(M)$, $D=\operatorname{diag}(y_e)$ on the support. Vary $p$ in
the kernel of the mass and mean map. Both signs are possible, so the vector
$(-1-\log p_M)_M$ annihilates that kernel. By finite-dimensional row-space
duality there exist $b,\lambda$ with
$\log p_M=b+\lambda\cdot X(M)$. No independent-row assumption is required.

For any $v\in L$ with $v^TD^{-1}v=1$ set
$Z=v^TD^{-1}(X-y)$. Its $p$-mean is zero. For small real $t$ of either sign,
$z=y+tv$ lies in $F$. Compare a maximizing law at $z$ with the strictly
positive law proportional to $p_M\exp(t\alpha Z_M)$. The entropy of a law
$q$ is at most $-\sum q_M\log r_M$ for any positive probability law $r$,
by $\log u\le u-1$ on entries where $q_M>0$. Here
$\mathbb E_q Z=t$, so
\[
 J(z)\le J(y)-t\lambda\cdot v-\alpha t^2+
               \log\mathbb E_p\exp(t\alpha Z)
       =J(y)-t\lambda\cdot v-\alpha t^2+
               \tfrac12 t^2\alpha^2\mathbb E_p Z^2+o(t^2).
\]
All sums are finite. The second derivative of $H$ in direction $v$ is $-1$.
Convexity of $\phi$ gives $\phi(H(z))\ge\phi(H(y))+\alpha(H(z)-H(y))$.
Use these bounds for $t$ and $-t$, add and divide by $t^2$. Maximality
then gives $0\ge\alpha-\alpha^2\mathbb E_p Z^2$. In particular,
$\mathbb E_p Z^2\ge1/\alpha$.

Choose an orthonormal basis $v_i$ of $L$ for the inner product with matrix
$D^{-1}$. Bessel's inequality, followed by the binary identity $X_e^2=X_e$,
gives
\[
 k/\alpha \le \sum_i \mathbb E_p (v_i^TD^{-1}(X-y))^2
 \le \mathbb E_p \|X-y\|_{D^{-1}}^2
 = \sum_{e:y_e>0}(1-y_e)=d-m .
\]
This also holds for $k=0$ with the empty sum. Combine $d-3m\le k$ with
$k\le(1-3e^{-s})(d-m)$ and $e^{-s}\ge m/d$. We get
$3m(d-m)/d\le2m$, or $d\le3m$, the desired contradiction.

Thus $G\le0$ throughout $P$. The factor 3 implies both 4 and the requested
8 because $1-\exp(-H/m)\ge0$. This proves the exact inequality including
deterministic marginals, faces with unused edges, and all multigraph cases.

## How the checked coefficient 4 proof differs

The following details connect the preceding argument to the formal modules.
The formal proof uses $\phi(u)=u-4m(1-\exp(-u/m))$. Its two dimension
bounds are $d-4m\le k$ and $k\le (1-4\exp(-H/m))(d-m)$.

**Attainment without a description of the polytope.** Consider the laws
that are entropy maximizing in their own fibers. This set is closed.
If such laws approach $p$ and $q$ has the same mean as $p$, any sufficiently
close law $r$ in the sequence can be tested against $r+(q-p)/2$. This has
the same mass and mean as $r$. Where $p_i=0$ the adjustment is nonnegative,
and elsewhere eventually $r_i>p_i/2$. Passing to the limit gives
$H(p)\ge H((p+q)/2)$, using H here for entropy of a law. Concavity now
gives $H(p)\ge H(q)$. Maximizing the continuous penalized expression on
this compact set of laws gives the required maximizing marginal.

If $p_i=0$ but a law $q$ in its fiber has $q_i>0$, choose
$t=\exp(-(H(p)+1)/q_i)$. In the entropy of $(1-t)p+tq$ retain the exact
gain $-tq_i\log t=t(H(p)+1)$ above the concavity bound on that coordinate.
Even using only concavity on every other coordinate gives a strict gain.

**Sufficiency of the cut inequalities.** The formal argument uses Tutte's
theorem in the case without a nontrivial tight cut. After deleting a set
of vertices, every odd component of the positive support sends at least
one unit of weight to the deleted vertices. Their total available degree
is the number deleted. This proves Tutte's condition. Lift a perfect
matching of the support to positive labeled edges. At an extreme point
without a nontrivial tight cut the line toward this matching is feasible
in both signs for sufficiently small parameters, since it preserves the
active constraints. Extremality forces equality. In the other case the
contraction and gluing argument above applies. Compactness and the closed
convex hull of extreme points complete the induction.

**Counting equations.** A maximal nested family of tight odd shores has
at most twice the number of vertices. To see the bound $2n-1$ on a
nonempty ground set, split off a maximal proper member. Every other
proper member is inside it or disjoint from it. Apply induction to both
parts and allow one more set for the whole ground set.

Any direction vanishing on zero edges and annihilating these cut rows
annihilates every tight row. Otherwise take a missed tight shore $A$ with
the fewest crossings with the family, and a family member $B$ crossing it.
For odd intersection use $A\cap B,A\cup B$, and for even intersection use
$A\setminus B,B\setminus A$. In either case the two new cut rows sum
coordinatewise to at most the old sum, by checking both endpoints.
The new shores are odd. Their cut masses are each at least one and sum
to at most two. Hence both are tight and there is equality of row sums
on every positive edge. Both are compatible with $B$ and with every
family member compatible with $A$, by nesting with $B$. Each crosses
strictly fewer members than $A$. Both are therefore annihilated, which
forces the same for $A$, a contradiction. Rank-nullity now gives $k\ge
d-4m$. All inactive inequalities have strict slack and there are finitely
many, so the kernel consists of two-sided feasible directions.

**Paired variation.** The formal argument uses unnormalized exponential
weights. For perturbed laws $q_+,q_-$ giving opposite marginal changes,
their average belongs to the central fiber. Both laws therefore vanish
where $p$ does. The entropy derivative at $p$ in direction $q_++q_--2p$
is zero by optimality and feasibility for both signs at small scale.
For $f(x)=-x\log x$ and $p_i>0$ use
\[
 f(q_i)+q_i a_i\le f(p_i)+f'(p_i)(q_i-p_i)+p_i(e^{a_i}-1).
\]
This follows from $\log x\le x-1$ with $x=p_i e^{a_i}/q_i$ when $q_i>0$
and directly otherwise. Apply the inequality with $a_i=\pm t\alpha Z_i$
and add. The linear terms cancel by the derivative identity. The same
second derivative bound follows as above. Scaling positive coordinates
by $1/\sqrt{y_e}$ is injective on the feasible subspace, so the weighted
orthonormal basis exists even when other coordinates vanish. Summing
gives the trace bound. With coefficient 4 the scalar argument gives
$d\le4m$ and $H/m\le\log 4\le3$. On that interval
$4(1-e^{-s})\ge4s/(1+s)\ge s$. This proves the stronger formal estimate
used in the final declaration.
