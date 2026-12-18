# What the conflict equation does and does not force

Throughout, $k=|B|$, and sums allow repeated summands. A set is Sidon exactly when its nonzero ordered differences are unique. Both implications follow by moving one term across a sum equality. Call a sequence of Sidon sets $B\subset[1,M]$ near-optimal when $M\to\infty$ and $k/\sqrt M\to1$. A fixed lower bound $(1-\varepsilon)\sqrt M$ with constant positive $\varepsilon$ alone does not justify the limiting equidistribution used below. For example, one may confine a near-optimal set to a fixed shorter subinterval.

## 1. Reduction and exact covers

For Sidon $A\subset[1,N]$ and Sidon $B\subset(N,M]$, sums of two old elements are strictly below sums of two new ones. A conflict between an old sum and a mixed sum uses a point of $B$ at most $2N-1$, removable at bounded cost. Two distinct mixed pairs with the same sum give a positive difference from $A$ occurring in $B$. Each of the $\binom{|A|}2$ differences occurs at most once in $B$. Deleting one endpoint per occurrence suffices. It remains to avoid
\[
                      x+y=z+a,\qquad a\in A,\quad x,y,z\in B.
\]
Use an edge $\{x,y,z\}$ for each such equality with $x\le y$. This is a hypergraph of rank three, with two-point edges when $x=y$. Let $\tau$ denote the least number of vertices meeting every edge, and $\tau^*$ its fractional version with nonnegative vertex weights summing to at least one on each edge. The least number of deletions to retain all of $A$ and get a Sidon union is between $\tau$ and $\tau+2N+\binom{|A|}2$. The exact collision criterion is also proved in [Lean](lean/Sidon44.lean).

**One old point.** Write $H_a$ for its edges. Let $G_a$ be the ordinary intersection graph on these edges and $\nu$ its matching number. Then
\[
          \tau^*(H_a)=\tau(H_a)=|H_a|-\nu(G_a).
\]
Indeed $z>x,y$ and fixing $z$ determines the unordered pair by Sidonicity. Fixing $x$ determines $z-y=x-a>0$ and hence $y,z$. A vertex belongs to at most one edge as summand and one as output. Adjacent edges share the smaller output as a summand of the larger edge. Each edge has at most one neighbor of larger output, so a cycle is impossible by looking at its least output. In any forest the maximum independent set has size $|V|-\nu$. Remove an isolated vertex or a leaf with its neighbor, noting that some maximum independent set contains the leaf and some maximum matching uses the leaf edge by exchange. Induction gives the formula. An independent set in $G_a$ gives disjoint edges of $H_a$, forcing at least that much fractional weight. Pairing edges by a maximum matching and choosing the common point for each pair, then one point for every unpaired edge, attains it.

For several old points each vertex is in at most $2|A|$ edges. Let $T(a)$ count **ordered** triples, and let $T=\sum_{a\in A}T(a)$. Each vertex accounts for at most four ordered triples per $a$, so
\[
                       T/(4|A|)\le\tau^*\le\tau\le T
\]
for $A\ne\varnothing$. Thus for a fixed prefix, $o(k)$ deletions are possible exactly when $T=o(k)$. Concentration on a few vertices cannot rescue a linear number of actual integer conflicts. There is no universal value depending only on $A$ even for the same seed, as the affine experiments show.

Since $N$ can be enlarged with $A$ unchanged, #44 for all inputs is equivalent to the existence for each fixed finite Sidon $A$ of a sequence of near-optimal tails above $\max A$ with $T=o(k)$, taking $\max\varnothing=0$. In the forward implication prescribe cutoffs tending to infinity and errors tending to zero. The upper bound $k\le(1+o(1))\sqrt M$ follows in Section 2. For the reverse implication remove small points through the prescribed cutoff and apply the reduction. A single fixed $N$ need not itself force an unbounded sequence of witnesses.

## 2. Equidistribution and an almost-everywhere Fourier result

Put $f=1_B$, $I=1_{[1,M]}$, $g=k I/M$ and write $\widetilde f(n)=f(-n)$. Use Fourier transforms $\widehat f(t)=\sum_n f(n)e^{2\pi i nt}$ on $\mathbb R/\mathbb Z$.

Take $J=1_{[1,H]}$, $H=\lfloor M^{3/4}\rfloor$. Difference uniqueness and Cauchy–Schwarz give
\[
 (kH)^2/(M+H)\le\|f*J\|_2^2\le kH+H(H-1).
\]
The bound implies $k\le(1+o(1))\sqrt M$ (first use $k=O(\sqrt M)$ by counting distinct differences). For a near-optimal sequence both bounds are $(1+o(1))H^2$. Thus $(f*J)/H$ differs in $\ell^1$ from the constant $k/(M+H)$ on $[1,M+H]$ by $o(k)$, by expanding the square of the deviation and applying Cauchy–Schwarz. Replacing the constant by $g$ also costs $o(k)$. This yields interval equidistribution on scale $M$ by testing continuous functions of $n/M$, since $H/M\to0$.

In fact
\[
                       \|\widehat f-\widehat g\|_\infty=o(k).
\]
For $\|t\|\le L/H$, where $\|t\|$ is distance to an integer and $L$ is fixed, repeat the preceding smoothing with $\lfloor M^{2/3}\rfloor$ in place of $H$. Its normalized transform is $1+o(1)$ there. For larger $\|t\|$ use the original $H$. The sum of the weights $H-|d|$ on missing differences $0<|d|<H$ is $o(H^2)$ by the near equality above. Apply Cauchy–Schwarz to the convolution of $f(n)e^{2\pi i nt}$ with $J$. Expanding its square and comparing with the full difference sum gives
\[
 H^2|\widehat f(t)|^2\le (M+H)\big((k-1)H+|\widehat J(t)|^2+o(H^2)\big).
\]
Here $|\widehat J(t)|\le1/(2\|t\|)$, and the same bound applies to $\widehat I(t)$. Divide by $k^2H^2$, then let $L\to\infty$.

The desired count is $T(a)=(f*f*\widetilde f)(a)$. By Parseval
$\int|\widehat f|^4=2k^2-k$, using the zero and nonzero differences, and $\int|\widehat g|^4\le k^4/M=O(M)$. The inequality
$\big|z|z|^2-w|w|^2\big|\le 2|z-w|(|z|^2+|w|^2)$
now gives
\[
                \sum_{a\in\mathbb Z}|T(a)-(g*g*\widetilde g)(a)|^2=o(M^2).
\]
For $1\le a\le M$, counting the pairs with $a+1\le x+y\le a+M$ gives
\[
 (g*g*\widetilde g)(a)=\frac{k^3}{M^3}
   \left(M^2-\frac{a(a-1)}2-\frac{(M-a)(M-a+1)}2\right).
\]
Thus for all but $o(M)$ shifts there are at least $(1/2-o(1))k$ ordered representations, with a suitable error tending to zero. This argument cannot eliminate even one prescribed exception. Indeed a dense Sidon set containing a fixed point $a$ gives $T(a)=0$ after deleting $a$, with near-optimality preserved. Section 5 treats simultaneous exceptions.

The sumset itself has limiting density $t/2$ for $0<t<1$ and $(2-t)/2$ for $1<t<2$ in the sense of integrals on the $M$ scale. This follows from the convolution of two independent uniform coordinates, dividing by two for unordered pairs and ignoring $O(k)$ doubles. It supplies no relative density statement on a translate of $B$ of size $k$.

## 3. Residue supports and their cost

Write $D$ for a positive modulus and $U\subset\mathbb Z/D$. The exclusion is $(U+U)\cap(U+A)=\varnothing$. For nonempty $A$ this already implies $|U|\le D/2$ since $U+U$ contains a translate of $U$ when nonempty.

Here are exact maximum sizes, denoted by $m_D(A)$, for the three requested prefixes.

| $A$ | $m_D(A)$ |
|---|---|
| $\{1\}$ | $\displaystyle D\max_{d\mid D}\frac{\lfloor(d+1)/3\rfloor}{d}$ |
| $\{1,2\}$ | $\lfloor D/3\rfloor$ |
| $\{1,2,4\}$ | $\lfloor D/3\rfloor-1$ if $D\equiv1\bmod3$ and $D\ge7$, and $\lfloor D/3\rfloor$ otherwise |

For arbitrary $A$ an exact finite formula is available if less efficient. Form the family $\mathcal E$ of distinct supports $\{x,y,z\}$ of all modular triples with $x+y-z\in A$. Inclusion-exclusion shows $m_D(A)$ is the largest $j$ for which
\[
 \sum_{\mathcal C\subseteq\mathcal E}(-1)^{|\mathcal C|}
 \binom{D-|\bigcup\mathcal C|}{j-|\bigcup\mathcal C|}>0,
\]
with out-of-range terms zero.

For the table, take $U$ nonempty and quotient by the stabilizer of $U+U$. Write $d$ for the quotient order, $V$ for the image of $U$, $r=|V|$. The image sumset is still disjoint from $V+A$ since the original sumset is a union of whole cosets. Thus $d>1$ and $V$ is proper. [Kneser's theorem](https://arxiv.org/abs/1303.3539) gives $|V+V|\ge2r-1$, while $|V+A|\ge r$. If $A$ has two consecutive integers, $|V+A|\ge r+1$. Since $|U|/D\le r/d$ these give the first two upper bounds. For constructions use an interval of size $r$ in a cyclic group. Its triple set $V+V-V$ is an interval of length $3r-2$ when this does not exceed the group order, and translating the original interval moves that interval arbitrarily. Fit it into the complement of $A$, lifting from the optimizing quotient in the singleton case.

For $A=\{1,2,4\}$, a quotient of order 3 gives density $1/3$ whenever $3\mid D$. If $D=3j+2$ and $j\ge1$, the gap after 4 has length $D-4=3j-2$, enough for $j$ points. If $D=3j+1$ with $j\ge2$ it suffices for $j-1$. To attain $j$ in the last case the quotient must have $d=D$, since any smaller divisor gives density at most $1/3-1/(3d)$. Then
$|U+\{0,1,3\}|\le j+2$ by the sumset bound. If $U$ has a single cyclic run, the shifts 1 and 3 add three points altogether for $j\ge2$. Otherwise $U+\{0,1\}$ adds one point per run, forcing exactly two runs and $U+3\subseteq U+\{0,1\}$. Neither gap can then have length at least three, by looking at the last element before the gap. The combined gap length $2j+1>4$ contradicts this. For $D=1,2,4$ direct inspection gives $0,0,1$.

More generally the supremum density over all $D$ for nonempty $A$ is
\[
 \max\left(\frac13,\ \sup_{\substack{d\ge2\\d\mid(a-b)\ \forall a,b\in A}}
               \frac{\lfloor(d+1)/3\rfloor}{d}\right)
\]
with empty inner supremum taken as zero. Indeed $V$ has trivial stabilizer because $V+V$ does, so distinct projected members of $A$ force $|V+A|\ge r+1$. Use the singleton construction whenever the projection is constant, and long intervals missing a bounded segment to approach $1/3$.

**Cost in the Sidon bound.** If $B$ lies in residues $U$ and $J$ is now the indicator of $D,2D,\ldots,HD$, then
\[
    (kH)^2\le |U|(\lceil M/D\rceil+H)(kH+H(H-1)).
\]
This follows by counting support and squaring the convolution as before. For $D=o(\sqrt M)$ choose an integer $H$ with $\sqrt M\ll H=o(M/D)$ and $H/\sqrt M\to\infty$. This gives
$k^2/M\le (1+o(1))|U|/D$. Thus even these growing moduli cannot achieve coefficient one by residue exclusion. For any fixed $D$ the same squared-norm argument applied separately to each residue with counts $k_i$ gives
$\sum_i k_i^2\le(1+o(1))M/D$
by summing the lower bounds on energy before applying difference uniqueness. Near equality forces $k_i=k/D+o(k)$ for every $i$. The square-root loss bound is sharp for a single residue by dilating dense integer sets. For $D$ very large no general bound of this form is possible. Take $D>3M$, $U$ the residues of a good tail from Section 5, then the congruence exclusion is just integer exclusion. An arbitrary choice of a large modulus does not resolve the problem.

## 4. A carry bound and a concrete obstruction

There is also a necessary condition for **every** near-optimal extension, with no modular Sidon assumption. Take $B\subset(N,M]$ and $a\in A$. Among the triples
\[
                              x+y=z+a+M
\]
each $x$ occurs at most once in the first slot since $y-z=M+a-x>0$. The same holds for $y$ and there are at most two occurrences per $z$. If the ordered count divided by $k$ tends to $s$ along a subsequence, equidistribution gives
\[
                   s+s^2/4 \le 2s-s^2 .
\]
Indeed the sum of $z/M$ divided by $k$ is at least the integral of twice the coordinate over $[0,s/2]$ in the limit. Each summand slot contributes at most the integral over $[1-s,1]$. These extremal bounds follow by taking the smallest or largest available entries, or by integrating their interval counts. Hence $s\le4/5$. If $T(a)=0$ this forces at least $(1/5-o(1))k$ choices of $x\in B$ with $a-x\bmod M$ absent from $B-B\bmod M$. A wrap by $-M$ is impossible since $x,y>a$ and $z\le M$. The holes required here can depend on $a$ and are few relative to $M$.

In the opposite direction take any near-optimal modular Sidon set $D$ lifted to $[1,m]$, and a fixed outsider $a\in[1,N]\setminus D$. Suppose all but $o(|D|)$ values $a-x$ for $x\in D$ are represented as modular differences. There are then $(1+o(1))|D|$ ordered modular triples. Each summand occurs once except for $o(|D|)$ omissions, so the mean of $(x+y)/m$ tends to one. Each output occurs at most twice, so the mean of $z/m$ is at least $1/4-o(1)$. In $x+y=z+a+jm$, the proportion with $j=-1$ is negligible since it requires $x+y\le a$ (and $N$ is fixed), and $j\in\{-1,0,1\}$ for large $m$. Hence at least $(1/4-o(1))|D|$ ordered triples are genuine. Deleting the first $N$ vertices costs only $O(N)$ triples by the slot bounds. Adjoining $a$ therefore costs at least $(1/16-o(1))|D|$ deletions in total. This elementary estimate needs no curve bounds.

The hypothesis holds for every affine model in [UPPER.md](UPPER.md). Singer has all nonzero differences. Bose has exactly the nonzero group differences outside the scalar subgroup in multiplicative notation, since two distinct points of $\vartheta+K$ cannot be scalar multiples and the counts agree. The translate of the subgroup through $a$ hits the line in at most one point. For Ruzsa, missing differences have a zero additive coordinate or identity multiplicative coordinate. Each coordinate singles out at most one diagonal point. Affine changes preserve these arguments.

**Explicit hard prefix for these models.** The set $A_0=\{1,2,4,9,31\}$ is Sidon. Its positive differences are $1,2,3,5,7,8,22,27,29,30$. No sufficiently large affine model above can contain it, even modulo the period. To see this, in each model the membership test at index $1+n$ is the vanishing of a nonzero linear functional on $T^n v$ in dimension three with $T$ invertible and $v,Tv,T^2v$ independent. For Singer use multiplication by a representative of the projective generator on the cubic field. For Bose use multiplication by $(g,1)$ in $\mathbb F_{q^2}\times\mathbb F_q$, with minimal polynomial of degree three (irreducible quadratic times the distinct linear factor). In either case $v$ is a unit encoding the translation. For Ruzsa use $(1,b+un,cg^n)$ with $u c\ne0$ and $g$ primitive, a linear orbit with independent first three vectors by $uc(g-1)^2\ne0$.

Vanishing at $n=0,1,3$ implies $T^3=bT+cI$ for some coefficients $b,c$, by first applying the relation to $v$ and then to its translates. Invertibility forces $c\ne0$. The coefficient of $T^2$ in $T^8$ is $b^3+c^2$, so vanishing at 8 forces this to be zero and $b\ne0$. Set $W=(b/c)T$. Then $W^3=-W-I$. The coefficient of $W^2$ in $W^n$ starts $0,0,1$ and obeys $C_n=-C_{n-2}-C_{n-3}$. It gives $C_{30}=1$ over the integers, hence in every characteristic. This contradicts vanishing at 30. The same proof handles any fixed translation. The obstruction also holds for blocks shifted by $o(m)$, since the lifted representatives then differ from an affine standard lift only on a vanishing fraction of the points by equidistribution. This example refutes a template strategy alone.

## 5. Actual simultaneous exceptions

For $A=\{1\},\{1,2\},\{1,2,4\}$ the following direct proof works for every fixed $N\ge\max A$. In fact take any finite subset of the powers of two. Let $q=2^j$, $m=q^2+q+1$ and take the trace-zero projective Singer line $D$ as in [UPPER.md](UPPER.md). In exponent coordinates $2D=D$ by Frobenius. For nontrivial additive characters modulo $m$ the character sum on $D$ has modulus $\sqrt q$ by expanding its square and using each nonzero difference once. For $d\mid m$ the number of elements divisible by $d$ is therefore $(q+1)/d+O(\sqrt q)$ by character orthogonality. Inclusion-exclusion gives
\[
            \#\{e\in D:(e,m)=1\}=(q+1)\varphi(m)/m
                       +O(2^{\omega(m)}\sqrt q)>0
\]
for large $j$, since $m/\varphi(m)\le2^{\omega(m)}=m^{o(1)}$ by $\omega(m)!\le m$. Thus $e^{-1}D$ contains the requested powers. Lift to $[1,m]$ and delete the points through $N$ other than $A$. The remaining tail has size $q+O_N(1)$, and all the specified $T(a)$ are zero by the Sidon property. This argument follows the powers-of-two example in [Davis's log](https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/).

More generally [TRIPLES.md](TRIPLES.md) proves the result for every Sidon triple with an exact initial segment, building on [Sawin's argument](https://mathoverflow.net/questions/501983/can-every-sidon-set-of-size-3-be-extended-to-a-finite-perfect-difference-set). For arbitrary prefixes the lower and upper results in the other notes leave the essential gap. It would suffice to build near-optimal integer tails with $o(\sqrt M)$ ordered conflicts. A disproof would require a uniform positive deficit for all sufficiently large endpoints for one prescribed prefix, after which one can enlarge $N$ to eliminate smaller endpoints.
