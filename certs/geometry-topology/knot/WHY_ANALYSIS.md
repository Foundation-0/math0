# Why the certificates work, and where they stop

## What does projection forget?

A smooth knot can be studied through a generic plane projection. Only
transverse double points remain, with a height order at each. The planar
rotation gives the local incidence of the arcs. Forgetting heights loses
the difference between a trefoil and a diagram obtained by switching
one of its crossings. Forgetting the rotations admits Gauss words that
need a surface of positive genus.

Pair the two ends of each edge by an involution $\alpha$ and rotate
one port counterclockwise by $\rho$. The cycles of $\rho\alpha$ bound
the disks used to cap the ribbon neighborhood. The resulting closed
oriented surface has $n$ vertices, $2n$ edges and $F$ faces. A connected
block is spherical precisely when $F-n=2$. Disjoint blocks can be put
in disjoint disks. Crossing-free components are separate circles. The
opposite-port continuation has a different purpose. It recovers the
link components, which can pass through the same projection block.
For a braid this continuation must also agree with the cycles of the
endpoint permutation.

During generic isotopy a projection changes through isolated singular
events. A cusp produces a curl, a tangency creates two crossings, and a
triple point changes their order. The Reidemeister theorem makes these
moves, with planar isotopy, sufficient. This explains why deleting
crossings greedily fails. The [locked diagrams](HARD.md) have no first
non-increasing step. Their paths give positive proofs of unknottedness.
A unit Jones polynomial alone would leave that question open.

## What fixes the sign of the loop?

Work in the free smoothing calculus over $\mathbb Z[A,A^{-1}]$, with
one circle valued at one. An additional disjoint circle multiplies by
$\delta$. In the two-strand Temperley–Lieb algebra let $1$ be the
through pairing and $e$ the cap-cup. Stacking gives $e^2=\delta e$.
Fix the two crossing expansions
$R=A1+A^{-1}e$ and $R'=A^{-1}1+Ae$. Then

$$RR'=1+(A^2+A^{-2}+\delta)e.$$

The two planar pairings are independent. Type II therefore **forces**
$\delta=-A^2-A^{-2}$. The positive sum fails with these coefficients.
Uniqueness is conditional on this normalization and the free tangle
module. A change of variables or a degenerate quotient changes the
question.

On three strands write $a=A,b=A^{-1}$ and $R_i=a1+b e_i$. The
relations $e_1e_2e_1=e_1$ and $e_2e_1e_2=e_2$ give

$$R_1R_2R_1-R_2R_1R_2=b(a^2+ab\delta+b^2)(e_1-e_2)=0.$$

Distant generators commute. These are the Artin braid relations.
The quadratic identity $(R_i-A)(R_i+A^{-3})=0$ exhibits the Hecke
relation in this convention. Closing the diagram evaluates the
Temperley–Lieb trace, normalized by removing one circle. A positive
curl has multiplier $A\delta+A^{-1}=-A^3$ and a negative curl its
inverse. Thus $(-A^3)^{-w}\langle D\rangle$ absorbs type I as well.
Writing $q=A^{-2}$ and $t=q^2$ keeps half powers for links integral
in $q$. In the oriented skein test,

$$q^{-2}V_{+}-q^2 V_{-}=(q-q^{-1})V_0.$$

The state sum counts cycles of each complete smoothing. The recursive
check instead joins exposed endpoints, charges each completed loop,
and divides the full trace by $\delta$ exactly once. It uses no state
counts or binomial expansion. The C implementation walks alternating
edge and smoothing involutions.

## Why can span certify minimality?

For a connected projection with $n>0$ crossings let $s_A,s_B$ count the
two extreme state circles. Moving away from the all-$A$ state lowers
the smoothing exponent by two and can add at most one circle. The top
degree is therefore at most $n+2(s_A-1)$. The dual lower bound is
$-n-2(s_B-1)$. Join the extreme states by a saddle at every crossing
and cap both ends. This connected closed surface has Euler characteristic
$s_A+s_B-n\le2$. Consequently the bracket span is at most $4n$.
The writhe shift cancels in the difference and the Jones span in $t$
is at most $n$. Every projection of a knot with crossings is connected.

For a connected alternating projection the two extreme smoothings
trace the two colors of checkerboard regions, so $s_A+s_B=n+2$.
A crossing incident twice to one of its regions is nugatory. When
the diagram is reduced the first switch at either extreme **merges**
two circles. This lowers the corresponding extreme degree by four,
and further switches cannot restore it. Both outer coefficients survive.
This is the sharp case of the Kauffman–Murasugi–Thistlethwaite span
argument. It proves minimality for reduced alternating knots. The
eight-crossing torus example has span five. Its minimality follows
separately from the [finite search](SMALL.md). For split links even
the three-component unlink has nonzero span. The connected-projection
hypothesis is essential.

## Which information survives abelianization?

A meridian is a small loop around a strand. Cutting at underpasses
gives a generator per arc in the Wirtinger presentation of
$\pi_1(S^3\setminus K)$. With a consistent convention an overpass $g$
acts on the incoming meridian $x$ by $x\mapsto g^s xg^{-s}$.
Specialize to reflections $r_a(u)=2a-u$. The conjugation equation
becomes $a_{\rm in}+a_{\rm out}-2a_{\rm over}=0$. These integer
relations also arise by putting $t=-1$ in the Alexander matrix, up to
row signs. The [Seifert construction](SEIFERT.md) reaches the same
special value by a surface pairing.

If $UMV=S$ with $\det U,\det V=\pm1$, both changes of basis remain
invertible over every prime field. The coloring dimension counts
diagonal entries divisible by $p$, including zero. A common color is
always free. For a knot the other diagonal factors multiply to the
absolute Alexander special value, the order of the torsion part.
This explains the tricolorability criterion and also its limit. A
determinant alone does not specify the distribution of prime factors
over invariant factors. For $8_{18}$ the nonunit torsion entries are
$3,15$. The dimension at three is three.

For a link, the pairwise linking numbers retain the coordinates of
preferred longitudes in the abelianization of the complement group.
Deleting a strand of the pure Borromean braid leaves a two-strand
braid of exponent zero. Since $B_2$ is infinite cyclic, this proves
each sublink is an unlink, a stronger conclusion than zero linking
numbers. The Jones trace of the whole link still differs from the
three-component unlink.

## Where does the skein description lose information?

Resolve a two-string tangle in a disk. Only two crossing-free pairings
of its four boundary points survive, each with a Laurent coefficient.
A Conway half-turn preserves both basis diagrams. For rotations in
the plane of the diagram's axes, projection reflection and height
reversal occur together and preserve the coefficients. Closing against
any exterior tangle therefore sees the same bracket. For the supplied
mutation the signs also give equal writhe. This algebra explains
why increasing the precision of the same polynomial cannot reveal
the tangle rotation.

For the two eleven-crossing knots the Alexander polynomial is one.
Even the square Alexander presentation is invertible over the Laurent
ring. A different target for the original meridians still sees the
distinction. Counting maps to the six-cycle conjugacy class of $S_6$
uses the full crossing equations before linearization. The
[explicit counts](COLLISION.md) separate two polynomial collisions.
A third collision separates by signature, which retains the inertia
of a symmetrized pairing even when its determinant polynomial agrees.
None of these tests provides a complete invariant.

## Boundaries and novelty

Classical knot isotopy is the equivalence relation here. The
Thurston–Bennequin number concerns a chosen Legendrian representative
and its contact framing. A planar writhe correction supplies no such
choice. Gromov's relative simplicial volume measures an infimum of
real fundamental-cycle norms of the compact exterior. For a hyperbolic
exterior it is proportional to hyperbolic volume. Neither the smoothing
trace nor the meridian count constructs a minimizing cycle or a
hyperbolic metric. No contact or volume certificate is claimed.

**N0.** The algebra, topology, named examples and established invariant
phenomena are classical. The numerical results are finite verifications
on specified diagrams. **N1.** The candidate engineering contribution is
the reproducible combination of explicit integer witnesses, an independent
bounded checker and finite diagram searches. No priority claim is made.
The work was done offline without a prior-art survey.
