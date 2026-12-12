# Three exact collisions and their witnesses

The first two pairs agree in Jones polynomial, Alexander polynomial
and signature. Counting representations with **noncommuting meridians**
separates the knots in each pair. The third pair already separates by
signature. Each diagram is evaluated independently.

| Knot | Determinant | Signature | Fixed-meridian colorings | All colorings |
| --- | ---: | ---: | ---: | ---: |
| Conway, 11n34 | 1 | 0 | 7 | 840 |
| Kinoshita–Terasaka, 11n42 | 1 | 0 | 1 | 120 |
| 8_8 | 25 | 0 | 7 | 840 |
| 10_129 | 25 | 0 | 13 | 1560 |

## A visible Conway mutation

Use the four-strand braid for 11n34 in the KnotInfo convention,
with generators read from left to right in the word

$$
(-1,-1,2,-1,2,-1,3,-2,-2,3,3).
$$

The names use the usual knot tables up to reflection. Here is an
independent way to specify the two diagrams. Starting anywhere and in
either direction, number successive encounters from one. Record, in
order of odd visits, the other visit to each crossing. Negate an entry
if its odd visit has the opposite over/under status from the first
visit. The Python check searches the choices of starting visit and
direction for these signed Dowker–Thistlethwaite codes.

| Name | Code |
| --- | --- |
| 11n34 | 4 8 12 2 −16 −18 6 −20 −22 −14 −10 |
| 11n42 | 4 8 12 2 −18 −20 6 −10 −22 −14 −16 |

The mutation itself is tested on the rotation system. Take rows 0
through 5 of the braid PD. Both the induced graph and its complement
on the remaining five vertices are connected. Exactly four edges
cross this cut. Walking around the first graph's regular neighborhood
encounters all four ports on a single boundary circle. In zero-based
(row, slot) coordinates the cyclic order is

$$
(0,3), (5,2), (4,3), (2,0).
$$

Fill the other boundary circles on the projection sphere. The
connected exterior lies on the side containing the four ports, so
the filled neighborhood is a disk isolating a two-string tangle. A
half-turn in the projection plane permutes its boundary points by
two positions and preserves each local crossing. The check exchanges
the labels on opposite cut ports inside the disk. Reversing both
strands at each exterior crossing restores a consistent traversal
without changing signs. The result agrees with the second PD, down
to the individual edge labels. The conventional table names are
labels for these inputs. The argument for distinctness below only
uses the diagrams.

Both give $\Delta(t)=1$ and

$$
V(t)=t^{-6}-2t^{-5}+2t^{-4}-2t^{-3}+t^{-2}
        +2t-2t^2+2t^3-t^4.
$$

In particular, their ordinary Alexander modules vanish. The square
presentation matrix has unit determinant in the Laurent ring and
hence an inverse by the adjugate identity. The signatures also
coincide. No genus theorem for either mutant is used.

## A second pair

For 8_8 and 10_129 the common normalized polynomials are

$$
\begin{aligned}
\Delta(t)&=2t^{-2}-6t^{-1}+9-6t+2t^2,\\
V(t)&=-t^{-5}+2t^{-4}-3t^{-3}+4t^{-2}-4t^{-1}
       +5-3t+2t^2-t^3.
\end{aligned}
$$

Both have asymmetric Jones polynomial and hence are chiral. Both
constructed Seifert surfaces have first Betti number four and thus
genus two. The Alexander span four bounds twice the genus from
below, since any genus-$g$ Seifert matrix has size $2g$. These
tests leave the pair tied. No mutation relation is needed here.

## A signature witness

The positive two-strand torus knot 5_1 and the displayed 10_132 have

$$
\begin{aligned}
\Delta(t)&=t^{-2}-t^{-1}+1-t+t^2,\\
V(t)&=t^2+t^4-t^5+t^6-t^7.
\end{aligned}
$$

Both symmetrized Seifert forms have rank four. The first is negative
definite, giving signature $-4$. The other has two positive and two
negative directions, giving signature zero. Even the absolute
signatures differ, so allowing a mirror cannot identify the knots.

## Why the counts prove distinctness

Let $C$ be the 120 six-cycles of $S_6$. Assign elements of $C$
to Wirtinger arcs, constant through each overpass. At a crossing of
sign $s$, write $g$ for the overpass and $x,y$ for the incoming
and outgoing underpasses. Impose

$$
y=g^s x g^{-s}.
$$

These assignments are exactly the homomorphisms of the Wirtinger
group sending meridians into $C$. Inverting all colors exchanges the
two global conventions for crossing signs. The unoriented meridian is
defined up to conjugacy and inversion, both of which preserve $C$.
Thus this count is invariant even with no chosen orientation. Conjugation
acts transitively on $C$, giving equally many homomorphisms for each
possible image of a specified meridian. Division by 120 gives the
fixed-meridian column. The constant assignment contributes one.

Three meridians suffice in each presentation in the table. The Python
check derives a sequence of relations from the diagram. When the
overpass and either underpass are assigned, the relation determines
the remaining color uniquely, in either direction. The checker
requires that the sequence reaches all arcs and uses every relation.
It fixes the first color and runs all $120^2=14400$ assignments
to the other two seeds. Conjugation is a relabeling of cycles written
starting at zero.

The C checker instead enumerates all $6^6$ maps of six points,
keeping those whose first return of zero occurs at step six. It
represents each map by its six images and propagates colors directly
along PD edges. A trial with constant seeds checks reachability.
Every assignment then either violates a relation or reaches a fixed
point with every edge colored. This proves exhaustion, including
rejection of any partial solution. Distinct counts in each pair
preclude an isotopy even after reflection.
