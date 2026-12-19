# What information survives exchange?

A tempting specification for a universal certifier would give it a rank
table, let it check the axioms and ask it for coordinates. Three small
changes expose the missing assumption. Relax the circuit-hyperplanes at masks
56, 448 and 15 of Fano, Pappus and Vámos respectively. Every change adds one basis. Every change shifts
the Tutte polynomial by $x+y-xy$. The field effects are respectively
a change of characteristic, loss of every field, and recovery of a
rational representation. A successful certifier has to retain the
labeled incidences and ask what geometry they would force.

## Why a local check controls a whole independence system

In a vector space, adding a vector contributes either zero or one new
dimension. Once a vector is in the span, adding more generators cannot
make it leave. Abstract these two facts by writing
$\Delta_e(S)=r(S\cup\{e\})-r(S)$ for $e\notin S$. Require $r(\varnothing)=0$,
integer increments in $\{0,1\}$ and

$$
\Delta_e(S)\ \ge\ \Delta_e(S\cup\{f\})\qquad(e\ne f,\quad e,f\notin S).
$$

Chain the inequality to compare two nested conditioning sets. Then add
the elements of $A\setminus B$ in the same order starting once at
$A\cap B$ and once at $B$. The sums telescope to
$r(A)-r(A\cap B)\ge r(A\cup B)-r(B)$. This proves all submodular
inequalities using $\binom n2 2^{n-2}$ elementary squares for $n\ge2$.
Both verifiers visit every square, including those for the 14-element sum.

Put $e$ in the closure of $S$ when its increment is zero. If adding $f$
puts $e$ in the closure for the first time, then both increments at $S$
were one and $r(S+e+f)=r(S)+1$. Thus $e$ also puts $f$ in the closure.
This is Steinitz exchange. If $B,B'$ are bases and $e\in B\setminus B'$,
some element of $B'\setminus B$ must increase the rank of $B-e$.
Otherwise $B'$ lies in a flat of rank one too small.

For distinct circuits $C,D$, the intersection is independent.
Submodularity gives $r(C\cup D)\le |C\cup D|-2$, so deleting a common
element still leaves a dependent set. Its minimal dependent subsets
supply the required eliminating circuit. The verifiers also test exchange
and elimination directly. Python uses bit sets of basis indices and
searches the circuit list. C visits ordered basis pairs and checks
dependence of the allowed union after the common element is removed.

Complements of bases give the dual. Minimizing the intersection of a
basis with $S$ amounts to taking a largest independent subset of
$E\setminus S$ first. Hence

$$
r^*(S)=|S|+r(E\setminus S)-r(E).
$$

Both engines check dual axioms, involution and the interchange of
deletion with contraction for every single element. More generally the
minor $M/C\setminus D$ has rank $r(S\cup C)-r(C)$ on the surviving
elements. This works even for dependent $C$.

## Why several domains ask for the same table

| Domain | Elements and rank | What the rank determines | Extra information needed |
|---|---|---|---|
| Linear code | Generator columns, dimension of projection | Dimension $r(E)-r(S)$ after forcing zeros on $S$, hence the weight counts for a given field size | A generator for the specific code |
| Graph | Edges, vertices minus spanning components | Forests, spanning trees, coloring and flow counts with the vertex count | Vertex incidence for the full Laplacian |
| Alternating diagram | Edges of a plane Tait graph | State exponents from components and cycle nullity | Embedding, crossing convention and writhe |
| Bar framework | Bars, dimension of the span of their length differentials | Independent constraints and dimension of the stress space | Ambient dimension and positions to identify actual motions |

The spectral link is exact but limited. For a connected graph the
Laplacian is $BB^\top$ for signed incidence $B$. Delete one vertex row
of $B$. Cauchy–Binet writes the corresponding cofactor as a sum of
squared maximal minors. Trees contribute one each, all other sets zero.
The coefficient of the linear term of $\det(tI+BB^\top)$ is the sum of
these cofactors, also the product of the nonzero Laplacian eigenvalues.
Thus that product is $vT(1,1)$. Full spectra can differ even for trees
with identical free matroids. On four vertices the star and the path
have different sums of squared degrees and hence different traces of
the squared Laplacian.

The [polynomial checks](docs/TUTTE.md) exhibit the actual maps. A
change of viewpoint from a graph to a code is justified by a matrix
and its kernel. A change to a knot uses a planar boundary count. A
rigidity matrix uses *rows* indexed by bars, and its entries include
coordinate differences. For example the cycle matroid of $K_4$ has
rank three and its planar rigidity matroid has rank five.

## Why representation can fail

**Characteristic.** Incidences determine intersections after fixing a
projective frame. For the Fano pair the only exceptional maximal minor
is $-2$. The two rank requirements force contradictory equations on
$1+1$ in a common field. Even a representation of a direct sum would
restrict to representations in that very field.

**Commutativity.** Desargues' incidence law already holds in projective
geometry over division rings. In a Desarguesian plane Pappus imposes the
stronger commutativity condition. In this example the two perspectively
defined coordinate products agree because $ab=ba$. The last Pappus point
becomes a difference of the previous two. The relaxation forbids that
dependence. This projective argument is separate from the graph called
Desargues in the rigidity tests.

**Intersections.** An abstract rank table gives dimensions of unions of
labeled sets. In a vector space there is also an actual subspace
$X=U_A\cap U_B$, even if no labeled vector spans it. Its two quotient
images and their common kernel must account for all of its dimensions.
That dimension budget gives Ingleton's inequality. In Vámos it reads

$$
2+2+4+4+4=16>15=3+3+3+3+3.
$$

[The coordinate proofs](docs/REPRESENTATIONS.md) derive these conditions
without inferring impossibility from a failed matrix search.

**Motions.** Maxwell subtraction counts global translations and rotations.
Two rigid halves can still rotate relative to one another about two common
points. The double banana has 24 velocity coordinates. Six global motions
plus one hinge motion force rank at most 17. A determinant of −2 gives
the opposite bound. Replacing bar 67 by 26 leaves every count valid and
gives an 18-row determinant of 2. The extra motion depends on which
constraints meet, even when all count inequalities pass.
[The rigidity proof](docs/RIGIDITY.md) distinguishes polynomial identities
from a lower bound at one placement.

## Why algebraic independence is a different question

Linear forms in independent variables have transcendence rank equal to
their linear rank. Conversely, in characteristic zero the differentials
of a transcendence basis stay independent through separable algebraic
extensions, and differentiating minimal polynomials expresses every
other differential in their span. In characteristic $p$ the map
$u\mapsto u^p$ has zero differential despite preserving transcendence
degree.

Here is a pencil-and-paper illustration extending the checked Pappus
coordinates. Work over an algebraic closure of $\mathbb F_7(a)$ with
$a$ transcendental and take independent variables $x,y,z$. Put
$B(u)=3u+u^7$ and $V(u)=(B-I)(u/(a-1))$, where $I$ is the identity.
These are additive maps. Assign the nine elements, in order, the functions

$$
y,\quad y+z,\quad y+az,\quad x,\quad x+z,\quad x+B(z),\quad
x+y+z,\quad x+B(z+y/a),\quad x+B(z)+V(y+z).
$$

The eight required dependencies follow by substitution. In particular
the last function is also $x+z+V(y+az)$. The Jacobian columns are the
Pappus columns with parameters $(a,3)$ up to nonzero scaling.
Specializing just the rational entries of this Jacobian at $a=2$ gives
the checked $\mathbb F_7$ example up to column scaling. Every
Pappus basis thus has a nonzero Jacobian minor and is algebraically
independent. Indeed, differentiating a relation of minimal positive
degree would force all its partial derivatives to vanish. Over this
perfect base it would then be a seventh power, contradicting minimality.

For the last triple write $D_7,D_8$ for the last two functions minus
function 6, with indices starting at zero. Set $U=z+y/a$ and
$c=a/(a-1)$. Then

$$
D_7=(B-I)(U)-y/c,\qquad D_8=(B-I)(cU)-y,\qquad
D_7-D_8/c=(1-c^6)U^7.
$$

The factor is nonzero because $a$ is still transcendental. Recover $U$ algebraically, then $y,z,x$.
The last triple therefore has transcendence degree three as required
by non-Pappus. All pairs extend to checked bases, so this also settles
the lower ranks. This algebraic construction is a derivation in the
notes. The executable field table concerns linear representations only.

## Where the argument stops

Normalized monotone submodular functions are polymatroid ranks.
Integrality and unit singleton bounds specialize them to matroids.
No condition there supplies coordinates, multiplication, or a
distinguished realization. Rota's conjecture concerns finiteness of
the excluded-minor list for each fixed finite field. The explicit
$U_{2,4}$ witnesses here only need minor closure and the size of a
projective line. Seymour's decomposition theorem builds regular matroids
by 1-, 2- and 3-sums from graphic, cographic and $R_{10}$ pieces.
The signing checks certify concrete pieces directly. Neither structural
result is assumed as an algorithm for recognizing arbitrary input.

**N0** covers the mathematics, classical examples and their consequences.
**N1** describes the software contribution, the paired exact computations,
the side-by-side controls and the tests that isolate omitted inequalities.
No priority, general classification or formal proof-assistant claim is made.
