# Certificate format

A file declares one instance and supplies its evidence. All indices start
at zero. Separate tokens with ASCII space, tab, carriage return or line
feed. The generator uses lines to group related fields. Both readers
require all fields and reject trailing tokens.

Integers are `0` or an optional minus sign followed by a nonzero decimal
digit and further decimal digits. A rational is an integer or a reduced
`numerator/denominator` with denominator greater than one. Components have
absolute value at most $10^{30}$. Each input file is at most 1 MiB.

## Graphs and surfaces

The first row is `kind n m f`. Kind 1 specifies a graph with a choice of
filled triangles. Kind 2 also requires a closed triangulated surface and
the Hodge evidence below. The graph is simple, connected, undirected and
has $2\le n\le16$ vertices, $m$ edges and $f$ triangles.

The next two rows contain $m$ pairs and $f$ triples, respectively. Each
tuple is strictly increasing. Each list is in strictly increasing
lexicographic order. Every triangle edge must occur in the edge list.
For surfaces the edge list must equal the union of the triangle edges.
The surface limits are 12 vertices, 30 edges and 20 faces.

### Evidence for each edge

Take edges in the order given. Each contributes three rows.

1. `u v t F` gives the edge, number of incident triangles and augmented
   Forman value. All four entries are integers.
2. `W kappa phi... pi...` gives the transport evidence for idleness zero.
3. The same fields give the evidence for idleness one half.

All LP entries are rationals. The potential $\phi$ has $n$ entries in
vertex order. Its value at $v$ is zero. The half-lazy potential also has
$\phi(u)=1$. Couplings are row-major on the Cartesian product of the
positive supports in increasing vertex order. For centre $x$ use $N(x)$
in row 2 and $N(x)\cup\{x\}$ in row 3. All omitted entries have zero mass.

For example, the first ordinary walk in [k3.cert](certs/k3.cert) has the row

```text
1/2 1/2 -1 0 0 1/2 0 0 1/2
```

The potential is $(-1,0,0)$. The coupling sends $1/2$ from vertex 1 to
vertex 0 and leaves $1/2$ at vertex 2. Primal cost and dual gain are
both $1/2$.

### Cut and spectrum

After the final edge come four rows.

1. `mask volume boundary count ties h`. Bit $i$ includes vertex $i$.
   The first five fields are integers. Enumerate every nonempty set of
   volume at most $m$, counting both sides of a tie at half volume.
   `count` is the number of eligible sets and `ties` the number attaining
   the minimum. Report the least integer mask among minimisers.
2. The $n+1$ integer coefficients of $\det(xD-D+A)$ in **ascending**
   powers, including the zero constant. $A$ is adjacency and $D$ the
   diagonal degree matrix.
3. `lo hi` are rational endpoints of a closed interval with
   $0<\mathrm{lo}\le\mathrm{hi}\le2$, width at most $1/1024$ and
   endpoint denominators at most 1024. Coincident endpoints certify an
   exact eigenvalue.
4. Six integer Sturm variations at $0$, `lo`, `hi`, $h^2/2$, $2h$ and
   $\max(0,2\min_e\kappa_{1/2}(e))$.

Divide the determinant by $x$, then take the square-free part $p$.
The Sturm chain starts with $p,p'$ and continues by negative remainders.
Positive rescaling of terms does not affect sign changes. Ignore zeros
when counting variations $V(t)$. The number of distinct roots in $(0,t]$
is $V(0)-V(t)$. Subtract $[p(t)=0]$ for the strict count below $t$.
Both readers require zero roots strictly below `lo` and one through `hi`.
They apply the same strict test to each lower bound and require at least
one root through the upper bound.

### Additional evidence for surfaces

1. `n m f chi`
2. Three rational-field Betti **integers** in degree order
3. Three binary-field Betti integers
4. $n$ rational angle defects, in turns

For each degree $k=0,1,2$, write the integer Laplacian $L_k$, followed by
the exact, coexact and harmonic projectors. Each matrix occupies one line
in row-major order with side $n,m,f$ respectively. Vertices, edges and
faces follow the original order. Each projector begins with one positive
denominator $d\le10^9$, followed by integer numerators of magnitude at
most $d$. The gcd of all entries and $d$ must be one.

When the two Betti vectors differ, append three rows giving $m$ cycle
coefficients $z$, $f$ filling coefficients $b$ and $m$ binary cocycle
coefficients $a$. The first two vectors have entries in $\{-1,0,1\}$.
The checks are $\partial_1 z=0$, $\partial_2 b=2z$,
$a^\top\partial_2=0\bmod 2$ and $a^\top z=1\bmod 2$.

## Weighted incidence data

Kind 3 starts with `3 a n b`, the sizes of the lower, middle and upper
chain groups. Each size is at most 16 and $n>0$. The next rows contain

1. $a+n+b$ positive weights in degree order with numerators and
   denominators at most 32
2. the $a\times n$ lower incidence matrix $B$
3. the $n\times b$ upper incidence matrix $C$

Matrices are row-major with entries in $\{-1,0,1\}$. The readers check
$BC=0$. This certifies a chain complex. A geometric realisation of an
arbitrary pair of matrices is outside the claim.

For each middle cell $i$ there are three more rows. The first contains
row $i$ of the rational matrix $R$ defined in [the derivation](WHY_ANALYSIS.md).
The next two give the connection diagonal and weighted Forman curvature.
Each expression starts with an integer length followed by pairs `r c`
meaning $c\sqrt r$. The positive squarefree radicands increase strictly.
Coefficients are nonzero rationals. Zero is an empty list encoded as `0`.

## Arithmetic limits

The Python producer uses Newton sums for the characteristic polynomial.
Its verifier evaluates integer determinants by fraction-free elimination.
The C reader checks the polynomial modulo three distinct primes, verifying
primality by trial division. Equality at $n+1$ distinct field elements
implies coefficient equality in each field. The sum of absolute coefficients
of the determinant is bounded by $\prod_i 3\deg(i)$ by the determinant
expansion and the triangle inequality. The product of primes exceeds twice
that bound and the submitted coefficients must lie within the bound.
Consequently the check is deterministic over the integers.

C translates the remaining polynomial by $x=1+y$ and removes positive
content during Euclidean division. Python works directly in $x$ over
rationals. The fixed-width verifier rejects unrepresentable intermediate
values. The size limits restrict parsing and enumeration, and do not
guarantee that every graph within them admits this precision or fits every
128-bit intermediate. All published cases pass both implementations.
