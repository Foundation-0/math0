# Projective incidence spectra and characteristic obstructions

Run `./check.sh` from this directory. It checks the committed bytes with three isolated
Python runs and two independent C builds, tests mutations, and runs a clean Lean build
and fresh kernel replay. The shell also checks the small rounding rows. Only
`python3 -I -B python/verify_general_q_matroid.py --write` regenerates
[the certificate](certificate.json). Python requires version 3.10 or newer.
The C compiler must support 128-bit unsigned integers and the two sanitizers.

## Claim block

* **Class.** The Lean theorems are exact: universal integer and operator statements, kernel-checked with empty axiom sets. The incidence matrices at orders 2, 3, 4, 5, 7 and 17 are finite witnesses, constructed and checked one order at a time. The rounding rows are numeric controls and prove nothing.
* **Scope.** The Lean statements hold for every integer $q$ (the Gram action is a hypothesis, supplied for projective geometry by the finite-field counting argument). The matrix checks cover only the six listed orders. The Fano and non-Fano characteristic criteria hold over a field, as proved in the Lean module.
* **Novelty: N0 (known).** The gap identity and the Fano and non-Fano characteristic criteria are classical. No prior-art record supports a higher label.

## Incidence and mixing

Write $s_0=0$, $s_{t+1}=1+qs_t$. Then
$(q-1)s_t=q^t-1$ and $s_{t+1}-s_t=q^t$, including at $q=1$.
For $n=t+2$ set $v=s_n$, $k=s_{n-1}$, $l=s_{n-2}$ and $d=q^{n-2}$.
Substituting $k=1+ql$ and $v=1+qk$ gives

$$k^2-d=lv.$$

This holds for every integer $q$. For $q\ge1$ and $n\ge3$, both factors on
the right are positive. The squared nontrivial singular value divided by the
squared degree is $d/k^2<1$. The squared gap here means the difference
of squared singular values.

For a finite field of order $q$, divide the nonzero vector count by $q-1$
to count points. Duality counts the same number of hyperplanes. A hyperplane
has vector dimension $n-1$, and the common kernel of two independent forms
has dimension $n-2$. Thus a column of the zero-one incidence matrix $N$ has
weight $k$ and two distinct columns overlap in $l$ rows. This gives
$G=N^\top N=dI+lJ$. On constants $G$ acts by $k^2$ and on zero-sum vectors
by $d$. The two eigenspaces give multiplicities $1,v-1$ over the reals.

[The formal development](lean/GeneralQIncidenceMatroidCert.lean) proves
the integer identities and the operator consequences. It takes the Gram action
as a hypothesis. The finite-field counting argument above supplies that
hypothesis for projective geometry. The computational checks construct the
actual matrices for orders 2, 3, 4, 5, 7 and 17. Order 4 uses the polynomial
$t^2+t+1$ over the two-element field. The other orders use prime residues.

| Result | Proof |
| --- | --- |
| Integer powers and gap for all dimensions | `powerEq`, `generalGap`, `generalPositive`, `ratioBelowOne` |
| Dimensions 3, 4 and 5 | `planeGap`, `spaceGap`, `fourGap` |
| Constant and centered modes | `projectiveModes`, `rayleigh`, `normImage` |
| Traces of $G$ and $G^2$ | `traceIdentity`, `secondMoment` |
| Discrepancy | `varianceNonneg`, `discriminant`, `covarianceBound`, `generalMixing` |

The trace is $vk=k^2+(v-1)d$. The second moment is
$v(k^2+(v-1)l^2)=k^4+(v-1)d^2$.
For an indicator $y$, column regularity gives $\sum Ny=k|y|$.
The Gram identity gives $\|Ny\|^2=d|y|+l|y|^2$.
Apply the covariance bound to $x,Ny$ with $a=|x|$, $b=|y|$ and $e=x^\top Ny$.

$$(ve-kab)^2\le (va-a^2)d(vb-b^2).$$

The proof uses nonnegativity of the variance of every integer linear
combination, including the cases where either variance vanishes. Column
regularity is explicit because the Gram action alone allows changes of row
signs. Vectors are functions on natural indices, summed over the first $v$ entries.

A plane has $(q+1)(q^2+q+1)$ incidence edges. The separate polynomial
$E_{5,q}=q^6+q^3=q^3(q^3+1)$ gives 24,142,482 at 17. The edge count for
ordinary point–hyperplane incidence in dimension parameter $n=5$ is $s_5s_4$.

## Seven columns

Label the columns $a,b,c,p,q,r,s$. Take the first three as a basis with
determinant $D$. The six lines are $abp,aqc,rbc,psc,qbs,ars$.
The other 28 triples apart from $pqr$ must be bases. The two matroids differ
only at $pqr$. The proofs check all 35 minors of the canonical columns
$e_1,e_2,e_3,e_1+e_2,e_1+e_3,e_2+e_3,e_1+e_2+e_3$.

The frame map sends $x$ to $([xbc],[axc],[abx])$, with brackets denoting
determinants. It multiplies triple determinants by $D^2$. The first three
lines put the last four columns in the form

$$p'=(A,B,0),\quad q'=(C,0,F),\quad r'=(0,H,I),\quad s'=(X,Y,Z).$$

The other lines give $AY=BX$, $CZ=FX$, $HZ=IY$, so
$X(AFH-BCI)=0$. Cancel the unit $X$ to get $D^2[pqr]=-2AFH$.
The minors $D,X,A,F,H$ are units over a field because the corresponding
triples are bases. Thus `frameObstruction` gives $[pqr]=2u$ for a unit $u$.

Theorems `fano` and `nonFano` give the two directions of each representation
criterion. The first requires $1+1=0$, the second requires $1+1\ne0$.
Restricting a direct sum representation to each summand and choosing a basis
of each rank-three span would give both representations over the same field.
`directSumObstruction` rules out this pair. `charZeroExclusion` applies to
fields with injective integer map, including the rationals.
`oddPrimeExclusion` uses the stronger integer fact that no modulus at least
three divides two.

`Laws` records the ring operations and integer map. `KernelAt` specifies a
reduction by its kernel. For any such modulus $m$, `frameMod` gives the
test $m\mid 2$ under the displayed unit conditions. For example, 2 is
nonzero modulo 4 but has no inverse. Six zero minors alone would even allow
all seven columns to coincide. The field conclusions require the basis data.

## Pappus

Put $a,b,c$ on one line and $u,v,w$ on another. Construct the intersections
of $av$ with $ub$, $aw$ with $uc$, and $bw$ with $vc$ by taking the cross
product of the corresponding line coordinates. With the lines in the planes
$x=0$ and $y=0$, `pappusPolynomial` proves the determinant of these three
vectors vanishes over every commutative ring. All twelve coordinates are
free. `pappusInt` specializes this identity to integers.

For supplied intersection points, `Hexagon` records the six join incidences
and the unit minors needed for elimination. `pappus` adds the two base-line
incidences and a separation minor. The rows $b\times a,v\times u,b\times u$
give an invertible change of coordinates. The elimination identity replaces
each supplied point by its constructed intersection up to cancellable
factors. Every required unit is a basis minor in a field representation of
the non-Pappus matroid. Its independent intersection triple contradicts
`nonPappus`. Without nondegeneracy the implication fails. Setting all six
base vectors equal makes all six join tests vanish even if the supplied
intersections are the three coordinate vectors.

## Certificate rows and precision control

| Key | Values in order |
| --- | --- |
| spectral | $q,n,v,k,l,d$, gap, edges, second moment, reduced numerator and denominator of $d/k^2$ |
| incidence | $q,v,k,vk$, sum of $(i+1)(j+1)$ over incident pairs, then four sets of $(a,b,e,\mathrm{lhs},\mathrm{rhs})$ |
| fano, non_fano | prime and 35 determinant residues in lexicographic order of increasing triples |
| pappus | parameter, three homogeneous triples, determinant |
| rounding | $q$, exact plane gap, rounded left and right sides, their difference, difference from the once-rounded gap, exact and once-rounded $E_{5,q}$ |

Point and line indexing starts with $(1,i,j)$ in lexicographic order, then
$(0,1,j)$ and $(0,0,1)$. For seeds $s=0,1,2,3$, select rows with
$(i+s)\bmod 5\le s$ and columns with $(2j+s)\bmod 7\le s$.
The Pappus samples use horizontal lines at heights zero and one with
abscissas $(t,t+2,t+5)$ and $(0,3,t+9)$.

Both programs implement nearest-even binary64 rounding with integers.
For $q=2^{27}+1$, the exact gap is 18,014,398,912,135,171. The spacing is
four. Rounding each operation in $(q+1)^2-q$ gives 18,014,398,912,135,172,
while evaluating $q^2+q+1$ left to right gives 18,014,398,912,135,168.
Rounding the exact right side once masks the error. The 163-bit polynomial
is 2 modulo 4, so rounding also erases its lowest set bit. C stores it in
three 64-bit limbs with 128-bit intermediates. The large order is an
arithmetic control only.

The replay rejects 826 individual certificate edits and 396 mutations
checked against the underlying laws, incidence matrices or coordinates.
The benchmark counts complete upper-triangle Gram checks per second on the
order-17 matrix. A volatile function pointer forces a fresh call each time.
The integer arithmetic proofs and polynomial checker adapt the sibling
Kuo study, with evaluation generalized to commutative rings.
