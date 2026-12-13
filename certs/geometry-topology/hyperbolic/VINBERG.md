# Integral reflection chambers

Use coordinates $(t,x_1,\dots,x_n)$, pairing
$B(v,w)=-t_vt_w+x_v\cdot x_w$, and the future unit hyperboloid.
An outward normal $e$ cuts out $B(v,e)\leq 0$.
Each proof concerns the odd unimodular lattice with this form.

## Finding the walls

A primitive integral spacelike normal defines a lattice reflection precisely
when its norm divides 2. Indeed primitivity and unimodularity give a lattice
vector pairing to 1 with the normal. Apply the reflection formula to it to
obtain the divisibility condition. The converse follows immediately from
the same formula.

Choose the time axis as base point. The roots of time zero generate signed
permutations, since their spatial coordinates have squared sum 1 or 2.
Take the chamber $x_1\geq\dots\geq x_n\geq0$. With $b_i$ the
spatial basis vectors, its normals are
$b_{i+1}-b_i$ for $1\leq i<n$ and $-b_n$.

Vinberg's positive-height step orders outward roots by the squared
hyperbolic sine of wall distance, $t^2/B(e,e)$. For $t=1$
the spatial squared sum is 2 or 3. Compatibility with the initial walls
forces a decreasing sequence of nonnegative integers, hence a prefix of
ones and a tail of zeros. Write $m=\min(3,n)$. The first admissible
normal is

$$
 a=(1,\underbrace{1,\dots,1}_{m},0,\dots,0).
$$

For $n\geq3$ the alternative with two ones has pairing 1 with $a$
and fails the angle test. For $t\geq2$ the height is at least 2.
The cone proof below rules out any further compatible spacelike vector.
Python searches all binary candidates at time one. C checks the derived
prefix form directly.

## Why the chamber closes

The final inequality is $x_1+\dots+x_m\leq t$. Let
$q_0=(1,0,\dots,0)$ and for $1\leq j\leq n$ put

$$
 q_j=(\min(3,j),\underbrace{1,\dots,1}_j,0,\dots,0).
$$

Pair $q_j$ with wall $j$ for $j>0$ and $q_0$ with $a$.
These pairings are all $-1$, and every other pairing vanishes.
Consequently the normal matrix is invertible. The coefficients of every
point in this basis are the negatives of its wall pairings. This proves
that the displayed generators exhaust the cone. Their squared norms for
positive $j$ are $j-\min(3,j)^2$, all nonpositive through $n=9$.
Every generator lies in the closed future cone, which is convex. In
particular no further compatible spacelike normal exists.

Python reconstructs each generator by signed maximal minors. C pairs the
explicit generators with the supplied walls. Both check all $n+1$
principal vertex subdiagrams. A positive leading block of size $n-1$
leaves one scalar Schur complement whose sign is the determinant sign.
The inertia is $(n,0,0)$ at finite vertices and $(n-1,0,1)$ at
ideal vertices. In the latter case the link normals are connected. For
$j=1$ the surviving spatial chain meets the cap at wall $m$.
For $j=9$ the cap meets the surviving chain at wall 3. The null
relation therefore has strictly positive coefficients by the
Perron–Frobenius theorem. Every smaller principal subdiagram is spherical.
On a horosphere about an ideal vertex the incident walls bound a Euclidean
simplex, since their projected normals span and have this positive relation.
The volume above a sufficiently high horosphere is finite by integration
of $y^{-n}\,dy$ in upper half-space.

| Dimensions | Ideal generators | Finite vertices in each chamber |
| --- | --- | --- |
| 2 through 8 | $q_1$ | $n$ |
| 9 | $q_1,q_9$ | 8 |

The eight closed examples have 52 walls in total. The 164 wall pairs
have orders 2, 3, 4 and infinity with multiplicities 120, 34, 9 and 1.
For every pair the verifier checks nonpositive pairing and the value
$4B(e,f)^2/(B(e,e)B(f,f))$. The dictionary from values
$0,1,2,3,4$ to orders is $2,3,4,6,\infty$. Both implementations
check the integral involutions

$$
 r_e(v)=v-\frac{2B(v,e)}{B(e,e)}e
$$

for preservation of the form and of the future sheet. The first identity
power of each finite product is checked on the entire lattice basis.
For the parallel walls in dimension 2, $A=r_er_f$ satisfies
$(A-I)^3=0$ and $(A-I)^2\ne0$. It has infinite order since a
finite-order operator in characteristic zero is diagonalizable.
The Coxeter reflection theorem applies to these chambers. Their integral
matrices already lie in the ring of integers of every real quadratic field.

## Removing the last wall

A timelike interior point alone cannot certify infinite volume. Each
punctured example supplies a timelike vector $v$ and the strictly feasible
future **null** vector $u=v-(1,0,\dots,0)$. Both violate the omitted
cap inequality. In the generated examples let $M=4n^2$,
$S=\sum_{k=1}^{n-1}k^2$ and take

$$
 u=(M^2+S,M^2-S,2M(n-1),2M(n-2),\dots,2M).
$$

The check uses exact pairings. Strict inequalities persist on a nonempty
open set of the projectivized null cone. In the Klein ball a smaller open
angular patch therefore belongs to the chamber at every radius sufficiently
near 1. The radial volume integral diverges there, since its density is
$r^{n-1}(1-r^2)^{-(n+1)/2}$. These eight obstructions concern the
punctured wall lists only. They imply no nonreflectivity result for the
underlying lattices or in dimension 20.

## Record format and bounds

A `V` record starts with dimension, wall count $k$, and number of
ideal vertices. The count is $n+1$ for the closed examples and
$n$ for punctures, whose ideal count field is the sentinel $-1$.
Next come $k$ outward normals of width $n+1$ in the order above,
then the orders for all pairs $i<j$ in lexicographic order, with 0
for infinity. The final $n+1$ entries give a strict future timelike
interior witness.

Root coordinates are bounded by 1 in absolute value and witness coordinates
by $2^{30}$. With dimension at most 10 including time, a single
reflection increases the maximum coordinate size by at most a factor of
21. Testing finite orders needs at most 12 reflections on a basis vector,
and testing a parabolic pair needs at most three applications of $A-I$,
each with factor at most 442. All stay within signed 128-bit range.
The link entries have absolute value at most 2 after the pairing checks.
By Hadamard's inequality every minor of a link of size at most nine
has magnitude at most $6^9$, so the products in fraction-free
elimination are safe as well.
