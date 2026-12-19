# Condensation, cycle signs and the obstruction at K₃,₃

Run `./check.sh` here on Linux with Lean 4.36.0, Python 3.11 or later, Bash
and a C11 compiler supporting checked 128-bit arithmetic and sanitizers.
The script builds in a temporary directory. To regenerate the two certificate
files, run `python3 -I -B python/verify_kuo_k33.py --write`.

## Exact identities

For orders 3 and 4, Desnanot–Jacobi gives
`det(A) det(center) = det(NW) det(SE) − det(NE) det(SW)`.
Each corner is a contiguous submatrix one order smaller. The proof uses
no division, so a singular center is allowed.

In [Lean](lean/Kuo.lean), upper-triangle entries parameterize every skew
matrix of orders 4 and 6. In both orders the determinant is the square of
the Pfaffian. At order 6, factoring the five off-diagonal first-row minors
separately keeps kernel replay small. With subscripts denoting **deletion**,
the 15-variable identity is

```
pf(S) pf(S₁₂₃₄) = pf(S₁₂) pf(S₃₄) − pf(S₁₃) pf(S₂₄) + pf(S₁₄) pf(S₂₃).
```

The checker expands expressions into integer monomials and sums coefficients
in a tree. Its soundness proof derives the ring laws from differences of
naturals. The kernel checks the zero test for the symbolic expressions.
Every named theorem has an axiom report. The 16 numerical inputs in the
certificate exercise the same identities independently in Python and C.

## Cycles and graphical condensation

In a bipartite cycle with m vertices per side (m ≥ 2), row i can use column
i or i+1 modulo m. Covering each column once forces consecutive choices
to agree. Lean sums both choices at each step and checks the closing column.
There are two matchings. The shift has m−1 transpositions, so the signed sum
is x + (−1)^(m−1)y for the two alternating products x and y. With unit
weights the permanent is 2 and the determinants for C₄ through C₁₂ are
0, 2, 0, 2, 0. For signs, the absolute determinant is 2 exactly when
xy is −1 on a 4k-cycle or +1 on a (4k+2)-cycle. This means an odd or even
number of negative edges respectively.

On the lattice, vertical edges in odd columns are negative. Each unit square
has one negative edge. For cycles we change the wraparound edge when m is
even. Take the four outer corners in clockwise order from the top left,
using the two ends of the top and bottom rows for diamonds. For cycles take
vertices 0 through 3 in order. The vertices alternate colors, so the two
same-color deletions in the middle Plücker product have no balanced matching.
All 12 graphs satisfy the positive Kuo sum below.

```
M(G) M(G−abcd) = M(G−ab) M(G−cd) + M(G−ad) M(G−bc).
```

Each of the six factors is enumerated and compared with the absolute
determinant of the inherited signing, including the empty graph.

| Family | Matching counts |
| --- | --- |
| C₄, C₆, C₈, C₁₀, C₁₂ | 2, 2, 2, 2, 2 |
| 2×2, 2×4, 4×4 | 2, 5, 36 |
| Aztec diamonds of orders 1–4 | 2, 8, 64, 1024 |

The diamonds agree with 2^(n(n+1)/2). These graph checks cover the listed
instances. The universal identities and sign bounds are proved in Lean.

## Why no signing works for K₃,₃

For a signed biadjacency matrix A, the Pfaffian of the skew block matrix
with upper-right block A and zero diagonal blocks is −det(A) in this vertex
order. All 2×2 minors belong to {0, ±2}. Condensation therefore makes
det(A) times the central sign a difference of two multiples of four, each
in {0, ±4}. Multiplying by the same sign recovers det(A). Laplace expansion
has three terms of magnitude at most two, excluding ±8. Thus 4 divides
det(A) and |det(A)| ≤ 4. The permanent 6 violates both conditions.

| Determinant | −4 | 0 | +4 |
| --- | ---: | ---: | ---: |
| Signings | 96 | 320 | 96 |

For a missing top-left edge the rows (0,1,1), (1,1,−1), (−1,1,−1)
give determinant 4. Removing the edge deletes two of six matchings.
Cyclic row and column permutations preserve the determinant and move
the hole anywhere. Each deletion is planar (a square with a two-edge
path joining each opposite pair, one inside and one outside). This verifies
edge minimality of the obstruction in Little's theorem. The general
forbidden-subdivision characterization is outside the scope of the proof.

## Replay and negative control

Python uses rational elimination and memoized column subsets. C uses
Bareiss elimination and branches on a row of minimum degree. Bash separately
evaluates all six permutation products for every signing. Both verifiers
reconstruct the canonical JSON bytes before comparison. Each rejects 100
single-entry changes in ten sections. The script also presents both readers
with 100 rehashed forged files. The benchmark counts complete C replays per
CPU second, including the in-memory mutations.

In [certificate.json](certificate.json), mask bit 3i+j negates entry (i,j).
The histogram gives permanent, maximum magnitude and counts in increasing
determinant order. Deletion rows give hole, first successful mask, permanent
and determinant. Graph rows start with length and unsigned-matrix determinant
or width and height, followed by (count, signed determinant) pairs in the
order G, abcd, ab, cd, ad, bc. Algebra rows follow the displayed equations
with Pfaffian square rows storing (Pfaffian, determinant).

The only floating-point calculation is a negative control. For N = 2^54,
use rows (N+2,0,N), (0,1,0), (1,0,1). The center is 1 and condensation
gives (N+2)·1 − (−N)·(−1) = 2. Binary64 spacing is 4 here, so ties-to-even rounds
N+2 to N and the difference becomes 0. The C control uses volatile operands.
This erases the residue modulo four. Ordinary parity stays even.
