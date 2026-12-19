# Exact finite Sidon extensions

Here $N=\max A$ in every run. The optimum $k$ counts **all** marks in
$X=A\cup B$, retaining all of $A$ and permitting $B=\varnothing$.
These are finite results, with no inference about arbitrary prefixes or large moduli.

## Unrestricted search

The table gives the least $M>N$ at which each size is attainable, searching
through $M=40$. All intervening maxima follow by monotonicity and are
recorded with witnesses in `results.json`. A dash means the prefix itself is
larger than the column size.

| A | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| {1} | 2 | 4 | 7 | 12 | 18 | 26 | 35 |
| {1,2} | 3 | 4 | 7 | 12 | 18 | 26 | 35 |
| {1,2,4} | – | 5 | 8 | 13 | 19 | 28 | 37 |

No size 9 occurs. For `{1,2}` at $M=3$ and `{1,2,4}` at $5\le M\le7$,
the only possible extension is empty. All other unrestricted maxima use a new mark.

`experiment.py` recursively appends each larger candidate up to 40 for which
all new positive differences avoid the used differences. New differences
against distinct earlier marks are automatically distinct. The criterion
is exact, since unequal unordered equal-sum pairs rearrange to a repeated
positive difference and conversely. Indeed, with the smaller term of the
first pair below that of the second, the gap between these terms is also
the reversed gap between their partners. This includes a double in the
second pair. Every valid extension has one increasing order and every
prefix of that order is valid. The search retains one maximum for each
possible final mark and then takes running maxima.

## Modular templates

Each triple of entries below follows the prefix order
`{1}`, `{1,2}`, `{1,2,4}`. In each row all $n=M\varphi(M)$ affine parameter
pairs per prefix were considered. The final three columns are **separate**
maxima and need not share a witness.

| Family | q | M | n | k | ordered triples | minimum deletions for triples |
|---|---:|---:|---:|---|---|---|
| Singer | 3 | 13 | 156 | 4, 5, 5 | 3, 6, 7 | 2, 2, 2 |
| Singer | 5 | 31 | 930 | 6, 7, 7 | 5, 9, 13 | 2, 3, 3 |
| Singer | 7 | 57 | 2052 | 8, 9, 8 | 6, 12, 18 | 3, 4, 4 |
| Singer | 11 | 133 | 14364 | 12, 12, 12 | 10, 19, 27 | 4, 5, 5 |
| Bose | 3 | 8 | 32 | 4, 4, 4 | 2, 4, 3 | 1, 1, 2 |
| Bose | 5 | 24 | 192 | 6, 6, 6 | 4, 7, 10 | 2, 2, 2 |
| Bose | 7 | 48 | 768 | 8, 8, 8 | 6, 11, 15 | 3, 3, 3 |
| Bose | 11 | 120 | 3840 | 11, 11, 11 | 9, 17, 24 | 4, 5, 5 |
| Ruzsa | 3 | 6 | 12 | 3, 3, 3 | 1, 1, 1 | 1, 1, 1 |
| Ruzsa | 5 | 20 | 160 | 5, 5, 5 | 2, 4, 6 | 1, 2, 2 |
| Ruzsa | 7 | 42 | 504 | 7, 7, 7 | 5, 9, 11 | 2, 2, 3 |
| Ruzsa | 11 | 110 | 4400 | 11, 11, 10 | 8, 14, 21 | 4, 4, 4 |

The corresponding minima for the last two columns are **zero** in every
case. Thus a lift with no triple conflicts can exist even though other lifts
of the same modular set have substantial conflicts. The entry $k=3$ for
Ruzsa $q=3$ with all three old marks again uses the empty extension.

For primes $q=3,5,7,11$ in that order, put $g=2,2,3,2$ respectively.
These specify the following seeds $S$ of exponents $0\le i<M$.

* Singer has $M=q^2+q+1$. Use $z^3=z^2+g$ and take those $i$
  for which the coefficient of $z^2$ in $z^i$ vanishes.
* Bose–Chowla has $M=q^2-1$. Use $z^2=bz+c$ with
  $(b,c)=(1,1),(2,2),(2,2),(1,3)$ respectively and take those $i$
  with coefficient of $z$ equal to 1.
* Ruzsa has $M=q(q-1)$. Take $i\equiv g^i\pmod q$.

Arithmetic for these definitions is over the prime field of order $q$.
For each defining relation the program checks that successive powers run
through all nonzero vectors once before returning to 1. This also certifies
that the quotient is a field, since every nonzero vector has an inverse.
In every case the program explicitly checks the modular Sidon condition,
including repeated summands.

For each $1\le u<M$ coprime to $M$ and $0\le c<M$, lift each
$s\in S$ to $1+((us+c-1)\bmod M)$, keeping just the terms above $N$.
Write $C$ for this candidate set. Repeated values of $C$ have identical
optima and counts, so only one computation per distinct $C$ is needed.
The integer sum collisions among $A\cup C$ determine a hypergraph
on $C$. Each pair of distinct representations of the same sum contributes
the set of new marks appearing in either representation. A deletion set
works exactly when it meets every such edge. The recursion takes the first
edge and tries each of its vertices as a deletion, recursing on the edges
avoiding this vertex. The empty family has deletion cost 0. Every cover
contains at least one vertex of the chosen edge, proving optimality by
induction. The maximum $k$ therefore optimizes over both the affine
parameters and all subsets of the lifted candidates.

The triple count enumerates all ordered
$(a,b_1,b_2,b_3)\in A\times C^3$ satisfying $a+b_1=b_2+b_3$.
The unordered right side contributes 2 when distinct and 1 when doubled.
A second cover computation restricts to these conflicts, retaining even
the two-vertex edges from doubles. The JSON fields `tmin,tmax` record the
extrema of this count and `hmin,hmax` the extrema of this second minimum
cover size. The `u,c,X` fields give an optimum for the full problem in the
template. None of the affine maxima is claimed to be an unrestricted upper
bound.

## Reproduction

Run `python3 -I -B experiment.py` in this directory to recompute the entire
dataset and compare its canonical serialization byte for byte. The optional
`--write` flag explicitly regenerates it. The two top-level lists contain
113 unrestricted optima and 36 affine records across 82,230 parameter
choices counting prefixes and multiplicities.
