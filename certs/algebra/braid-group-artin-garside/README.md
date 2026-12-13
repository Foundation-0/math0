# Exact braid group certificates

This repository checks Artin relations, Garside left normal forms, pure braids
and Burau matrices over $\mathbb Z[t,t^{-1}]$. The main obstruction is a
five-strand braid whose reduced matrix is exactly $I_4$ and whose action on
$x_1$ has freely reduced length **521,066,001**. [The kernel certificate](KERNEL.md)
gives the word, a second example using two conjugates of $\sigma_3$, and a
small permutation witness for each.

## Reproduce

Use Python 3.10 or later with its standard library, Make, `sha256sum`, a POSIX
C11 toolchain with target attributes, ASan and UBSan, and the GMP development
headers and library. The build uses `-fno-tree-vectorize` for a scalar baseline.
The x86 binaries dispatch to every supported SIMD path at runtime. Other
architectures use the scalar path.

```sh
make check
make bench
```

`make check` sets `OMP_NUM_THREADS=1`, checks [SHA256SUMS](SHA256SUMS), runs
both Python suites under `-I -B`, `-I -O -B` and `-I -B -W error`, then runs
strict release and sanitized C builds. `make regen` rewrites the three JSONL
files and their manifest deterministically. Verification never regenerates
the files it reads.

| Dataset | Records | Checked results |
| --- | ---: | --- |
| [Relations](data/relations.jsonl) | 402 | 237 equal pairs and 165 distinct pairs |
| [Knot closures](data/closures.jsonl) | 4 | Numerator, exact quotient and normalization |
| [Kernel words](data/kernels.jsonl) | 3 | Two five-strand witnesses and one six-strand witness |

Words use signed, one-based indices. Products act on the left, so the rightmost
letter acts first. Each row stores the first word, writhe, permutation, normal
form, free images and both matrices. Polynomial cells list nonzero
`[exponent, coefficient]` pairs in increasing order. The empty list denotes
zero. The verifier derives both sides from [the inputs](examples.py) and rejects
missing, duplicate, reordered or altered records.

## Word problem and Garside structure

[artin.py](artin.py) applies the automorphisms of the free group $F_n$.
Appending $\sigma_i$ replaces the current images $(a,b)$ at positions
$i,i+1$ by $(aba^{-1},a)$. Appending its inverse gives $(b,b^{-1}ab)$.
Free reduction gives unique words. By [Artin's faithfulness theorem](https://arxiv.org/pdf/1010.0321#page=9),
agreement on this basis decides equality in $B_n$.

```python
from artin import equivalent, images
from garside import normal

equivalent(3, (1, 2, 1), (2, 1, 2))   # True
images(3, (-1, -2, 1, 2))[0]          # (2, 3, -2)
normal(3, (1, 2, 1, 1, 2, 1))         # (2, ())
```

Use `artin.compressed(n, word)` for long images. It returns the concatenation
table, roots and lengths. Calling `images` materializes every letter and can
exhaust memory on the five-strand kernel examples.

The free action and [Burau engine](burau.py) share no algebra code.
[Classical left normalization](GARSIDE.md) uses a third construction on
permutations of simple braids. The verifier expands each form and checks
its action. Self-tests cover all 872 simple braids on two through six strands,
2,055 signed words of length at most three, and six malformed forms.

For each $3\le n\le 6$ the suite covers every adjacent braid relation, every
far commutation and every generator in the identities

$$
\Delta_n=(\sigma_1\cdots\sigma_{n-1})\cdots(\sigma_1),\qquad
\Delta_n\sigma_i=\sigma_{n-i}\Delta_n,\qquad
\Delta_n^2\sigma_i=\sigma_i\Delta_n^2.
$$

The half-twist has length $\binom n2$ and reverses the endpoints. The full
twist has length $n(n-1)$, acts by conjugation by $x_1\cdots x_n$, and has
reduced matrix $t^n I$. Its permutation is trivial. With
$u=\sigma_{j-1}\cdots\sigma_{i+1}$ the pure generator
$A_{ij}=u\sigma_i^2u^{-1}$ has linking number one on $(i,j)$ and zero
elsewhere. Checks include all 34 such generators, an alternative expression
for each, the two cyclic triple identities, disjoint and nested commutations,
and the full twist as the product of $A_{ij}$ ordered by $j$ then $i$.

### Why the full twist generates the center

The flip identity makes every power of the full twist central. Conversely,
a central braid projects into the trivial center of $S_n$ for $n\ge3$,
since adjacent transpositions generate $S_n$. It therefore lies in the
pure subgroup $P_n=\ker(\pi:B_n\to S_n)$. The [Fadell–Neuwirth sequence](https://arxiv.org/pdf/1010.0321#page=12)
gives a surjection $P_n\to P_{n-1}$ by forgetting the last strand, with
kernel $F_{n-1}$. Start with $P_2=\langle\sigma_1^2\rangle$. A central
element of $P_n$ maps into the center of $P_{n-1}$. Deletion takes a full
twist to a full twist, as seen by rotating the remaining strands together.
By induction we can cancel the corresponding power upstairs. The residue
lies in the free kernel and centralizes it. Its center is trivial for
$n-1\ge2$. Thus $Z(B_n)=\langle\Delta_n^2\rangle$ for $n\ge3$.
The verifier checks deletion for $3\le n\le6$.

### Information lost in projections

In $B_3$ the commutator $\sigma_1^{-1}\sigma_2^{-1}\sigma_1\sigma_2$
takes $x_1$ to $x_2 x_3 x_2^{-1}$ and has reduced entry $(1,1)=-t^{-1}$.
The same adjacent generators witness noncommutativity for larger ranks.
The presentation of $B_2$ has a single generator and no relations, so
$B_2\cong\mathbb Z$.

The homogeneous Artin relations preserve exponent sum $e$. For every
$m\ge1$, $\sigma_i^{2m}$ is pure with $e=2m$ and determinant $t^{2m}$.
These powers are distinct, proving infinite order and infinite kernel of
the map to $S_n$. The suite checks six values of $m$ for each generator.
For arbitrary braids the [Garside lattice argument](https://arxiv.org/pdf/1010.0321#page=30)
proves torsion-freeness. If $g^k=1$, left multiplication by $g$ permutes
$1,g,\ldots,g^{k-1}$ and preserves the prefix order. It fixes their meet
$d$, so $gd=d$ implies $g=1$.

## Laurent matrices and knots

The unreduced generator $U_i$ has block
$\left(\begin{smallmatrix}1-t&1\\t&0\end{smallmatrix}\right)$.
The reduced generator $R_i$ changes row $i$ to $(t,-t,1)$ in columns
$i-1,i,i+1$, omitting out-of-range columns. With $D_j=e_j-e_{j+1}$
the verifier checks $UD=DR$ for the matrix $D$ of these columns.
[fox.py](fox.py) separately recovers $U$ by differentiating the free images
and sending every free generator to $t$.

Each generator has determinant $-t$ in both dimensions. Multiplicativity
gives $\det U(w)=\det R(w)=(-t)^{e(w)}$, including inverse letters.
Direct Laplace expansion checks this law for each word. At $t=1$ the
unreduced matrix is the permutation matrix. At $t=-1$ the unreduced action
preserves the integral alternating form with all entries above the diagonal
equal to one. Its restriction has ones on the first superdiagonal and
zeros further above. This reduced form is symplectic for odd $n$ and has
a one-dimensional radical for even $n$, by the tridiagonal recurrence.
The checks include the fixed radical vector in each odd dimension.

For a knot closure the [Burau formula](https://arxiv.org/abs/1510.06678)
gives $\det(I-R(w))/(1+t+\cdots+t^{n-1})$ up to a unit $\pm t^k$.
The verifier requires exact division, centers the exponents, and fixes the
sign by value one at $t=1$.

| Knot | Word | Normalized Alexander polynomial |
| --- | --- | --- |
| Trefoil | `[1,1,1]` | $t-1+t^{-1}$ |
| Figure-eight | `[1,-2,1,-2]` | $-t+3-t^{-1}$ |
| $T(2,5)$ | $\sigma_1^5$ | $t^2-t+1-t^{-1}+t^{-2}$ |
| $T(2,7)$ | $\sigma_1^7$ | $t^3-t^2+t-1+t^{-1}-t^{-2}+t^{-3}$ |

## Native verification and timing

[The C verifier](native/burau.c) constructs its own words. For
$t\in\{-3,-2,2,3,5\}$ and $q$ inverse letters it evaluates the integer
matrix $t^qR(w)$, cross-multiplies denominators and checks
$\det(t^qR)=t^{q(n-1)}(-t)^{e(w)}$. The 100 pairs give 1,000 integer
matrices. A separate GMP implementation multiplies forward by columns.
The scalar and SIMD paths work backward by rows and must agree bit for bit.

A lane holds one column at one point. Each entry uses radix $2^{27}$
with a signed top digit. A cleared generator has maximum absolute row sum
at most 11. For length $L$ the entry bound $11^L\le2^{4L}$ permits
$1+\lfloor4L/27\rfloor$ digits. Before carry propagation each digit has
magnitude at most $11\cdot2^{27}+12<2^{31}$.

[The packed verifier](native/packed.c) checks 10,240 words of lengths 0–64.
Each 32-bit lane encodes six permutation images as nibbles. Writhe uses
unsigned arithmetic modulo $2^{32}$ and has a unique representative in
$[-64,64]$. A separate oracle traces each strand. The mutation suites
reject 840 Python faults and, with all three backends, 172 native faults.
One polynomial mutation vanishes at every native point and at both units,
so the exact Laurent check is essential.

`make bench` times the 122-letter five-point batch and 2,048 packed
length-64 words on six strands. It reports the median of seven samples
relative to scalar, using 64 and 32 repetitions per sample respectively.
Input packing and independent reference checks run outside the timed loops.

Licensed under [Apache-2.0](LICENSE).
