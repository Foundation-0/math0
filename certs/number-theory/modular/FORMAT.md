# Certificate format, version 1

The [reference certificate](certs/modular.txt) has 832 records. Each record
uses printable ASCII tokens, one space between tokens, no surrounding spaces
and exactly one terminating LF. Integers are `0` or a nonzero decimal with
optional leading minus and no leading zeros. The record length limit is
4,096 bytes before LF. The total limit is 65,536 bytes including separators.
The file ends immediately after the final LF.

## Matrix and quadratic form records

The first record is `MODULAR-CERTS 1`. Next come eight words in the order
below. Each row here lists the four required target entries in row-major
order. The generators are

$$
S=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
T=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
$$

```text
1 0 0 1
-1 0 0 -1
0 -1 1 0
1 1 0 1
1 -1000000000000 0 1
89 55 55 34
-7 3 2 -1
13 -8 -8 5
```

A `WORD a b c d K` record appends exactly $K$ pairs of the form `S e` or
`T e`. Multiply the factors from left to right starting with $I$. For example,
`WORD 1 0 0 1 0` and `WORD 1 0 0 1 1 S 4` are both valid. Require
$0\le K\le128$, $|e|\le10^{15}$ and each entry after each factor at most
$10^{18}$ in magnitude. These are limits on serialized witnesses. The
Python word API uses arbitrary integers.

Next come twelve groups, in the following order.

| $D$ | −3 | −4 | −7 | −8 | −11 | −19 | −43 | −67 | −163 | −23 | −31 | −47 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $h$ | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 3 | 3 | 5 |

Each group starts with `CLASS D h`. Enumerate the $h$ primitive reduced forms
in lexicographic order on $(A,B,C)$. Require $-A<B\le A\le C$, $A>0$
and $B\ge0$ if $A=C$. Each `FORM A B C` has exactly two following records
of the form `REDUCE a b c A B C u v w z`.

For $F=Ax^2+Bxy+Cy^2$ the two source forms $G=ax^2+bxy+cy^2$ are the
substitutions $F\mid L$ for the following two matrices in order.

$$
L_1=\begin{pmatrix}2&3\\1&2\end{pmatrix},\qquad
L_2=\begin{pmatrix}1&-4\\-2&9\end{pmatrix}.
$$

The verifier accepts any matrix $U$ with rows $(u,v),(w,z)$, determinant 1,
entries at most $10^6$ in magnitude and $G(ux+vy,wx+zy)=F(x,y)$.
For instance, negating all four proof entries preserves the substitution.
The targets, sources and class lists are recomputed.

## Arithmetic records

The final 751 rows have the grammar `label index value`. The blocks below
are consecutive and indices within a block increase by one. Each block
contains both endpoints. All values are integral.

| Label | Indices | Value |
|---|---:|---|
| `E4` | 0…60 | $[q^n]E_4$ |
| `E6` | 0…60 | $[q^n]E_6$ |
| `E8` | 0…40 | $[q^n]E_8$ |
| `E10` | 0…40 | $[q^n]E_{10}$ |
| `691E12` | 0…60 | $691[q^n]E_{12}$ |
| `TAU` | 1…280 | $\tau(n)$ |
| `J` | −1…40 | $[q^n]j$ |
| `P` | 0…150 | $p(n)$ |
| `W13` | 0…12 | Least $n$ in the indexed residue class with $13\nmid p(n)$ |

The verifier compares each record with its own computed term. The series
are determined by their definitions, independently of the evidence.
The supplied values cannot change loop limits or arithmetic precision.

## Numerical limits in C

A signed 128-bit temporary suffices for a word multiplication because each
entry is a sum of two products bounded by $10^{33}$ apiece. The finite
quadratic substitutions use signed 64-bit arithmetic with source entries
smaller than 5,000 in magnitude. For the Fourier coefficients the bounds
$\sigma_k(n)\le60^{k+1}$ for $n\le60$ and the sums of at most 61 products
give ample margin for the weight-12 comparisons. The source gives the
full bound. Delta and partition accumulators use signed 128-bit arithmetic,
with checked narrowing to 64 bits for stored terms.

For Laurent division and reconstruction the C verifier accumulates positive
and negative contributions separately using eight base-$10^9$ limbs.
A carry out of the highest limb or a negative final difference fails.
The [boundary tests](tests/limbs.c) exercise both failures, long carries
and conversion of both signed 128-bit extremes. These capacities apply to
the stated finite ranges.
