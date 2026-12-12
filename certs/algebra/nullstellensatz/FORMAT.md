# CERT1 format

A file starts with the line `CERT1`, followed by one or more records.
A record begins with `@ KIND NAME N P` and ends with `end`. The body
depends on the kind. Tokens are separated by one ASCII space. Every
line, including the last, ends in LF. Blank lines and comments are
invalid. Names are unique in a file. Both identifiers match
`[A-Za-z0-9_-]{1,64}`.

`N` is the number of variables in the sparse representation. `P` is 0
for the rationals or a prime for a finite field. Indices in the file
start at 0. All natural numbers are decimal without leading zeros.
The only allowed negative sign is a minus on a nonzero numerator.

A scalar is a reduced fraction such as `-3/5`, `1/1` or `0/1` with
positive denominator. Field elements use least nonnegative residues
and denominator 1. A polynomial is `0` or a sequence of nonzero terms
joined by semicolons. A term has the form `numerator/denominator:e0,e1,...`
with exactly `N` comma-separated exponents. Terms are in strictly
decreasing lexicographic order, including in grevlex proofs.
For example, `1/1:2,0;-1/2:0,1` denotes $x^2-y/2$.

## A complete input

Save this block with its final newline and pass its path to either checker.
The first record proves $x-(x-1)=1$ modulo 5. The second checks that
$(x,y)$ is the reduced lex basis for $(x+y,y)$. The third eliminates
$x$ from $x+1,x-2$.

```text
CERT1
@ identity unit_mod_5 1 5
size 2
system 1/1:1 1/1:1;4/1:0
target 1/1:0
cof 1/1:0 4/1:0
end
@ gb custom_lines 2 0
order lex
sizes 2 2
f 1/1:1,0;1/1:0,1
f 1/1:0,1
g 1/1:1,0
g 1/1:0,1
forward 1/1:0,0 -1/1:0,0
forward 0 1/1:0,0
backward 1/1:0,0 1/1:0,0
backward 0 1/1:0,0
pair 0 1 0 0
end
@ res custom_linear 1 0
inputs 1/1:1;1/1:0 1/1:1;-2/1:0
result -3/1:0
bezout -1/1:0 1/1:0
end
```

## Open input types

### identity

`size M` gives the number of equations. `system` carries the $M$
polynomials $f_i$, `target` carries one polynomial $h$, and `cof` carries
$M$ multipliers $g_i$. The checked statement is $\sum_i g_i f_i=h$
in the given ring. The name is a label. A target of 1 proves
infeasibility, including over extensions of the base field.

### gb

Use a name starting with `custom_` and a nonempty suffix for arbitrary
nonzero input generators over ℚ. The six reference names also require
the corresponding system and order. The first variable has highest
priority. Grevlex compares total degrees first and breaks ties by the
smaller exponent at the last differing index.

1. `order lex` or `order grevlex`, then `sizes M T`.
2. $M$ separate `f` lines and $T$ separate `g` lines, each with one polynomial.
3. $T$ lines of `forward` with $M$ entries per line. Row $k$ expresses $g_k$ in the $f_i$.
4. $M$ lines of `backward` with $T$ entries per line. Row $i$ expresses $f_i$ in the $g_k$, with each product bounded above by $\operatorname{LM}(f_i)$.
5. One `pair I J` line with $T$ polynomial entries after the indices for every $I<J$ in lexicographic order. For $L=\operatorname{lcm}(\operatorname{LM}(g_I),\operatorname{LM}(g_J))$, the target is $(L/\operatorname{LM}(g_I))g_I-(L/\operatorname{LM}(g_J))g_J$. Every nonzero product must have leading monomial strictly smaller than $L$.

### res

Use a name with the same `custom_` convention and coefficients in ℚ.
`inputs` carries $f,g$, `result` carries $R$ and `bezout` carries $A,B$.
Elimination is in the first variable $x$, of degrees $m=\deg_x f>0$
and $d=\deg_x g>0$. The first $d$ Sylvester rows contain the coefficients
of $f$ in descending order, shifted right by 0 through $d-1$. The next
$m$ rows use $g$ analogously. The checks require its determinant to be
$R=Af+Bg$, with $\deg_x A<d$ and $\deg_x B<m$. For $R=0$ the coefficients
of $A,B$ in descending order must concatenate to the last row of the
adjugate. In Python, `elimination.resultant_certificate(f, g)` constructs
these three lines in the active ring.

Named discriminant examples add a `disc` line, and the two named singular
examples add a scalar `root` line. In the bivariate circle examples the
variable sequence is $y,x$.

## Benchmark-specific inputs

The named examples in [the corpus](corpus/certificates.txt) supply the
complete body of every type. The checkers reconstruct the named systems
or relations independently. Alternative valid witnesses can change the
digest.

| Kind | Body in order | Interpretation |
| --- | --- | --- |
| `graph` | `system`, `degree`, `cof`, `dual` | Vertex generators first, then edges. The coefficient of each residue monomial in `dual` is the value of the linear functional there. Missing values are zero. |
| `graph` | `system`, `colors` | Each color is an exponent of a fixed primitive cube root. |
| `unit` | `system`, `cof` | The target is 1. |
| `radical` | `system`, `power M H`, `cof`, `jet` | Target $H^M$. Two polynomials in the first variable give the images of the variables modulo $t^M$. |
| `projective` | `affine`, `homogeneous`, `pullback`, `points C`, then $C$ lines `point X Y Z M` | Two input equations and their homogenizations. The restriction of the second to the first conic uses variables $S,T$ with the third exponent zero. Affine points use $Z=1$ in increasing $X$ order. The point at infinity, if present, comes last. |
| `plucker` | `space K D`, $K$ lines `row`, `minors`, `quadrics C`, $C$ lines `quad`, optional `syzygy`, `obstruction`, `values` | A rational $K\times D$ matrix, coordinates, relations, exterior form and its evaluations. Gr(2,5) requires five nonzero linear syzygy coefficients. |

For Plücker coordinates enumerate increasing $K$-subsets in lexicographic
order. The ring arity is the greater of the number of coordinates and
$KD$. During symbolic substitution, matrix entries use the first $KD$
variables in row-major order. To enumerate quadrics, iterate increasing
tuples $I,J$ of lengths $K-1,K+1$ in lexicographic order, with $I$
outermost. Compute $\sum_j(-1)^j p_{I,J_j}p_{J\setminus J_j}$ starting
at $j=0$, sorting indices with the alternating sign and assigning zero
to repeats. Discard zero relations, choose positive lex-leading
coefficient, and keep the first copy of each distinct relation.

## Limits and failure behavior

* Input size is at most 16 MiB with 1–4096 records, 1–32 variables,
  prime at most 65521 and individual exponents at most 65535.
* Numerators and denominators have magnitude at most $2^{127}-1$.
  Integers in Python intermediate results have arbitrary precision.
  C rejects if a checked intermediate leaves the symmetric signed
  range, even if a later cancellation would make the final answer fit.
* Identity and Gröbner lists have 1–64 entries each. Sylvester matrices
  have size at most 7. Products allow at most 131072 term pairs before
  combining like terms. C limits its arena to 128 MiB and reclaims it
  between records. These limits can exclude mathematically valid inputs.
* A nonzero exit indicates rejection or failure. No verification line
  is printed in that case. The digest binds the exact serialized file,
  including names, ordering and proof choices. It does not authenticate
  the producer.
