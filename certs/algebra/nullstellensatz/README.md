# nullstellensatz-certs

This repository contains 39 exact algebra certificates and two independent
checkers. The Python generator writes all inputs and witnesses to
[one text file](corpus/certificates.txt). Both checkers reconstruct the
polynomial identities and print the record count and SHA-256 of the input
bytes only after every record passes.

The main example is a field-dependent degree bound. For the usual
three-coloring equations, **the minimum cofactor degree for K₄ is 4 over
the rationals and 1 over the field with two elements**. The file contains
the cofactors and a proof of each lower bound.

## Run

Use Linux, Python 3.10 or newer, GNU Make and GCC with signed 128-bit
integers and overflow builtins. The checkers need no third-party libraries.
The sanitizer build uses the compiler's ASan and UBSan runtimes.

```sh
make
python3 -I -B python/verify.py corpus/certificates.txt
build/verify corpus/certificates.txt
make test
make benchmark
sha256sum -c SHA256SUMS
```

Both commands that verify the reference file print

```text
verified 39 d820d1819614d281da281457bf0c75c2d5af5230c235212c4518ebd36894e164
```

`make check` regenerates the corpus in memory and compares every byte.
It runs isolated Python with bytecode writes disabled in all four combinations
of optimization and warnings-as-errors, then C11 at `-O3` and with both
sanitizers. `make test` also runs the mutation audit and the floating-point
demonstration. `make regenerate` replaces the reference file.

See [the format and custom input examples](FORMAT.md) for how to check
another ideal identity, reduced Gröbner basis or resultant. The proof
checkers can read subsets. Compare the digest above to check that a file
contains this entire benchmark suite.

## What the records establish

| Family | Records | Checks |
| --- | ---: | --- |
| Graphs | 10 | Seven minimum-degree certificates and three exact colorings |
| Nonlinear systems | 5 | Polynomial combinations equal to 1 over ℚ |
| Radical membership | 2 | A power in the ideal and the preceding power outside it |
| Prime fields | 2 | Unit identities modulo 5 and 65521 |
| Reduced Gröbner bases | 6 | 34 basis elements, both ideal inclusions and 139 S-pairs |
| Sylvester resultants | 8 | Bareiss determinants and Bézout identities, including two discriminants |
| Projective intersections | 3 | Homogenization and all local multiplicities on a smooth conic |
| Grassmannians | 3 | 51 symbolic minor identities, rational instances, a syzygy and exterior obstructions |

### Colorability and the degree obstruction

For three colors the generators are $x_v^3-1$ and
$x_u^2+x_u x_v+x_v^2$. The latter vanishes on distinct cube roots of
unity and evaluates to $3x_u^2$ on equal roots. For two colors the
generators are $x_v^2-1$ and $x_u+x_v$. Each negative record multiplies
out $\sum_i g_i f_i=1$ in the polynomial ring, with degree measured by
$\max_i \deg g_i$. The generator first solves a sparse linear system
modulo the vertex equations, then lifts the identity by keeping the
quotients from exponent reduction.

| Instance | Field | Colors | Minimum degree |
| --- | --- | ---: | ---: |
| K₄, five-rim wheel with hub, Moser spindle | ℚ | 3 | 4 |
| K₄ | 𝔽₂ | 3 | 1 |
| C₃, C₅, C₇ | ℚ | 2 | 1 |

Here is the rational lower bound. Reduce each exponent modulo 3. On
the resulting monomial basis take the linear functional

$$
L(1)=1,\qquad L(x_i^2x_j)=-1/2,\qquad L(x_i x_j x_k)=1
$$

for distinct indices in each expression, with all remaining values zero.
Every vertex multiple reduces to zero. An edge generator times a monomial
of degree at most 3 can contribute only if the multiplier has degree 1,
since reduction preserves degree modulo 3. For a variable on the edge
the three values add to $1-1/2-1/2$. For a third variable they add to
$-1/2+1-1/2$. Thus applying $L$ would turn a degree-at-most-3 certificate
into $0=1$. Each checker tests the supplied functional on every required
monomial multiple. The degree-one cases use the constant coefficient
functional to exclude degree zero.

For C₆, Petersen and K₃,₃ the colors signify $1,\omega,\omega^2$ in
$\mathbb Q[\omega]/(\omega^2+\omega+1)$. Each generator evaluates to
zero. Evaluating any purported identity at that point would force 1 to
vanish.

### Infeasibility over the complex numbers

Real separation alone gives no certificate over ℂ. The circle example
uses $x^2+y^2=1$ and an isotropic line $x=zy$ with $z^2=-1$. The parabola
$y=x^2, z=0$ and the hyperbola $xy=1, z=y-x+1$ lie in different planes.
Their four equations, in that order, have cofactors
$(-1,x+1,-1,-x-1)/2$. The other systems include a hyperbola and its
asymptote, and the affine twisted cubic with a disjoint line.

An affine hyperplane always meets $(t,t^2,t^3)$ over ℂ because its
restriction is a nonconstant polynomial. The hyperplane example therefore
uses the chart $s^2t\ne 0$ of $[s^3:s^2t:st^2:t^3]$. Here $xy=1$ and
$z=y^2$, so $z=0$ misses the curve. The checked identity is

$$
-(xy+1)(xy-1)-x^2(z-y^2)+x^2z=1.
$$

For $I=(y-x^2,x^m)$ and $h=x+y$, the records for $m=2,3$ give explicit
cofactors for $h^m$. Substitution $x=t,y=t^2$ into $\mathbb Q[t]/(t^m)$
kills both generators and sends $h^{m-1}$ to $t^{m-1}\ne0$. This proves
minimality and excludes $h\in I$.

### Gröbner bases

Each checker validates monicity and checks every term against the other
leading monomials. It verifies every expression of a basis element in the
input generators and each reverse expression, bounding every nonzero
reverse product by the leading monomial of its target. For each unordered
pair, including coprime pairs, the supplied expression for the S-polynomial
must have every nonzero product **strictly below** the leading-monomial
LCM. A true but circular representation can fail this last check.

| Benchmark | Order | Basis size | Pairs |
| --- | --- | ---: | ---: |
| Twisted cubic | lex | 4 | 6 |
| Twisted cubic | grevlex | 3 | 3 |
| Cyclic-3 | lex | 3 | 3 |
| Katsura-3 | grevlex | 7 | 21 |
| Circle and ellipse | lex | 2 | 1 |
| Steiner surface | lex | 15 | 105 |

The Steiner example eliminates $u,v,w$ from $x=uv,y=vw,z=wu$ and
$u^2+v^2+w^2=1$, giving $x^2y^2+x^2z^2+y^2z^2-xyz$.
Checking uses the provided rows without basis completion or a search for
reductions. The number of pair checks is $t(t-1)/2$ for a basis of size
$t$. Arithmetic work also depends on term counts and coefficient sizes.

### Elimination and multiplicities

The checkers construct shifted coefficient rows, evaluate the Sylvester
determinant by fraction-free Bareiss elimination with exact polynomial
division, and check $Af+Bg=\operatorname{Res}(f,g)$ with the degree
bounds on $A,B$. For zero determinants they also check the signed minors
that yield the chosen adjugate row. The univariate examples give resultant
5 and a common root 1, respectively. The two monic discriminants are

$$
\Delta(x^3+px+q)=-4p^3-27q^2,
$$

$$
\Delta(x^4+px^2+qx+r)=256r^3-128p^2r^2+144pq^2r-27q^4+16p^4r-4p^3q^2.
$$

Eliminating $y$ from $x^2+y^2=25,xy=12$ gives
$(x^2-9)(x^2-16)$. The unit circle and $y=1$ give $x^2$.

For the three projective examples the first conic is $YZ=X^2$. The map
$[S:T]\mapsto[ST:S^2:T^2]$ has inverse $[X:Z]$ on $Z\ne0$ and
$[Y:X]$ on $Y\ne0$. These charts cover the conic, so orders of linear
factors of the second equation pulled back to the projective line give
the local intersection multiplicities. The nonzero quartics factor with
multiplicities $1+1+1+1$, $2+2$ and $1+1+2$. In the last case the
pullback is $-S(S-T)T^2$. The two affine points contribute 1 each and
$[0:1:0]$ contributes 2, accounting for all $2\cdot2$ intersections.

### Maximal minors and exterior forms

Both programs generate the alternating Plücker relations and expand them
on a matrix of independent variables. They also recompute the maximal
minors of each rational matrix and evaluate the relations on those numbers.
For Gr(2,4) the coordinates of the example in lexicographic order are
$(1/3,3/4,6/5,1/2,16/15,3/5)$. On $e_1\wedge e_2+e_3\wedge e_4$ the
Klein quadric $p_{12}p_{34}-p_{13}p_{24}+p_{14}p_{23}$ takes value 1.
Gr(2,5) has five quadrics and the supplied nonzero linear coefficients
combine them to zero as a polynomial identity in the coordinates.

Gr(3,6) has 30 three-term and 15 four-term relations after discarding
zero and duplicates up to sign. These need not be linearly independent.
Six evaluate nontrivially on $e_{123}+e_{456}$, excluding decomposability.

### Binary64 contrast

`make demo` runs [the isolated rounding example](python/binary64.py).
For $f=(x-a)(x-b)+d$ and $g=x-a$ the exact resultant is $d$. All entries
of both Sylvester matrices are representable in binary64. Direct cofactor
expansion produces $-1$ for an exact zero and $-16$ for an exact $+2$.
In both records the exact Bézout residual is zero. Neither verification
entry point imports the demonstration.

## Audit and scope

`make check` includes 203 extra cross-language records, the three
examples from FORMAT.md, 24 comparisons with Leibniz determinants,
six custom resultants and nine C arithmetic cases per build. `make audit` uses 81 invalid records and individually
weakens 25 Python and 27 C predicates. Each source mutant must accept
the original corpus and its paired invalid proof. Both C builds replay
the same mutations. The reference run killed all 133 distinct mutants
without sanitizer diagnostics. This score covers the specified mutations.

`make benchmark` sets `OMP_NUM_THREADS=1` and `CUDA_VISIBLE_DEVICES=""`.
It times fresh processes, including startup, parsing, arithmetic and
digest output. After one warmup per checker it reports three samples,
the ratio of medians and Linux peak RSS, enforcing a 250 MiB limit.

One local Linux run with Python 3.14.8 and GCC 16.2.1 measured the
following times on the 48,954-byte file. The median ratio was 48.75×.
These numbers include process startup and vary with the host.

| Checker | Wall time samples (ns) | Median (ns) | Peak RSS (KiB) |
| --- | --- | ---: | ---: |
| Python | 277840917, 287265973, 263114903 | 277840917 | 18064 |
| C11 `-O3` | 5699343, 5715701, 4834036 | 5699343 | 17080 |

Python uses integers and `fractions.Fraction`. C uses checked signed
`__int128` and rejects operations outside its supported range. Its
allocation and arithmetic limits are documented in [FORMAT.md](FORMAT.md).
The implementations share the file format and the corpus. Each has its
own parser, arithmetic, proof checks and digest implementation.

**Law-4 novelty** · N0 mathematics, N1 engineering candidate for independent cross-language exact certification.
`WEIGHTS=0` · [MIT](LICENSE)
