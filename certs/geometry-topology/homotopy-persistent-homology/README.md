# Exact simplicial and persistent homology certificates

Two six-vertex complexes in this dataset have identical graded persistent
barcodes over F₂. Their integral first homology groups are ℤ/2 and ℤ.
The certificates exhibit the cycles, distinguish them over F₃ and ℚ, and
verify the complete reductions over both finite fields.

## Run

```sh
make check
```

Use Linux, Python 3.10 or newer, Make, `sha256sum` and a C11 compiler with
target attributes, CPU feature builtins, ASan and UBSan. Python uses only
the standard library. The check runs offline with `OMP_NUM_THREADS=1`.
It compares regenerated data byte for byte, verifies the proofs in three
isolated Python modes, runs optimized and sanitized native tests, benchmarks
each available engine and removes build products.

- `make python` checks the dataset and exports the native input.
- `make bench` measures the native kernels and full reduction.
- `make regenerate` replaces the four JSONL files and `SHA256SUMS`.

The dataset contains 15 filtrations, 946 simplices and 78 distinct
case–threshold pairs. Across F₂ and F₃ there are 1,356 births, including
238 zero-length pairs. The verifier checks all 1,118 nonempty intervals
against 2,124 induced ranks in dimensions 0 through 2.

## Triangulations

Counts and Betti vectors are in dimension order. Each complex enters
by skeleton, with vertices at 0, edges at 1 and triangles at 2.

| Complex | Vertices, edges, triangles | χ | β over F₂ | β over F₃ and ℚ |
|---|---|---:|---|---|
| Circle | 3, 3, 0 | 0 | 1, 1, 0 | 1, 1, 0 |
| Tetrahedron boundary | 4, 6, 4 | 2 | 1, 0, 1 | 1, 0, 1 |
| Möbius torus triangulation | 7, 21, 14 | 0 | 1, 2, 1 | 1, 2, 1 |
| Projective plane | 6, 15, 10 | 1 | 1, 1, 1 | 1, 0, 0 |
| Klein bottle | 9, 27, 18 | 0 | 1, 2, 1 | 1, 1, 0 |
| Möbius strip | 5, 10, 5 | 0 | 1, 1, 0 | 1, 1, 0 |
| Dunce hat | 8, 24, 17 | 1 | 1, 0, 0 | 1, 0, 0 |
| Free comparison | 6, 15, 10 | 1 | 1, 1, 1 | 1, 1, 1 |

The torus consists of the cyclic translates of 013 and 023 modulo 7.
The projective plane is the antipodal quotient of the icosahedron. Its
20 triangles project in pairs onto the ten listed faces. These vertex
counts are minimal. A closed triangulated surface satisfies
$3(V-\chi)=E\le V(V-1)/2$, giving $V\ge7$ and $V\ge6$, respectively.

The surface checks cover connectedness, vertex links, boundary circles,
Euler characteristic and either consistent face orientations or a
reversing dual walk. These invariants identify the surfaces by
classification. The dunce hat has a separate disk witness. Its nine rim
edges follow the word $a a a^{-1}$ around a three-edge loop. The quotient
check rules out additional edge or face identifications.

## Integer proof and torsion

Orient each simplex by increasing vertex label. For $a<b<c$ the two
boundary formulas are $d_1[ab]=[b]-[a]$ and
$d_2[abc]=[bc]-[ac]+[ab]$. At each threshold the verifier reconstructs
both matrices, evaluates $d_1d_2$ over ℤ, F₂, F₃ and ℚ, and undoes the
recorded unimodular operations from the claimed Smith diagonal. It checks
positivity and divisibility of the nonzero factors.

Independent Gaussian elimination gives ranks $r_1,r_2$ in each field.
The verifier compares these with the Smith ranks, evaluates
$\beta=(V-r_1,E-r_1-r_2,F-r_2)$ and checks
$V-E+F=\beta_0-\beta_1+\beta_2$.

The nonzero Smith factors of $d_2$ are nine ones and a 2 for the projective
plane, and seventeen ones and a 2 for the Klein bottle. The quotient
$(\operatorname{coker}d_2)/H_1$ is isomorphic to the free abelian group
$\operatorname{im}d_1$, so the torsion in the cokernel is exactly that
in $H_1$. Each record supplies integral chains $w,z$ and an F₂ cochain $u$
with

$$
d_1 z=0, \quad d_2 w=2z, \quad u d_2=0\pmod 2, \quad u z=1\pmod 2.
$$

Thus $z$ has order exactly two in integral homology. Modulo two, $w$
is a nonzero top cycle and $z$ survives in degree one. Over F₃ and ℚ,
$z=d_2(w/2)$. This realizes both contributions of the
[universal coefficient theorem](https://pi.math.cornell.edu/~Hatcher/AT/ATch3.4.pdf)
and explains why the two extra dimensions cancel in χ.

The comparison complex cones off all edges of the complete graph on
vertices 1–5 except 45, includes the edge 45, and adds the face 123.
Its chord cochain evaluates to one on the loop 0–4–5–0 and vanishes on
every triangle boundary. The tetrahedron boundary on 0123 gives a top
cycle. The verifier compares the complete graded barcode multisets of
this complex and the projective plane. Over F₂ both have nine H₁ bars
$[1,2)$ and one $[1,\infty)$. Over F₃ the projective plane has ten
$[1,2)$ bars in H₁.

## Persistence and stability

Order simplices by exact time, dimension and vertex tuple. The lower-star
example assigns each simplex its maximum vertex height. Its pentagon
persists in H₁ on $[4,6)$ until the cone fills. Vietoris–Rips examples
use the maximum edge length and include the **2-skeleton**. Their H₀
and H₁ agree with full Rips persistence. All H₂ and Euler claims refer
to the listed complexes, with no tetrahedra.

The verifier checks $R=DV$, graded unit upper triangular $V$ and distinct
largest occupied rows of nonzero columns of $R$. It derives the pairs
from those rows and independently merges components by the Elder Rule.
The [column reduction convention](https://arxiv.org/abs/1303.0477) treats
zero-length pairs as empty intervals.

For every pair of thresholds $s\le t$, let $P$ retain rows born after
$s$. The rank of $H_k(K_s)\to H_k(K_t)$ is

$$
\dim Z_k(K_s)-\operatorname{rank} d_{k+1}(t)
+\operatorname{rank}(P d_{k+1}(t)).
$$

The subtracted dimension counts boundaries at $t$ supported in $K_s$.
The verifier counts intervals containing both thresholds and compares
each dimension to that rank. At $s=t$ it also checks the alternating
sum of live intervals against the simplex Euler characteristic.

The two six-point rational metrics differ by $3/40$ in maximum norm.
Identity on vertices gives inclusions in both directions with this
shift. Their composites are the inclusions at twice the shift. The
optimal bottleneck distances in H₀, H₁ and H₂ are **1/50, 1/20 and 0**
over each finite field. The H₁ bar $[13/10,27/20)$ goes to the diagonal
at cost $1/40$. Each positive optimum has a matching and a Hall deficit
at strictly smaller cost. A second solver checks the minimum directly
over partial matchings, including essential bars.

### Binary32 ordering obstruction

Take $(0,0),(-19048,-26663)/32768,(32495,4221)/32768$ with vertex
births $0,1/4,1/2$. Edge times are **squared** lengths. All coordinate
differences are exactly representable. Rounding is nearest, ties to even.

| Evaluation | Edge 02 | Edge 01 | First H₀ death in simplex order |
|---|---|---|---|
| Exact | $1+42/2^{30}$ | $1+49/2^{30}$ | vertex 2 |
| Round only the result | 1 | 1 | vertex 1 by lexicographic tie break |
| Round each square and the sum | $1+2^{-23}$ | 1 | vertex 1 |

Final rounding is monotone and can create a tie. The tied deaths have
the same filtration time. Separate square roundings give pre-final sums
$1+72/2^{30}$ and $1+64/2^{30}$, producing a strict reversal. Each
ordered filtration obeys the Elder Rule. Using rounded times to answer
the exact pairing question gives the wrong first death.

## Certificate format and independent checks

The generator (`generate.py`, `complexes.py`, `filtrations.py`) and
verifier (`verify.py`, `algebra.py`, `topology.py`, `comparison_check.py`,
`mutations.py`) share no project modules. Indices start at zero. Rational
strings are reduced, and `null` denotes an essential interval endpoint.

| File in `data/` | Contents |
|---|---|
| `inputs.jsonl` | Facets, topology witnesses, metrics or heights, and ordered simplices |
| `chains.jsonl` | One record per threshold with dense row-major boundaries in filtration order within each dimension, Smith proofs, Betti vectors, χ and torsion witnesses |
| `persistence.jsonl` | Sparse columns of `R` and `V` as row–coefficient pairs, birth–death indices and nonempty intervals |
| `comparisons.jsonl` | Interleaving counts, matching permutations, strict Hall deficits and rounding witnesses |

Smith operations `[axis,i,j,q]` act on rows (`r`) or columns (`c`).
Zero swaps the two vectors. A nonzero multiplier adds $q$ times vector
$j$ to vector $i$. The operation `["neg",i]` reverses row $i$.

The C11 verifier rebuilds incidences from the simplex orders. It packs
each F₂ column in 64-bit words and checks every reduced bit and pivot
against the verified Python export. Scalar, AVX2 and AVX-512F kernels
also check every signed 64-bit boundary product entry. Each entry is a
sum of three terms of magnitude at most one. Runtime CPU checks select
all usable implementations. The scalar path always runs.

Fault tests alter facets, orientation and quotient witnesses, incidence
signs, Smith data, torsion chains, reduction factors, pairs, matchings,
rounding claims and native kernel behavior. One mutation preserves the
entire Betti curve while exchanging two deaths.

The benchmark reports seven-round CPU-time medians for repeated XOR of
two hot 256-word columns, reduction of a 4,096-simplex filtration and
verification of its 126,815 integer product entries. Reduction includes
the matrix copy and excludes incidence construction. Explicit vector
intrinsics remain enabled while automatic loop vectorization is disabled.
Timings depend on the machine.

Licensed under [Apache-2.0](LICENSE).
