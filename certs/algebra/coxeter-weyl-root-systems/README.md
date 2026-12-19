# Crystallographic root system certificates

This repository verifies 17 finite root systems, their Weyl groups and three
obstructions to finite crystallographic type. The inputs contain 708 roots.
The verifier checks all 85,992 ordered pairs, including both orientations,
equal roots and opposites.

## Reproduce the checks

Run `make check` on Linux with Python 3.10 or later, Make, `sha256sum` and a
C11 compiler with address and undefined-behavior sanitizers. The build uses
one thread. The Python programs use the standard library. Verification runs
offline.

| Command | Work performed |
| --- | --- |
| `make python` | Verify hashes, regenerate in memory, check the mathematics and reject corruptions under `-I -B`, `-I -O -B` and `-I -B -W error` |
| `make native` | Build optimized C, test every supported engine and compare its E₈ witnesses with Python |
| `make sanitize` | Repeat native checks and comparison with ASan and UBSan |
| `make bench` | Measure the E₈ pair and orbit kernels separately |
| `make generate` | Rewrite the four JSONL tables and the root-level SHA256SUMS manifest |
| `make clean` | Remove the two executables |

`make check` runs the first four targets. The checked files stay unchanged.
The generator, Python verifier and native engine share no implementation code.
The native engine builds its own inputs.

## Finite certificates

| Type | Roots | det A | h | ℓ(w₀) | Fundamental degrees | Group order |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| A₁ | 2 | 2 | 2 | 1 | 2 | 2 |
| A₂ | 6 | 3 | 3 | 3 | 2, 3 | 6 |
| A₃ | 12 | 4 | 4 | 6 | 2, 3, 4 | 24 |
| A₄ | 20 | 5 | 5 | 10 | 2, 3, 4, 5 | 120 |
| A₅ | 30 | 6 | 6 | 15 | 2, 3, 4, 5, 6 | 720 |
| B₂, C₂ | 8 | 2 | 4 | 4 | 2, 4 | 8 |
| B₃, C₃ | 18 | 2 | 6 | 9 | 2, 4, 6 | 48 |
| B₄, C₄ | 32 | 2 | 8 | 16 | 2, 4, 6, 8 | 384 |
| D₄ | 24 | 4 | 6 | 12 | 2, 4, 4, 6 | 192 |
| G₂ | 12 | 1 | 6 | 6 | 2, 6 | 12 |
| F₄ | 48 | 1 | 12 | 24 | 2, 6, 8, 12 | 1,152 |
| E₆ | 72 | 3 | 12 | 36 | 2, 5, 6, 8, 9, 12 | 51,840 |
| E₇ | 126 | 2 | 18 | 63 | 2, 6, 8, 10, 12, 14, 18 | 2,903,040 |
| E₈ | 240 | 1 | 30 | 120 | 2, 8, 12, 14, 18, 20, 24, 30 | 696,729,600 |

### Roots and Cartan matrices

[systems.jsonl](data/systems.jsonl) stores each root and simple root as twice
its Euclidean vector. The following descriptions use the original scale.

* Aₙ uses all differences of distinct coordinate vectors in dimension n+1.
  D₄ uses all signed sums of two distinct coordinate vectors. Bₙ and Cₙ
  extend the corresponding signed pairs by the axial roots ±eᵢ and ±2eᵢ,
  respectively.
* G₂ uses permutations of (1,−1,0) and ±(−2,1,1). Its six short and six long
  roots have squared lengths 2 and 6. F₄ adds the eight unit axial roots
  and all 16 half-sign vectors to D₄, giving 24 roots of each length.
* E₈ consists of 112 signed pairs in dimension eight and 128 half-sign
  vectors with an even number of minus signs. Every squared norm is 2.
  Intersecting with x₇ = −x₈ gives E₇. Also imposing x₆ = x₇ gives E₆.

The verifier reconstructs the set as the union of the simple root orbits.
Each root has integral simple coordinates, all nonnegative or all nonpositive.
The ambient space for the axioms is their real span. All six permutations of
the D₄ outer nodes preserve the set in simple coordinates.

The coroot goes in the column, so Aᵢⱼ = 2(αᵢ·αⱼ)/(αⱼ·αⱼ).
The code checks the numbered diagram, diagonal, signs and symmetric zero pattern.
Right multiplication by the diagonal of squared lengths gives twice the Gram
matrix. Positive leading principal minors prove positive definiteness.
Bareiss elimination in [generate.py](generate.py) and rational Gaussian
elimination in [verify.py](verify.py) agree on every determinant, including
the singular affine case. The unscaled E₈ Gram matrix equals its integral
Cartan matrix. Even diagonal entries and determinant one certify an even
unimodular lattice.

### Weyl groups

Products act on columns, with the rightmost reflection acting first.
The `coxeter` columns give the images of the simple roots under c = s₁⋯sᵣ.
The verifier reconstructs them from root permutations. It multiplies integer
matrices through every exponent from 1 to h. Only the last power is the
identity. Every root also has first return h, and there are r × h roots.

The one-based `longest` word sends the full positive set to the negative
set. It sends the simple roots to the negatives of the simple roots in
some order.
Each simple reflection changes the sign of exactly one positive root.
Inverting every positive root requires at least half the root count in
letters. The word attains this bound. The length polynomial also has a
unique top term at this length.

The generator adds simple roots in height layers. Transposing the height
partition gives the exponents, and adding one gives the degrees
([Abe et al., Corollary 1.2](https://arxiv.org/pdf/1304.8033#page=2)).
The verifier computes the entire length polynomial independently.

1. For every leading subdiagram of rank m, start at the last fundamental
   weight. Its simple coroot pairings form the last unit vector. Reflection
   i sends y to y − yᵢ Aᵢ, using row i of the submatrix.
2. The stabilizer is generated by the first m−1 reflections. Indeed, for
   a nonidentity stabilizer element w, a left descent i makes w⁻¹αᵢ negative.
   Pairing with the fixed dominant weight forces its pairing with αᵢ to
   vanish. Remove that reflection and induct on length.
3. Breadth-first distances in this orbit give minimum coset lengths.
   Parabolic length additivity makes the product of these histograms the
   group length polynomial. For E₈ the orbit sizes in descending rank are
   240, 56, 27, 16, 10, 3, 2, 2.
4. Check every coefficient against ∏ᵢ(1 + q + ⋯ + q^(dᵢ−1)) and evaluate at
   q = 1 for the group order. See [Reiner, Theorem 1.1 and §2.1](https://www-users.cse.umn.edu/~reiner/Papers/SteinbergNotes.pdf).
   These factors determine the degree multiset uniquely. A primitive root
   of unity of the largest degree detects that degree and its multiplicity,
   then division and induction recover the rest.

For orders through 1,152 the verifier also traverses the entire Cayley
graph of root permutations. All 14 distance histograms agree, covering
3,108 group elements. The three larger E groups use the parabolic calculation.

## Obstructions

### Angles

For any ordered pair put p = 2(α·β)/(α·α) and q = 2(α·β)/(β·β).
The verifier requires both divisions to be exact and looks up β − pα.
It checks that every root has its opposite and that equality in
Cauchy–Schwarz occurs precisely for β = ±α. Otherwise

$$
0 \le pq = \frac{4(\alpha\cdot\beta)^2}{(\alpha\cdot\alpha)(\beta\cdot\beta)}
= 4\cos^2\theta < 4.
$$

Integrality leaves four classes. [angles.jsonl](data/angles.jsonl) gives
the counts by system, excluding the 1,416 proportional ordered pairs.

| pq | Angles | Ordered pairs |
| ---: | --- | ---: |
| 0 | 90° | 42,488 |
| 1 | 60°, 120° | 40,824 |
| 2 | 45°, 135° | 1,216 |
| 3 | 30°, 150° | 48 |

For a nonzero product, the smaller absolute pairing is one. The larger
squared length divided by the smaller is therefore pq. Orthogonality
alone imposes no length ratio. The verifier separately checks ratios
1, 2 or 3 across every listed irreducible system.

### E₉ and E₁₀

[extensions.jsonl](data/extensions.jsonl) numbers the E₉ chain 0 through 7,
with node 8 attached to 5. The verifier adjoins the negative highest root
to the E₈ simple roots in order 8, 7, 6, 5, 4, 3, 1, 2. This gives precisely
the affine matrix and the primitive null vector m = (1,2,3,4,5,6,4,2,3).
The marks sum to 30. The E₈ restriction is positive definite, so the
determinant is zero and the inertia is (8 positive, 0 negative, 1 zero).

E₁₀ attaches node 9 to 0. Its determinant is −1. The integral vector
(2m,1) has quadratic value −2. Deleting node 9 gives E₉ and every other
single deletion is positive definite. This proves hyperbolicity and
signature (9,1). Every further extension along this chain retains the
singular E₉ principal submatrix, precluding finite type.

### Fivefold symmetry

Let z = exp(2πi/5) and t = z + z⁻¹. Dividing the fifth cyclotomic equation
by z² gives t² + t − 1 = 0. Since t > 0, t = (√5 − 1)/2. The verifier works
in the integral basis (1,t), with t² = 1 − t. Thus

$$
4\cos^2(\pi/5) = 2+t = (3+\sqrt5)/2, \qquad
4\cos^2(2\pi/5) = t^2 = (3-\sqrt5)/2.
$$

Both values are irrational. This excludes I₂(5) and the corresponding
rank-two subsystem of H₃. Two mirrors at 36° give a rotation R through
72°. The verifier checks first return five using R² = tR − I. Its trace
is t in the plane and t + 1 with a fixed axis. A preserved full lattice
would give an integral matrix in a lattice basis, hence an integral trace.
The obstruction concerns discrete lattices in these dimensions.
The invariant module ℤ[z] has rank four and is nondiscrete in the plane.

[fivefold.jsonl](data/fivefold.jsonl) represents a + bt by [a,b]. It lists
the two angle products in the order above and the traces of R through R⁵.
The generator reduces powers of z modulo five. The checker independently
recurs on the coefficients of I and R.

## Native checks

The C11 executable detects CPU support at runtime and tests the scalar
implementation plus every available AVX2 and AVX-512F implementation.
It dispatches the exported result to the widest supported path.
The optimized build disables automatic loop vectorization. Explicit SIMD
uses four or eight signed 64-bit lanes. Bounded signed 32-bit operands
multiply to 64-bit products. The 512-bit path requires only AVX-512F.

* [finite.c](native/finite.c) starts from Dynkin edges and grows roots
  and coroots together. It checks all ordered Cartan products and first
  returns under c for every finite type. The verifier compares the entire
  product array and all intermediate orbit coordinates byte for byte.
* [engines.c](native/engines.c) reconstructs E₈ reflections in doubled
  Euclidean coordinates. For x = 2α and y = 2β, d = x·y = 4(α·β).
  The raw dots −8, −4, 0, 4, 8 have counts 1, 56, 126, 56, 1 for each
  fixed x. Thus d/2 takes values −4, −2, 0, 2, 4. The reflected vector
  is y − (d/4)x.
* The kernel encodes coordinates as signed base-13 digits. Each candidate
  reflected digit lies in [−6,6], so the encoding is injective. Lookup
  checks the full key. A separate coordinate replay verifies all 57,600
  images, c¹⁵ = −I and c³⁰ = I. Python compares the entire native output
  with its own enumeration.

`build/verify --dump` emits 240 lexicographically ordered doubled roots,
then 57,600 triples of raw dot, Cartan product and reflected root index
with α outermost. The last 7,200 lines are indices of cᵏβ, ordered by
k = 1 through 30 and then β. Indices start at zero.

[mutate.py](mutate.py) tests malformed data, corrupted witnesses and
mathematical counterexamples. Each case must reach its intended rejection.
Native injections change coordinates, lookup slots, simple roots, pair
products, periods and individual output bits. Each supported engine must
reject all eleven faults.

Benchmarks report median CPU microseconds per complete E₈ batch over nine
samples of 32 repetitions. Pair timing includes the product test and
reflection lookup. Orbit timing includes every simple reflection and all
30 return checks per root. Setup, mutations, independent replay and output
formatting are outside the timed region. Speedups use the scalar median
on the same run.

## License

[Apache-2.0](LICENSE)
