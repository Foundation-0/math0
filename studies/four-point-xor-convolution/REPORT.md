# Arithmetic, timing and spherical code bounds

## One four-point tile

The division-free circuit saves one multiplication and one addition relative to nested Gauss. On the measured CPU its median time was 2.715 ns for 32-bit integers and 2.144 ns for double precision. Nested Gauss had the lowest double-precision median. The timing ranges overlap.

| Formula | Products | Adds or subtracts | Divisions by four | Integer ns | Double ns |
|---|---:|---:|---:|---:|---:|
| Direct | 16 | 12 | 0 | 3.487 | 2.180 |
| Nested Gauss | 9 | 20 | 0 | 2.782 | 2.096 |
| Strassen on pairs | 12 | 36 | 0 | 3.523 | 3.103 |
| Spectral Walsh | 4 | 24 | 4 | 6.920 | 2.466 |
| Integer lift | 8 | 19 | 0 | 2.715 | 2.144 |

The two pair formulas use split-complex arithmetic with the square of the second basis element equal to one. A pair product costs three scalar products and four additions. In the symmetric two-by-two embedding, Strassen's third and fourth products coincide. Only four distinct pair products feed the requested first row.

The [benchmark](src/bench.cpp) compiled with `g++ -O3 -std=c++20 -ffp-contract=off`. One pinned CPU thread ran 1,024 tiles 2,048 times per round. After one warm-up, each of eleven rounds rotated the method order. [Raw timings](logs/bench.log) give medians, extrema and throughput in millions of tiles per second.

Integer inputs ranged from −127 to 127. The same values were exactly representable in double precision. All 4,096 output coordinates per method and type matched direct evaluation. Operation counts are exact source counts. The timings measure this batch layout and make no prediction about other processors or arbitrary floating-point inputs.

## Packing

For unit vectors, impose maximum pairwise inner product 1/2, or minimum squared distance one. The Delsarte linear programme gives the following size bounds. The balanced column uses a different constraint, namely sign vectors with half their entries positive and minimum Hamming distance half the dimension.

| Dimension | Rational spherical bound | Integer upper bound | Balanced maximum |
|---|---:|---:|---:|
| 4 | 127787/4995 | 25 | 6 |
| 8 | 240 | 240 | 14 |
| 16 | 20784452021811/2499987500 | 8,313 | 30 |
| 24 | 196560 | 196,560 | 46 |

Expand a polynomial in normalised Gegenbauer polynomials with nonnegative coefficients and positive constant coefficient $c_0$. The sum of its values on all ordered pairs is at least $c_0 M^2$ by positive definiteness. Nonpositivity on the off-diagonal interval gives an upper bound of $M f(1)$ on the same sum. Dividing gives the quoted size bound.

[Musin's survey](https://arxiv.org/pdf/0901.1129) gives the classical polynomials in dimensions 8 and 24 and the rounded coefficients for dimension 4. Lowering the latter constant to 999/1000 allows an exact interval sign check. The resulting integer bound is one above the exact four-dimensional kissing number of 24, proved by [Musin](https://annals.math.princeton.edu/2008/168-1/p01).

In dimension 16 the [rational simplex solver](src/fit16.py) took 100 pivots on a refined grid. After rounding and decreasing the constant term, the [certificate checker](src/duals.py) bounded every Bernstein coefficient above by zero on 35 intervals covering the entire domain. The grid alone would leave gaps. The size bound in dimension 16 need not be sharp.

For balanced vectors the ambient subspace has dimension $d-1$. In that subspace $t(t+1)$ has normalised polynomial coefficients $1/(d-1),1,(d-2)/(d-1)$ and is nonpositive for $-1$ through zero. Its bound is $2(d-1)$. The checker verifies orthogonality in the constant-weight distance distribution and supplies matching signed Hadamard rows with their negatives.

## Worst-case quantisation

For a finite set of unit directions $C$, measure the maximum over unit inputs of the squared distance to the nearest direction. If the least possible best inner product is $r$, this distortion is $2-2r$. A packing bound limits pairwise separation. It does not determine the covering distortion.

The entries below are lower bounds rounded down to six decimal places. The last column applies to any code of at most $16^d$ directions. The first four columns assume all nonzero words over the indicated coordinate alphabet are normalised and available. The [exact fractions](certificates/duals.json) also include the corresponding rate bounds for each alphabet.

| Dimension | Binary signs | Ternary | Odd levels ±1 to ±15 | Signed four-bit integers | Any four bits per coordinate |
|---|---:|---:|---:|---:|---:|
| 4 | 1.000000 | 0.275086 | 0.013201 | 0.014691 | 0.001728 |
| 8 | 1.292893 | 0.376480 | 0.030403 | 0.032557 | 0.003069 |
| 16 | 1.500000 | 0.461908 | 0.063508 | 0.063508 | 0.003665 |
| 24 | 1.591751 | 0.506036 | 0.094998 | 0.089524 | 0.003816 |
| 64 | 1.750000 | 0.598818 | 0.232233 | 0.177124 | 0.003937 |

**Binary and ternary.** The best sign correlation equals the input's absolute sum divided by the square root of the dimension. An axis minimises it. For ternary words, sort the absolute input entries in descending order. The best correlation is the largest prefix sum divided by the square root of its prefix length.

Let $v_i=\sqrt{i}-\sqrt{i-1}$ for one-based indices. If every prefix correlation is at most $r$, each prefix sum is at most the corresponding prefix of $rv$. Summing these bounds against successive differences of the sorted input gives $1\le r$ times its dot product with $v$. Cauchy–Schwarz gives $r\ge 1/\lVert v\rVert$. The normalised vector $v$ attains equality.

**Odd levels.** Take the sixteen levels from −15 to 15 in steps of two. Scale the unit input until its largest absolute coordinate is 15, then round each coordinate without bias to its adjacent levels. The largest coordinate is exact and each other coordinate adds at most one to the expected squared norm. The mean dot product with the input is the scale.

Bounding each dot product by the best correlation times the rounded norm, then taking expectations, gives $r^2\ge 225/(224+d)$. An axis gives equality. The Lean proof checks the axis obstruction by cross multiplication, including the dimension-16 consequence that squared distortion exceeds 31/500.

**Integer grid.** Use the positive input proportional to $(1,\delta,…,\delta)$ with $14\delta +(d-1)\delta^2=1$. Negative word entries can be zeroed when maximising positive correlation. For a remaining word with leading entry $a\le 7$, tail sum $S$ and squared tail norm $Q$, integrality gives $S\le Q$ and Cauchy–Schwarz gives $S^2\le (d-1)Q$.

Consequently $(a+\delta S)^2\le a^2+Q$. After normalisation the squared best correlation at this input is at most $(1+7/\sqrt{49+d-1})/2$. The bound holds for both the symmetric grid from −7 to 7 and the two's complement alphabet from −8 to 7. The upper distortion estimate uses unbiased rounding to the symmetric unit grid, with variance at most one quarter per rounded coordinate.

**Rate bound.** For positive threshold $t$, the fraction of the sphere in a cap is at most $c(1-t^2)^{(d-1)/2}/((d-1)t)$, where $c$ is the ratio of the areas of the unit spheres in dimensions $d-1$ and $d$. Integrate the coordinate density using $u/t\ge 1$ on the cap. If the sum of the cap areas is below one, some input has squared error above $2-2t$.

The checker uses the alternating arctangent series in Machin's formula to bound the area ratio, then tests the squared inequality with fractions. This yields an information-theoretic floor. Equality with the unknown best covering at that rate is not assumed.

## Lattice comparisons and block rotations

| Normalised minimal vectors | Directions | Squared worst correlation | Squared distortion |
|---|---:|---:|---:|
| D4 | 24 | 1/2 | 2 − √2 |
| E8 | 240 | 1/2 | 2 − √2 |
| Leech | 196,560 | 3/8 | 2 − √(3/2) |

For D4 and E8 the checker intersects the polar constraints with an ordered chamber under permutations and even sign changes. The two largest coordinates sum to at most one. In E8 the total is also at most two. Exact vertex enumeration gives maximum squared norm one. Dividing by the root length gives the unit-shell correlation.

For the Leech shell the [contact polytope classification](https://doi.org/10.1007/s00454-010-9266-z) supplies the external maximum squared norm 8/3 in the polar scaled to inner products at most two. The shortest vectors have length two. Normalising gives squared correlation 3/8. These comparisons use the minimal shells at their own cardinalities.

A fixed normalised signed Hadamard transform preserves all distances and maps the entire sphere onto itself. Its worst-case distortion therefore stays unchanged. The odd-level example gives 0.063508… for a full block of 16 and 0.232233… for a full block of 64. A four-trit lookup table instead evaluates 81 linear forms. The specific reconstruction levels and scaling of the deployed codec remain unverified.

For the Sylvester transforms, composing ordinary butterflies with one full four-trit table per four lanes costs 208 additions at length 16 and 960 at length 64. These counts exclude normalisation and use free signs. The small-circuit lower bound does not establish optimality for the two larger transforms.
