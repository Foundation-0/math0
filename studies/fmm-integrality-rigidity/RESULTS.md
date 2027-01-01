# Which terms must keep fractions?

A published 48-product formula for 4×4 matrices has exactly 32 terms that can be integral at once. Every rational change of basis leaves at least 16 fractional terms. The formula already attains this minimum. A search for a 48-product integer formula must therefore change the decomposition.

No rank record changed. The best bounds found for the square were 49 ternary, 49 integer, 48 rational and 47 binary. These computations concern particular decompositions. The minimum integer rank of the square remains open.

## A sharp obstruction for the square

Write a term as three matrices U, V and W around a cycle. A basis change sends them to P U Q⁻¹, Q V R⁻¹ and R W P⁻¹. Each term may also have three nonzero scalar multipliers whose product is one. A term is integral if all entries of its outer product are integers. For rational factors this is equivalent to being able to rescale its three factors to integers.

To see the equivalence, write each factor as a rational scalar times a primitive integer vector. Primitive means its entries have greatest common divisor one. The outer product of three primitive vectors is primitive. If the product of the scalars is integral, assign it to the first vector and leave the other two primitive.

In [the square input](schemes/q444.json) there are 64 entries of absolute value one half and eight of absolute value two. After making each vector primitive, the absolute scalar products are 1 on 32 terms and 1/4 on 16. Call those sets A and B. The second input represents the same orbit. [Explicit matrices and multipliers](results/equivalence.json) check this term by term.

For i in A and j in B, choose a and b independently from i and j. Let a' and b' denote their partners in that pair. Consider the trace

```text
tr(U_i V_a W_b U_j V_a' W_b').
```

Each factor of each term occurs once. The basis matrices cancel inside the trace and so do the multipliers. If both terms are integral, this trace is integral. For example, rows 0 and 11 with a = 0 and b = 11 give 1/2. Indices start at zero.

[The certificate](results/rigidity.jsonl) gives 256 such pairs with fractional trace. Each A term has eight neighbors in B. Each B term has sixteen neighbors in A. If k terms of B become integral, their 16k incidences touch at least 2k distinct terms in A. Those terms must become fractional. Hence at most 32 − k terms are integral. Equality at 32 requires precisely A.

### Which bases attain equality?

In each mode take the 32 cyclic products from A. For example the first mode uses U V W. These products are integral whenever the terms are integral, since their entries are sums of outer product entries. In each mode the certificate selects 16 words of length one or two in the products. Flattening the words into rows gives determinant of absolute value one.

Thus these words span every integer 4 by 4 matrix over the integers. At equality conjugation by P sends the entire integer matrix ring into itself, and likewise for Q and R. The lattice P⁻¹ Z⁴ is then stable under every matrix unit. The diagonal units split it into four coordinate subgroups. The other units force those subgroups to coincide.

A full rational lattice on a line is a rational multiple of the integers. Consequently P is a scalar times a unimodular integer matrix, and the same holds for Q and R. Conversely all such changes preserve integrality and the primitive scalar products. In particular all sixteen quarter denominators survive at equality.

This also gives a replacement bound. Any integral scheme can share at most 32 unchanged outer products with any transformed copy of this formula. Attaining that overlap requires keeping exactly A. The bound for integrality is sharp. Whether the remaining sum admits sixteen integral products is a separate problem.

## Other rational formulas

The [trace scan](results/invariants.jsonl) also checks single terms and products of two shorter traces in place of the six-factor trace. Every fractional single trace forces its term to be fractional. Every fractional pair requires at least one fractional endpoint. The [minimum covers](results/covers.jsonl) count how many terms are needed to meet all these constraints.

| Shape | Products | Forced singles | Remaining conflicting pairs | Lower bound on fractional terms |
|---|---:|---:|---:|---:|
| 2×4×5 | 32 | 0 | 228 | 20 |
| 3×3×6 | 40 | 40 | 0 | 40 |
| 3×4×7 | 63 | 12 | 348 | 30 |
| 4×4×4 | 48 | 0 | 320 | 16 |

The last row includes 64 additional pairs within B. The cover code either includes a selected vertex or includes all its neighbors, then solves the remaining graph. A minimum cover need not arise from any basis change.

## Why two integer formulas resist ternary conversion

For the rank-74 and rank-75 formulas, [integer elimination](results/algebra.txt) on the cyclic products and their pairwise products gives full rank and lattice index one in every mode. The matrix unit argument above therefore reduces any rational conversion to unimodular changes. All input factors are primitive. Unimodular maps preserve primitivity, so any further rescaling to ternary factors can only change signs.

Sparse integer basis changes simplified both formulas. The replay reproduces both inputs. For either enumeration, a list of linear forms with full column rank bounds the possible integer directions. Pick independent forms, assign all ternary values to them, invert exactly, discard noninteger directions and check all remaining forms. Keep one sign of each nonzero solution.

### 2×6×8 at 74 products

The first factors include rank-one matrices with column directions (1,0), (0,1) and (1,−1). A row (a,b) of P must therefore have a, b and a − b ternary. Up to sign it is (1,0), (0,1) or (1,1). There are three unordered choices of two independent rows.

[All three choices](results/columns.jsonl) give the same 13 possible columns of Q⁻¹ from the constraints on P U Q⁻¹. Of the 1,716 subsets of size six, 363 are unimodular. Permuting or negating columns only permutes or negates rows of Q V. For each basis we enumerate the integer vectors c for which every Q V c is ternary.

The spans of those c modulo two have dimensions 0, 1 and 2 in 148, 210 and 5 cases. Eight are required to form R⁻¹. This excludes the entire rational orbit, even before using the last factors.

### 2×7×7 at 75 products

There are 16 rank-one middle matrices. Write each as x yᵀ with primitive integer vectors. Both Q x and yᵀ R⁻¹ must be ternary for their nonzero integer outer product to be ternary. This leaves 1,093 possible rows h of Q and 271 possible columns c of R⁻¹, up to sign.

For each h, retain c only if h V c is ternary for every middle matrix. Those c must span seven dimensions modulo two. [Just five h survive](results/compat.json), too few to form Q. Thus the middle matrices alone exclude a unimodular conversion.

## Search and verification

The [main walk](results/walk.csv) covered all seven ternary gaps at or below 80 products in the comparison and nine other small formats. The [extra walks](results/extended.csv) used another rank-49 square and a projected rank-52 square. Across 144 islands and 68,800,000 steps, no island beat its starting rank.

The two rank-49 square inputs accounted for 28,800,000 steps, 5,149,372 accepted flips, 709,384 plus moves, 104,033 splits and 768,542 merges. The rank cap was one to three above the starting rank. The walk penalized denser flips and discouraged immediate reversals. Its archive sorted support sizes across modes to identify rotations and transposes. Different states can share this coarse key.

On the rational square, all 19,683 normalized diagonal choices with exponents −1, 0 and 1 in the nine free positions left at least 16 fractional terms. Signed permutations preserve entry magnitudes. The [basis log](results/basis.csv) also records 240,000 integer shear proposals per input. The score counts nonzeros and penalizes scaled entries outside the desired coefficient set.

For projections the code chose two directions x and y supported on at most two coordinates with dot product ±1. It restricted to the kernel of xᵀ and projected along y. The [21 scans](results/project.csv) tested 9,147 pairs, including 9,040 with different directions. Of 1,224 ternary outputs the best for the square kept 52 terms from 61. The log uses the axis order before sorting.

Separately, [all 58 oblique inputs](results/oblique.jsonl) have a nonintegral single trace. None can become ternary by rational basis change. Among 181,623 terms no two in one formula had proportional factors in two modes, so no direct merge applied. The scan tested the supplied coefficients. It did not reprove these large upstream identities or exhaust longer reduction sequences.

### First lift modulo four

Let D be the sum of binary terms represented by zeros and ones, T the target and J the derivative with respect to all factor entries. A lift with the same terms exists modulo four exactly when J d = (D − T)/2 modulo two. This is the common zero case of all minimum flattening ranks μ. The test does not compute positive minima or ensure an integer lift when it passes.

Five rank-47 square seeds, two rank-60 rectangles and 320 distinct rank-48 square variants failed. The variants came from a binary plus move followed by up to 14 flips. The [lift log](results/lift.jsonl) includes a dual vector annihilating every derivative column and pairing oddly with the half residual for every failure. A separate script checks these contractions directly. All three ternary controls passed.

The rejection applies to the fixed reductions and their factor orderings. The sample can overlap prior work. Other binary reductions remain possible.

### Evidence boundary

The independent verifier checked [35 stored schemes](results/verified.jsonl), 288 saved walk outputs, 28 basis or projection outputs and every generated binary variant. Some files repeat the same scheme. The verifier tests all Brent entries and 100 exact matrix pairs per input. Intermediate walk states were visited by exact identities and counted as search steps. They were not submitted as separate candidates.
