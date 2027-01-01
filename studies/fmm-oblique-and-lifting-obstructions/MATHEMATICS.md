# Which changes preserve a matrix product?

A formula can use fewer sums without changing any product. It can also change all three factors and still compute the same matrix. The distinction matters when asking whether a binary formula works over the integers.

## Common coordinates

Let A have size m×k and B have size k×n. Write x and y for their lists of independent entries. The three factors in term t are vectors uₜ, vₜ and wₜ. The term contributes (uₜ·x)(vₜ·y)wₜ to the output. All vectors use row order. In a symmetric input we keep the upper triangle, and in a skew input we omit the diagonal and negate the lower triangle.

For each pair of input coordinates i and j, let Tᵢⱼ be the ordinary product of the two corresponding basis matrices. With a positive integer divisor D the identity to check is

$$
\sum_t u_{ti}v_{tj}w_t = D T_{ij}.
$$

A dyadic identity allows division by powers of two. A binary identity uses D = 1 and compares the entries modulo two. Since multiplication is bilinear, these tests cover every input. The order of the two factors never changes.

The [conversion](src/strip.py) first expands each named sum to its vector of coefficients. It then transposes the catalogue's output coordinates. Comparing those vectors and the three gate counts found four exact overlaps among the starting circuits at 2×4×4, 3×3×3, 3×4×4 and 4×4×4 over the integers.

In a factor file the first line gives m, k, n, input type, modulus, number of products and D. Type 0 means general, 1 symmetric and 2 skew symmetric. Modulus 0 means ordinary arithmetic. Each following line concatenates one triple of vectors. In a circuit file the header adds an input scale before D. All ten new schedules have scale one.

Each of the three stages starts with a gate count. A gate row gives two signed wire numbers and a divisor, which is one throughout the new schedules. Numbering starts at one and each gate appends its result. The last row selects the wires to return. The third stage starts with the pairwise products from the first two stages. Its outputs are divided by D.

## What the search changed

For a shared factor a, the flip identity is

$$
a\otimes b\otimes c + a\otimes e\otimes f
= a\otimes (b+e)\otimes c + a\otimes e\otimes(f-c).
$$

The two cross terms cancel. Signed versions allow opposite first factors. A zero factor removes a term. With no repeated factor up to sign, this move alone cannot leave the starting point. The five binary formulas tested for general 4×4 multiplication each have 47 products. The [walk](results/walk.txt) attempted basis changes on the four starting maps without finding a common factor.

An elementary change of basis adds a multiple of one row to another and applies the inverse change on the paired dimension. For structured inputs the substitutions are A′ = SASᵀ and B′ = S⁻ᵀBS⁻¹. The original output is S⁻¹(A′B′)S. Both symmetry types survive. Moving a common factor of two between vectors of one term also preserves its contribution.

The 24 walks proposed 44,761 flips, 82,903 basis changes and 16,336 transfers of a factor of two. A fixed random seed of 241 gives 6,000 proposals per input. The search rejected increases above the starting coefficient height. It scored the rest by required forms, remaining forms after sharing and coefficient magnitudes. It retained up to twenty distinct scores for circuit synthesis.

A requested vector already available as the sum or difference of two wires needs one gate. If no such vector remains, the search tries an intermediate sum that makes several requests possible. It then drops or replaces intermediate sums. Short numerical keys guide this step. Each retained circuit must reproduce every original vector by full expansion.

Reversing the edges of a linear circuit computes the transpose when each wire sums the contributions of its outgoing edges. A circuit with a inputs, b outputs and g binary gates has 2g+b edges including the returns. With no unused wires, reversal needs (2g+b)−(a+g) = g+b−a additions. This lets the search work from either end of the output stage.

The [second pass](results/alternating.txt) used seed 331 and alternated directions twelve times. Two schedules received [eighty further passes](results/polish.txt). The [larger rectangles](results/rectangular.txt) started from the catalogue schedules, used seed 8709 and tried 2,400 replacements per stage. Neither winning rectangle changed a single coefficient.

## Oblique deletion and coefficient size

A projection discards a direction while retaining a left inverse on the smaller space. Choose vectors α, β with αᵀβ nonzero and an index h with αₕ = 1. Insert a row at h so that αᵀE = 0, leaving all other rows of E equal to the identity. If R drops row h, then

$$
P=R(I-\beta\alpha^T/(\alpha^T\beta)),\qquad PE=I,\qquad P\beta=0.
$$

For a row deletion, substitute EA and project the output with P. For an inner deletion use AP and EB. For a column deletion use BP and multiply the output by E. These constructions use PE = I. An oblique choice can kill terms that no coordinate deletion removes at that step.

The [projection search](results/oblique_search.txt) limited the dot product to ±1. It merged terms whose other two factors agreed after removing common integer factors. One coordinate run retained 109 terms. The best of nine runs allowing oblique directions retained 24, with 21 noncoordinate deletions. Subsequent flips and basis changes gave 20 products at divisor eight.

For the 702-product formula take S diagonal with entries (1,8,8,8,1,8,1,16,8,1,8). Use BS⁻¹ as input and multiply the result on the right by S. For each term let g be the greatest common divisor of the entries of 16VS⁻¹. Replace V by 16VS⁻¹/g and W by gWS/16. The input factors then have the same normalisation as in the source.

The resulting maximum denominator and maximum absolute numerator both equal 16. The count of nonintegral terms increases from 465 to 466. At term 40, coordinates (2,28,7) give −1/16 with indices starting at zero. Any rescaling that preserves this term also preserves that coefficient.

If a reduced fraction has odd numerator n and even denominator d, representing it as x/y with y odd requires dx = ny. The left side is even and the right side odd, already a contradiction modulo four. The [58 witnesses](results/oblique_witnesses.csv) apply this argument once per source file. It also rules out clearing individual terms by changing their factor scales.

The formal proof checks the parity argument for the 58 listed fractions. The [extraction test](tests/oblique_witnesses.py) ties each one to a term, three indices and a file hash. Offline replay checks the fraction arithmetic and the bundled source. Replay against the pinned archive extracts all 58 again.

The sum of the terms can still be integral because different terms cancel. Clearing a common even denominator and reducing the entire identity modulo two gives zero on the target side. This does not produce the binary matrix product needed for a lifting test.

## Lifting a binary formula

Let F be the sum of the outer products at the binary factors, read as zeros and ones in the integers. Let J be the matrix of first derivatives of F with respect to every entry of every factor. A lift changes each entry by twice an arbitrary integer. In the expansion modulo four all terms with two or more changes vanish.

$$
 F(X+2H)\equiv F(X)+2JH\pmod 4,
 \qquad JH=(T-F(X))/2\pmod 2.
$$

A set of equations is a certificate if its rows of J sum to zero modulo two while the right sides sum to one. Elimination tried up to 45 pivot orders and combined dependencies to shorten the certificates. The last two columns below give ordinary integer sums over the selected rows before any changes.

| Factors | Rank of J | With right side | Rows | Sum of F | Sum of T |
|---|---:|---:|---:|---:|---:|
| Released 4×4 | 2,117 | 2,118 | 118 | 66 | 8 |
| Earlier basis change | 2,117 | 2,118 | 140 | 150 | 8 |
| C3 | 2,117 | 2,118 | 102 | 178 | 8 |
| Endpoint after 143 steps | 2,117 | 2,118 | 118 | 66 | 8 |
| New 172-operation square | 2,117 | 2,118 | 156 | 134 | 8 |
| Original 60-product rectangle | 3,163 | 3,164 | 180 | 386 | 12 |
| New 206-operation rectangle | 3,158 | 3,159 | 146 | 102 | 8 |

Every selected sum of F is two modulo four. Every selected sum of T is zero modulo four. Even changes to the factors leave that discrepancy intact. Thus matching just the selected equations fails for every integer multiple of T. Adding any extra tensor whose selected entries sum to zero modulo four also fails for the original target.

The released square needs 118 rows here, compared with 305 in an earlier certificate. These rows omit output positions 0, 1, 2, 4, 8 and 12. An arbitrary extra tensor supported on those positions cannot help. The earlier calculation separately excluded one arbitrary slice in any of the three modes by testing all 65,536 directions per mode. This package does not repeat that enumeration.

For the [remaining tests](results/lift.tsv), one search kept zero entries fixed and another allowed them to change. A successful correction at modulus q doubles the precision by adding q times a binary vector. The search tested centred representatives through at most modulus 64. It recovered twelve signed integer controls, including repeated reductions of three known integer maps.

For a candidate with coefficient bound M and r terms, each residual has absolute value at most k+rM³. The search checked odd primes in addition to the power of two until the product of coprime moduli exceeded this bound. Only the zero residual is then possible. Independent integer expansion checked each recovered lift.

Both symmetric binary maps admit corrections modulo four. The selected branches stalled at the next precision. This leaves their liftability open. The failure of a fixed 47-product lift places no lower bound on the rank of a different integer decomposition.

## What the proofs certify

The small identities evaluate the actual gates on all input basis pairs. For the larger rectangles the proof uses signed coefficients packed in base 512. The absolute difference between a computed and expected digit is at most r+1, less than the base. The least nonzero difference cannot disappear by carrying.

The same argument at 9×11×11 uses base 2²⁵. The bound 702·4·32·256 + 16 is strictly smaller. The formal proof unpacks the equality to all 1,185,921 coefficients. The count of operations comes from the schedules. The proof establishes correctness of the tensors without asserting minimality.

The independent checker changes each factor coordinate by one, including zeros, and negates each nonzero integer coefficient. For each change it tests a residual where both complementary factors are nonzero. It also recomputes whole tensors after sample corruptions and after each of 4,784 operand or return edits. In binary arithmetic the sign is immaterial, so the reader rejects negative wire numbers separately.
