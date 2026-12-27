# Scope of the two addition bounds

The rank is the smallest number of products of a linear form in A with a linear form in B. Each schedule uses 15 such products. [Reed, Theorem 1.3 and Corollary 1.7](https://zenodo.org/records/25469924) give rank 15 over the binary field and the integers. The formal proof here establishes the upper bounds and their costs. It does not repeat Reed's lower bound.

The circuit has three linear stages. The first two read A and B separately. The last stage reads the products. Each gate adds or subtracts two earlier values. Reusing a wire is free. All basis conversions count. The schedules need no scalar multipliers, divisions or separate negations. The lower bounds allow free sign changes.

## Published comparison

[Table 3, row ss](https://arxiv.org/abs/2511.10786) reports the ranks. The [released integer formula](data/kgp.txt) supplies the coefficients. Its license is in [data](data/LICENSE.txt). Remark 1.8 of Reed's preprint identifies that same file. The two works therefore supply one set of rank 15 factors for this comparison.

The [48 gate bound](WHY_PEEL.md) applies to those fixed factors. The addition savings are measured after accounting for shared sums in all three stages. The general matrix tables in the [source audit](sources.json) concern two unrestricted inputs. For instance, the 55 sums for general 3 × 3 multiplication use 23 products. They do not give a baseline at 15.

## The finite family

Work over the binary field first. Number the six entries of a symmetric matrix in upper triangle order. A six bit mask encodes a linear form, with its least significant bit on entry 11. For each of the 63 nonzero masks x, evaluate x on vvᵀ for the seven nonzero binary vectors v of length three. Keep x if exactly two evaluations equal one. There are 21 choices.

Let L be the span of the nine coordinate matrices of AB. Each coordinate matrix gives the 36 coefficients of one bilinear output. Reduce each of the 441 outer products xyᵀ of retained forms modulo L by Gaussian elimination. This gives 441 different nonzero points. The program checks both properties.

A line is a triple of points p, q, p + q. Keep a line when its three left masks are distinct and its three right masks are distinct. There are 448 lines. Choose three lines whose combined nine left masks are distinct and whose nine right masks are distinct. Require the lines to span six dimensions in the quotient.

Take all dictionary points in this span. Choose any 15 of the corresponding outer products that are independent and whose span contains L. The chosen 15 need not contain all three generating lines. Membership depends on the containing space.

For example, the following triples use product numbers from the [displayed schedules](CIRCUITS.md). Each row generates a space containing 17 dictionary points.

| Schedule | First line | Second line | Third line |
| --- | --- | --- | --- |
| Integer reduced modulo two | 2, 3, 4 | 1, 9, 7 | 5, 11, 12 |
| Binary | 1, 2, 5 | 3, 14, 8 | 6, 9, 10 |

The published formula generates a space with 21 dictionary points. Its three lines can be taken as (4, 2, 5), (6, 8, 13) and (14, 10, 3) in the original order. The two new spaces differ from this one even before choosing which 15 products to keep.

## Enumeration

[The enumerator](search/family.cpp) visits every eligible unordered triple of lines. The first two lines span 16 vectors including zero. If the third line meets this span, it cannot add two dimensions. Otherwise its three points translate the first span into three new disjoint sets of 16 vectors each.

Intersect the 64 vectors with the dictionary, discard intersections smaller than 15 and remove duplicates. For each remaining set the program tries every subset of size 15. It solves for all nine output rows in the original 36 coordinates, which fixes their values uniquely whenever the 15 columns are independent.

| Points in the intersection | 15 | 16 | 17 | 18 | 19 | 21 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Distinct sets | 12,544 | 4,788 | 1,890 | 588 | 336 | 1 |

There are 22,736 valid binary decompositions with products sorted by their masks. The [sign search](search/lifts.py) rechecks the binary equations, excludes duplicate supports, and confirms membership of the two displayed solutions.

## Testing the gate budgets

The [gate search](search/bounds.cpp) starts from the coordinate vectors. For each map, every required sum that is already possible can be moved to the front of the remaining circuit. This preserves all subsequent options because a computed form stays available. Repeat until no requested sum can be built.

If targets remain, branch over every distinct new pair sum. This step accounts for one auxiliary wire. When only one auxiliary is left, it must make a target immediately available. Otherwise the schedule cannot finish. This gives an exhaustive decision for each budget. [Sidebottom, Sections 4 and 5](https://arxiv.org/abs/2610.27451) discusses this method and reversing the output map.

For the binary case the program tests a combined budget of 38 on the two input maps and the reversed output map. Six more gates restore the forward direction. Exactly 12 decompositions attain 44. None attain 43 or less.

For the integer case, restrict all factor coefficients to 0, 1 and −1. For each binary support, fix the first nonzero coefficient in both input factors of each term to +1. Flipping one input and the corresponding output factor preserves that term. This normalization therefore covers every possible choice of signs up to free negations.

If m signed contributions must sum to t at a coordinate, exactly (m − t)/2 must be negative. Taking the parity gives a linear equation on the sign bits. Eliminate those equations, enumerate every assignment of the free bits, and check the original sums over the integers. This leaves 1,064 normalized choices on 218 supports.

Count distinct signed input targets up to sign, omitting coordinate vectors. If they cannot all be built using only those targets, add one to the lower bound. For each support take the smallest combined input bound over its lifts. Test the remaining budget for 46 on the output side modulo two. Every support fails. Hence the integer minimum within this family is 47.

This finite computation makes no claim about other masks, spans, unrestricted integer coefficients or circuits that mix the two input stages. The enumeration and the lower bound arguments are separate from the formal proof of the three constructions.

## Reading the data

Each circuit file in the data directory starts with 15 rows of three words. The first two words encode the six input coefficients. The last encodes the nine output coefficients in row order. The characters 0, + and - mean zero, one and negative one.

Each stage starts with the number of gates. Number the input wires from one and append the result of each gate. A pair i, j adds wire i to wire j when j is positive. A negative j subtracts wire |j| from wire i. The final line of the stage selects the results in order. Pair the first two stages' selections by index to obtain the products.

## Reproduction

Run `./verify.sh` in this directory. It needs a C++17 compiler, Python 3.10 or newer and Lean 4.37.1 with the matching checker. It checks the manifest, runs three independent verifiers, recomputes the finite search, builds the proof and replays the module. The [proof source](lean/Symmetric.lean) imports only Init and prints the axiom dependencies of all 18 theorems.

The [forward verifier](checks/verify.cpp) contracts each tensor and expands wires in coordinates. The [packed verifier](checks/packed.py) uses 64 bit spacing between successive powers for integer monomials and one bit per binary input pair. An integer coefficient grows by at most a factor of two per sum, so 47 or 48 sums cannot bridge that spacing.

The [reverse verifier](checks/reverse.py) traces each selection back to its inputs, expands the bilinear polynomials and compares the file values with the formal definitions. It also tries all 4,096 binary pairs and 10,000 deterministic random integer pairs for each integer schedule. Both scripts repeat in isolated, optimized and strict warning modes.

Each verifier replaces every coefficient by each other allowed value. It changes one operand at a time through all earlier addresses, including either sign of the second operand over the integers. It also tries zero and the first unavailable address. The same address tests cover each selected output. All such changes must fail.

| Schedule | Coefficient edits | Gate edits | Selection edits |
| --- | ---: | ---: | ---: |
| Published | 630 | 2,670 | 948 |
| Integer | 630 | 2,605 | 933 |
| Binary | 315 | 1,620 | 894 |
