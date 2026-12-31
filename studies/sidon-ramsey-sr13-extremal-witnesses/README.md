# A 13-colour Sidon partition of 179 integers and candidate C4-free bounds

This study partitions the integers 1 to 179 into 13 Sidon sets, which raises the lower bound on the Sidon-Ramsey number SR(13) from the published 175 to 180. It also records arithmetic certificates for 13 candidate upper bounds on ex(n, C4), the maximum number of edges in a graph on n vertices with no 4-cycle. The Sidon partition is proved; the graph candidates are not established bounds because the counting proof connecting the local arithmetic inequalities to C4-free graphs is missing.

A Sidon set is a set of integers whose pairwise sums are all distinct, counting each element added to itself. SR(k) is the smallest N such that the integers 1 to N cannot be split into k Sidon sets. A partition of 1 to 179 into 13 such sets therefore proves SR(13) is at least 180.

## Certified Sidon result

| Quantity | Published | This study | Gain |
| --- | ---: | ---: | ---: |
| SR(13) lower bound | 175 | 180 | +5 |

The published values come from [SOURCES.md](SOURCES.md). Combining the new partition with the reported upper bound of 213 gives 180 <= SR(13) <= 213. Only the lower endpoint is certified here.

## Unproved C4-free candidate bounds

The following arithmetic candidate values are below the listed literature comparators, but are not established graph upper bounds or record improvements. The comparators were not independently checked in review.

| Quantity | Published comparator | Arithmetic candidate | Difference |
| --- | ---: | ---: | ---: |
| ex(46, C4) | 163 | 161 | -2 |
| ex(47, C4) | 168 | 166 | -2 |
| ex(48, C4) | 174 | 171 | -3 |
| ex(49, C4) | 180 | 176 | -4 |
| ex(50, C4) | 186 | 182 | -4 |
| ex(51, C4) | 191 | 188 | -3 |
| ex(52, C4) | 196 | 194 | -2 |
| ex(53, C4) | 201 | 200 | -1 |
| ex(60, C4) | 241 | 240 | -1 |
| ex(61, C4) | 248 | 244 | -4 |
| ex(62, C4) | 254 | 249 | -5 |
| ex(63, C4) | 260 | 255 | -5 |
| ex(64, C4) | 267 | 261 | -6 |

## The Sidon partition

[The witness](witness_sr13_179.txt) lists 13 classes covering each integer from 1 to 179 exactly once. The construction starts from a published 12-class partition of 1 to 167, shifts every class up by five, and repairs the boundary conflicts by moving nine interior points and opening a thirteenth class.

The [verifier](verify_sr13_c4.py) checks that all 1,324 within-class pair sums are distinct, that all within-class positive differences are distinct, and that the classes cover 1 to 179 with no gaps or repeats.

The verifier also runs two mutation experiments. Moving each of the 179 points forward by two colour classes is rejected in all 179 cases. Testing every possible single-point recolouring, 2,148 in total, rejects 2,147 and accepts exactly one.

The single accepted move takes the point 153 from class 10 to class 11 and gives a second valid partition. That alternative is reported rather than hidden, because rejecting it would be wrong.

## The C4-free arithmetic candidates

The candidate calculation evaluates 14 integer coefficient tuples from [the certificate file](witness_dual_certificates.txt), seven for threshold 8 and seven for threshold 9. For each tuple it checks the following integer inequality in the finite domain 0 <= a <= d < 64, with H defined in the verifier as 1 when d is at least the threshold and 0 otherwise:

u*a*(a-1) + r*(a*(d-a)+H*(d%2)) + t*(H*d-a) + p*H + q*(1-H) >= w*d.

The proposed counting reduction would need to justify why summing these local inequalities over the vertices of an arbitrary C4-free graph gives

m <= floor((u*h*(h-1) + r*h*(n-h) + p*h + q*(n-h)) / (2w)),

where h is intended to be the number of vertices at or above the degree threshold. This reduction, including the graph interpretation of a, d and H and the parity correction, is not proved in this study. The displayed inequality in m is conditional on that missing argument.

For each order the verifier evaluates the right-hand side at every possible h, takes the minimum across the seven tuples at that threshold, then the maximum over h, and checks the resulting arithmetic candidate against the table above. The 29,120 local inequality checks use integer arithmetic only. Passing them does not establish an extremal graph bound.

## Verification

With Python 3 and the pinned Lean 4.37.1 toolchain installed, run [the replay script](replay.sh) from a clean extraction. The [Python verifier](verify_sr13_c4.py) was executed under three interpreter modes: isolated with no bytecode writing, optimised, and with warnings as errors. All three runs produced byte-identical output. The [verification record](verification.txt) lists the outputs and their SHA-256 digests.

The [Lean formalisation](lean/SidonRamseySR13.lean) imports only `Init`. It proves that for every n below 180 there is a 13-colouring of 1 to n in which each colour class is Sidon. The proof uses a decoder lemma: if a function recovers the pair (a, b) from the colour of a and the sum a+b whenever a and b share a colour, then every colour class is Sidon. The kernel checks the finite computations directly.

Both the main theorem and the decoder lemma have zero axiom dependencies, confirmed by printing the axioms of each.

## Scope and limits

The Sidon bound is certified twice, by the Python verifier and by the Lean kernel. The 13 graph rows are unproved arithmetic candidates. The verifier checks every listed local inequality and cap evaluation; it does not establish the graph-theoretic implication. A complete counting proof (including the parity term and summation) is required before any graph row may be claimed as a bound or record. No graph bound is formalized in Lean.

The construction is derivative in its starting point, since it repairs a published 12-class partition rather than searching from scratch. The improvement over the published bound is real against the cited sources, but publication priority worldwide remains unconfirmed pending independent literature review. No classical Ramsey record is claimed.
