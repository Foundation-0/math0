# A 13-colour Sidon partition of 179 integers and 13 tighter bounds for C4-free graphs

This study partitions the integers 1 to 179 into 13 Sidon sets, which raises the lower bound on the Sidon-Ramsey number SR(13) from the published 175 to 180. It also gives integer certificates that lower 13 published upper bounds on ex(n, C4), the maximum number of edges in a graph on n vertices with no 4-cycle. Every claim ships with a witness file and a verifier that a reader can run from a clean extraction.

A Sidon set is a set of integers whose pairwise sums are all distinct, counting each element added to itself. SR(k) is the smallest N such that the integers 1 to N cannot be split into k Sidon sets. A partition of 1 to 179 into 13 such sets therefore proves SR(13) is at least 180.

## Results

| Quantity | Published | This study | Gain |
| --- | ---: | ---: | ---: |
| SR(13) lower bound | 175 | 180 | +5 |
| ex(46, C4) upper bound | 163 | 161 | -2 |
| ex(47, C4) upper bound | 168 | 166 | -2 |
| ex(48, C4) upper bound | 174 | 171 | -3 |
| ex(49, C4) upper bound | 180 | 176 | -4 |
| ex(50, C4) upper bound | 186 | 182 | -4 |
| ex(51, C4) upper bound | 191 | 188 | -3 |
| ex(52, C4) upper bound | 196 | 194 | -2 |
| ex(53, C4) upper bound | 201 | 200 | -1 |
| ex(60, C4) upper bound | 241 | 240 | -1 |
| ex(61, C4) upper bound | 248 | 244 | -4 |
| ex(62, C4) upper bound | 254 | 249 | -5 |
| ex(63, C4) upper bound | 260 | 255 | -5 |
| ex(64, C4) upper bound | 267 | 261 | -6 |

The published values come from the sources listed in [SOURCES.md](SOURCES.md). Combining the new partition with the reported upper bound of 213 gives 180 <= SR(13) <= 213. Only the lower endpoint is certified here.

## The Sidon partition

[The witness](witness_sr13_179.txt) lists 13 classes covering each integer from 1 to 179 exactly once. The construction starts from a published 12-class partition of 1 to 167, shifts every class up by five, and repairs the boundary conflicts by moving nine interior points and opening a thirteenth class.

The [verifier](verify_sr13_c4.py) checks that all 1,324 within-class pair sums are distinct, that all within-class positive differences are distinct, and that the classes cover 1 to 179 with no gaps or repeats.

The verifier also runs two mutation experiments. Moving each of the 179 points forward by two colour classes is rejected in all 179 cases. Testing every possible single-point recolouring, 2,148 in total, rejects 2,147 and accepts exactly one.

The single accepted move takes the point 153 from class 10 to class 11 and gives a second valid partition. That alternative is reported rather than hidden, because rejecting it would be wrong.

## The C4-free certificates

Each upper bound on ex(n, C4) comes from an integer dual certificate. The counting argument splits vertices into a high-degree set H and its complement and counts two-paths through H. In a C4-free graph the neighbourhood of any vertex induces a matching, so an odd-degree vertex has a neighbour that shares no common neighbour with it. Summing one local inequality over all vertices with integer weights gives

m <= floor((u*h*(h-1) + r*h*(n-h) + p*h + q*(n-h)) / (2w)),

where h is the size of H and (u, r, t, p, q, w) are the certificate coefficients. [The certificate file](witness_dual_certificates.txt) lists 14 coefficient tuples, seven for a degree threshold of 8 covering orders 46 to 53 and seven for a threshold of 9 covering orders 60 to 64.

For each order the verifier evaluates every certificate at every possible h, takes the strongest, and confirms the result matches the table above. All 29,120 local inequality checks use integer arithmetic only.

## Verification

With Python 3 and the pinned Lean 4.37.1 toolchain installed, run [the replay script](replay.sh) from a clean extraction. The [Python verifier](verify_sr13_c4.py) was executed under three interpreter modes: isolated with no bytecode writing, optimised, and with warnings as errors. All three runs produced byte-identical output. The [verification record](verification.txt) lists the outputs and their SHA-256 digests.

The [Lean formalisation](lean/SidonRamseySR13.lean) imports only `Init`. It proves that for every n below 180 there is a 13-colouring of 1 to n in which each colour class is Sidon. The proof uses a decoder lemma: if a function recovers the pair (a, b) from the colour of a and the sum a+b whenever a and b share a colour, then every colour class is Sidon. The kernel checks the finite computations directly.

Both the main theorem and the decoder lemma have zero axiom dependencies, confirmed by printing the axioms of each.

## Scope and limits

The Sidon bound is certified twice, by the Python verifier and by the Lean kernel. The 13 graph bounds are certified at the arithmetic level: the verifier checks every local inequality and every cap evaluation, but the underlying counting argument is proved in prose and has not been formalized in Lean. Readers who want kernel-level certainty for the graph rows should treat that formalization as open work.

The construction is derivative in its starting point, since it repairs a published 12-class partition rather than searching from scratch. The improvement over the published bound is real against the cited sources, but publication priority worldwide remains unconfirmed pending independent literature review. No classical Ramsey record is claimed.
