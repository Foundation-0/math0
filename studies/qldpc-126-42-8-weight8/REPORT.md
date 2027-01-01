# Report: construction and local verification

## Construction

The code lives over the ring R = F_2[x]/(x^21 - 1), the group algebra of the cyclic group of order 21. Two 2 x 3 polynomial matrices A and B carry the 16 exponents.

Expanding each monomial x^s into the 21 x 21 cyclic shift matrix P^s gives binary blocks, and the check matrices are H_X = [A(P) | B(P)] and H_Z = [B*(P) | A*(P)], where the involution * negates every exponent. Each matrix has 42 rows and 126 columns.

Orthogonality reduces to the polynomial identity A B^T + B A^T = 0, which holds because A B^T is symmetric: both off-diagonal entries evaluate to x^8 + x^11 + x^13, the remaining terms cancelling in pairs modulo 21. The formal module proves the general commuting-action theorem behind this and then rechecks the concrete matrices by kernel computation.

## Distance certificate

The lower bound is a meet-in-the-middle enumeration. A nonzero kernel word of weight at most 7 splits into two disjoint parts, one of size at most 4 and one of size at most 3, with equal syndrome.

Stage one enumerates all 333502 subsets of size at most 3 and verifies their syndromes are pairwise distinct. Stage two enumerates all 10009125 four-subsets and verifies that none of their syndromes matches a stored one.

Both stages ran clean on both check matrices, in the extracted certifier and in two independent re-implementations, which excludes every nonzero kernel word of weight at most 7. The explicit weight-8 witnesses then pin the distance at exactly 8 on both sides.

## Local verification procedure

1. Extracted `lean/Hunt.lean` and `python/verify.py` verbatim from the record, and generated `data/HX.txt` and `data/HZ.txt` directly from the 16 exponents.

2. Built the formal module fresh with `lake build --wfail` on Lean 4.37.1: exit code 0. A source scan confirms `import Init` only and zero occurrences of `sorry`, `admit`, `axiom` and `native_decide`. `#print axioms` on all four named theorems reports only propext and Classical.choice. `lake env leanchecker --fresh` replayed the module in a fresh kernel: exit code 0.

3. Ran the extracted Python certifier in its documented mode: exit code 0, output matching the record (333502 distinct small syndromes, 10009125 four-subsets, zero collisions, on both sides).

4. Wrote an independent Python oracle that rebuilds both matrices from the 16 exponents with its own rank routine and its own sorted-list syndrome scan. It ran under `-I -B`, `-I -O -B` and `-I -B -W error`: exit code 0 each time, byte-identical output, zero bare assertions, zero floats.

5. Wrote an independent C++17 certifier, since the record ships no C++ source: exit code 0, all 23 checks pass, including both lower-bound enumerations and both witnesses.

## Limits

The formal module proves the algebra, the orthogonality, the row and column weights, the ranks and the explicit witnesses by kernel computation. It does not formalize the exhaustive enumeration, so the distance lower bound rests on the three program runs, which agree exactly.

The record also reports a decoder experiment in which the older distance-7 code had fewer logical failures on uniformly random weight-4 errors (52164 against 57897 out of 10009125 supports). The distance improvement is exact, but a stochastic decoder advantage is not claimed, and no threshold claim is made.

Prior-art coverage is limited to the board snapshot cited and checksummed in [README.md](README.md#qualification), with the exact comparison rows in [data/board-comparison.csv](data/board-comparison.csv). No unspecified discovery-record literature index is relied upon. The code does not beat [[128, 20, 12]] at k*d^2/n = 22.5, and worldwide novelty is not established.
