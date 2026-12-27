# Findings

## Result 1: H(9,13) <= 134

Nine pairwise disjoint 13-mark Golomb rulers fit inside [1, 134]. Each
ruler has 78 distinct positive pairwise differences and 91 distinct
unordered pair sums including doubles. The union holds 117 distinct
marks, leaving 17 unused positions in [1, 134].

This improves the previously reported upper bound of 135 by one
position. Combined with the previously reported computational lower
bound of 131, the current range is 131 <= H(9,13) <= 134. Whether
H(9,13) equals 134 exactly remains open.

The reported value H(8,13) = 128 also yields H(9,13) <= H(8,13) + 6.

## Result 2: H(2,24) = 427

Two pairwise disjoint 24-mark Golomb rulers fit inside [1, 427]. Each
has 276 distinct positive pairwise differences and 300 distinct
unordered pair sums including doubles. The union holds 48 distinct
marks. This proves H(2,24) <= 427 unconditionally.

The matching lower bound uses the established result that the optimal
single 24-mark Golomb ruler has span 425, so no 24-mark Golomb ruler
fits within 425 consecutive positions.

Any 24-mark ruler inside [1, 426] must then contain both 1 and 426. A
ruler missing 1 would lie in [2, 426]; shifting every mark down by one
preserves all pairwise differences and lands in [1, 425], a
contradiction. A ruler missing 426 already lies in [1, 425].

Two disjoint rulers cannot share the mark 1, so no pair fits in
[1, 426] or in any smaller interval. Hence H(2,24) >= 427, and
together with the witnessed pair this gives H(2,24) = 427.

This exact value depends on the established span-425 input. That input
is a large published computation and is taken as given here, not
re-derived.

## What remains open

Exact optimality of 134 for H(9,13) is open. The lower bound of 131 and
the value H(8,13) = 128 are previously reported results. The general
disjoint Golomb ruler conjecture is unresolved.
