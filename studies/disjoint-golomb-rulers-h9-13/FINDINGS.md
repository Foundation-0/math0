# Findings

## Result 1: H(9,13) <= 134

Nine pairwise disjoint 13-mark Golomb rulers fit inside [1, 134]. Each
ruler has 78 distinct positive pairwise differences and 91 distinct
unordered pair sums including doubles. The union holds 117 distinct
marks, leaving 17 unused positions in [1, 134].

This improves the upper bound of 135 in [Baoxin Xiu, Changjun Fan and Meilian Liang, *On Disjoint Golomb Rulers*, arXiv:1405.4535v1 (2014), Table II](https://arxiv.org/pdf/1405.4535v1#page=6)
by one position. Whether 134 is optimal remains open. The basic
counting lower bound is 117, since nine disjoint 13-mark
rulers require 117 positions; no stronger lower bound is claimed here.

The conditional Lean lemma `step` is a redundant corollary of
`bound`. Its 8-ruler hypothesis is unused and is not an established
result claimed here.

## Result 2: H(2,24) = 427

Two pairwise disjoint 24-mark Golomb rulers fit inside [1, 427]. Each
has 276 distinct positive pairwise differences and 300 distinct
unordered pair sums including doubles. The union holds 48 distinct
marks. This proves H(2,24) <= 427 unconditionally.

The matching lower bound uses the established result that the optimal
single 24-mark Golomb ruler has span 425, so no 24-mark Golomb ruler
fits within 425 consecutive positions ([distributed.net, OGR-24 completion announcement, 1 November 2004](https://blogs.distributed.net/2004/11/)).
The witnessed pair is a translated optimal ruler and its reflection,
not a new search result.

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

Exact optimality of 134 for H(9,13) is open. No exact value for
H(8,13) or stronger lower bound for H(9,13) is asserted; the general
disjoint Golomb ruler conjecture remains unresolved.
