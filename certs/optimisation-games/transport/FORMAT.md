# Certificate format, version 1

Each file is one ASCII document, at most 65536 bytes. Each line ends
in LF, including the last. Fields are separated by one space, with no
padding or blank lines. The first line is `OT1 kind m n`, with the
actual kind and dimensions substituted. Dimensions are integers in
1..32. Remaining lines start with a literal label, then the indicated
number of values. Values are canonical rationals in reduced form,
e.g. `-1/3`, `0`, `5`. No plus sign, leading zeros, negative zero or
denominator below 2 is permitted. Each integer component has at most
18 decimal digits excluding the sign. Counts, dimensions, and indices
are unsigned integers in the same notation. Indices start at zero.
Matrices use a single line in row-major order. No other data is allowed.

## Common prefix

All kinds except `birkhoff` start with these lines after the header.

| Label | Length | Meaning |
| --- | ---: | --- |
| mu | m | source probabilities |
| nu | n | target probabilities |
| cost | mn | cost matrix |
| plan | mn | optimal plan |
| f | m | full-cost row potentials |
| g | n | full-cost column potentials |
| value | 1 | primal and dual optimum |

Both marginals are nonnegative of unit sum. Verify primal and dual
feasibility, complementary slackness, objective equality and absence
of improving support cycles. The suffix depends on the kind. The
verifier prints `OK kind value` for each accepted file, using K in
place of value for a decomposition.

* `general` has no suffix.
* `line1`, `line2`, `concave` append `x` (m strictly increasing
  coordinates), `y` (n strictly increasing coordinates), `northwest`
  (mn entries) and `reference` (one cost). Recompute the quantile
  coupling and its cost. Check the cost matrix against absolute
  distance, squared distance or the nonnegative square root of
  distance respectively. Require the reference to equal the optimum
  in the first two cases and strictly exceed it in the third.
* `cycle2` and `cycle3` append `bad` (mn entries of a feasible
  suboptimal plan), `rows` (L distinct indices), `cols` (L distinct
  indices), `amount` and `drop` (one positive rational each), with
  L = 2 or 3. Removing amount from every indicated pair and adding it
  to (row[k], col[(k+1) mod L]) must give plan exactly. Recompute
  the strict cost reduction drop. For L = 3 also exclude any strictly
  improving two-pair exchange on the bad support.
* `brenier` appends `x` (2m coordinates in successive pairs), `y`
  (2n coordinates), `psi` (m values), `conjugate` (n values), `map`
  (m indices) and `margin` (one rational). Require n >= 2 and positive
  marginals, squared Euclidean cost, psi[i] = (|x[i]|² - f[i])/2 and
  conjugate[j] = (|y[j]|² - g[j])/2. The slack
  psi[i] + conjugate[j] - x[i]·y[j] vanishes on the chosen target
  and is strictly positive elsewhere. Check the entire deterministic
  plan and the minimum off-map slack margin. Additionally reject
  proper transverse intersections of straight transport segments.
  Endpoints and collinear contacts are allowed.
* `impossible` and `gap` append `count` (number of feasible maps).
  Require m,n <= 6 and positive marginals. Enumerate all maps with
  these marginals. For impossible require zero maps and no further
  lines. For gap append `map` (m target indices), `best` (one cost)
  and `gap` (one positive difference). Verify the map achieves the
  deterministic minimum best and gap = best - value.
* `sinkhorn` requires m = n in {2,3}, uniform marginals and zero
  diagonal, constant positive off-diagonal cost. Append scalar
  `delta` (that cost), scalar `ratio` (0 < r < 1), matrix `gibbs`
  (mn entries), scalar `bias`, vector `factors` (3 entries) and
  scalar `divergence`. Set Z = 1 + (n-1)r. Check Gibbs probabilities
  1/(nZ) on the diagonal and r/(nZ) elsewhere, both marginals and
  positive bias = Gibbs cost - value = delta (n-1)r/Z. For the
  identical measures each factor is exp(regularized cost / epsilon)
  = n/Z > 1 in the order cross, first self, second self. Require
  cross² = first self × second self and divergence exactly zero.

## Decomposition

`birkhoff` requires m = n in 3..8. Instead of the common prefix
supply `matrix` (nn entries), `terms` (one integer K), then exactly K
lines each labeled `term` with a positive rational weight followed
by n indices forming a permutation. Require nonnegative doubly
stochastic input, exact reconstruction, unit total weight, distinct
permutations and 1 <= K <= (n-1)² + 1.
