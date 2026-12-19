# Two-player certificates

Every game begins with `m n` and the row player's matrix `A`, in row-major order.
Bimatrix records add the column player's matrix `B` in the same order. Strategies
`x` and `y` always have lengths `m` and `n` and must be nonnegative with unit
mass. Action indices start at zero. Dimensions run from 1 through 32, with a
limit of 3 for `all-nash`, `ce` and `farkas`.

## Zero-sum games

Both `minimax` and `blotto` append `x y v` to the matrix. The row player
maximizes. Every column earns the row player at least `v` against `x`, and
every row earns at most `v` against `y`. Averaging gives
`v ≤ xᵀAy ≤ v`. The same bounds hold against any opposing mixture by
linearity. Both verifiers also check equality for each action of positive
probability. The number of rational operations is proportional to `mn`.

| Game | Strategies | Value |
| --- | --- | --- |
| Matching Pennies | Uniform | 0 |
| Rock–Paper–Scissors | Uniform | 0 |
| Asymmetric Rock–Paper–Scissors | Both proportional to (3,2,1) | 2/5 |
| Inspection | (2,3)/5 and (4,1)/5 | −2/5 |
| Colonel Blotto | Both split mass equally across two permutation classes | 0 |
| Skewed six | (1,2,3,4,5,6)/21 and (5,1,4,2,3,7)/22 | −3/7 |

Inspection compares inspecting and skipping against compliance and cheating.
For the six-action game, subtract the value from each entry. The resulting
matrix has entries `s[(i−j) mod 6] / (u[i] w[j])`, where `u,w` are the two
unnormalized strategy vectors above and `s = (13,−2,1,−7,−4,−1)`.
The offsets sum to zero, so all twelve constraints bind.

`blotto` also reconstructs the entire matrix. A pure action assigns five
indivisible units to three labeled fields. The 21 triples are ordered
lexicographically. Each field contributes the sign of the difference in units.
All six permutations of (0,2,3) have mass 1/12 each, all three permutations
of (1,1,3) have mass 1/6 each, and the other twelve actions have zero mass.
The negative tests replace a single unused action's payoffs to give its
owner an exact gain of 1/10000000.

## Nash and dominance

| Kind | Fields following both matrices |
| --- | --- |
| `nash` | `x y` |
| `all-nash` | Count followed by that many `x y` pairs |
| `dominance` | Row loser, row winner, column loser, column winner |
| `ce` | Complete Nash list including count, joint law in row-major order, welfare |
| `irrational` | Two row mixes, one column mix, joint law in row-major order, welfare |
| `farkas` | Side, own support mask, opponent support mask, count, then that many triples |

For each listed equilibrium, every pure payoff is at most the player's
expected payoff and every action in support attains it. Dominance requires
strict improvement against each opposing pure action on both sides.

The complete-list check handles all nonempty support pairs. Fix supports
`S,T` and consider the polytope of column mixtures supported within `T`
for which all actions in `S` are row best replies. Build the analogous
polytope for the row mixture. Their constraints decouple, so any two
points with the required exact supports give an equilibrium.

For a support of size `k`, a vertex has `k−1` independent active constraints
besides normalization. Python solves all candidate systems by rational
elimination. C intersects homogeneous planes, using one reference best reply
and cross products in dimension three. Both filter candidates against every
constraint. Each polytope is bounded. It has a point positive on the entire
support exactly when the union of its vertices' supports covers it, since
averaging all vertices then works. When both polytopes pass and either has
distinct vertices, segments from a full-support point give infinitely many
equilibria. The verifier rejects a finite-list claim in that case.
Otherwise each feasible pair contributes exactly one equilibrium.

The Battle of the Sexes and Hawk–Dove lists each have two pure and one
mixed equilibrium. Defection strictly dominates cooperation for each player
in the Prisoner's Dilemma. The Shapley fictitious-play example has just one
equilibrium, uniform on both sides. The certificate concerns the equilibrium
set only and makes no claim about a trajectory of play.

## Obedience and welfare

For every recommendation and alternative action, both players' unnormalized
expected payoffs from following the recommendation must weakly exceed those
from switching. The joint law must be a probability distribution. A
recommendation of zero probability contributes zero on both sides.

In Chicken the row payoffs in order are (6,2,7,0), with the transpose for
the column player. Each player's obedience margins at the two recommendations
under (1/3,1/3,1/3,0) are 1/3 and 1/3. Total welfare is 10. Both pure
equilibria give 9 and the equilibrium with both mixes (2/3,1/3) gives 28/3.
The `ce` check requires a strict advantage over the largest welfare in the
verified complete list.

An isolated irrational equilibrium is impossible for rational bimatrix
payoffs. A singleton in the support calculation has rational coordinates,
and any nontrivial feasible segment precludes isolation. The `irrational`
witness uses degeneracy. It checks distinct rational row endpoints that
are equilibria against the same column mix. By linearity every convex
combination is an equilibrium. Taking the second endpoint with weight
`√2/2` gives an irrational coordinate, since at least one endpoint difference
is nonzero and rational. In this game the segment joins the first two pure
rows against the first column. The same record exhibits a rational correlated
equilibrium with equal mass on cells (0,0), (1,0), (2,1) and welfare 7/3.

## Support obstruction

A `farkas` record uses side 0 for the row player or 1 for the column player.
Bit `i` includes action `i`. Each triple `i d w` assigns positive multiplier
`w` to a best-reply inequality for supported action `i` against deviation
`d`. Unlisted terms have zero weight. Write `P` for that player's payoff
matrix with own actions as rows. The weighted sum of differences
`P[i,j] − P[d,j]` must be strictly negative at every supported opponent
action `j`. Its expectation under any proposed opposing mixture must then
be negative, contradicting the nonnegative weighted sum required at Nash.

For `infeasible-support`, action 0 earns (1,1), while deviations 1 and 2 earn
(3,0) and (0,3). The two multipliers 1/2 give (−1/2,−1/2). This witness
rules out even a weakly supported opponent mix. Some infeasible support
pairs need different arguments, for example when only strict positivity fails.
