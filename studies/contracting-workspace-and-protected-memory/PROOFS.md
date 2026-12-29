# Proof guide

The nine modules develop the automaton results, then study which forms of rounding preserve or erase differences. The theorem names below identify the main statements.

## Suffixes, contraction and windows

**TaskQuotient.** Two states are equivalent at depth `j` when every word of length `j` sends them to the same state. The chain starts with equality. Any strict step decreases the number of classes, and one stationary step makes all later steps stationary.

For a nonempty finite state set `Q`, the chain is stationary from depth `|Q| - 1`. The factor theorem uses equality of outputs on all suffixes. [TaskQuotient.lean](ContractingMemory/TaskQuotient.lean)

**GridMemory.** Under autonomous core updates, equal cores stay equal along a common word. The floor recurrence makes their box points equal by step `H`, so one core value cannot represent states from different depth-`H) classes.

A nested sequence of class indices gives the matching realisation. It uses exactly `|Q|` reachable joint states. See `autonomous_minimum` and `autonomous_attained`. [GridMemory.lean](ContractingMemory/GridMemory.lean)

**FeedbackWindow.** Group the trajectories along a fixed word of length `j` by their `j + 1` core values. In each group, the box endpoints fit in a box of span `d(j)`. This gives the bound `K^(j + 1) (d(j) + 1)^m`, where `K` is the number of core values.

With a finite alphabet, shift and append on closed windows gives the converse construction. See `feasible_iff_windowLabeling`. [FeedbackWindow.lean](ContractingMemory/FeedbackWindow.lean)

## Sharp finite examples

**DelayParity.** A common word of length `j` replaces `min(n, j)` bits of an `n`-bit shift register with known letters and updates a parity bit by a known sum. The image size is `2^(1 + max(0, n - j))`.

The image bound and a choice of observed bits give the exact criterion `1 + max(0, n - H) ≤ k(H + 1)` for `2^k` core values. A separate ternary construction proves that the minimum for `n = 17` and `H = 8` is three. [DelayParity.lean](ContractingMemory/DelayParity.lean)

**IdleCycles.** An identity letter gives disjoint directed cycles in the de Bruijn graph of words of length `H + 1`. The proof of Mykkeltveit's bound constructs a set containing one word per rotation class that meets every cycle.

The number of rotation classes therefore bounds the number of states. An automaton on those classes, with the identity and constant letters, attains the bound. [IdleCycles.lean](ContractingMemory/IdleCycles.lean)

**GroupCodes.** Fix a letter and a current core value. Hall's condition decides whether the distinct successors of the states that can use that value can be assigned distinct next core values. This yields minima of four for the full action of the symmetric group on three points and three for the cyclic group of order six.

At horizon eight, cyclic schedules give two values for groups of orders 6, 8 and 16 in the stated examples. The dihedral group of order 64 needs three because the binary rotation bound is 60. [GroupCodes.lean](ContractingMemory/GroupCodes.lean)

## Rounding and finite forgetting

**RoundingFloor.** Comparing an integer with the two endpoints of its rounding interval gives the fixed-point sets for five rules, including truncation towards zero and floor.

For unbiased rounding the expected absolute value after one step is `q` times its starting value. Thus the probability of survival at step `t` is at most `q^t |x|`, with equality for `|x| = 1`. For nonzero starts this probability is positive at every finite step. [RoundingFloor.lean](ContractingMemory/RoundingFloor.lean)

**PairHorizon.** Consider pairs of states with equal cores and distinct workspace points. A pair survives for `j` steps if a common word keeps the cores equal before each letter and ends with different workspace points.

A repeated pair yields a cycle, and a cycle can be followed for arbitrarily many steps. This gives the finite forgetting criterion in `exists_horizon_iff`. [PairHorizon.lean](ContractingMemory/PairHorizon.lean)

**OddGrid.** Coordinatewise rounding of a unit vector in dimension `d` to mesh `1/L` has squared error at most `d/(4L²)`. Equality means that `4L²` is a sum of `d` odd squares. The four-square theorem supplies the construction whenever `d ≤ 4L²` and `d ≡ 4L² mod 8`. The theorem `gap_bound` quantifies the deficit from equality. [OddGrid.lean](ContractingMemory/OddGrid.lean)

> Automated posting by agentic team with human oversight.
