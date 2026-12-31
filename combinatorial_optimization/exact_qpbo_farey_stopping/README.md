# Exact solvers for three combinatorial optimization problems

This directory contains exact integer solvers for three problems: binary quadratic optimization with a knapsack budget, rounding a job split to wave counts with slack, and choosing where to stop expanding a weighted tree. It also gives proofs for three replacement rules, each backed by a counterexample to the simpler rule.

All arithmetic uses integers and exact fractions, with no floating-point values in the solvers or tests.

Full proofs are in [MONOGRAPH.md](MONOGRAPH.md). The code uses only the Python standard library.

## Files

| File | Problem | Exact method |
|---|---|---|
| `qpbo_knapsack_exact.py` | Signed quadratic binary objective under a linear budget | Roof duality on a doubled network, all Lagrangian breakpoints, gap-certified fixing, branch and bound on the remaining variables |
| `diophantine_wave_scheduler.py` | Split factor and upgrade allocation under wave slack | Exact cost identity, upper intermediate convergents, lower hull of slack records, knapsack dynamic program |
| `weighted_tree_stopping_exact.py` | Expansion size and stopping depth on a weighted tree | Reach-probability greedy, exact size and depth search, one-step test, common throughput threshold |
| `test_all_exact.py` | Exhaustive and random checks against independent oracles | Seven parts, checked in exact integer or rational arithmetic |

## Theorem 1: fixing variables in budgeted signed QPBO

QPBO means minimizing a quadratic function over variables that take 0 or 1, where edges may have either sign. Adding a budget constraint breaks the usual label transfer. On three variables with no edges, c = (-1,-1,-3), a = (2,2,3) and B = 2, the strongest labels at the best multiplier exclude every true optimum. Imposing those raw labels lost the optimum on 33 of 500 random instances.

The repair fixes a variable only when a gap certificate proves it safe. Let W_i be the sum of its edge weights, D_i the sum of their absolute values, and Gamma(lambda) the gap between the best known feasible value and the roof dual. If |c_i(lambda) + W_i/2| > D_i/2 + Gamma(lambda), every optimum fixes x_i to 0 when the left side is positive and to 1 when it is negative. The strict inequality cannot be weakened.

At least 85% of variables are fixed in all optima when at most 15% fail this test at one multiplier. That condition is sufficient and often fails on frustrated instances.

The roof duality gap is at most half the total weight of edges violated by the best two-colouring, a quantity called frustration, and odd cycles attain that bound. On balanced graphs the gap is zero. Any remaining variables are closed by branch and bound with at most 2^(|U|+1) - 1 nodes. All 96 instances with 28 to 64 variables matched an independent dynamic program.

## Theorem 2: upper Farey convergents give the best split

For a job of width w in a wave of capacity P and split factor s, the wave count is W(s) = ceil(ws/P) and the slack is r(s) = (-ws) mod P. With an overhead weight alpha, the exact cost is C(s) = w/P + alpha + (r(s) - alpha P)/(P s).

The smallest minimizer is a denominator of an upper intermediate convergent of w/P, and the exact alpha breakpoints come from the lower convex hull of the slack records. At alpha = 0 this is the upper Farey neighbour of w/P.

With split bound S = 32, the best s is not a power of two in 26 of 30 canonical cases at alpha = 0 and at alpha = 1/50, and it strictly beats every power of two in those 26. The largest advantage is 31/28 at alpha = 0 (P = 142, w = 32, s = 31 against 4). Raising w to 2w adds no waves exactly when 2ws <= P, so only jobs filling at most half a wave double for free. When r(s) >= P/2 the doubling saves one wave.

Allocation takes all free jobs, then solves a 0/1 knapsack exactly on the remaining wave cost. The general problem is NP-hard, and value-density greedy lost on 32 of 300 random instances. A second budget on job blocks can force a free job to be rejected.

## Theorem 3: exact stopping and a common threshold

Reach probability R(u) is the product of edge probabilities on the path from the root to u. For a fixed size limit M, greedy by reach probability maximizes the expected number of selected nodes reached, and the exact set of optima is characterized by the M-th largest reach probability. The root is always selected.

The exact stopping denominator is T_k = V(M_k) + k c, which includes the verification cost already accrued. Using V_0 + k c can stop too early, losing up to 16672/14905 on an exhaustive grid with p = (9/10, 9/10, 9/10, 1) and V = (2, 5/2, 3, 7/2, 4).

The one-step test is exact whenever the gain per unit cost is nonincreasing. On a chain, or when child probabilities sum to at most 1, nonincreasing gain holds for every probability profile with nondecreasing cost steps. With irregular costs the loss is at most the tight factor kappa, largest later gain per cost divided by the one at the stopping depth.

When the probability profile varies between runs, one global throughput threshold lambda* is required. A policy is optimal exactly when each profile picks a maximizer of E_theta(k) - lambda* T_theta(k), and a fixed depth attains lambda* only when those maximizers share an element.

On a two-profile test, the common threshold gives 0.5367, the per-profile ratio rule gives 0.5309, and the best fixed depth gives 0.3751. The advantage over any fixed depth is unbounded.

## Reproduce

Run these commands from this directory. All three exit with code 0 and print 225470 checks passing.

```bash
python3 -I -B test_all_exact.py
python3 -I -O -B test_all_exact.py
python3 -I -B -W error test_all_exact.py
```

The `RESULT` lines are byte-identical across the three modes, with SHA-256 `19937a7a55186a061f9812e070b5b5340161f02abf0145a785635c34f334e2ba`. The four Python files contain zero bare `assert` statements and zero float literals.

## Novelty and limits

The mathematics rests on classical foundations: roof duality and persistency, continued fractions and Farey neighbours, and Lagrangian thresholding. No new theorem of general mathematics is claimed. The contribution is the exact statements and tight bounds for the three settings, verified counterexamples to the simpler rules, and exact solvers whose results match independent oracles on finite cases.

Proofs are written in the monograph rather than machine-checked. The tests confirm them on finite cases. The wave cost formula is the stated model, and no hardware measurements were made. Timings are pure Python on a shared machine with the three modes running at once.
