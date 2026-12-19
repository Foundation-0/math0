# Why the certificates shrink

**L0 · observation.** Upstream supports run to 38 nonzeros; on the pairs proved here the exact minimum is often a third of that, and the largest single drop seen so far is 24 coordinates.

**L1 · mechanism.** A certificate found by an LP solver is whatever vertex the solver lands on; nothing in the infeasibility proof asks for sparsity, so the archived vectors carry coordinates that only balance other coordinates.

**L2 · structure.** Minimum support is a minimum hitting set problem in disguise. Each feasible subsystem names a set of equalities that every certificate must touch, and the certificate support is exactly a transversal of those sets. The minimal infeasible subsystems and the maximal feasible ones are hitting-set duals of each other.

**L3 · why it is provable.** The lower bound needs only primal points: a nonnegative rational type vector that satisfies everything except a dropped set is a checkable fact, and the hitting-set number of finitely many small sets is a finite search. Nothing about optimality of a solver has to be trusted.

**L4 · what it says about the problem.** The pairs with an empty class collapse to one coordinate because one degree class alone is impossible. For populated pairs the minimal certificates name the few degree classes and class-to-class edge balances that actually carry the contradiction; the rest of the 13×15 bookkeeping is inert for that pair.

**L5 · bedrock.** Farkas's lemma with free multipliers for equalities, plus the observation that the dual support of any certificate must meet the complement of every feasible subsystem. Everything above is that statement made finite and exact.
