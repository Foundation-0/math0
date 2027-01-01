# Gaussian finite entropy regularization

**Status is `uncompiled_source`.** The candidate in
`GaussianFiniteEntropy_Solution.lean` preserves the upstream declarations
of `openai/math` through `FiniteEntropyStatement` and gives the exact
`finite_expected_regularization` declaration. It chooses the witness 3.
The lower-dimensional counterexample is a separate arithmetic check.
The upstream `MainStatement` is outside this theorem.

## Tree and drift lemmas

* `Tree.nested` and `Tree.equal_cell` use the scaled coordinate
  \((x+1/(2\sqrt n))\sqrt n\,2^j\). The right endpoint is strict.
  Multiplying the coarser interval by the integer \(2^{k-j}\) reduces nesting
  to two natural-number inequalities. `Tree.heavy_covered` takes the least
  level of a heavy ancestor of an occupied cell. `Tree.first_unique` separates
  the selected cells.
* `Tree.letter_some`, `Tree.letter_none` and `Tree.letter_branch` distinguish
  the whole-space selector from its restriction to the current cell. The
  measurable run proof treats a fixed previous history as a parameter.
  `Tree.measurable_attempts` searches for the first stop or a nonterminating
  input. On the latter it returns zero. `Tree.measurable_terminalLog` gives
  the second conjunct for every positive dimension and every law.
* `Tree.self_event`, `Tree.event_run` and `Tree.event_terminal` identify
  the folded event on the starting cell. `Tree.run_stable` and
  `Tree.terminal_length` relate fuel, log length and the first stopping time.
  The stopped branch has conditional mass at least one half. Every heavy
  descendant is removed and the remaining masses can increase by at most
  two. `Tree.regular_terminal` gives the third conjunct assuming almost sure
  termination, absolute continuity and finiteness.
* `Drift.balance` and `Drift.progress` are estimates for arbitrary families
  of child masses with the stated real `HasSum` witnesses. `Drift.telescope`
  records an alternative summation step. The final induction works directly
  with conditional lower integrals.
  `Drift.additive_constant` compares the budget \(\log 2\) with \(2/e\).

## The boundary dimension

Write \(L=\log 2\), \(b=nL/4\), and let \(p\) be residual mass.
For each heavy branch of depth increment \(h\) and mass \(t\), set
\(G=t(\log t+3bh)\). The exact threshold gives \(G\ge bht\). An input
with \(p\ge1/2\) pays its residual loss from \(pL\). In the retry case,
the tangent of \(x\log x\) at \(1/2\) gives \(-p\log p\le(1-p)L\).
This suffices directly when \(n\ge4\).

For \(n=3\) the proof uses \(b\ge0.5198\), \(L\le0.6932\),
\(1/e\le0.368\), and \(2^{-3/2}\ge0.353\). All decimals in these
bounds denote exact rationals. The estimates come from
`Real.log_two_gt_d9`, `Real.log_two_lt_d9`, `Real.exp_one_gt_d9`
and squaring the threshold.

1. Two distinct depth-one children force \(p\le0.294\).
   The tangent at \(1/4\) bounds the loss by
   \(1/4+(2\cdot0.694-1)p\le0.364072\).
   The gain is at least \(0.5198\cdot0.706=0.3669788\).
2. Two distinct depth-two children each contribute at least
   \(0.5198/8\) beyond their basic \(0.5198t\) charge. The total exceeds
   \(0.5198\cdot0.75=0.38985>1/e\).
3. Otherwise there is at most one child at each of the first two levels.
   Charge \(1.5594t\) per child. At depth one the possible deficit is at
   most \(0.368\). At depth two the tangent at \(1/8\) bounds it by
   \(1/8-(1-3\cdot0.6932+1.5594)/8=0.065025<0.0651\).
   All deeper children pay in full. Since
   \((1.5594-0.6932)/2=0.368+0.0651\), the retry inequality follows.
   `Drift.unique_charge` sums the exceptional terms by singletons.

## From conditional densities to the finite-horizon estimates

Write \(S\) for the current cell and \(\mu\) for its conditional law. A live node has divergence allowance \(D(\mu\Vert U_S)+L\). A stopped node has allowance \(D(\mu\Vert U_S)\).

**Cell volumes.** In `cell_mass` the half-open coordinate intervals have common length \((\sqrt n\,2^j)^{-1}\). The finite-product formula gives a positive finite volume. For a descendant \(T\) at level increment \(h\), `child_uniform` gives both \(U_S(\cdot\mid T)=U_T\) and \(\log U_S(T)=-nhL\).

**One branch.** Let \(E\subseteq T\), with mass \(t=\mu(E)\) and relative volume \(v=U_S(T)\). The residual uses \(T=S\). On \(E\), the Radon-Nikodym chain rule and the two restriction identities give the original density for the unnormalized restricted measures. Normalization multiplies it by \(v/t\). For \(t>0\), `cond_llr` gives the almost-everywhere log identity under the new law. Restriction, finite scaling and addition of the constant preserve integrability. The probability-measure mass correction in the divergence formula is zero. Thus `child_cost` gives
\[
  \int_E \mathrm{llr}(\mu,U_S)\,d\mu
    =t\bigl(D(\mu(\cdot\mid E)\Vert U_T)+\log t+nhL\bigr).
\]
At zero mass the integral vanishes. The source uses the real projection of divergence, and the finiteness conclusion for the child applies only at positive mass.

**Countable sum.** The disjoint first-heavy cells and residual cover a set of full measure. Apply `heavy_integrals` to 1 and to the integrable log likelihood. On a heavy cell the log integral is \(tD'+bht+G\). All three terms are nonnegative, so comparison gives summability of the gains. Subtract that series and add the heavy masses times \(L\). By `Drift.balance` the resulting heavy costs together with the residual cost are bounded by \(D+L\). The residual receives \(L\) only on a retry. The real estimate in `real_budget` passes through `weighted_ofReal` and `lift_budget` to the extended-real inequality `split_budget`. Zero weights are handled separately.

**Induction on remaining fuel.** A `Reached` record gives the conditional law at a log, the almost-sure run identity, a level inequality, absolute continuity and finite divergence. The initial event has full mass. At every positive child, `descend` identifies iterated conditioning with conditioning on the new event. The induction fixes a horizon \(k=j+m\) with current step \(j\) and remaining fuel \(m\). Write \(H_j\) for the depth at the current log \(w\), \(A_k\) for log length, and \(C_k\) for the depth charge plus divergence on stopped histories. The two bounds in `Within` are
\[
   \mathbb E_\mu C_k \le bH_j + D + L\,\mathbf 1_{\mathrm{live}},\qquad
   \mathbb E_\mu A_k + 2 H_j \le 2\mathbb E_\mu H_k + |w| + 2\,\mathbf 1_{\mathrm{live}} .
\]
The zero-fuel and already-stopped cases use `fixed_bound`. A stopped witness identifies the terminal log fiber with the folded event almost everywhere under the original law. This reasoning does not presuppose almost sure termination.

In `compare_children`, lower integrals split as weighted sums of conditional lower integrals, with no finiteness requirement on a continuation cost. In `join_cost` the previous depth charge is constant and `split_budget` pays the rest. In `join_length` the next letter costs one. A heavy child gains at least one level, which cancels its entire two-unit live allowance. A stop gets no allowance. The remaining cost from a retry is at most \(2p\le1\). The argument cancels only the finite constant two and permits infinite lower integrals. Evaluating `remaining_bound` at the empty log and using \(L\le 2/e\) gives `fuel_bounds`.

**Limit.** The monotone limit of lengths has finite integral because the depth coefficient is positive. Nonterminating runs have length equal to their fuel and hence infinite limiting length. Almost sure termination identifies the limiting charge with the terminal divergence plus depth cost. The log measurability and regularity results supply the remaining conclusions in `sufficient_fuel_bounds`.

## Static controls

The primary verifier simulates five laws on a grid with eight children per cell and two levels. It checks immediate and deeper first-heavy selections, a zero residual, a retry and a stop at exact half mass. For integer weights of sum \(M\), multiplying the entropy inequality by \(4M\) and exponentiating turns every term into a rational product with integer exponents. This checks the potential at each horizon without rounding logarithms. The finite checks cannot validate elaboration, almost-everywhere identities or passage to a countable limit.
