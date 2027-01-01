# Why the three obstructions survive

Each claim faces four questions. T1 fixes an observation. T2 asks which calculation explains it. T3 changes one assumption and looks for failure. T4 identifies the narrow conclusion that survives. All theorem names refer to `uncompiled_source`.

## Why does the loop balance?

**T1.** The filtration goes from \((0,0)\) through \((1,1)\) and \((0,2)\) back to \((0,0)\). Why can the first degree be two if the total must vanish? Closure compares the last piece with the first. It places no such condition on adjacent pieces.

**T2.** Why can a line be counted once when it survives many cuts? Subtraction at consecutive thresholds isolates its one exact weight. Applying that difference in both variables isolates the exact pair in `exact_bidegree`. Summing target minus source counts each interior total twice, with opposite signs. Permuting the lines leaves those totals unchanged.

**T3.** Why insist on closure? The single step from zero to one already has defect one. Removing its only cut or its only line removes the failure. Conversely, the middle step alone joins two distinct jets of equal degree. Their displacement \((-1,1)\) has degree zero.

**T4.** The exact condition for zero defect is equality of endpoint degrees by `defect_endpoints`. Returning to the same jet suffices. A finite list of weights alone cannot recover transport maps between lattices.

## Why does zero degree leave positive height?

**T1.** The pair \((-1,1)\) has squared height two. Which calculation prevents the two contributions from cancelling again?

**T2.** The transpose in \(\operatorname{tr}(X^tX)\) makes every entry multiply itself. With \(B(E_{11},E_{11})=1\), a diagonal jump of size \(e\) contributes \(2e^2\) by `balanced_height`.

**T3.** Can the adjoint rules fix the sign? Negating the scalar product preserves both rules and changes the unit value to \(-1\). Dropping the transpose makes a separate error. On the quarter turn the trace of the square is \(-2\), whereas the Gram value is \(2\).

**T4.** The chosen normalised trace is nonnegative in rank two. The scalar example rules out deriving positivity from the two adjoint identities alone. Neither argument identifies these heights with a global spectral measure.

## Why can a reciprocal pair fail the first Li test?

**T1.** At \(q=5\) the trace \(-3\) passes every rational test in the displayed Weil forms. Why is there still a nonzero vector of value zero?

**T2.** The three entries reduce to \((x-qz,y+az)\). At \((5,3,1)\) both entries vanish. In two entries the square decomposition leaves the factor \(4q-a^2\). Testing \((-a,2)\) eliminates the first square, so a negative factor cannot hide behind it.

**T3.** Keep the product \(q=4\) but choose \(11/5\) and \(20/11\). Their transformed coordinates still sum to one. The determinant is \(-441/3025\) and the Li sum equals a quarter of that number. Reflection alone failed to control the sign.

**T4.** The calculation uses \(1-1/\rho=\alpha^2/q\). Replacing \(\rho\) by a polynomial root or an analytic lift changes the test. The finite obstruction supplies no location theorem for zeta zeros.

## Why do both cubic windows miss the quartic failure?

**T1.** Both rows of cubic evaluations alternate in sign. What justifies counting all their complex zeros as real?

**T2.** Continuity gives a real zero in each of three disjoint open intervals. If there were a fourth distinct zero, successive divided differences would force the leading coefficient to vanish. Both leading coefficients are positive.

**T3.** Keep the five weights fixed and apply them to the binomial coefficients of degree four. With \(u=z+1/z\) the quartic reduces to a quadratic changing sign between \(-2\) and zero. For such a root \(u\), the factor \(z^2-uz+1\) has negative discriminant. The constructed root has strictly positive imaginary part.

**T4.** The same diagonal operation sends a polynomial with four coincident real roots to one with a nonreal pair. This refutes upward propagation for the given windows. A finite success at another degree cannot establish an infinite multiplier property.

## Why does undo need a separate count?

**T1.** Every data count can survive while the output conceals the redex. The three inputs \(I\,(a\,b)\), \((I\,a)\,b\) and \(a\,(I\,b)\) all yield \(a\,b\). Which part of the recovery theorem distinguishes them?

**T2.** The path distinguishes the three I commands. At a known site B reassociates, C exchanges and W or S leaves a copy available to the inverse. Adding the one-step balances records copied atoms and charges the spent head. Undoing the tail first puts the next inverse back at its own site.

**T3.** Keep the path and opcode public but fire K. With a fixed survivor, the output loses the entire last argument. If two originals share a tag as well as an output, a decoder would have to return two different values on one input. Three originals need at least two bits. A joint choice of 27 needs five.

**T4.** Numbering members of a fibre reaches the bound. For a nonempty fibre of size \(m\), the least fixed width is the least \(b\) with \(m\leq 2^b\). Keeping the discarded argument in the observation can reduce the fibre to a singleton. The theorem charges distinguishability for the declared observation, independent of any storage format.

**NO_FORCED_LINK.** The finite cancellation, sign and recovery results require different hypotheses. They imply neither global RH nor a law of physical energy. The [verification receipt](LEAN4_WAVE5_RECEIPT.md) separates arithmetic checks from pending kernel verification.
