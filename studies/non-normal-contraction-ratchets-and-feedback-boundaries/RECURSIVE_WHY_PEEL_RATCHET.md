# Why retracing and feedback work

## T1-T4 false-bedrock sieve

Each chain tests an apparent obstacle in four ways. T1 checks a prototype by exact substitution to exclude a numerical artifact. T2 changes basis, metric or measured quantity. T3 tries a dual construction, inversion or quotient that could bypass the obstacle.

T4 identifies the hypotheses under which the remaining obstruction has a proof. Letters refer to the [proofs](NON_NORMAL_RATCHET_REPORT.md). The [source companion](NS_DEC31_BARE_OPERATOR_SPEC.md) records the wider survey. A finite replay checks the examples within each chain.

## 1. Why can dissipation increase a measured norm?

* **T1.** At $(r,t,s)=(3/5,1/5,3)$ start from the second basis vector. The shear creates a large first component. The first coordinate is $3$ before damping and $6/5$ after reversal. The retained fraction is $2/5$. The final first coordinate alone exceeds the initial norm.

* **T2.** In transport coordinates the Euclidean unit ball becomes an ellipsoid with metric $H=U^{-T}U^{-1}$. A diagonal contraction may send a point outside that ellipsoid.

* **T3.** Erase the differential damping, set viscosity to zero, or replace the shear by a rotation. Every gain disappears. A symmetric positive-definite transport can still expand. Halve both damping factors and the same ratio can fall below threshold.

* **T4.** A negative direction of $H-DHD$ is necessary and sufficient. For a shear the sign of $(1-r^2)(1-t^2)-s^2(r-t)^2$ settles the question, including equality. A3 and A4 require a specified rate law to optimize the pause. In A4 reversing the two rates can move the entire gain interval away from zero.

## 2. Why does a successful pass fail to grow when repeated?

* **T1.** Run the same loop twice. The intermediate transport and inverse cancel, leaving a single conjugate of $D^2$.

* **T2.** Replace the gap between passes by a rotation. The singular direction of the output can become the next input.

* **T3.** A quarter turn at the first example changes the characteristic polynomial at one to $-2/25$. The unchanged loop has spectral radius $3/5$. Isotropic damping makes the rotation powerless.

* **T4.** C4 proves that the largest spectral radius over proper rotations equals the original operator norm. Alternating the transports $U$ and $U^{-T}$ realizes $R^TR$, with exact cancellation at zero viscosity. The second transport is an extra resource.

  The source companion proves why the inverse adjoint need not itself come from a projected displacement. A finite-dimensional construction says nothing about closing all scales of Navier-Stokes IV or tracking the aligned profiles of V.

## 3. Why can a correct arithmetic answer coexist with wrong borrowed bits?

* **T1.** A clean-scratch XOR query specifies its result on one slice. Change the permutation away from that slice by a controlled scratch flip. Every clean test still passes.

* **T2.** For arbitrary words, factor out the intended diagonal operation before observing the borrowed register. A5 gives the exact defect $D^{-1}U^{-1}[D,U]$.

* **T3.** At width three try $s=1,3,4$. Only the last restores every word. Both of the last two give real gain. A many-to-one truncation can also lose information with no inverse available.

* **T4.** The all-word test is $2^w\mid2s$ in the stated ring. More generally a deterministic continuation must distinguish inputs requiring different final words. A vanishing defect on a chosen readout need not establish injectivity of the entire implementation.

## 4. Why can disjoint regions be steered independently?

* **T1.** Request interior drops $(1,-1)$ in the two balls. Boundary values $(12,-12)$ produce them.

* **T2.** Eliminate the interior by the weighted Laplace equations. The two rows of the resulting map are the responses seen by the target.

* **T3.** Keep the balls disjoint and replace both contact pairs by $(3/2,3/2)$. Every attainable drop pair lies on the diagonal.

* **T4.** Full row rank is exactly the ability to prescribe every pair. A fixed passive extension with no independent boundary inputs cannot deliver that control. B1 accounts for the two external values explicitly.

## 5. Why can an unstable direction protect the target?

* **T1.** Fix the same hidden and target coefficients $5/4$ and $1/4$. The third unit-step sample changes from $21/16$ to $13/16$ under feedback. Flipping the sign gives $29/16$.

* **T2.** Separate internal roots, constant-input gain and interval sums. One characteristic polynomial controls the first two. A telescoping difference controls the third.

* **T3.** Below the lower stability boundary a root escapes through one. At the upper boundary the product of roots reaches one. Even between the boundaries an oscillation at a quarter cycle per tick is transmitted more strongly. Perturb the extra input coefficient by $\epsilon$ about its cancelling value and the limiting unit-step output becomes $-g\epsilon/(g-L)$.

* **T4.** B2 requires $L<g<V$ for stability and $2L<g<V$ for improvement with $c=0$. B3 gives bounded sums for every bounded input exactly at $gc=1-a$ within the stable interval. A device may be arbitrarily close in constant gain and still fail the interval test. At every $c$ some frequency incurs extra gain by the first three coefficients of the transfer ratio. These are fixed-tick formulas.

## 6. Why does the feedback transfer to some recurrent systems?

* **T1.** Read the first coordinate of the returned mean-drop signal. At $e^{-\nu}=1/2$, the C1 port turns $9/8$ into a feedback gain of $1/2$.

* **T2.** Apply a nonsingular change of state variables to the transition, input and output simultaneously. Every observed sample is preserved.

* **T3.** Append a doubling state invisible to the output. All input histories produce exactly the same readings. Internal stability is destroyed.

* **T4.** A compatible state map, input map and output map prove transfer of observations. Stability also tests the invisible kernel. For an unmeasured trained system the verdict is **NO_FORCED_LINK**.

## 7. Why do scalar restorers preserve the wrong projection?

* **T1.** The scalar corrections in Navier-Stokes I and Vacuum I fix two symbols with zero first derivative. C3 spells out the coordinate change and the restriction to real values.

* **T2.** Both corrections send the idempotence error ideal into its square. Thus starting from an idempotent modulo two, two rounds suffice modulo eight.

* **T3.** Perturb the upper-right entry of $\operatorname{diag}(1,0)$. The whole resulting family remains idempotent. The error in the entry survives every round.

* **T4.** The derivative on matrices kills the within-block perturbations and preserves the cross-block ones. Improving the accuracy of the eigenvalues cannot repair the chosen basis. Vacuum IV's fixed-input stability estimates involve additional structure described in the source companion.

## 8. Which cross-family exclusions survive?

* **T1.** The arithmetic tensor curve uses motion of individual modifications and alternating tensors. The Newtonian approximation theorem accepts symplectic targets. Each supplies an explicit operation to test.

* **T2.** Compare the determinant polynomial and the integral equivalence class of the cleared matrix. Separately, augment a proposed dissipative map with the inverse transpose on conjugate coordinates.

* **T3.** Two integer shears have identical arithmetic observations and opposite gain decisions. Dropping the conjugate action from the Newtonian target violates volume preservation. Exact scratch cleanup from zero does not guarantee restoration of arbitrary scratch. A permutation preserving the full clean slice also preserves its complement, but can permute that complement nontrivially.

* **T4.** Arithmetic reconstruction requires an observation sensitive to the metric. Geometric analogies to shtukas do not identify the available morphisms or settle fullness. Symplectic approximation requires a symplectic target and a stated tolerance. A claim of exact gravitational implementation exceeds those hypotheses.

## Testing the proposed explanations against each other

**Q1. Is there a universal attractor?** Drop the choice of observation and the proposed unification fails. A strictly damped fixed conjugate converges to zero, each tilted idempotent in C3 remains fixed, and a stable driven feedback loop follows its input.

Even with identical eigenvalues, the arithmetic example changes the gain by changing the frame. The common test asks what is observed after a specific transformation and which initial states must agree.

**Q2. Where is the erasure boundary?** A5 over the word ring keeps every full state distinguishable, even when the specified inverse fails. A different inverse can recover it. A collision of two full states requiring different answers blocks every deterministic continuation.

A readout collision alone blocks only continuations that use that readout exclusively. In B1 the boundary difference disappears when both contacts coincide. In B2 a disappearing difference can be deliberate, since the mean rejects the stable hidden mode.

That distinction determines whether lost information matters.

**Q3. Which dual operation changes the conclusion?** Keeping $U$ fixed cancels intermediate transports. Using $U^{-T}$ on the second pass gives $R^TR$ instead. The exact collision of these predictions at zero viscosity makes the inviscid control alone inconclusive.

For the prototype, $\|Re_2\|^2=37/25$ so the paired spectral radius is at least $37/25$, while $\rho(R^2)=9/25$. The inverse transpose also appears in a symplectic lift. There it acts on a simultaneous second coordinate. In C4 it chooses a successive transport.

Changing between these compositions changes the theorem.

**Self-peel of the gain explanation.** Noncommutation is necessary for one-pass gain. A5 at $s=1$ falsifies sufficiency. Normality of the transport fails as a substitute by A1. Even requiring no gain of $RD$ for every diagonal damping fails to force $[D,UU^T]=0$ by A2.

First-order decay at zero does not settle the higher-order response of $RD$ either. The reversed example in A4 is contractive initially and expands later. The surviving certificate is the signed Gram inequality at the actual damping and with the actual order of factors.

**A falsifiable extension.** Given only a subspace of allowed first-pass inputs $E$ and an allowed second transport $V$, measure the two passes on the same states. With $B=V^{-1}DV$ the minimum set of data for the proposed adjoint action on $RE$ is equality $BRv=R^TRv$ on a basis of $E$.

A single failed basis test rejects exact agreement there. Passing it implies growth under repeated pairs on $E$ only with an additional argument, for example an eigenvector in $E$ of $R^TR$ with eigenvalue above one. The source companion rules out realizing the full inverse adjoint by a second nontrivial compactly supported projected displacement.

It leaves this restricted action open.

## Replay scope

**Trust boundary.** The exact prototype checks are local to the [primary program](ns_ratchet_and_feedback_engine.py). Retracing and reverse order begin at `ns_ratchet_and_feedback_engine.py:81` and `ns_ratchet_and_feedback_engine.py:151`.

Word restoration starts at `ns_ratchet_and_feedback_engine.py:212`. Harmonic transfer, stability and interval sums start at `ns_ratchet_and_feedback_engine.py:241`, `ns_ratchet_and_feedback_engine.py:268` and `ns_ratchet_and_feedback_engine.py:307`.

The joint design, frame and flat-polynomial tests start at `ns_ratchet_and_feedback_engine.py:355`, `ns_ratchet_and_feedback_engine.py:377` and `ns_ratchet_and_feedback_engine.py:425`.

The primary engine compares Gram roots against the strict determinant inequality on $8^2\cdot21$ shear triples. It checks 12,276 word traces, all 81 drop pairs in $\{-4,\ldots,4\}^2$, 9,280 stability triples, and 21 nonempty intervals on each of $3^6$ signed drives.

The joint test takes 360 triples. The rotation test takes 66 cases. All 2,048 matrices modulo eight that are idempotent modulo two receive all four ordered pairs of polynomial updates. All comparisons use integers or rational numbers.

No enumeration certifies source proofs or replaces the universal arguments.
