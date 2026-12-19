# Follow-up questions

Each row names what the reduced quotient makes testable and the result that would kill the proposal.

| Question | Why it is now in reach | Kill test |
|---|---|---|
| Can four sites in convex position give three local minima? | Minima of $\widetilde F$ are exactly those of $V_\alpha\vert_\Pi$ (Theorem 3), and $\widetilde F$ is real-analytic on the open hull, so a chord or Morse argument can be run on $\widetilde F$ instead of on $V_\alpha$. The rhombus and tuned-square wells of the [simplex study](../riesz-simplex-open-questions/README.md) already give two. | A convex quadrilateral with three strict minima of $V_\alpha\vert_\Pi$, certified by rational interval boxes. |
| Are local minima nondegenerate when the sites are dependent? | Theorem 2(4) transfers nondegeneracy between $V_\alpha\vert_\Pi$ and $\widetilde F$. The paper's Proposition 7.3 uses fourth derivatives along straight chords in $\lambda$, which leave the critical section, so it does not transfer as it stands. | A dependent configuration with a degenerate local minimum, for instance in a one-parameter family whose Hessian determinant has a double root at a minimum. |
| How large must the fiber residual be between two minima? | Theorem 2(2) writes $d^2F$ at each end of a chord as the reduced curvature minus the residual $\frac1{dJ}\sum_i\frac{R_i}{\lambda_i}(u_i-u_i^*)^2$. If the paper's chord inequality (5.13) holds on the full simplex, two PSD critical points need a residual sum larger than both reduced curvatures plus the chord bound. The simplex study checked this on the tuned square. | A pair of PSD critical points on dependent sites whose residual sum falls below that threshold, which would show that (5.13) does not transfer. |
