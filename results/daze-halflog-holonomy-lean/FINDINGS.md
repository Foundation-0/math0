# DAZE hint · Executive findings

**Verdict.** The local half-log law is exact. The visible single-valued operators do not implement its odd sign by analytic continuation. The original spectral connection and reconstruction into $\operatorname{Dom}H$ remain unverified in the supplied materials.

* At order $m$, $\sqrt{\Lambda}$ returns with $(-1)^m$. A real symmetric half-angle eigenline realizes it. A spatial AB seam gives $(-1)^n$ for $n$ physical turns. A pullback identifying the two windings is needed.
* In the finite delay graph, $\operatorname{ord}D_V=k-d$ with $k$ physical modes and $d$ reference modes. $D_{-I}=1$. For $V=1,z=-1$ a simple pole gives a negative half-sign **without a mode**.
* A $-1$ eigenvector of the genuine Cayley transform of $H-tI$ reconstructs an eigenstate. A sign or a boundary determinant limit alone cannot do that.
* In a rank-one infinite graph, the determinant limit can vanish while the only candidate has infinite mass. At nonresonant heights a zero limit plus finite radial slope is necessary and sufficient. Dense seam poles can obstruct any meromorphic spectral loop even with a state.
* The pole, archimedean factor, arithmetic specificity and independent unit requirements all remain. W-5 adds blindness to even orders and unobserved nonreal pairs. A reciprocal Dirichlet polynomial preserves simple line signs while adding roots at real parts $1/4,3/4$.
* Signed Pascal reversal, the triangular involution and the Krawtchouk–Cayley identity are exact. With $\Delta_h=I-T_h$, the first nonzero $\lim_{h\to0}h^{-r}\Delta_h^r f(t_0)$ gives the full order. At the double zero of $t^2$ the first difference is $-h^2$, so lower differences need not vanish at fixed mesh. Center the stencil for exact step parity.

**Verification.** [2,217 exact Python checks](verify_daze_hint.py) passed all three isolated modes byte identically with PYCACHE=0. [Lean 4.36.0](DazeHintOperators.lean) verified 51 Init-only algebraic theorems, zero unfinished proofs, standard axioms only. Build and fresh kernel replay both returned 0. The analytic results are paper proofs for the specified models.

**Suggested peer reply, unsent**

The local half-log and signed reversal calculations agree exactly. Could you specify the horizontal equation over the spectral loop and show how its lift compares with the square-root line? For the state step, could you give the nonzero trace, domain and finite-mass estimate for the reconstructed wave, keeping the physical and reference multiplicities separate? Those would distinguish an eigenstate from a sign shared by a reference pole.
