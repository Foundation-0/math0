# Recursive why peel for the finite square

Read each row left to right. T1 names a claim worth trying to break. T2 fixes its objects. T3 supplies the missing hypothesis. T4 states the smallest proved conclusion and what remains open. Section references are to `INTEGRAL_SPECTRAL_GESTALTEN_SYNTHESIS.md`.

| T1 · Seductive or misleading label | T2 · Actual formal representation | T3 · Conditional implication | T4 · Certified bedrock fact and open boundary |
|---|---|---|---|
| Three axioms are absolutely minimal | A square, lists of rational labels and a matrix pairing | Allow each predicate to fail in the same signature | Section 6 gives three rank-one independence witnesses. No absolute lower bound on axiom counts. |
| Every measured clock is integral | Ranks of images in \(Q/\pi Q\) | Require integral labels and calibrate every integer cut to the DVR filtration | Mixed differences recover Smith jumps in a split basis. Half grading preserves balance and violates the height bound. |
| A KdV pole is a removable singularity | H1 transport with \(y=1/W\) and intermediate wave | Require the displayed auxiliary faces, unit spectral differences and regular alternate path | The wave really has a pole of depth \(e\). Its two-step endpoint and inverse transport are regular at that pole. No general spectral sheaf. |
| Commutativity conserves degree | Two path products and four determinant valuations | Flatness equates products. A unit determinant separately fixes each sum. | Setting \(r=0\) leaves degree zero and loses resolution. A flat scalar path can have degree one on its first edge. |
| Any leg type defines an absolute shtuka | Split jets over the rationals, and a separate Galois lattice predicate | Impose disjoint right-closed crossing intervals for every sufficiently small dilation | Three explicit cuts realize the middle type in `ShtukaCondition`. No Frobenius estimates or uniqueness for `ShtukaOf`. |
| A finite square gives a Gestalt | A commuting diagram of matrices | The proposed comparison would require categorical and analytic input | Even an exact type comparison supplies no Stefanich ring or analytic quotient. `NO_FORCED_LINK` |
| Height is tensor rank | Integer flattening, its Gram matrix and the row projector | Use Cauchy-Schwarz plus integer row norms | \(H_2^2\le rH_4,\ r\le H_2\). The pair \((-d,d)\) has fixed rank and unbounded height. |
| Reduction gives arbitrary precision | Nonzero maximal minor with locally low-rank lifts | Require the actual precision at each prime | \(F^2r^r\le H_2^r\) is sharp on \((-2,2)\). Modulo two rank alone fails at precision two. |
| A two-site calculation yields all tensor prices | Matrix rank and the primitive representative | Simultaneous approximations for arbitrarily large common tensor powers give the two-site implication | Ordinary minor estimates suffice there. No multisite admissibility or ultrafilter comparison. |
| Any trace square is positive | The transpose adjoint and normalized matrix units | Use a Gram trace, or a square of a self-adjoint member | \(J^2=-I\) has trace \(-2\), with squared norm \(2\). Duality without positive normalization admits negative height. |
| Signed flow equals height | A pair of conjugate skew slopes | Use orthogonal branch projections and sum their squared norms | Crossings cancel and the two masses add. Oblique contributions \(1,2\) can sum to three for a unit vector. No canonical height or arithmetic zeros. |
| Zero degree forces reflection | The first moment of the signed list | Require rank two per balanced block | The list \((-1,-1,2)\) has third moment six. No general spectral reflection theorem. |
| Local ranks compute synthetic cohomology | A finite two-term localization fiber | Specify the full comparison map before computing a kernel | The repeated and independent pairs of rank-one rows have different joint kernels. No Selmer or compact Tate comparison. |
| Radical defect is the signed jump sum | The quotient of the comparison image onto the nilradical of the marked algebra | Use coprimality, a nonzero Wronskian and the product rule | Signed sum zero, cropped length \(m-1\). Wild and unmarked excess are separate. The characteristic-five power example violates the inequality without separability. |
| The archimedean place is another finite layer | The polynomial chart \(u=1/t\) has a DVR. Integer infinity uses an ordinary absolute value. | Reverse all polynomials at the same height and transform the frames. Over the integers one would need the magnitude estimate of Section 5. | Polynomial infinity contributes \(e_\infty-d_\infty+\mathbf1_{m_\infty=0}\) to affine slack. For \(1+8=9\) the least substitute is \(12>8\). The epsilon estimate is equivalent to integer \(abc\). `NO_FORCED_LINK` |
| Finite verification proves the global claims | Deterministic integer and rational checks | Interpret a checked identity only on its stated inputs | Proofs cover the indicated finite families. No unconditional RH, Langlands, BSD, integer Szpiro or global Weil positivity. |

## Reverse dependency check

* **Why does the positive length count a conductor?** The derivative forces divisibility by \(q^{m-1}\). The first edge has negative entry valuation \(-v_q(W)\) and determinant one. Smith reduction gives a cyclic image of that length. The first coordinate maps onto the nilradical by multiplication by \(\operatorname{rad}(ABC)\). The kernel removes precisely the surplus.

  A single Frobenius can miss a nilpotent layer, as the \(t^6\) factor in Section 5 shows. Without the derivative, the same edge accepts an arbitrary nonzero polynomial and places no constraint on the triple.

* **Why does that image determine the two other measurements?** Each surviving layer in a cyclic image contributes one to the pole depth. The first such layer detects support. Weight the successive layers by \(1,3,5,\ldots\) to recover the square of the depth. Degree copies count residue dimensions.

  This reconstructs the flattening rank and the trace height on the same matrix.

* **Why can a nonflat control pass the height tests?** The first edge has not moved. The image complex and the diagonal readout cannot detect a change solely in the second edge. Testing the two path products separately is indispensable.

* **Why stop here?** Replacing the scalar coefficient field, changing the category of the fiber, or taking a limit requires a comparison map. The boundary table isolates these changes. None is certified by the common finite readout.
