# Why each step is needed

The release is `uncompiled_source`. Apply the four tests in order. A passing finite test establishes only its displayed calculation.

| Test | Operation | Stop condition |
| --- | --- | --- |
| T1. Statement | Read the comparator and recover the exact qualified statement, definitions and active variables. Exhibit an input or check the exceptional case. | Reject a changed type, binder, instance, implicit premise or conclusion. |
| T2. Derivation | Follow the proof backwards to the identity, order comparison or limit that licenses the last inference. Locate its hypotheses in the proof. | Reject an assumed conclusion, a missing side condition or an unresolved dependency. |
| T3. Falsification | Perturb that step or its input. Run the corresponding exact countercheck and the structural mutations. | Reject the test if it accepts the mutation. |
| T4. Scope and replay | Run both independent programs in three modes, then repeat without references. Check the manifest. Separate source evidence from kernel acceptance. | Withhold compiler certification until a serialized build and fresh kernel check pass. |

## HadamardCubeFiber.lean:28-33

**T1.** Inspect the two column identities and the inequality of row indices. In `fibers`, the six cubic exponent strings have both Gram identities. On distinct rows they give a full selected fibre for one cube and an empty fibre for the other.

**T2.** Why can one cancel the selected sum? Conjugating is involutive and the factor a minus b is nonzero. Why is its product with the conjugate sum zero? Each summand is the difference between the second moment and b times the conjugate first moment.

Why do the row moments vanish? A square matrix with a scaled left inverse also has that right inverse. Check `HadamardCubeFiberProof.lean:36-89`.

**T3.** Delete the square Gram hypothesis. The order-six Fourier matrix has selected sum 3. Flip a sign in the cubic matrix to preserve only the square Gram hypothesis and obtain selected sum -1. Repeating a row gives 6. The checker also changes the index size and the inequality between cube values.

**T4.** Enumerating 46,656 sixth-root words yields 90, 720 and 90 valid words at selected sizes 0, 3 and 6 respectively. The independent histogram calculation checks the multiplicities by a different enumeration. A valid word need not extend to a matrix.

## PartialPermutation.lean:67-111

**T1.** The test is over the symmetric group on the original finite type. Read the left coset sum, the mass bound, both squared norms and the real supremum. Uniform probability realizes B = 1. The singleton with one block is admissible.

**T2.** Why is the operator norm controlled? The sum of squared column lengths dominates its square. Why can energies overlap? The small-type projections cover every joint component, since the product of the corresponding degrees cannot exceed the ambient dimension.

Why does the cap apply on the correct side? Inversion followed by the adjoint yields the right projection of the Fourier operator. Why can one use a real supremum? The tableau bound and short diagram code yield a summable majorant.

The Specht index bijection transfers that bound to exactly the selected regular components. Check `PartialPermutationProof.lean:1842-1920,1922-2047,2757-2874,4194-4387,5631-5684,5720-5785`.

**T3.** In `projection`, the S4 left and right maxima are 1 and 1/2. Interchanging the factors of the projected Fourier operator changes the result. The S3 example has squared Hilbert-Schmidt norm one and different initial and final projections. In `diagrams`, replacing the largest antidiagonal index by its maximum occupancy fails for the single row of length two.

**T4.** Corner removal and hook products agree on 1,597 shapes including the empty shape through order 18. The squared degrees sum to the factorial in each order. The finite counts test the estimates. Only the unbounded-order argument in the proof addresses the supremum for every positive real exponent.

## HilbertCrouzeix.lean:115-137

**T1.** Geometry permits the zero space. Only the rational assertion specifies a nontrivial space. The compression input is algebraic, and the local omission of completeness is part of the contract. A finite shift and the zero space exercise the two regimes.

**T2.** Why does the segment of quadratic values cross zero? After translation and rotation the endpoint values are real with opposite signs. A unit phase kills the imaginary cross term and its sign prevents a zero interpolating vector.

Why is the shifted operator onto? Its range is closed by the norm estimate, and the adjoint estimate gives zero orthogonal complement. Why can the ambient operator be compressed? The finite orbit includes every required endpoint. Projection fixes each next vector through degree d.

Why is the denominator a unit? Spectral mapping would send a spectral point to zero, contradicting the pole exclusion. In a subsingleton space the completed tensor is zero by density. Check `HilbertCrouzeixProof.lean:153-373,380-516`.

**T3.** In `geometry`, using the same phase in both cross terms fails. An antipodal pair can have zero midpoint without the sign adjustment. A nilpotent matrix makes the denominator X singular, whereas the shifted quadratic denominator has a verified two-sided inverse. In `compression`, deleting the terminal iterate changes the polynomial value in each sample degree.

**T4.** The rational phase checks use unnormalized directions, preserving the sign and realness under positive rescaling. The shift test checks degree 0 through 2 and an iterate leaving the span. Infinite-dimensional closedness, completion and spectral mapping still require their formal hypotheses.

## DirectCrouzeix.lean:37-38

**T1.** The bound with constant c is a hypothesis. The test uses positive dimensions 2 and 1, degree 1, twice a matrix unit and a singleton linear polynomial.

**T2.** Why does the inequality force 2 at the bottom? The tensor entry has modulus 2, while twice the product of the coordinate lengths is bounded by their squared sum. The maximum is attained and nonnegative. A negative c would contradict the lower estimate. See `HilbertCrouzeixProof.lean:594-666`.

**T3.** The matrix squares to zero and maps a basis vector to a vector of squared length 4. Substituting its spectral radius loses this witness. The rational trial constant 15/8 fails.

**T4.** A successful lower-bound test gives no upper estimate on the class of all matrix polynomials. The structural checker rejects adding the excluded theorem.

## TraceIdealTransportSupport.lean:61-95,134-165,193-195,225-231

**T1.** Test the closed two-sided star ideals and extended traces on three coordinates. Coefficients (0, 1, infinity) separate the zero ideal, supported on coordinate one, from the finite ideal, supported on coordinates one and two.

**T2.** Why does membership of a positive sum imply membership of the summands? The approximate-unit estimate and closedness yield heredity. Why take the closure of the finite square set? Lower semicontinuity does not supply a uniform finite bound along arbitrary approximants.

Why do idempotent weights recover ideals? Finite idempotent values are zero, and lower semicontinuity extends that zero to finite-ideal limits. Why do both ideals transport? Positive scalar limits at zero and infinity are unique and preserved by the cone equivalence. Check `TraceIdealTransportSupportProof.lean:310-447,453-650,690-885,918-1002`.

**T3.** In `traces`, reversing the inclusion for ideal weights fails on the empty and first-coordinate supports. For a coefficient equal to infinity, exact scaling by zero differs from every positive scaling. The residual estimate fails for x = 2, b = 1 and e = 0 after dropping square domination.

**T4.** The tests check 64 coefficient lists, eight idempotent weights and every coordinate permutation. They also test the additive absorption identities in the notes.

In the nonunital algebra of sequences tending to zero, finite truncations of the sequence with entries 1 divided by the square root of the index converge uniformly, yet the sum of squared entries diverges. This example explains the closure issue beyond finite tests.

## Release procedure

1. Use the commands and the two program names in `LEAN4_WAVE3_FORMALIZATION_REPORT.md`. In each environment compare each program's stdout byte for byte across modes. Require successful exits, empty stderr and no bytecode cache.

2. For the portable check, copy just the four modules and two scripts to an empty directory. No comparator or library checkout is needed there. Recheck the same finite examples and all contract and mutation tests.

3. Compare the recorded output hashes and verify every entry of `SHA256SUMS.txt`. Review the independent findings in `LEAN4_WAVE3_ADVERSARIAL_AUDIT.md`.

4. Keep the source status until the pinned environment has accepted the files and a fresh checker has validated the selected declarations. Any source edit requires a new contract review before updating the pins.
