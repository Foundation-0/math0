# Independent audit of the finite shift and trace models

The finite statements in the report survived the tests below with the clarified hypotheses on realizations. The verifier uses only standard-library integers and rational numbers. It reads no data files, imports no project code and does not run another verifier. Its inputs are the mathematical statements, the stated finite ranges and the published census totals. It computes the totals before comparing them. The case proofs in the report and specification carry the unbounded claims.

## Shortness, duality and the order of legs

Over the binary field, represent each subspace of a three-dimensional space by its set of vectors. For each row of a pair of flags the jumps of
\[
 \dim(P^i\cap Q^j)-\dim(P^{i+1}\cap Q^j)
\]
recover its joint weights. All 126,025 ordered pairs of flags with four intermediate levels pass orthogonal reversal. For each of the 512 operators, kernels of the cubes of \(T\) and \(T-I\) give the two linear primary components. A residual component must be simple because it has dimension at most three and no linear factor. This gives an allocation prediction independent of trying the candidate flags.

| Test | Exact result |
|---|---|
| 89,600 one-sided instances | 4,064 empty, 21,564 singletons, 63,972 with multiple flags |
| 29,400 invertible instances with both directions | 528 feasibility losses, no singleton change |
| Self-dual singletons for the dot product | 2,596 total, including 356 with self-adjoint operator |
| All two-dimensional matrices at \(p=2,3,5,7,11,13\) | 46,325 projective line counts agree with the eigenvalue test |

For \(k[u]/u^2\), multiplication by \(u\) and by \(1+u\) fix just the line \((u)\) in the sense of inclusion. With \(1+u\) the tolerance change \(0\to1\) admits all \(p+1\) lines. Dimension two and one proper level are minimal. Changing the perfect residue Gram to the identity preserves the count but moves the perpendicular of \((u)\) to \(k1\) as a vector line. For observed inclusion the regular trace admits every line. Its radical has dimension one at odd primes and two at two. The rank-one form \(a_0 b_0\) also tests a one-dimensional radical in characteristic two.

The order in the jet source is \(\operatorname{pos}(P(\mu/t),P(\mu))\). The crossing interval is \((a,ta]\). Including \(a\) produces the wrong type at the cut itself. The finite line calculation tests incidence and endpoints. The source predicate separately has a characteristic-zero hypothesis, scale data and the seventh field *algebra*. **NO_FORCED_LINK** from these flags to a unique arithmetic lattice, a height or a trace axiom.

## Pairing and differential controls

The residue check evaluates multiplication on each basis element and takes the diagonal sum. The determinant tests include repeated roots, 1,128 condensations and 3,384 borders. With \(g=X^2,w=1\) the first minor is zero and the full determinant is \(-1\). Moving the leg from zero to one changes the modified determinant from zero to \(-1\).

Multilinearly expanding Wronskians gives individual exponential terms with Vandermonde coefficients. Differentiating \(\tau_x=W\tau\) recursively gives the KdV residual using rational arithmetic. All 95 invertible examples with paired roots passed, including modified rows. The unpaired row with roots 1 and 2 and coefficients 1 and 2 gives residual \(-4\) at the origin. **NO_FORCED_LINK** from condensation to a differential reduction or a global curve.

The trace test requires a field and parity-preserving actions for nilpotent ideals to disappear under supertrace. The square-zero ideal \((p)\) acts on a free line over \(\mathbb Z/p^2\) and has a member with trace \(p\). Over \(\mathbb Q\), the matrix with rows \((1,1),(-1,-1)\) squares to zero but mixes parities and has signed diagonal sum two. A scalar on one even and one odd coordinate has zero supertrace even when the ordinary trace separates the scalar algebra. The restricted reverse test only sees the forward image modulo its intersection with the reverse annihilator. Scalar matrices in dimension two miss rank-one projectors. **NO_FORCED_LINK** from separation, a Lefschetz isomorphism or agreement of two-site prices to fullness or global descent.

## A denominator computation without Fourier inversion

Put \(g=\Phi_m\), \(d=\deg g\), \(R=(X^m-1)/g\) and \(C_s=\lfloor g/X^{s+1}\rfloor\), the polynomial part for \(0\le s<d\). Then
\[
 \lambda(X^i C_s)=[i=s]\quad(0\le i<d),\qquad
 X R g'=m\pmod g .
\]
For the first identity expand \(X^i C_s/g\) at infinity. The discarded negative powers in \(g/X^{s+1}\) contribute order at most \(-2\) after multiplication by \(X^i/g\). The second identity follows by differentiating \(Rg=X^m-1\). Hence the columns \(XRC_s\bmod g\) form an integral matrix \(U\) with \(HU=mI\), for \(H_{ik}=c_m(i+k)\). The program checks this product and computes
\[
 B=Uv=m b_j,\qquad v_i=S(i,j;m),\qquad
 D=m/\gcd(m,\text{all integer entries of }B).
\]
Here each row of \(B\) uses the power basis in a separate coefficient variable \(Z\). No predicted denominator enters the computation. A search over positive integers then compares \(D\) with the first \(t\) satisfying \(m\mid24jt^2\).

**Local refinement.** For \(p^a\parallel m\) put \(M=m/p^a,\ e=\varphi(p^a)\). Remove the common integer factor \(p^k\) from all rows of \(B\), with \(k\) maximal. In \(\mathbb F_p[Z]\) compute the gcd of the resulting rows and \(\Phi_m\). In every tested case this gcd is exactly \(\Phi_M^r\), \(0\le r<e\). This checks equality of the minimum at every prime above \(p\). Indeed \(\Phi_m\bmod p=\Phi_M^e\) and \(\Phi_M\bmod p\) is squarefree. At a primitive root \(\alpha\beta\) with factors of orders \(M,p^a\), the value \(\Phi_M(\alpha\beta)\) has valuation \(1/e\) by its first-order expansion at \(\alpha\), whose derivative is a unit. Each row divisible by \(\Phi_M^r\bmod p\) thus has valuation at least \(r/e\) after removal of \(p^k\). At each prime some quotient row is a unit by the gcd test. Hence the measured denominator depth is \(a-k-r/e\).

All 1,830 interpolants through modulus 60 passed both tests, with 244 integral. Unit phase one also passed at \(64,81,125,128,169,243,256\). The first nonintegral modulus is 5. Depths at \(5,9,16,25\) with phase one are \(1/2,1/3,1/2,7/10\). At 25 the entire cokernel needs two digits but this class needs one.

## Sharpness and loss of information

The 73,810 phase triples through 60 pass reality, saturation and the nonzero-spin Ramanujan maximum. There is a direct saturation proof independent of trace denominators. If all exponents agree, comparing \(1,-1\) forces \(2(s+j)=0\bmod m\). Then \((s+j)(a-1)=0\bmod m\) for every unit \(a\), since units are odd for even \(m\). The remaining condition is \(j(a^2-1)=0\bmod m\) for all units. Reduction on units is onto by the Chinese remainder theorem. All units square to one precisely at divisors of 24, as witnessed by 2 at primes above three and at 9, and by 3 at 16. Reversing the argument proves sufficiency.

At \(m=5,j=1\), scramble the inverse labels to the identity. This preserves the zeroth moment and product of weights. It changes the least denominator from 5 to 1 and makes spin 4 saturate. The verifier separately expands 198 weighted determinants in cyclic group rings before cyclotomic reduction. The determinant cannot recover the prescribed class.

A common nonzero spin equal to the least common multiple through 60 saturates all 60 initial Ramanujan bounds and fails at 61. The infinite supremum follows from the tail estimate in the report. The scalar weights \(a/4,3a/8,7a/16\) have identical arithmetic arrays at fixed spins and different rate comparisons. **NO_FORCED_LINK** to optimality of the analytic cut, positivity or uniqueness of completion. The supplied existence statement allows varying threshold multiplicity.

## Lifting and the finite boundary

The scaled Gram rank modulo \(p\) fixes the number of smallest Smith exponents. The exact discriminant accounts for all remaining valuation, forcing each remaining exponent up by exactly one. Direct kernel and image enumeration checks 34 reductions. Dual tests on moment vectors at moduli 3, 5 and 8 detect their class orders. Computing the obstruction on the kernel and projecting to the cokernel gives ranks \(p-2,p\) at \(p,p^2\) for all six primes. The derivation \(X\mapsto1\) for \(X^p\) fails to lift already at two. For \(\Phi_p(1+X)\) at odd primes, two factors reducing to positive powers of \(X\) would have constant product zero modulo \(p^2\), contradicting constant term \(p\).

The three-coordinate projections of the common-residue quotient pass at 2, 3 and 5. The infinite obstruction uses continuity. Finite-support elements are torsion and dense in the residue kernel, so integral continuous functionals factor through a residue field and vanish. Separate finite lifts need not be compatible. In the supplied papers XI gives the normalized sum of surviving digits, XXV gives the lifting test and this profinite example, and XXIX uses additional category hypotheses for lifting a projector. Taking the minimum of surviving digits is a separate Smith calculation. **NO_FORCED_LINK** from a total image size or an isolated finite lift to that global conclusion.
