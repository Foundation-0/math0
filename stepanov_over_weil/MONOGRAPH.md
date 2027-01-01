# Stepanov over Weil

## How one polynomial couples many local conditions

A polynomial of degree at most \(d\) has \(d+1\) coefficients. Asking for \(m_a\) vanishing Taylor coefficients at each distinct site \(a\) gives \(Y=\sum_a m_a\) homogeneous equations in that **same vector**. Over the rationals the engine proves the exact threshold

\[
 \exists F\ne0,\quad \deg F\le d,\quad
 T^{m_a}\mid F(a+T)\text{ for all }a
 \quad\Longleftrightarrow\quad Y<d+1.
\]

This explains both the power and the limit of interpolation. An excess \(Y>d\) becomes useful when a separate construction forces the jets under a hypothesis about the sites. Choosing one independent equation per jet cannot by itself produce this excess.

### Theorem map

Every entry is in [the standalone module](StepanovOverWeilEngine.lean). The rational and modular representations are separate.

| Lean declarations | Exact conclusion |
|---|---|
| `Linear.kernel`, `Linear.matrixKernel` | Every rational homogeneous system with \(N<M\) has a nonzero solution supported in the first \(M\) slots. Rows need not be independent. |
| `RatPoly.Jets.taylorDvd`, `factorDvd`, `ceiling` | The low translated coefficients vanish exactly when the corresponding linear power divides the polynomial. Distinct sites give \(Y\le\deg F\) for \(F\ne0\). |
| `RatPoly.Jets.globalSection`, `coupledCriterion`, `sharp` | The threshold above holds, and the least attainable degree is \(Y\). |
| `RatPoly.bezout`, `greatest`, `copIff`, `repeated`, `radicalMul` | A greatest common divisor exists up to units, repeated powers contribute to it, and radical degrees add on coprime nonzero products. |
| `RatPoly.wronskian`, `wronskian_ne`, `wronskian_dvd`, `mason` | Three Wronskian presentations, non-vanishing, simultaneous divisibility and both forms of polynomial abc. |
| `RatPoly.polynomialFermat`, `sharpMason`, `exponentTwo` | Fermat for \(n\ge3\), equality in abc for every positive monomial exponent, and the coprime exponent-two identity. |
| `Curves.taylor_identity`, `shift_iff`, `multiplicity_ceiling`, `uniform_ceiling` | Over every prime residue field, distinct canonical sites and a nonzero leading residue give \(Y\le d\), hence \(m|S|\le d\) for uniform orders. |
| `Curves.frobenius_separation`, `nonzero_sections`, `twist_bracket`, `elliptic_bounds`, `quintic_bounds`, `exact_counts` | Disjoint exponent blocks, monic witnesses, two-sided inequalities and exact counts in the table below. |
| `Linear.spectralUnion`, `spectralFloor`, `unchangedAway`, `noCancellation` | Rational point spectrum localises, a uniform floor persists, and independent positive contributions cannot cancel. |
| `RatPoly.Jets.separation`, `residual`, `Linear.defectBudget`, `trap`, `coerciveTrap` | The two kernel conclusions hold together. The signed degree budget rules out excess and, with a strictly positive floor, saturation. |

### Elimination and multiplicity

Eliminate the last row inductively. If it detects a solution \(u\) of the preceding rows, forbid one coordinate where \(u\) is nonzero. The shortened system still has more variables than rows. Its nonzero solution \(w\), extended by zero, is independent of \(u\). Subtract the unique multiple of \(u\) that kills the last row. This proves existence over \(\mathbb Q\) without a height estimate.

Horner substitution supplies the actual jet rows. Removing \(X-a\) preserves the orders at \(b\ne a\) because the translated factor has invertible constant term \(b-a\). In prime characteristic, successive monic divisions give Taylor coefficients without factorial denominators.

The proof uses commutation of the divided differences and coprimality of \(p\) with the nonzero distance between representatives. This also covers orders at least \(p\).

### From the Wronskian to Fermat

Rational polynomials are finitely supported coefficient sequences. Convolution gives the product and its leading term. The degree of zero is set to zero. Leading-term cancellation shows that a nonzero Bézout combination of least degree divides both generators.

Classical choice selects a gcd, whose degree is independent of its unit factor.

Write \(R(P)=\gcd(P,P')\) and \(r(P)=\deg P-\deg R(P)\) for \(P\ne0\). The product rule gives \(Q^j\mid R(P)\) when \(Q^{j+1}\mid P\). For coprime \(A,B\), the two products \(R(A)R(B)\) and \(R(AB)\) divide each other. In the harder direction \(R(AB)\) divides both \(A^2R(B)\) and \(B^2R(A)\). Combine these using Bézout for \(A^2,B^2\).

Take nonzero polynomials \(A,B,C\) satisfying \(A+B=C\) with \(A,B\) coprime and positive maximum degree \(D\). Then

\[
 W=AB'-A'B=AC'-A'C=CB'-C'B.
\]

If \(W=0\), coprimality forces \(A\mid A'\) and \(B\mid B'\). Strict degree drop forces both derivatives to vanish. Characteristic zero makes all three polynomials constant. Thus \(W\ne0\).

Pairwise coprimality lets the three divisors \(R(A),R(B),R(C)\) divide \(W\) jointly. Each presentation bounds its degree strictly below the corresponding sum of two degrees. Consequently

\[
 D+\sum_{P=A,B,C}\deg R(P)<\sum_{P=A,B,C}\deg P,
 \qquad D+1\le r(ABC).
\]

Equality holds for \((X^k,1,X^k+1)\), \(k\ge1\). For \(A^n+B^n=C^n\) the repeated-power lemma gives \(r(P^n)\le\deg P\). Hence \(nD+1\le3D\), impossible for \(n\ge3\). At two, \((X^2-1,2X,X^2+1)\) works.

### Concrete double covers

For \(y^2=u(x^e-bx)\), use \(u=1\) and a nonsquare \(v\). The odd degree gives one point at infinity. In these examples \((e-1)b\ne0\pmod p\), which excludes repeated branch roots by the derivative test. Each side has three rational branch points. The elliptic benchmark \(E_5\) has bad reduction at five, so the first row uses a different cubic.

| \(e,b\) | \(p\) | \(v\) | Count | Twist | Degrees of the two auxiliaries |
|---|---:|---:|---:|---:|---:|
| 3, 1 | 5 | 2 | 8 | 4 | 6, 0 |
| 3, 25 | 7 | 3 | 8 | 8 | 6, 6 |
| 3, 25 | 11 | 2 | 12 | 12 | 12, 12 |
| 3, 25 | 13 | 2 | 20 | 8 | 24, 6 |
| 3, 25 | 17 | 3 | 20 | 16 | 24, 18 |
| 3, 25 | 19 | 2 | 20 | 20 | 24, 24 |
| 3, 25 | 23 | 5 | 24 | 24 | 30, 30 |
| 5, 1 | 7 | 3 | 8 | 8 | 6, 6 |
| 5, 1 | 11 | 2 | 12 | 12 | 12, 12 |

`sectionPoly` searches directly from \(f=u(X^e-bX)\) by cubing the monic Euclidean output for \(X^p-X\) and \(f^{(p-1)/2}-1\). This construction takes no list of points.

For every case the kernel checks the output against \(\prod_{a\in S}(X-a)^3\), with \(S\) the split unramified abscissae. The proof separately checks three Hasse coefficients, successive divisions, the leading one and the degree budget.

Writing \(n=i+pj\), \(0\le i<p\), gives a unique slot in \(\sum c_{ij}X^i(X^p)^j\). The leading coefficient survives even for degree exceeding \(p\).

The fibre tests give \(N=4+2|S|\) and \(N+N_v=2(p+1)\). With \(d\) the auxiliary degree, \(3|S|\le d\) and \(2d+9\le3(p+H)\) yield \(N\le p+1+H\). Apply this also to the twist to obtain the lower bound.

Each chosen \(H\) satisfies \(H^2\le4p\). Thus \((N-p-1)^2\le4p\) in all nine examples, including the two genus-two samples.

These are finite certificates. The degree budget is checked case by case, and the method still enumerates fibres for verification.

### What the diagonal obstruction says

A nonzero eigenvector of a direct product has a nonzero coordinate block. Its eigenvalue already occurs there. For zero-preserving blocks the converse follows by extension by zero.

A change at one site leaves the other outputs unchanged. The spectral assertion concerns rational eigenvalues. The separate quadratic-form comparison simply sums given local bounds.

Neither assertion supplies an analytic spectrum or an infinite determinant.

Take positive active mass \(M\) as the detection condition, with unit quantum for positive integral mass. A lower bound supplies \(cM\le U\) for \(c>0\), and an upper bound supplies \(U\le d-Y\) on the same test. Thus \(cM+Y\le d\).

The polynomial instance \(U=d-\deg F\) automatically gives the upper estimate and non-negativity. Excess is impossible, and saturation is impossible if an independent positive floor holds. No such strict floor is assumed for arbitrary sections.

A separate construction on finite jets separates binary kernel existence from geometric realisation. Here translation proves realisation over the rationals.

An argument with a fixed vector distinguishes summability from a shared coefficient vector. The comparison concerns this structural distinction only.

A bare factorisation on the prime diagonal supplies no shared coefficient vector. A Weil argument with additional global geometry lies outside this obstruction.

The results establish polynomial abc over the rationals, finite prime-field certificates and a comparison of operators. They imply no unconditional integer abc, general motivic Riemann hypothesis for \(\mathrm{GL}_n\), effective number-field Subspace Theorem or BSD assertion.
