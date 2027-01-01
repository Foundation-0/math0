# Why the finite tests work, and where they stop

Each question is checked against a prototype (T1), a change of representation (T2), a counterexample to a stronger inference (T3) and the precise stopping rule (T4). Section numbers refer to the [proofs](WEIL_LI_POLYA_SPECTRAL_OBSTRUCTIONS.md). The [finite verifier](verify_weil_li_polya.py) and [independent audit](WEIL_LI_POLYA_ADVERSARIAL_AUDIT.md) give complementary checks.

## 1. Which zeros give rational Li sums?

**T1 · Prototype.** Over the five-element field, $y^2=x^3+x+1$ has nine rational points and numerator $1+3T+5T^2$. Its trace is $-3$ and $S_2=-1$. Thus $2-S_2/5=11/5$.

**T2 · Change of representation.** The curve counts give character sums. Passing to multiplication determinants modulo the branch polynomial recovers every numerator coefficient and proves the tail vanishes. On the genus-two example this yields $(1,1,4,5,25)$. Passing from $\alpha$ to $z=\alpha^2/q$ carries reciprocity to inversion. Passing from $z$ to $\rho=1/(1-z)$ carries inversion to reflection.

Newton traces evaluate the resulting Li sums (§§1.1-1.2, 1.5).

**T3 · False-bedrock test.** On the same elliptic curve $\rho=T$ gives $-3$ at index one, and $\rho=\alpha$ gives $-3/5$. Even after choosing the reflected coordinate, substituting $\rho$ for $1/\rho$ in the power gives the wrong sign at index one on the positive real split. The endpoint $(1-2T)^2$ at $q=4$ forces the convention $1/\infty=0$.

**T4 · Stopping rule.** The chosen finite sums are rational and nonnegative at all indices precisely for circle spectra in the stated reciprocal class. Squaring loses the signs of individual nodes. **NO_FORCED_LINK** to raw polynomial zeros or a choice of analytic lifts of $T=q^{-s}$.

## 2. Which obstruction appears first?

**T1 · Prototype.** For $q=4$, $r=11/10$, $c=3/5$ the quartet fails at $W_2$. The first negative two-point minor uses lag 7. The first negative Li value also occurs at 7.

**T2 · Change of representation.** Interpolation on the distinct reciprocal roots detects an off-circle orbit by a negative two-node exchange block. In rational coefficients this becomes a principal-minor search through $W_{m-1}$. In the paired trace coordinate $x=\alpha+q/\alpha$, a Hankel form tests reality and a second form weighted by $4q-x^2$ tests support.

The Li search terminates by simultaneous phase alignment (§§1.2-1.4).

**T3 · False-bedrock test.** A real split passes the unweighted Hankel test. At $(r,c)=(6/5,4/5)$ the bad lag is 4 and the first Li failure is 5. Appending $\pm2i$ to the prototype moves its first Li failure to 10 with the same split. For $c=3/5$ any fixed positive prefix persists for sufficiently close rational perturbations of radius 1, although a later term fails.

**T4 · Stopping rule.** The earliest indefinite truncation, the smallest order there, the globally smallest failing order and the first Li failure have separate definitions. A negative determinant can be made arbitrarily negative by shifting its indices in the rationally scaled matrix. **NO_FORCED_LINK** from a bounded Li prefix or from the split parameters alone to the full spectrum's first failure.

## 3. Does a spectral test control transient growth?

**T1 · Prototype.** For the bidiagonal family with $a=1/2$ and $t=3/4$, the first two defect determinants are $3/4,0$. The third is $-27/256$.

**T2 · Change of representation.** Maximizing the output norm gives the sign test on $I-A^*A$. The tridiagonal determinant recurrence turns it into a nested Sylvester test. At the first zero pivot the previous compression was positive definite. The next determinant is strictly negative when the adjacent coupling is nonzero (§1.6).

**T3 · False-bedrock test.** Keep every eigenvalue and power trace fixed at each size. The three shears $1/2,3/4,1$ give first failure never, at 3 and at 2. For $t=1$ the fourth determinant has returned to positive although the failing two-dimensional compression remains.

**T4 · Stopping rule.** One-step amplification persists with size after the first negative compression. **NO_FORCED_LINK** from eigenvalue moduli or power traces to one-step contractivity of a non-normal operator.

## 4. How far does Jensen hyperbolicity propagate?

**T1 · Prototype.** For $(11,25,29,25,11)$ the three Turán gaps are $306,216,306$. Both cubic discriminants are $1670868$. The quartic discriminant is $-17375440896$.

**T2 · Change of representation.** Root reality becomes a Hermite trace form, then a congruent Bézout form. A separate Sturm count handles repeated roots by passing to the squarefree part. Polarization converts a passing window into a finite multiplier theorem. Differentiation and reversal move down to the two adjacent lower windows (§§2.1-2.3).

**T3 · False-bedrock test.** The prototype breaks the upward implication. A strict determinant test discards the boundary double root and the constant sequence. For $(1+X)^4+1$ all leading minors are nonnegative yet the minor on $\{0,2\}$ is $-16$. Each of the three moment controls has a positive quartic determinant and zero real quartic roots.

**T4 · Stopping rule.** All principal minors, or a full Sturm count with multiplicities handled, decide the specified window. The supremum norm box about $(1,2,5/2,2,1)$ is safe through radius $1/16$, including its unique collision corner. Along $(-1,1,-1,1,-1)$ every sufficiently small increase fails. **NO_FORCED_LINK** from lower windows to the next degree or an infinite multiplier sequence.

## 5. Can adding finitely many primes enforce global positivity?

**T1 · Prototype.** $P_3(2)=3/2$, $P_3(-1)=1/2$, and the four-term Dirichlet polynomial at 2 equals $25/18$.

**T2 · Change of representation.** Geometric series separate the prime cutoff from the exponent cutoff. Completion tests reflection by orders at 0 and 1. The finite product's leading pole determines the eventual Taylor signs. For the global function the theta transformation gives an entire reflection formula and a positive even kernel (§3).

**T3 · False-bedrock test.** The algebraic product identities hold for every finite cutoff. Yet the completed truncation has a pole at 0, a zero at 1 and a negative value at $1/2$. The global completion has equal nonzero endpoint values and a positive central value. Absolute convergence to zeta on $\Re s>1$ leaves that discrepancy intact.

**T4 · Stopping rule.** The finite identities and the convergence bound on each $\Re s\ge1+\epsilon$ are valid. The opposite center signs rule out direct pointwise convergence of these completions there. **NO_FORCED_LINK** from the curve criterion, moment examples, or prime cutoffs to the location of all global zeta zeros.
