# Short flags, residue determinants and the denominator of an inverse phase

A finite shift has two different rigidity tests. The lengths of constant stretches of a flag decide which ranks must be invariant. The elementary divisors of a trace matrix decide which prescribed moments can come from integral multiplication. For cyclotomic moments we determine the exact obstruction for every modulus and phase, including the primes two and three. In particular, the ratio of a twisted Hankel determinant to its ordinary counterpart can be a unit even when the twist requires a denominator.

The scope matters. The supplied study of shtuka legs, §1.2, lists the fields of the source predicate as *low, scale, value, frobenius, short, unique, algebra*. Its separate jet definition supplies the relative positions. Below, low height and shortness are explicitly specified finite conditions. We test trace self-duality as an additional conclusion. Identifying it with the seventh source field, or identifying a single finite flag with the arithmetic fibre, would require extra mathematics.

## Theorem A. A classification of unique short flags

Let \(D=(k^n)^\vee\) over a field \(k\). Use decreasing flags \(P^0=D\supseteq\cdots\supseteq P^{H+1}=0\), extended constantly at both ends. Take \(H\ge0\) common to all flags. For a perfect bilinear form write \(W^\perp=\{y:\tau(W,y)=0\}\), and put \((P^\#)^i=(P^{H+1-i})^\perp\). Set
\[
 d_{ij}=\dim(P^i\cap Q^j),\quad
 m_{ij}=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1},\quad
 \mathrm{pos}(P,Q)=\biguplus_{0\le i,j\le H}\{j-i\}^{[m_{ij}]}.
\]
Then
\[
 m^\#_{ij}=m_{H-i,H-j},\qquad
 \mathrm{pos}(P^\#,Q^\#)=-\mathrm{pos}(P,Q).
\]
Indeed \(m_{ij}\) is the dimension of the intersection modulo the sum of its two next intersections. Its row and column sums are the successive drops. The reversed intersection dimension is
\(n-\dim P^{H+1-i}-\dim Q^{H+1-j}+d_{H+1-i,H+1-j}\).
Taking the mixed difference proves the formula. In particular the sum of positions is \(\sum_{i=1}^H(\dim Q^i-\dim P^i)\). Reversing about different heights \(H_P,H_Q\) adds \(H_Q-H_P\) to each negated position.

At a dilated leg the order used here is \(\mathrm{pos}(P(\mu/t),P(\mu))\). For example take rank two, height one, and intermediate levels zero, a line, a distinct line, zero on consecutive intervals cut at \(1,2,4\), each closed on the right. For \(1<t<2\) the two arguments cross only one cut \(a\) when \(a<\mu\le ta\). The intersection formula gives respectively \((0,1),(-1,1),(-1,0)\), with zero displacement off those intervals.

### Which flags are rigid?

Low height fixes the allowed jet levels \(0,\ldots,H\) and a dimension profile \(r_i=\dim P^i\). We give the budget version below. A single endomorphism \(T\) has one-sided shortness \(s\ge0\) integral if
\[
 T P^i\subseteq P^{i-s}\quad\text{for all }i.
\]
For invertible \(T\) one can also impose this for \(T^{-1}\). The two inclusions together are equivalent to \(\max|\mathrm{pos}(P,TP)|\le s\) (empty maximum zero). Indeed \(\dim P^i-d_{i,i-s}\) sums the entries with row at least \(i\) and column below \(i-s\), and the transposed condition tests the other side.

For each distinct proper rank \(0<r<n\) let its length be the number of indices having that rank. Retain only those of length \(>s\). Write the primary decomposition for the action of \(k[t]\) by \(t=T\) as
\[
 D=\bigoplus_f D_f,\qquad D_f\simeq \bigoplus_b k[t]/(f^{a_{fb}}),
 \quad d_f=\deg f,\quad N_f=\sum_b a_{fb}
\]
over monic irreducibles. For each retained rank \(r\) allocate integers \(0\le c_f(r)\le N_f\) with \(\sum_f d_fc_f(r)=r\). Require them to be nondecreasing in \(r\) for each \(f\). The empty allocation counts once.

* One-sided feasibility is equivalent to having at least one allocation.
* For either shortness convention there is exactly one flag if and only if **every proper rank is retained, there is exactly one allocation, and every component used partially at any rank has just one cyclic summand**.
* In that event the unique flag is explicit. At rank \(r\) take the direct sum of \(f(T)^{N_f-c_f(r)}D_f\) on a cyclic component, and zero or the whole component on all others. For the left adjoint defined by \(\tau(T^*x,y)=\tau(x,Ty)\), this flag is self-dual **if and only if**
\[
 r_i+r_{H+1-i}=n\quad\text{and}\quad T^*P^i\subseteq P^i\quad\text{for every }i.
\]
This last test uses the computed subspaces. In particular \(T^*\in k[T]\) suffices for the adjoint condition. It applies to multiplication with a perfect associative pairing on a commutative algebra.

**Proof.** At the last index of a retained plateau, shifting back by \(s\) stays on that plateau, forcing invariance. For invariant spaces the primary projectors, polynomials in \(T\) by Bézout, split each level. The decomposition displayed above follows by diagonalizing the presentation \(tI-T\) over the Euclidean ring \(k[t]\) and splitting coprime factors. For the diagonalization, use row and column division to clear a pivot, replacing it by any nonzero smaller-degree remainder. If the pivot fails to divide an entry in the remaining rectangle, add its row to the pivot row and divide again. Degrees decrease until the pivot divides the rectangle, then recurse. Each cyclic summand has exactly the submodules given by powers of \(f\), as follows by pulling back ideals. Thus dimensions give the indicated allocations, and filling the summands in any fixed order realizes each nested allocation.

In a noncyclic primary component any strict partial length \(0<c<N_f\) gives two different realizations. Fill one chosen summand of length \(a\) first or last. Its occupied lengths are \(\min(a,c)\) and \(\max(0,c-(N_f-a))\), which differ. Both choices extend to the whole chain. In a cyclic component every length determines a unique submodule.

To fill skipped ranks between invariant bounds \(U\subset V\), work in \(V/U\). Choose any nonzero first vector, then repeatedly append the image of the last vector if independent, and otherwise any independent vector. Each prefix maps into the prefix one dimension larger. Take the required prefixes and their inverse images. At each skipped rank the shift reaches at least the next larger rank, proving feasibility. If there is any skipped rank, the first vector can be chosen outside a previously constructed proper intermediate space, yielding a second flag. This proves the one-sided assertions.

For the two-sided problem \(T\) permutes the candidates. A singleton must therefore be invariant at every level. Any skipped proper plateau could then be replaced freely between its invariant neighbors. At that plateau both shifts land within the larger invariant neighbor. For all other levels invariance suffices. Hence uniqueness again requires all proper ranks retained, where the two problems coincide. Feasibility can differ. Multiplication by a root of \(t^3+t+1\) on \(\mathbb F_8\) over \(\mathbb F_2\) admits a one-sided line-plane flag for \(s=1\). A two-sided plane would contain \(v,Tv,T^{-1}v\) for a nonzero vector on the line. These are independent by the degree-three minimal polynomial.

Finally \(P^\#\) has the required ranks exactly under profile symmetry. Its levels are \(T\)-invariant precisely when the original levels are \(T^*\)-invariant, by perfectness. This proves sufficiency by uniqueness and necessity by invariance.

If low height instead selects a finite list of profiles, for example by bounding \(\sum_{i=1}^H r_i\), exactly one profile must give a singleton and all others must be infeasible. For one-sided shortness the allocation test decides the latter. For two-sided shortness over a finite field one can test existence by enumerating flags. A height cap alone always admits the all-zero proper levels. For \(H>0,n>0\) those levels fail profile symmetry. An unrestricted cap cannot force a unique self-dual flag in this convention.

### Minimal failures and the lattice convention

The split lattice attached to a flag is
\[
 \Lambda(P)=\sum_{i=0}^H z^{-i}P^i[[z]]\ \subseteq D((z)).
\]
The allowed coefficient at \(z^{-i}\) recovers \(P^i\) for \(0\le i\le H\). Shortness says \(T\Lambda\subseteq z^{-s}\Lambda\). In a basis adapted to the flag, a weight \(i\) gives the summand \(z^{-i}k[[z]]\). Its right dual has exponent \(i\), so \(\Lambda(P^\#)=z^{-H}\Lambda(P)^\vee\) for the integral pairing dual. This classifies split jet lattices only. For instance \(k[[z]]e_1+k[[z]]z^{-2}(e_2+ze_1)\) and the version with \(e_2\) have the same leading subspaces and differ as lattices.

Take \(D=k[x]/x^2\), \(T=1+x\) acting by multiplication, \(H=1,r_1=1\). The coefficient pairing \([x](uv)\) is perfect. The only stable line is \((x)\), its own annihilator. For \(s=1\) all lines pass, exactly \(p+1\) over \(\mathbb F_p\). The unchanged operator and the perfect dot product in the basis \(1,x\) give the same unique stable line at zero but its perpendicular is now \(k1\). This shows why compatibility matters.

A form cannot change the count in a test which never uses it. For **observed shortness**, ask that every functional \(\tau(-,y)\) vanishing on the target also vanish on the shifted source. This tests inclusion in the target plus the left radical, by taking annihilators in the quotient. On the same algebra in odd characteristic the regular trace is \(2u_0v_0\), with radical \((x)\). Now all lines pass at zero since \(Tv-v\in(x)\). Dimension two and one intermediate level are minimal for distinct flags of one profile. One is the smallest possible positive radical dimension and the smallest positive integral relaxation.

## Theorem B. Residue, trace and leg modification

Let \(A=R[X]/(g)\) for a monic polynomial of degree \(d>0\) over a commutative ring. Write \(X\) also for its class. Define \(\lambda(a)=[X^{d-1}](a\bmod g)\), equivalently the coefficient of \(X^{-1}\) in \(a/g\) expanded at infinity. Its product pairing has zeros before the antidiagonal and ones on it. Every linear functional is therefore uniquely \(\lambda(w\,\cdot)\). For the multiplication trace,
\[
 \operatorname{Tr}(M_a)=\lambda(g'a),\qquad
 \operatorname{rad}\lambda(wuv)=\ker M_w.
\]
For the first equality take a universal monic polynomial with independent coefficients over the integers and pass to its characteristic-zero splitting field. At distinct roots \(\alpha\) interpolation gives \(\lambda(a)=\sum_\alpha a(\alpha)/g'(\alpha)\). The trace is the sum of values. Both sides for each basis vector are integral polynomials in the coefficients, so specialization proves the identity including repeated roots. The second equality follows by perfectness. Over a field, the radical ideal is generated by \(g/\gcd(g,w)\), of dimension \(\deg\gcd(g,w)\), by cancelling common factors in \(g\mid wa\).

Put \(\mu_i=\lambda(wX^i)\) and \(\tau_n(s)=\det(\mu_{s+i+j})_{0\le i,j<n}\) for \(s\ge0\), with empty determinant one. Moving the weight by \(X-z\) changes the moments to \(\mu_{i+1}-z\mu_i\). Denote the new determinant by \(\tau_n^{[z]}\). Then
\[
 \begin{aligned}
 \tau_n^{[z]}(s)&=(-1)^n
 \det\begin{pmatrix}
 (\mu_{s+i+j})_{0\le i<n,\ 0\le j\le n}\\
 1\ \ z\ \ \cdots\ \ z^n
 \end{pmatrix},\\
 \tau_d^{[z]}(s)&=(-1)^d g(z)\tau_d(s),\\
 \tau_{n+1}(s)\tau_{n-1}(s+2)&=\tau_n(s)\tau_n(s+2)-\tau_n(s+1)^2 .
 \end{aligned}
\]
For the border, subtract \(z\) times the preceding column from each column from right to left and expand the last row. In full size the Gram matrix is multiplied on the right by \(M_X-zI\), with characteristic polynomial \(g\) for \(M_X\). For the last identity eliminate the middle \(n-1\) rows and columns of the order \(n+1\) matrix and expand the remaining two by two determinant. The row and column permutations for the off-diagonal minors have equal signs, which cancel in the product. Clearing the central determinant first for a generic matrix gives a polynomial identity valid even when it vanishes. No division by a tau value is required. A nonzero full determinant does not ensure nonzero leading minors. The residue of the dual numbers has first minor zero.

### A precise KdV specialization

Over a characteristic-zero field let \(E=\exp(xX+tX^3)\) be formal. The columns obtained by successive \(x\)-derivatives of \(f_i=\lambda(w_i E)\) give a Wronskian. Choosing \(w_i=wX^{s+i}\) for \(0\le i<n\) gives the Hankel determinant at the origin. Multiplication of all weights by \(X-z\) acts as \(\partial_x-z\) on the rows. These statements use only coefficient extraction.

There is a genuine differential equation when the span of the weights is stable under \(X^2\). Wherever the Wronskian \(\tau\) is invertible,
\[
 u=2\partial_x(\tau_x/\tau),\qquad 4u_t=u_{xxx}+6uu_x .
\]
To see this, put \(\partial=\partial_x\). The monic differential operator \(A_0=\partial^n+a\partial^{n-1}+b\partial^{n-2}+\cdots\) killing the rows exists uniquely by the Wronskian, with \(a=-\tau_x/\tau\) by differentiating its columns. Use \(b=0\) for \(n=1\). A remainder of order below \(n\) killing the rows is zero. Since \(\partial^2\) preserves the row span, division gives \(L A_0=A_0\partial^2\), \(L=\partial^2-2a_x=\partial^2+u\). The next coefficient gives \(a_{xx}+2b_x+ua=0\). As \(f_{i,t}=\partial^3f_i\), division again gives
\[
 A_{0,t}+A_0\partial^3=B A_0,\qquad
 B=\partial^3+\tfrac32u\partial+\tfrac34u_x.
\]
Indeed the coefficients of orders \(n+2,n+1,n\) set the quadratic term to zero and the linear and constant terms to \(-3a_x\) and \(-3a_{xx}-3b_x+3a_xa\). Differentiate the first intertwining relation to get \(L_t=[B,L]\) by cancellation of a monic right factor. Its constant coefficient is the asserted equation.

The modification commutes with \(X^2\), so the proof applies again if the new Wronskian is invertible. Rows supported on separate root pairs \(\{\pm a_i\}\) are examples by interpolation. In contrast a single row \(e^{x+t}+2e^{2x+8t}\) gives \(4u_t-u_{xxx}-6uu_x=-4\) at zero. Indeed \(u=2v(1-v)\), \(v=2e^{x+7t}/(1+2e^{x+7t})\), and the residual is \(27u_x\). **NO_FORCED_LINK** from a general Hankel condensation identity to KdV or to a global spectral curve.

### The realization test

In this subsection work over a field with finite-dimensional spaces and parity-preserving realizations. For linear maps on morphism spaces let \(\rho:U\to\operatorname{Hom}(V,W)\) and \(\sigma:U'\to\operatorname{Hom}(W,V)\) have images \(B,B'\). Use degree-preserving maps and supertrace on a graded realization. Define the homological kernel \(K=\ker\rho\), and the numerical kernel \(N\) by testing \(\operatorname{str}(\sigma(y)\rho(x))=0\) for all \(y\). Restriction of \(\rho\) gives
\[
 N/K\simeq B\cap(B')^\perp .
\]
This is onto by the definitions and has kernel \(K\). Thus equality holds exactly when the restricted reverse pairing separates \(B\). For the regular multiplication representation with both images \(A\) this defect is exactly \(\ker M_{g'}\). A scalar inclusion into a larger matrix algebra can already be trace-perfect in characteristic zero while missing every non-scalar operation.

For a split matrix block acting on \(m_+\) even and \(m_-\) odd copies of its standard module, matrix units pair with their transposes with coefficient \(m_+-m_-\). Orthogonal blocks contribute independently. The whole block disappears exactly when this integer vanishes in the ground field. More generally, for these finite-dimensional parity-preserving actions over a field, every product of an element of a nilpotent ideal with a test in the same algebra is nilpotent on each parity, hence has zero supertrace. The field hypothesis matters. Over \(\mathbb Z/p^2\) the scalar \(p\) on a free line generates a square-zero ideal and has trace \(p\ne0\). This proves the criterion for the stated split blocks and explains an additional obstruction outside that case.

For an irreducible module with scalar commutant, a nonzero invariant pairing into a specified dual irreducible is an isomorphism by its kernel and image. Two such isomorphisms differ by a scalar. On several copies the space of such pairings is therefore the space of multiplicity matrices, and perfectness amounts to their invertibility. For a graded perfect pairing in complementary degrees \(i,2N-i\), a degree-two self-adjoint map \(L\) induces \(B_i(x,y)=\langle L^{N-i}x,y\rangle\) for \(i\le N\). Its left kernel is precisely \(\ker L^{N-i}\), so perfectness is equivalent to the Lefschetz isomorphism at that degree. On \(k[X]/X^{N+1}\) with \(\deg X=2\), \(L=X\) and residue \([X^N]\), this is the complementary monomial pairing. For \(N>0\) the regular trace kills \(X\) despite those isomorphisms. **NO_FORCED_LINK** to algebraicity of an inverse operator, positivity, or a standard conjecture on cycles.

### Exact cyclotomic moments

For \(g=\Phi_m\) let \(\zeta=\zeta_m\) be primitive, \(O=\mathbb Z[\zeta]\cong\mathbb Z[Z]/(\Phi_m(Z))\), \(d=\varphi(m)\). Keep \(Z\) for the coefficient variable and \(X\) for the operator. With \(a\) running over units modulo \(m\), set
\[
 S(s,j;m)=\sum_a\zeta^{sa+j/a},\qquad
 w_j=\sum_a \zeta^{j/a}\frac{g(X)}{X-\zeta^a}.
\]
For \(m=1\) use the single phase 1. The weights are integral. Evaluating at the roots and interpolating gives \(\lambda(w_j X^s)=S(s,j;m)\). In particular \(w_0=g'\). Writing the Hankel matrix as a Vandermonde times the diagonal of the phases times its transpose gives
\[
 \det(S(s+i+k,j;m))_{0\le i,k<d}
 =\operatorname{disc}(\Phi_m)\operatorname{Norm}(X)^{s+j}.
\]
Indeed inversion permutes the units. Thus full rank over the fraction field persists for every phase. Representing the same functional by **ordinary trace** requires division by \(g'\) in the algebra. The next result measures exactly how much this costs.

## Theorem C. The exact denominator of the inverse phase

Let \(m\ge1\), \(j\in\mathbb Z\), \(g=\Phi_m\), \(O=\mathbb Z[\zeta_m]\) and \(K=\operatorname{Frac}(O)\). In \(K[X]/g\) there is a unique \(b\) satisfying
\[
 \operatorname{Tr}(bX^s)=S(s,j;m)\qquad (0\le s<\varphi(m)).
\]
Here the trace is the regular algebra trace over \(K\). Indeed the Vandermonde matrix at the distinct primitive roots is invertible, so the conditions amount to \(b(\zeta_m^a)=\zeta_m^{j/a}\) for every unit \(a\) modulo \(m\). Thus the identities extend to all integer \(s\). The least positive integer \(D\) with \(Db\in O[X]/g\) is
\[
 \boxed{D=\prod_{p^n\parallel m}p^{\left\lceil\max(0,n-v_p(24j))/2\right\rceil}}.
\]
Use \(v_p(0)=+\infty\). In particular an integral representative exists exactly when \(m\mid24j\). In that case \(b=X^j\), since every unit squares to one modulo \(m/\gcd(m,j)\), a divisor of \(24\). This follows from the square identities modulo \(8\) and \(3\).

### Reduction to a primitive phase

For clarity, the power basis fact used here follows from the elementary irreducibility argument. Let \(F\) be the monic minimal polynomial of a primitive root \(z\), and let \(H=\Phi_m/F\), both integral by Gauss’s lemma. If \(z^p\) is a root of \(H\) for a prime \(p\nmid m\), then \(F\mid H(X^p)\), so modulo \(p\) the reductions of \(F,H\) share a factor. This contradicts separability of \(X^m-1\) there. Applying the same argument to every primitive root of \(F\) and composing the maps \(z\mapsto z^p\) for primes \(p\nmid m\) gives all primitive roots in \(F\).

The cases \(m=1\) and \(j=0\) give \(b=1\). For each exact prime power \(q\parallel m\), write \(M_q=m/q\), \(t_q=M_q^{-1}\bmod q\), \(\zeta_q=\zeta_m^{M_q}\). The tensor product over \(O\) of the algebras \(O[X_q]/\Phi_q\) identifies with \(O[X]/g\) via \(X_q\mapsto X^{M_q}\), inversely \(X\mapsto\prod X_q^{t_q}\). Both maps can be checked at all roots because the algebras are free and split over \(K\). Accordingly \(b\) is the product of the prime power interpolants for \(t_q j\). Specializing all other variables to primitive roots leaves each factor times a unit. No additional denominator can disappear by extending coefficients. Products of the local power bases form a \(\mathbb Z\)-basis of \(O\) since they span by the same exponent identity and their number is \(\varphi(m)\). Hence \(O\cap\mathbb Q(\zeta_q)=\mathbb Z[\zeta_q]\). The global denominator is the lcm of the local ones.

Now take \(q=p^n\). If \(p^n\mid j\) the phase is constant. Otherwise, for \(t=v_p(j)<n\), substitute \(X^{p^t}\) into the interpolant for \((p^{n-t},j/p^t)\). Its degree remains below \(\varphi(q)\) and the coefficients are unchanged, so its denominator is unchanged by the power basis for the nested extension (powers \(1,\zeta_q,\ldots,\zeta_q^{p^t-1}\) span over the smaller ring and have the correct rank). We may therefore assume \(p\nmid j\).

### Fourier differences

Set \(h=q/p\), \(\zeta=\zeta_q\), \(\omega=\zeta^h\), and \(f(a)=j/a-ra\) with inverses taken modulo \(q\). Extend the prescribed values by zero at nonunits. Fourier inversion gives the coefficient at \(X^r\) before reduction as \(q^{-1}\sum_{a\text{ unit}}\zeta^{f(a)}\). Since \(\Phi_q=\sum_{w=0}^{p-1}X^{hw}\), the reduced coefficient at \(X^{r+hv}\) for \(0\le r<h,\ 0\le v<p-1\) is
\[
 q^{-1}N_{r,v},\qquad
 N_{r,v}=\sum_{a\text{ unit}}\zeta^{f(a)}(\omega^{-va}-\omega^a).
\]
For arbitrary integral \(r\), \(q^{-1}N_{r,0}\) is still a difference within a single Fourier block and hence an integral combination of reduced coefficients. Such \(r\) may witness sharpness.

Measure divisibility by \(\pi=\zeta-1\) using \(\nu(\pi)=1/\varphi(q)\). This is additive on products because reduction modulo \(\pi\) gives \(\mathbb F_p\). Each \((1-\zeta^a)/(1-\zeta)\) for a unit \(a\) is a unit by the inverse exponent identity, so \(p=\Phi_q(1)\) is a unit times \(\pi^{\varphi(q)}\). The same argument at lower conductors gives \(\nu(1-\zeta^u)=1/\varphi(p^{n-v_p(u)})\) when \(q\nmid u\). Since the only possible denominator is a power of \(p\), a lower bound \(\nu(N)\ge L\) for all numerators and a witness \(\nu(N)<L+1\), for integral \(0\le L\le n\), give exactly \(p^{n-L}\).

### Summing lifts

For \(n=2l+\epsilon\), \(l\ge1\), \(\epsilon\in\{0,1\}\), group units by representatives \(a\bmod p^l\). The weight involving \(\omega\) is constant on each group. Modulo \(p^n\),
\[
 f(a+p^l z)\equiv f(a)+p^l z f'(a)+p^{2l}z^2j/a^3,
 \qquad f'(a)=-j/a^2-r.
\]
Summing over \(z=u+p^\epsilon y\), \(u\bmod p^\epsilon\), \(y\bmod p^l\), gives zero unless \(p^l\mid f'(a)\). A surviving representative contributes its original weighted phase times \(p^l\), and for \(\epsilon=1\) an additional factor
\[
 G(c,d)=\sum_{u\bmod p}\omega^{cu^2+du},
 \qquad c=j/a^3,\quad d=f'(a)/p^l.
\]

**Odd primes.** Completing the square gives \(G(c,d)\) equal to \(G(c,0)\) times a root of unity. Counting squares gives \(G(c,0)=\chi(c)G(1,0)\) for the quadratic character \(\chi\), and \(G(1,0)G(-1,0)=p\) by changing variables to the sum and difference. Hence \(\nu(G)=1/2\). The weight contributes at least \(1/(p-1)\), so every numerator has valuation at least
\[
 A=l+\epsilon/2+1/(p-1).
\]
Take \(r=-j,v=0\). Exactly \(a=\pm1\) survive modulo \(p^l\), since \(p\) cannot divide both \(a-1\) and \(a+1\). Use these representatives, with derivative zero. Factoring out the contribution at \(1\) leaves
\[
 1-\chi(-1)^\epsilon\omega^{-1}\zeta^{-4j}.
\]
This factor has valuation zero or \(1/\varphi(q)\), since \(p\nmid(h+4j)\). Thus \(L=\lfloor A\rfloor\) works. Indeed \(A+1/\varphi(q)<\lfloor A\rfloor+1\) for \(n\ge2\). This gives \(L=l\) except for \(p=3\) and odd \(n\), where \(L=l+1\).

For \(n=1,p=3\), inversion is the identity. For \(n=1,p\ge5\) take \(r=v=0\) and let \(u_a\) represent \(j/a\) modulo \(p\). Then
\[
 N_{0,0}\equiv-\pi\sum_{a=1}^{p-1}a
 -\pi^2\sum_{a=1}^{p-1}\left(a u_a+\binom a2\right)\pmod{\pi^3}.
\]
The first sum vanishes modulo \(p\) and the second equals \(-j\) modulo \(p\) by the elementary sums of first and second powers. Therefore \(\nu(N_{0,0})=2/(p-1)<1\).

**The prime two.** Inversion is the identity for \(n\le3\). For \(l\ge2\) the weight is \(2\), and \(G(c,d)\) is \(2\) if \(c+d\) is even and zero otherwise. We have the integral lower bound \(L=l+1+\epsilon\). For the witnesses below the stationary equation is \(a^2=1\bmod 2^l\), with roots \(\pm1\) and, when \(l\ge3\), also \(\pm(1+2^{l-1})\). This list follows because exactly one of \(a-1,a+1\) has valuation one for odd \(a\).

For even \(n\), set \(r=-j\). After dividing by \(2^L\), at \(l=2\) the sum is \(\zeta^{2j}(1+\zeta^{-4j})\) of valuation \(1/2\). For \(l\ge3\), put \(i=\zeta^{q/4}\). Since \(f(1+x)=2j+jx^2/(1+x)\), taking \(x=2^{l-1}\) gives the extra phase \(i^j\). The sum after division is
\[
 (1+i^j)\zeta^{2j}(1+i^{-j}\zeta^{-4j}),
 \qquad \nu=1/2+4/\varphi(q)<1.
\]
For odd \(n\), set \(r=-j+2^l\). Both \(\pm1\) have \(d=-1\) and survive. The extra roots when present have even \(d\), since \(1-(1+2^{l-1})^{-2}\equiv 2^l\bmod 2^{l+1}\). The sum after division is \(\zeta^{2j-2^l}(1+\zeta^{-4j+2^{l+1}})\) of valuation \(4/\varphi(q)<1\). These valuations follow by replacing a plus sign with a minus sign via \(-1=\zeta^{q/2}\). Thus \(n-L=l-1\) for both parities. Combining the local exponents proves the formula.

### Sharp bounds and the subthreshold question

The denominator has two useful consequences. For all \(s\) simultaneously the numbers \(S(s,j;m)\) are rational if and only if \(m\mid24j\). Indeed the first \(d\) moments solve the nonsingular rational system \(H b=v\), with \(H_{ik}=S(i+k,0;m)\). Rationality would force \(b\) to have rational coefficients. Since \(b(\zeta)=\zeta^j\), the minimal polynomial forces \(b=X^j\bmod\Phi_m\), which is integral. The converse follows from the following formula.

By inclusion-exclusion for the condition \((a,m)=1\), the complete sum over multiples of \(m/d\) contributes \(d\) when \(d\mid s\) and zero otherwise. With \(\mu\) the Möbius function this yields
\[
 c_m(s)=S(s,0;m)=\sum_{d\mid(m,s)}d\,\mu(m/d)
 =\mu(t)\varphi(m)/\varphi(t),\qquad t=m/\gcd(m,s).
\]
The last equality follows by multiplying the local values \(p^a-p^{a-1},-p^{a-1},0\) according as \(p^a\mid s,\ p^{a-1}\parallel s,\ p^{a-1}\nmid s\) for \(p^a\parallel m\). If \(m>1\) and \(p_0\) is its least prime divisor, then
\[
 \max_{m\nmid s}|c_m(s)|=\varphi(m)/(p_0-1).
\]
Indeed a nonzero term requires squarefree \(t\), whose totient is at least \(p_0-1\) for \(t>1\). Take \(s=m/p_0\).

The full sums are real by pairing \(a\) with \(-a\). More precisely,
\[
 \boxed{\quad |S(s,j;m)|=\varphi(m)
 \iff m\mid24j\ \text{ and }\ m\mid 2(s+j).\quad}
\]
Equality in the triangle inequality means all phases agree. At \(a=1\) the common phase is \(\zeta^{s+j}\), so \(\zeta^{s+j}X^{-s}\) represents \(b\) integrally. Theorem C then reduces the sum to \(c_m(s+j)\), whose absolute value is maximal exactly for \(t=1,2\) by the formula. This also proves sufficiency. More quantitatively, away from equality, \(d^2-|S|^2\ge16(d-1)/m^2\). Indeed this difference is the sum of squared distances over unordered pairs of phases. At least \(d-1\) pairs differ, each at distance at least \(2\sin(\pi/m)\ge4/m\) by concavity. Here the strict case implies \(m\ge3\).

For a kernel derivative bounded by a common factor times \(m^{-2}\), the extra \(1/m\) in the supplied modular kernel makes the following absolute arithmetic constant relevant.
\[
 \sup_{s\in\mathbb Z\setminus\{0\}}\sum_{m\ge1}\frac{|c_m(s)|}{m^3}
 =\sum_{m\ge1}\frac{\varphi(m)}{m^3}
 =\frac{\zeta(2)}{\zeta(3)} < \zeta(2).
\]
For each cutoff \(M\) the nonzero spin \(\operatorname{lcm}(1,\ldots,M)\) saturates the first \(M\) bounds. The tail is at most \(1/M\). The zeta identity follows from \(\sum_{d\mid n}\varphi(d)=n\) by absolutely convergent multiplication. No fixed nonzero spin attains the infinite supremum, by any odd prime not dividing it. The same uniform supremum holds with both spins variable if the zero second spin is allowed.

**What is sharp at \(3a/8\)?** For \(a=(c-1)/12>0\) and \(0<h<a/2\) one has \(\sqrt{a-2h}>\sqrt a/2\) exactly when \(h<3a/8\). In a comparison of the two corresponding exponential rates the ratio of the first exponential to the second diverges exactly in this range, and equals one at the boundary. The arithmetic factors at moduli one and two have absolute value one for every pair of spins. Thus absolute estimates for these factors alone cannot suppress a competing second rate at equality. More fundamentally the entire array \(S(s,j;m)\) is identical for scalar weights \(h=a/4,3a/8,7a/16\) at fixed \(a\). It cannot decide which side of the cut a weight lies on.

The supplied Hellerman-Xu synthesis, §3, equations (3.6)-(3.7), gives the arithmetic kernel and reports Proposition 3.1 with strict bounds on both minima and existence for all sufficiently large threshold multiplicities. The arithmetic bound above improves on using \(m\) in the absolute majorant and proves optimality of the **uniform arithmetic constant**. The elementary rate comparison is conditional on those rates. **NO_FORCED_LINK** to an optimal analytic threshold, a smaller admissible multiplicity, positivity of the completed spectrum, or uniqueness of a completion. Those would require control of the signed kernel and the analytic existence argument. A unique vacuum does not specify the threshold multiplicity.


## Theorem D. The trace defect determines the exact lifting depth

Work over \(R=\mathbb Z_p\), put \(R_n=R/p^n\), and use length over \(R\).
Let \(H=(c_m(i+j))_{0\le i,j<d}\), \(d=\varphi(m)\), be the ordinary
trace Gram matrix and \(T=\operatorname{coker}(H:R^d\to R^d)\).
Write \(e_1\le\cdots\le e_d\) for its Smith exponents, including zeros.
If \(p\nmid m\) they all vanish. If \(p^a\Vert m\), set
\(h=p^{a-1}\) and \(f=\varphi(m/p^a)\). Then
\[
  (e_i) = ((a-1)^{[hf]},\,a^{[(p-2)hf]}),
  \qquad e_d=a-\mathbf1_{p=2}.
\]

**Proof.** The cyclotomic algebra on \(m\) is the integral tensor product
of those on the exact prime powers \(q\mid m\). Send their generators
to \(X^{m/q}\). Bézout gives surjectivity since these exponents have
gcd one and \(X^m=1\). Both free ranks equal \(d\), and regular traces
multiply on pure tensors. For \(q=p^a\), change the second basis to
inverse powers and group indices \(i+hr\) by \(0\le i<h\), with
\(0\le r<p-1\). The entries are differences of indices evaluated by
\(c_q(t)=q\mathbf1_{q\mid t}-h\mathbf1_{h\mid t}\).
This gives \(h\) blocks \(h(pI-J)\), with \(J\) the all-ones matrix.
The determinant of \(pI-J\) is \(p^{p-2}\) by its action on constants
and the sum-zero hyperplane over \(\mathbb Q\). Its rank modulo \(p\)
is one, so its Smith exponents are one zero and \(p-2\) ones.
All other prime-power factors are invertible over \(R\).
For \(m=1\) the matrix is \((1)\).

For \(n\ge0\) the index
\[
  L(n)=\operatorname{len}\operatorname{Hom}_R(T,R_n)
      =\sum_i\min(e_i,n)
      =nd-\operatorname{len}\operatorname{im}(H\bmod p^n)
\]
has increment \(\#\{i:e_i>n\}\) from \(n\) to \(n+1\).
Indeed a cyclic summand of exponent \(e\) sends its generator into
\(p^{(n-e)_+}R_n\). Thus the first saturation index is \(e_d\).
At width \(w>0\) the minimum surviving number of digits is
\((w-e_d)_+\), while the sum of surviving digits divided by width is \(d-L(w)/w\).
The latter is the image-size formula of *The arithmetic tensor curve*,
XI, lines 9030-9040. The minimum follows by taking the smallest
coordinate contribution. This distinguishes the total-length loss
from the last obstruction. For instance, \((0,2)\) and \((1,1)\)
have the same total length but indices 1 and 2 at width one.

**The class of a particular moment vector.** Put
\(C=R\otimes_{\mathbb Z}\mathbb Z[\zeta_m]\). For \(v\in C^d\) define \(r\ge0\)
by the additive order \(p^r\) of \([v]\in T\otimes_R C\). Then \(r\) is
the least integer \(r\ge0\) with \(p^rH^{-1}v\in C^d\). Equivalently it is the least \(r\) such that
\[
         p^r y^\top v=0\bmod p^{e_d}C
    \quad\text{for every }y\in\ker(H^\top\bmod p^{e_d}).
\]
In Smith coordinates each test can isolate one component by multiplying
it by \(p^{e_d-e_i}\), detecting exactly divisibility by \(p^{e_i}\).
The kernel here is precisely \(\operatorname{Hom}_R(T,R_{e_d})\).
This gives a finite membership test even at a ramified prime. For
\(m=p^a\) one may instead use width \(a\). Within each row block
the test vectors are exactly those whose sum vanishes modulo \(p\),
generated by \(p e_0\) and the differences \(e_r-e_0\) in standard
coordinates. This tests the inverse-phase vector
\(v_i=S(i,j;m)\) directly. The worst possible depth \(e_d\)
need not occur for these vectors, as \(j=0\) already gives the first
column of \(H\).

**Lifts.** For \(B=R^b\oplus T\), write \(F_n(B)=\operatorname{Hom}_R(B,R_n)\)
and \(F_\infty(B)=\operatorname{Hom}_R(B,R)\).
All these maps are continuous in the natural topologies.
For \(s\ge1,\ r\ge0\), restriction gives
\[
 0\to F_\infty(B)/p^sF_\infty(B)\to F_s(B)\to F_s(T)\to0,
 \qquad
 \operatorname{len}\operatorname{im}(F_{s+r}(B)\to F_s(B))
   =bs+L(s+r)-L(r).
\]
The first sequence follows by splitting. On a cyclic summand of
exponent \(e\), a value at order \(s\) lifts exactly when it belongs
to \(p^{(s+r-e)_+}R_s\). This is equivalent to killing the subgroup
annihilated by \(p^r\), and contributes \(\min(s,(e-r)_+)\) digits.
Consequently lifting \(e_d\) additional steps detects integral
liftability. This bound is sharp for every \(s\) when \(e_d>0\).
On a largest cyclic factor the nonzero value \(p^{s-1}\bmod p^s\)
lifts \(e_d-1\) steps and fails on the next step.

This proves the finite module part of XXV, lines 414-435 and
42794-42845, and identifies the truncated index in the accompanying
*Definition convergence* findings, first comparison. For the
profinite limitation of XXV, lines 42847-42859, take sequences
in \(\prod_{n\ge1}R_n\) with a common residue modulo \(p\).
Projection lifts the common residue to each finite order. Integral
continuous functionals kill the finitely supported sequences, dense
in the residue kernel, and then factor through \(R_1\), hence vanish.
Separate lifts here cannot be made compatible.

`NO_FORCED_LINK`. Two-site prices in XXIX, lines 255-259, depend only
on rank at fixed sites. Even \(\operatorname{diag}(1,p^2)\) and
\(pI_2\) agree in generic rank while their indices above differ.
Lifting a projector via fullness in XXIX, lines 9654-9667, uses
surjectivity on morphisms. A faithful inclusion of scalar matrices
into \(M_2(\mathbb Q)\) misses every rank-one projector. Trace data
alone provide no such surjectivity.

### An obstruction visible after one more digit

Via the residue pairing, the trace operator is \(M_{g'}\) followed by an integral isomorphism. The module of relative differentials of \(A\) is \(A\,dX/(g'\,dX)\), since prescribing a derivation means choosing the image of \(X\) killed by \(g'\). Thus the cokernel above is also the module of differentials in this coordinate. For a square integral map \(M\), the obstruction
\[
 \beta:\ker \bar M\longrightarrow\operatorname{coker}\bar M,\qquad
 x\longmapsto[M\widetilde x/p\bmod p]
\]
is well defined because changing a lift adds an image. Subtracting \(p\) times a correction proves that its kernel consists precisely of vectors lifting to the kernel modulo \(p^2\). In Smith coordinates its rank counts the exponents equal to one. For the trace Gram this gives \(p-2\) at conductor \(p\) and \(p\) at conductor \(p^2\). For \(g=X^p\), the derivation \(X\mapsto1\) modulo \(p\) cannot lift since \(pX^{p-1}(1+pa)\ne0\bmod p^2\).

A single example connects the flag and the lifting results. For odd \(p\) let \(Y=X-1\) and \(g(Y)=\Phi_p(1+Y)\). Modulo \(p\) this is \(Y^{p-1}\). The shift \(X\) has the unique stable line \((Y^{p-2})\) and trace radical \((Y)\) since the constant term acts on all \(p-1\) diagonal entries. No proper nonzero stable subspace lifts to a stable direct summand modulo \(p^2\). In a basis extending such a summand the block triangular matrix of \(Y\) would factor \(g\) into two positive-degree monics reducing to powers of \(Y\). Their constant terms would multiply to zero modulo \(p^2\), contradicting \(g(0)=p\). This is a subspace obstruction, separate from a lift of a single functional.

## Verification and scope

The primary program checks all pairs of flags with four intermediate levels on \(\mathbb F_2^3\), using increasing indices obtained by reversing the decreasing chain. It enumerates all 512 linear maps, 35 profiles and five tolerances. Exactly 21,564 of 89,600 one-sided problems have one solution. Among 29,400 invertible two-sided tests, 528 lose feasibility on adding the second direction. None changes singleton status. The output named *forced* counts the 356 one-sided singletons with both a symmetric profile and an operator self-adjoint for the standard dot product. This is a sufficient subclass. The exact adjoint criterion can also hold for other operators. Odd primes through 13 test the measured radical. Other exact checks use signed matrix units, multiplication traces, 832 condensation identities, 20 formal KdV jets with a failing control, and 260 weighted determinants over cyclotomic rings.

The Fourier computation reduces both variables independently. It tests all \(0\le s,j<m\le60\) and twelve larger prime powers with \(j=1\), giving 77,206 phase triples and 1,842 denominator tests. For \(m\le24\) it also reconstructs every moment by the trace matrix. Local elimination tests 166 Smith spectra, and explicit solution sets test 18 reductions of Hom groups. These finite tests check implementations and illustrate sharp cases. The proofs above establish the statements for arbitrary parameters.

The companion specification supplies the finer local denominator ideal before rounding to rational integers. The supplied studies of trace realizations, descent and twisting motivate the distinction between perfect tests and fullness. The study of derived heights additionally requires integral extensions and real-place data. **NO_FORCED_LINK** from these finite computations to global descent or recovery of a height. The verification receipt records which computations have been checked.

