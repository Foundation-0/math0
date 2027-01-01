# Integral spectral geometry on a finite square

**Result.** A rational dressing of a lattice potential KdV wave produces a leg whose two elementary divisors at a pole of depth \(e\) are \((-e,e)\). With a Wronskian as the reciprocal pole coordinate, the same leg measures the excess of multiplicity over support in a polynomial \(abc\) problem. Its integral jump matrix gives both a tensor rank bound and a positive trace form.

All four calculations below can be performed on **one square**, including a square with nonzero jumps, sharp bounds and a nonconstant wave.

There are two different conservation statements. The unit determinant condition conserves degree. Flatness identifies the two transports. A failure of flatness alone **cannot** force a failure of degree conservation. Similarly, \(e=m-1\) at a marked fiber requires tameness. The exact replacement in general is an equality for a truncation and an explicit remainder.

Theorems here concern finite algebra and the stated specializations. External manuscript comparisons are optional context and are not inputs to either verifier. No truth of a global conjecture is used.

## 1. Signature and three axioms

Fix \(R=\mathbb Z,\ \mathbb Z_{(p)}\) or \(\mathbb F_p[t]\), its fraction field \(K\), and a nonempty finite set \(S\) of nonzero primes of \(R\). Write \(O_v=R_{(v)}\), \(\pi_v\) for a positive prime or monic irreducible generator, \(v(\pi_v)=1\) and \(f_v=1\) in the arithmetic cases, \(f_v=\deg\pi_v\) in the polynomial case.

Use \(v(0)=+\infty\) only as an ordering convention. We can enlarge \(S\) to include any finite support in a calculation. Finite primes exclude infinity.

Raw data consist of a rank \(n\ge1\), four invertible \(K\)-matrices on a square with fixed frames,

\[
  00\xrightarrow{L}10\xrightarrow{M}11,\qquad
  00\xrightarrow{N}01\xrightarrow{T}11,
\]

an ordered rational list \(\lambda_{v,1}\le\cdots\le\lambda_{v,n}\) per observed place and a rational bilinear form \(B\) on \(\operatorname{End}(V)\), where

\[
 V=\bigoplus_{v\in S}\bigoplus_{j=1}^{f_v}\mathbb Q^n,\qquad
 D=\bigoplus_{v,j}\operatorname{diag}(\lambda_{v,i})_{i=1}^n .
\]

The lists are proposed measurements of the first edge. Any other edge can be measured by the same rule. The copies implement degree weights, without mapping a field of positive characteristic into an ordered field. The transpose uses exactly these frames.

**A1. Ranked place-lattice filtrations.** At \(v\), take \(P=O_v^n,\ Q=LP\). The list must give the ranks of the integral filtration of \(Q/\pi_v Q\) by the images of \(Q\cap\pi_v^k P\). Precisely, for every integer \(k\),

\[
 \lambda_{v,i}\in\mathbb Z,\qquad
 \dim_{\kappa_v}\frac{(Q\cap\pi_v^kP)+\pi_v Q}{\pi_v Q}
       =\#\{i:\lambda_{v,i}\ge k\}.
\]

This fixes the unit of measurement and all multiplicities. Only a finite interval changes. Rational inputs in the signature make a change of graduation testable.

**A2. Discrete transport.** \(ML=TN\) and each of the four determinants lies in \(O_v^\times\) at every \(v\in S\). Equivalently the two paths have trivial relative holonomy and the individual edges preserve the determinant lattice. The two clauses have different jobs. The Lax family below is a realization of this axiom.

**A3. Normalized trace duality.** For arbitrary rational matrices \(U,X,Y\) on \(V\),

\[
 B(UX,Y)=B(X,U^tY),\qquad B(XU,Y)=B(X,YU^t),\qquad B(E_{11},E_{11})=1.
\]

Here \(E_{ij}\) are matrix units in a fixed ordering. This is a positive normalization with two adjoint rules. Positivity of the quadratic form will follow. No rank bound, spectral multiplicity or height formula occurs among these tests.

Minimality here means independence of these three predicates for this signature and outputs (Section 6). It does not mean a unique presentation or a lower bound on the number of logical sentences. A2 permits other flat squares. The rational KdV family and polynomial triples below are specified inputs to the calculus, not consequences about arbitrary matrices.

Differentiation is the explicit formal derivative on the indicated polynomial ring.

### Reading a leg and its finite complex

Suppress \(v\) and set \(\pi=\pi_v\). There is a basis \(b_i\) of \(P\) with \(Q=\bigoplus_i O_v\pi^{s_i}b_i\), \(s_i\) increasing weakly. Indeed clear denominators, pivot on an entry of smallest valuation, and clear its row and column over the DVR. It divides every remaining entry. Induct and undo the common power.

In that basis the filtration in A1 has one surviving class per \(s_i\ge k\). Hence \(\lambda=s=\operatorname{pos}(P,Q)\), with target minus source sign. Also

\[
 \sum_i s_i=v(\det L),\quad
 \ell(P/(P\cap Q))=\sum_i s_i^+,\quad
 \ell(Q/(P\cap Q))=\sum_i(-s_i)^+,
 \qquad u^+=\max(u,0).
\]

Here \(\ell\) is length over \(O_v\). These identities follow one summand at a time. In rank two the first exponent is the minimum valuation of the entries, since invertible integral row and column operations preserve the fractional ideal they generate.

Take an integer \(b\ge\max |s_i|\). The map induced by inclusion gives a two-term complex in degrees zero and one,

\[
 C_v=[P/\pi^bP\xrightarrow{d_v}\pi^{-b}P/Q].
\]

Its image is \((P+Q)/Q\), its kernel is \((P\cap Q)/\pi^bP\), and its cokernel is \(\pi^{-b}P/(P+Q)\). The term lengths are \(nb,nb+\sum s_i\), so the Euler length is \(-\sum s_i\). Put \(I_v=\operatorname{im}d_v\). Then

\[
 \ell(I_v)=\sum_i s_i^+,\qquad
 \dim_{\kappa_v}\pi^{j-1}I_v/\pi^jI_v=\#\{i:s_i\ge j\}\quad(j\ge1).
\]

Thus cropping the positive filtration to its first \(h\) layers means taking \(I_v/\pi^h I_v\). This definition uses no local coordinates beyond the valuation. In the polynomial case each unit of length contributes exactly \(f_v\) dimensions over \(\mathbb F_p\). Over \(\mathbb Z_{(p)}\) a length is a composition count, even when the module itself is not a residue vector space.

## 2. Corollary I · A pole of lattice potential KdV

For spectral parameter \(z\), define

\[
 L_a(x,y)=\begin{pmatrix}x&a-z-xy\\1&-y\end{pmatrix},\qquad
 (L,M,N,T)=(L_a(x,y), L_b(y,r), L_b(x,w), L_a(w,r)).
\]

This is the potential lattice KdV equation in the H1 convention below. Its auxiliary scalar action on ratios is \(s\mapsto x+(a-z)/(s-y)\). Set \(d=x-r\). Direct multiplication gives

\[
 ML=\begin{pmatrix}yd+b-z&y(a-b-yd)\\d&a-z-yd\end{pmatrix}.
\]

For \(TN\) interchange \(a,b\) and \(y,w\). Subtraction gives

\[
 ML-TN=(d(y-w)-(a-b))
 \begin{pmatrix}1&-(y+w)\\0&-1\end{pmatrix}.
\]

Thus compatibility is **equivalent** to \((x-r)(y-w)=a-b\). Each determinant is \(z-a\) or \(z-b\), so unit spectral differences supply the rest of A2.

Take \(a=1,b=0,z=2,\ x=w=0,\ y=1/W,\ r=-W\) with \(0\ne W\in R\) and \(2\) a unit at the observed places. At \(v\) put \(e=v(W)\). The first edge and the endpoint are

\[
 L=\begin{pmatrix}0&-1\\1&-1/W\end{pmatrix},\qquad
 ML=TN=\begin{pmatrix}-1&0\\ W&-2\end{pmatrix}.
\]

Hence A1 gives \((-e,e)\) and \(I_v\simeq O_v/(\pi^e)\). At a pole \(e>0\), the intermediate vector \(L(0,1)^t\) has a pole of exact depth \(e\). The composite and its inverse are integral, so every initial lattice vector is transported through the singularity, with the same final lattice along both paths. This is the precise resolution assertion.

For example \(W=3\) at \(3\) works over both integer rings. A2 alone would allow \(M=I,N=L,T=I\), which has the same pole at the endpoint.

### A rational Baker-Akhiezer calculation

Here the wave can be constructed independently of multiplying around the singular face. Work over \(\mathbb F_5(t)\) with nonconstant nonzero \(W\), on the rational spectral line \(z=1-k^2\). Use \(n,m\in\{0,1\}\) for vertex coordinates in this paragraph. Set

\[
 h=-W/(1+W),\qquad c=W/(1+W)^2,\qquad U_{nm}=h+m,
 \qquad \psi^0_{nm}=k^n(k-1)^m(U_{nm}+k,1)^t.
\]

The vacuum steps in the two directions have increments \(p=0,1\) respectively and parameter \(a_p=1-p^2\). Indeed

\[
 L_{a_p}(U,U+p)(U+k,1)^t=(k-p)(U+p+k,1)^t.
\]

Let \(u_{00},u_{10},u_{01},u_{11}=0,1/W,0,-W\) in that order. Dress the wave by

\[
 \psi_{nm}=k^{-1}L_c(U_{nm},u_{nm})\psi^0_{nm}.
\]

On each directed edge \(i\to j\), the required auxiliary face equation is \((U_i-u_j)(U_j-u_i)=a_p-c\). All four follow from

\[
 h(h-1/W)=(h+1+W)(h+1)=1-c,\qquad
 h(h+1)=(h+W)(h+1-1/W)=-c .
\]

The matrix difference formula therefore intertwines the two wave systems on every edge, proving \(\psi_j=L_{a_p}(u_i,u_j)\psi_i\). After removing the two prescribed step factors, the entries are

\[
 k+U+(U^2+c-1-Uu)/k,\qquad 1+(U-u)/k .
\]

These rational functions have at most a simple finite pole at \(k=0\), with leading terms \(k,1\) at infinity. This is the finite rational wave with prescribed multipliers and poles meant here by Baker-Akhiezer. It entails no assertion about a general spectral curve. At \(k=2\), \(z=2\) in characteristic five.

At every zero of \(W\), the initial second coordinate is a unit and the dressed intermediate second coordinate has exact pole order \(e\). The endpoint is regular. Possible poles of the dressing at \(W=-1\) are outside this assertion.

### Which perturbations fail

* Keep \(W\) nonconstant and replace \(r\) by \(0\). The scalar in the difference formula becomes \(-1\). The upper right entry of \(ML\) is \(1/W\), while that of \(TN\) is zero. Resolution and flatness fail, although the first jump and every determinant are unchanged.

* In the original square replace only \(L\) by \(\operatorname{diag}(\pi,1)L\) at a pole. Its minimum entry valuation stays \(-e\), its determinant valuation becomes \(1\), and its second exponent is \(e+1\). Flatness fails by invertibility of \(M\). This perturbation loses both properties.

  In rank one the two paths \((\pi,\pi^{-1})\) and \((1,1)\) show the opposite separation, flatness without edgewise balance.

## 3. Corollary II · Flattening rank and arithmetic height

First A3 forces \(B(X,Y)=\operatorname{tr}(X^tY)\). Move the outer units of \(E_{ij}=E_{i1}E_{11}E_{1j}\) to the other argument. One obtains \(B(E_{ij},E_{kl})=\delta_{ik}\delta_{jl}B(E_{11},E_{11})\). Write \(H_2(X)=B(X,X)\), \(H_4(X)=H_2(X^tX)\). These are arithmetic sums of squares, with no logarithm in the verifier.

For any nonzero rational tensor \(\mathcal T\) with integral matrix flattening \(X\) on the measured axes (pad a rectangular matrix with zero rows or columns to fit, or apply the forced trace formula on a larger finite matrix space), put \(r=\operatorname{rank}_{\mathbb Q}X\). A1 supplies such a tensor directly, \(X=D\), or in three slots

\[
 \mathcal T_D=\sum_i e_i\otimes e_i\otimes(\lambda_i,\lambda_i^2)
\]

with repeated labels from all places. Its first slice is \(D\). The slice and the displayed expansion give its exact tensor rank \(\#\{i:\lambda_i\ne0\}\). For any flattening as above,

\[
 \operatorname{rank}_{\otimes,\mathbb Q}\mathcal T\ \ge\ r\
 \ge\frac{H_2(X)^2}{H_4(X)},\qquad H_2(X)\ge r .
\]

The first inequality follows because each simple tensor flattens to rank at most one. For the second, let \(E\) be the orthogonal projector onto the row space of \(X\). It is rational by the Gram inverse formula on a rational basis. Then \(B(E,X^tX)=H_2(X)\), \(B(E,E)=r\). Apply Cauchy-Schwarz, obtained by completing the square in A3.

Equality holds exactly when \(X^tX\) is a scalar multiple of \(E\). For the last inequality choose \(r\) independent nonzero rows, each with squared norm at least one. Equality requires exactly \(r\) nonzero entries, each a signed unit in different rows and columns. The zero tensor has \(r=H_2=0\) and needs no quotient.

### Simultaneous price savings at finite places

There is a stronger divisibility test. Let \(X\) be integral of rank \(r>0\). For distinct primes \(\ell\) suppose \(X\equiv X_\ell\bmod \ell^{a_\ell}\) with \(a_\ell\ge1\), where \(X_\ell\) is integral locally of rational rank \(\le s_\ell\le r\). Set \(F=\prod_\ell\ell^{a_\ell(r-s_\ell)}\). Then

\[
                 \boxed{F^2 r^r\le H_2(X)^r}.
\]

Choose a nonzero \(r\)-minor \(\Delta\). Expand its columns as approximation plus error at each prime. More than \(s_\ell\) approximation columns give zero, hence \(F\mid\Delta\). Orthogonalizing the rows bounds \(|\Delta|^2\) by the product of their squared norms, bounded in turn by \((H_2(X)/r)^r\) by arithmetic-geometric mean.

This proof uses the same integral valuation filtration, now on exterior powers of the integer readout. Only rank mod \(\ell\) is needed at exponent one, by lifting a rank factorization. At higher exponents a rank bound modulo \(\ell\) alone does not give the asserted accuracy.

On the square with \(W=2t\) over \(\mathbb F_5[t]\), omit zero labels. \(D=\operatorname{diag}(-1,1)\) attains both rank bounds with \(H_2=H_4=2\). For \(W=3t^2\) the same construction gives \(D=\operatorname{diag}(-2,2)\), \(H_2=8,H_4=32\), and the zero approximation at \(2\) has \(s_2=0,a_2=1,F=4\). Both sides of the boxed inequality are \(64\).

It would fail with \(a_2=2\) inferred merely from reduction mod \(2\). The matrix \(\operatorname{diag}(1,2)\) gives \(H_2^2/H_4=25/17<2\), excluding universal equality. Large energy alone gives no growing rank lower bound, even on balanced legs \((-d,d)\).

### Exact two-site interface with projective height

For a nonzero rational matrix choose its primitive integer representative \(X\). The finite sup norms are then one and the Euclidean norm squared is \(H_2(X)\). In the conventions of Part I this gives \(h(X)=\tfrac12\log H_2(X)\). Without primitiveness the common content must be divided out.

The two-site spectral value is \(r\) by reducing to a padded identity, and rank multiplies under Kronecker product by the same reduction. Hence the manuscript price at distance \(d>0\) is \(d\log r\). These identifications use exactly the two-site normalization.

For clarity, even the **two-site implication** for simultaneous approximations over \(\mathbb Q\) follows by a minor estimate. This is a consequence for a sequence of finite tests. It is optional for the four finite conclusions. Keep \(X\) primitive.

Suppose that for arbitrarily large \(k\), \(X^{\otimes k}\) admits simultaneous rational approximations at a fixed finite set of places for that same \(k\), each with price saving \(k\delta>0\) and relative error at most \(\exp(-ka_v)\), \(a_v>0\), in the respective norms. Zero approximations count as rank zero. Write \(m=r^k\), \(s_v\le m\exp(-k\delta/d)\) for their ranks.

For a nonzero \(m\)-minor \(\Delta_k\), finite-place expansion gives

\[
 \log|\Delta_k|\ge k\sum_{v\text{ finite}}a_v(m-s_v)
\]

over the tested finite places, since a local error entry is divisible by \(\ell^{\lceil ka_v/\log\ell\rceil}\). At infinity let \(U=\|X\|_2^k\) with the entrywise Euclidean norm. If tested, expand columns into approximation of norm at most \(2U\) and error of norm at most \(Ue^{-ka_\infty}\). In each nonvanishing term at least \(m-s_\infty\) columns are errors.

After rescaling the error columns by \(e^{ka_\infty}\) the mixed submatrix has squared norm at most \(5U^2\). The same determinant estimate and at most \(2^m\) terms give

\[
 |\Delta_k|\le (2\sqrt5\, U/\sqrt m)^m
                      \exp(-ka_\infty(m-s_\infty)).
\]

If infinity is untested use the ordinary norm estimate with the last exponent zero. Divide the logarithmic inequalities by \(km\) and let those \(k\) grow. This proves \(\sum_v a_v\le h(X)-\tfrac12\log r\le h(X)\). The argument uses elementary real inequalities in this comparison only. It makes no extension to general tensor prices.

A square with zero jump matrix carries no nonzero projective tensor.

## 4. Corollary III · A discrete positive trace and spectral flow

For any rational matrix \(P_0\) on the measured space write \(2\widehat h(P_0)=B(P_0,P_0)\). Vectors embed as one-column matrices. Let \(E_s\) project onto the coordinates of a given distinct value \(s\) of \(D\). Equivalently \(E_s=\prod_{t\ne s}(D-tI)/(s-t)\) over the distinct values. By A3 and \(E_s^t E_t=\delta_{st}E_s\),

\[
 \sum_s\|E_sP_0\|^2=2\widehat h(P_0),\qquad
 B(g(D),g(D))=\sum_s m_s g(s)^2\ge0
\]

for rational polynomials \(g\), \(m_s=\operatorname{tr} E_s\). In fact the form on polynomial tests is the moment matrix \((\operatorname{tr}D^{i+j})_{i,j}\). It is positive semidefinite and annihilates precisely tests vanishing on the support. This proves a finite trace positivity assertion for the actual leg measure. No identification of its atoms with zeros is implicit.

A2 gives more than a choice of a quadratic form. In rank two **actual** Smith positions are \((-e_v,e_v)\) by the unit determinant. Thus the multiplicities are even under reflection \(s\mapsto -s\), in the sense \(m_s=m_{-s}\), and all odd moments vanish. A1 identifies these positions with the recorded data.

Equivalently one can apply A2 and A3 directly to the intrinsic Smith lists. The pencil \(uD\) has cancelling signed crossings at zero for the moving branches. Balance alone in higher rank gives only the first moment, as \((-1,-1,2)\) shows.

To match the skew convention, put \(J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\) and \(K_v=e_vJ\) on each copy. Here \(K_v^t=-K_v,\ K_v^tK_v=D_v^2\), and \(\det(sI-uK_v)=s^2+u^2e_v^2\). For \(e_v>0\), the two projectors \((I\mp iJ)/2\) are Hermitian, orthogonal and sum to the identity.

For a rational input each projected block has half its squared norm by conjugation. For \(e_v=0\) use the entire stationary block once. This proves the same sum of squares with imaginary displacements \(\pm iue_v\), and zero net crossing after division by \(i\). Everything involving \(i\) here is the algebra of pairs of rationals.

In particular with \(P_0=D\) on the square \(W=2t\) the two contributions are \(1,1\), while the signed crossing sum is zero. A vector supported on one block can have zero projection to another block.

**Controls.** Dropping the adjoint in the test gives \(\operatorname{tr}(J^2)=-2\) even though \(B(J,J)=2\). The idempotent \(E=\left(\begin{smallmatrix}1&1\\0&0\end{smallmatrix}\right)\) and \(I-E\) split the second basis vector with squared norms \(1,2\) instead of total \(1\). These are the spectral projectors of \(2E-I\), which is not self-adjoint.

The Gram form itself remains positive. The failures are in the replacement trace and the oblique sum formula respectively.

## 5. Corollary IV · The polynomial conductor in the very same leg

Let \(A+B=C\) be pairwise coprime nonzero polynomials in \(\mathbb F_p[t]\). Put \(W=A'B-AB'\) and assume \(W\ne0\). Write \(a,b,c\) for their degrees, \(h=\max(a,b,c)\), \(R_0=\deg\operatorname{rad}(ABC)\), with the radical the product of distinct monic irreducibles. Observe all primes dividing \(ABCW\). Use exactly the \(L\) of Section 2 with this \(W\).

For odd \(p\) use that entire H1 face. For \(p=2\) the second determinant \(2\) vanishes. Use \(M=L^{-1},N=T=I\) to keep the same first leg and A2, without claiming the same H1 spectral specialization. This also works at any integer place where \(2\) is not a unit.

For an observed prime \(q\), put \(m_q=v_q(ABC),\ e_q=v_q(W),\ d_q=(m_q-1)^+\). The derivative is given by \( (t^j)'=jt^{j-1}\) for \(j>0\), constants mapping to zero. The product rule follows on monomials. Therefore

\[
 W=A'C-AC'=C'B-CB'.
\]

If \(q\mid ABC\) exactly one factor \(X\) is divisible by \(q\). Use a displayed Wronskian involving that factor and a unit \(Y\) at \(q\). Writing \(X=q^m U\) gives, up to orientation,

\[
 W=q^{m-1}\{m q' UY+q(U'Y-UY')\}.
\]

Irreducibility implies \(q'\not\equiv0\bmod q\), since otherwise \(q'=0\) by degree and \(q\) would be a \(p\)-th power. Thus \(e_q\ge d_q\), with equality on the support exactly for \(p\nmid m_q\). At primes off the support \(e_q\) can also be positive. For the map \(A/C\), its fibers over \(0,1,\infty\) are cut out by \(A,-B,C\).

At their finite points the local target coordinate is respectively \(A/C,-B/C,C/A\), each of order \(m\). Its derivative has order \(e_q\) by the quotient rule and the unit denominator. Since \(q'\) is a unit, this is also the differential order in the local parameter \(q\). This identifies the tame ramification count and explains the extra order in wild characteristic.

A1 on the first leg gives \(I_q=O_q/(q^{e_q})\) up to isomorphism. Define the defect and the surplus using that module,

\[
 \ell(I_q/q^{d_q}I_q)=d_q,\qquad
 \ell(q^{d_q}I_q)=e_q-d_q.
\]

The content of the first equality is the proved divisibility. Cropping to the multiplicity budget is needed only to remove excess. Neither \(\sum_i\lambda_i\), always zero, nor the entire positive length in the wild case equals the radical defect in general. For tame support with no other finite critical points, the full positive length is exactly the defect.

### A quotient selected by the marked fibers

There is a way to recover the required quotient without specifying any truncation lengths. Put \(G=ABC,\ \rho=\operatorname{rad}G,\ H=G/\rho\), so \(R_0=\deg\rho\). Let \(P_R=R^2\) and \(Q_R=LP_R\) in \(K^2\). The global comparison image \(\mathcal I=P_R/(P_R\cap Q_R)\) localizes to \(I_q\). In fact

\[
 Q_R=\{(-v,u-v/W):u,v\in R\},\qquad
 P_R\cap Q_R=WR\oplus R.
\]

Thus the first coordinate identifies \(\mathcal I\) with \(R/(W)\) in the given frame. Its decomposition by the Chinese remainder theorem has precisely the moving local summands of the first leg.

Let \(\mathcal N\) be the nilradical of \(R/(G)\). A polynomial has nilpotent class exactly when every irreducible dividing \(G\) divides that polynomial. Consequently \(\mathcal N=(\rho)/(G)\) and \(\operatorname{Ann}_R\mathcal N=(H)\). We have the exact sequence of \(R\)-modules

\[
 0\longrightarrow R/(W/H)\xrightarrow{\ \times H\ }
 \mathcal I\xrightarrow{\ \times\rho\ }\mathcal N\longrightarrow0 .
\]

Indeed the derivative calculation proves \(H\mid W\), so \(G\mid\rho W\). The right-hand map hits the generator \(\rho\bmod G\) and kills exactly the multiples of \(H\). Cancellation of \(H\) proves injectivity on the left. In particular the quotient is \(\mathcal I/(\operatorname{Ann}_R\mathcal N)\mathcal I\), chosen by the marked algebra.

Locally its length is \(d_q\), and the kernel has length \(e_q-d_q\). This also explains why recovering the defect from the unmarked square would fail.

For a second computation choose \(k\ge0\) with \(p^k\ge\deg G\). Then

\[
 \mathcal N=\ker\bigl(R/(G)\longrightarrow R/(G),\ x\longmapsto x^{p^k}\bigr).
\]

Every multiplicity is at most \(\deg G\), so this power kills every multiple of \(\rho\) modulo \(G\). The converse follows from nilpotence. The map is \(\mathbb F_p\)-linear by the binomial theorem. Its kernel dimension therefore measures the defect using only \(G\), independently of factoring \(G\) or computing \(W\).

### Degree and slack

By factorization, with \(f_q=\deg q\),

\[
 \begin{aligned}
 a+b+c-R_0 &=\sum_q f_q d_q,\\
 \deg W &=\sum_q f_q e_q
  =\tfrac12\sum_i|\lambda_i|
  =a+b+c-R_0+\underbrace{\sum_q f_q(e_q-d_q)}_{\delta_{\rm fin}} .
 \end{aligned}
\]

Take a Wronskian of the two factors left after omitting one of largest degree. Each nonzero term has degree at most \(a+b+c-h-1\). Set \(\delta_\infty=a+b+c-h-1-\deg W\ge0\). Equivalently the derivative in \(t\) lowers degree by at least one, with extra cancellation recorded here. We obtain the **exact slack formula**

\[
 \boxed{h+\delta_{\rm fin}+\delta_\infty=R_0-1}.
\]

This proves Mason-Stothers. The contribution of the omitted place admits its own lattice calculation.

### The same square in the chart at infinity

Let \(u=1/t\) and \(X^\ast(u)=u^hX(1/u)\) for \(X=A,B,C\). These polynomials still add and are pairwise coprime. Away from zero this follows by inversion. At zero at least two are units since the largest degree in the sum is attained at least twice. Differentiate with respect to \(u\). The terms from differentiating \(u^h\) cancel, giving

\[
 W^\ast=(A^\ast)'B^\ast-A^\ast(B^\ast)'
        =\alpha W(1/u),\qquad \alpha=-u^{2h-2}.
\]

Here \(h\ge1\) since \(W\ne0\). We apply A1 in the polynomial ring \(\mathbb F_p[u]\) at \(u=0\).

The two calculations are compatible on the overlap \(u\ne0\). In the following display write \(w=W(1/u)\). Use frame changes \(D_0=\operatorname{diag}(1,\alpha)\) at vertices \(00,11\) and \(D_1=\operatorname{diag}(\alpha,1)\) at \(10,01\). For the odd-characteristic square of Section 2 the four matrices are

\[
 L(w)=\begin{pmatrix}0&-1\\1&-1/w\end{pmatrix},\quad
 M(w)=\begin{pmatrix}1/w&-1\\1&w\end{pmatrix},\quad
 N(w)=\begin{pmatrix}0&-2\\1&0\end{pmatrix},\quad
 T(w)=\begin{pmatrix}0&-1\\1&w\end{pmatrix}.
\]

Multiplication gives \(D_1 X(w)=X(\alpha w)D_0\) for \(X=L,N\) and \(D_0 X(w)=X(\alpha w)D_1\) for \(X=M,T\). In the inverse completion use \(D_0\) also at \(01\). The identity for \(L\) and its inverse then suffice. Both changes and their inverses are integral on the overlap. They identify the meromorphic transports and preserve the local Smith lists there, even at poles.

For \(h>1\) the changes cease to be invertible over the local ring at \(u=0\).

Put \(m_\infty=v_u(A^\ast B^\ast C^\ast)=3h-a-b-c\), \(e_\infty=v_u(W^\ast)=2h-2-\deg W\) and \(d_\infty=(m_\infty-1)^+\). The same local proof gives position \((-e_\infty,e_\infty)\) and a marked quotient of length \(d_\infty\). Thus

\[
 \delta_\infty=e_\infty-d_\infty+\mathbf1_{m_\infty=0},\qquad
 \boxed{h+\delta_{\rm fin}+(e_\infty-d_\infty)=R_0+\mathbf1_{m_\infty>0}-2}.
\]

Indeed the total positive length on both charts, counting the overlap once, is \(2h-2\). The marked quotient lengths sum to \(3h-(R_0+\mathbf1_{m_\infty>0})\). Subtraction proves the boxed identity directly. In the affine inequality one extra unit enters when infinity is unmarked.

For \(A=t^5+t,B=1\) over \(\mathbb F_5\), the finite transport has no jumps, while \(W^\ast=-u^8\) gives \(e_\infty=8,\ d_\infty=4\) and \(\delta_\infty=4\).

### How much do the marks determine?

The independent audit's count at \(p=5\) extends to every odd prime \(p\). Fix \(W=2t\) and allow \(\deg A,\deg B\le2\). Write \((A,B)^t=U t^2+Vt+Z\) with column coefficients in \(\mathbb F_p^2\). Comparing coefficients of the Wronskian gives

\[
 \det(U,V)=\det(V,Z)=0,\qquad \det(U,Z)=1 .
\]

Thus \(V=0\). Conversely every such basis gives a coprime triple of height two, since \(U t^2+Z\) never vanishes as a vector and neither coordinate nor their sum vanishes identically. On a common set of places every triple gives the same square in both charts, with one positive layer at \(t=0\) and one at \(u=0\).

Exactly three of the \(p+1\) directions in the plane kill a coordinate or their sum. At \(t=0\) the multiplicity is two if \(Z\) has one of those directions and zero otherwise. At \(u=0\) the same test uses \(U\). The two directions are distinct and each ordered pair has \(p-1\) lifts of determinant one, because choosing the first nonzero vector fixes the scale of the second.

Hence the numbers of triples with \((\delta_{\rm fin},\delta_\infty)=(0,0),(0,2),(1,0),(1,2)\), in that order, are

\[
 (p-1)\bigl(6,\ 3(p-2),\ 3(p-2),\ (p-2)(p-3)\bigr).
\]

At \(p=5\) these are \(24,36,36,24\). Even the two charts together do not recover the marking.

### A single numerical ledger

For the original finite places, \(D\) has \(f_q\) copies of each pair \((-e_q,e_q)\). Consequently

\[
 r=2\deg\operatorname{rad}W,\quad
 \widehat h(D)=\sum_q f_q e_q^2,\quad
 (\deg W)^2\le (r/2)\widehat h(D),\quad
 \widehat h(D)=\sum_q f_q\sum_{j\ge1}(2j-1)
               \dim_{\kappa_q}(\pi_q^{j-1}I_q/\pi_q^j I_q).
\]

The inequality is Cauchy-Schwarz on the positive positions, including the zero case by inspection. The last identity follows from the sum of the first \(e_q\) odd numbers. Thus the very image layers used in the conductor calculation generate the tensor support and both branch heights.

All rows below have \(C=A+B\) over \(\mathbb F_5\). The column \(H_2\) means \(H_2(D)\).

| \(A\) | \(B\) | \(W\) | \(h,R_0\) | \(\delta_{\rm fin},\delta_\infty\) | \(r,H_2\) |
|---|---|---|---|---|---|
| \(t^2\) | \(1\) | \(2t\) | \(2,3\) | \(0,0\) | \(2,2\) |
| \(t^3\) | \(1\) | \(3t^2\) | \(3,4\) | \(0,0\) | \(2,8\) |
| \((t^2+2)^2\) | \(1\) | \(4t(t^2+2)\) | \(4,5\) | \(0,0\) | \(6,6\) |
| \(t^5\) | \(t+1\) | \(-t^5\) | \(5,7\) | \(1,0\) | \(2,50\) |
| \(t^2+1\) | \(1\) | \(2t\) | \(2,4\) | \(1,0\) | \(2,2\) |
| \(t^5+t\) | \(1\) | \(1\) | \(5,10\) | \(0,4\) | \(0,0\) |

In the first row \(C=(t-2)(t+2)\). The sole nonzero affine pair at \(t\) gives all of I-IV. In the third row \(t^2+2\) is irreducible and \(C=t^2(t^2-1)\). Counting each prime just once without \(f_q\) would lose one positive layer. The first and fifth rows give the same square after enlarging the place set to their union, but their marked multiplicities differ.

Thus the square measures the available image lengths, while the marked triple determines the crop. The fourth row has wild excess at \(t\), the fifth an unmarked critical point. If \(A=t^5,B=1\), then \(C=(t+1)^5,\ W=0\), and \(5>2-1\). The reciprocal pole chart is undefined. If coprimality is dropped, \(A=t^2,B=t,C=t(t+1)\) gives \(W=t^2\ne0\) but \(2>2-1\).

**One Frobenius can miss a layer.** Keep the fourth row's \(W=-t^5\) but take \(A=-t^6,B=1\). Now \(G=t^6(t^6-1)\), with \(t^6-1\) squarefree because its derivative is \(t^5\). The defect is five and the surplus zero. On the factor \(\mathbb F_5[t]/(t^6)\) the kernel of \(x\mapsto x^5\) is \((t^2)\), of dimension four.

The kernel of \(x\mapsto x^{25}\) is \((t)\), of dimension five. Frobenius is injective on all remaining factors. Thus the same affine square can require a deeper kernel. In the fourth row the defect is four and the surplus one. The heights differ, so the two extensions to infinity are distinct. The fourth row has \(e_\infty=3\) and the new marking has \(e_\infty=5\).

### The precise integer obstruction for this proof

For positive coprime integers \(a+b=c\) set \(R_*=\operatorname{rad}(abc)\) and \(F_*=abc/R_*\). Unique factorization gives the same finite multiplicity count. Taking \(W=F_*\) in the first leg realizes it, with balanced unit completion as above. This choice does not give an independent upper estimate.

Every additive Leibniz derivation of \(\mathbb Z\) into a unital module vanishes, first on \(1\) and then by additivity. It also vanishes after localization by the product rule. There is no nonzero derivative Wronskian in this argument.

For any nonzero integer substitute \(W_*\) satisfying the required finite divisibilities, \(F_*\mid W_*\). The missing bound with the **ordinary absolute value at infinity** is explicit. For a fixed \(\epsilon>0\), the existence for all such triples of substitutes with

\[
               |W_*|\le K_\epsilon\, ab\, R_*^\epsilon
\]

and a uniform \(K_\epsilon\) is equivalent to \(c\le K_\epsilon R_*^{1+\epsilon}\). Divide \(F_*\le |W_*|\) by \(ab\) in one direction and take \(W_*=F_*\) in the other. The naive stronger estimate \(|W_*|\le ab\) already fails for \(1+8=9\), where \(F_*=12,\ R_*=6\). This isolates both the missing differential and the exact magnitude estimate.

No archimedean inequality follows from measuring the finite defects alone.

## 6. Independence and scope of minimality

Use one degree-one place with uniformizer \(\pi\). All entries below are in the raw signature, with paths written in order of traversal. Denote ordinary Hilbert-Schmidt pairing by \(B_0\).

| Omitted | Two paths | List and pairing | Failure with the other predicates true |
|---|---|---|---|
| A1 | \((1,1),(1,1)\) | \((1/2),B_0\) | The lattice is unchanged. The alleged measurement has rank one and squared height \(1/4\), violating the integral bound. |
| A2 | \((\pi,1),(1,1)\) | \((1),B_0\) | Actual filtration, unequal composites and sum \(1\). |
| A3 | \((1,1),(1,1)\) | \((0),-B_0\) | Actual flat data, squared height of \([1]\) equals \(-1\). Both adjoint rules survive. |

The first witness passes every integer threshold test because zero and one half have the same integer lower bounds. It isolates the integrality clause. These examples are minimal by rank and place count in this signature. There are also controls with a genuine moving leg, where rank two is minimal since a balanced singleton vanishes.

Use \(L=\operatorname{diag}(\pi^{-1},\pi)\), \(M=L^{-1},N=T=I\). Regrading the actual filtration by half units gives labels \((-1/2,1/2)\) with \(B_0\), preserving balance but giving \(H_2=1/2<2\). Alternatively keep the actual list and use \(-B_0\), giving \(H_2(D)=-2\). Even positivity without calibration would allow \(B_0/4\), too small for the integral height bound.

The two A2 clauses are separated in Section 2.

A1 concerns faithfulness of the measured list. Defining it by Smith form would build that condition into the data type. The rational trace inequalities needing only a Gram form remain true on arbitrary rational lists. Integrality enters the height lower bound, and calibration to \(Q\) enters the identification with the conductor.

The polynomial inequality also has its usual independent proof by divisibility. Here the new link is the explicit image complex and its common readout, with no assertion that all three axioms are necessary for Mason-Stothers by itself.

## 7. Scope of external comparisons

### Absolute legs and the scope of the analogy

An external jet definition uses characteristic zero. Its Rees conditions, intersection dimensions and mixed differences use the same target-minus-source sign as Section 1. Its simultaneous lattice basis criterion is the diagonal relation in Section 1. The external files are optional context and are not included in this study.

For an exact comparison take the common coordinate forms over \(\mathbb Q\) and weights \(\alpha_i=b,\ \beta_i=b+s_i\), \(b\ge\max |s_i|\). At level \(j\) span the forms of weight at least \(j\). For the two flags the intersection dimension \(d(i,j)\) counts coordinates with \(\alpha\ge i,\beta\ge j\).

The mixed difference \(d(i,j)-d(i+1,j)-d(i,j+1)+d(i+1,j+1)\) counts the coordinates of **exact** bidegree \((i,j)\). Their multiset of \(j-i\) is the Smith list. Over \(\mathbb Q[u]_{(u)}\) the Rees conditions require a coordinate of weight \(i\) to be divisible by \(u^i\), so cancelling the common shift gives the same two lattices in split coordinates.

This is a comparison of integral types. It avoids a characteristic-zero algebra structure on \(\mathbb F_p[t]_{(q)}\) or \(\mathbb Z_{(p)}\).

There is even a finite description satisfying the full **flag predicate** for the first example. The zero jet has weights \((0,0)\) by lines 30-47. Use all positive reals as the dense subgroup. At \(\mu\in(1,2]\) use weights \((1,1)\), at \((2,4]\) use \((0,2)\), and elsewhere use the zero jet. This path is compactly supported and left constant.

For every \(1<t<2\), the intervals \((a,ta]\), \(a=1,2,4\), are disjoint. Exactly on such an interval the pair \(\mu/t,\mu\) crosses that cut, including the stated right endpoint. Elsewhere it crosses none. The three types are \((1,1),(-1,1),(-2,0)\), all nonzero, with strictly ordered cuts. This proves the stated interval condition for every dilation in the stated range.

The middle type is exactly the measured pole type. The other two show why the flag predicate itself does not impose local determinant balance.

A separate external structure named `ShtukaOf` includes `low`, `scale`, `value`, `frobenius`, `short`, `unique` and `algebra`. Its Frobenius rescaling has two conjugation bounds. Matrix trace duality does not give those bounds. An external transcript describes Gestalten as the opposite category of Stefanich rings.

A rank table and a commuting face supply neither that category nor its transmutation functor.

### Manuscript evidence and precise interface

The external comparison uses an arithmetic tensor curve manuscript family dated 30 December 2026. The following table records verbatim single-line substrings from that earlier audit. The cited files are optional external inputs and are not included here. The right column gives the use or restriction, not an endorsement of a claimed global theorem.

| Source | Verbatim | Reading |
|---|---|---|
| `guide/guide.tex:100` | `The construction uses asymptotic tensor geometry.` | Starting point |
| `guide/guide.tex:101` | `\emph{admissible Euclidean tensor price} on rational tensors and construct the stacks` | Additional input |
| `guide/guide.tex:232` | `From finitely many commuting operators we form commutative rings` | Coordinate construction |
| `guide/guide.tex:233` | `of coordinates by a double commutant condition at each evaluation, allowing auxiliary tensor factors.` | Stronger than one flat square |
| `guide/guide.tex:234` | `We take the union over finite sets of tensor factors, invert the` | Passage beyond one finite test |
| `guide/guide.tex:235` | `reindexing arrows and identify pairs of positions in the closure` | Diagonal closure in the following line |
| `guide/guide.tex:244` | `\mathcal C_F=[K_F\backslash Y]\longrightarrow [K\backslash Y]=\mathcal C_\Q,` | Stack quotient of the position presheaf |
| `guide/guide.tex:260` | `A local comparison with \(\mathcal C_\Q\) remains open.` | The guide's own boundary for the Scholze comparison |
| `guide/guide.tex:781` | `Frobenius moves one leg at a time` | Partial Frobenius in the analogy |
| `guide/guide.tex:782` | `Here we translate individual lattice modifications at a prime` | The actual operation described |
| `I/paper.tex:338` | `\|u-v\|\log\rank M.` | Two-site price |
| `I/paper.tex:1082` | `value is exactly \(r\).` | Two-site spectral value |
| `I/paper.tex:1166` | `The projective height \(h(T)=\sum_v n_v\ell_v(T)\) of a nonzero` | Local norm convention in the preceding lines |
| `I/paper.tex:1190` | `\sum_{v\in V} n_v a_v\le h(T).` | Section 3 proves the rational matrix case |
| `I/paper.tex:2948` | `design can be taken along a nonprincipal ultrafilter.` | Additional limiting procedure |
| `I/paper.tex:16558` | `m_{\bar\rho}(-t)=m_\rho(t).` | Reflection with representation duality |
| `I/paper.tex:16571` | `\int_\R\|A_\rho(F_P,t)\|_{\mathrm{HS}}^2\,dN_\rho(t).` | Squared norm summand |
| `II/paper.tex:194` | `an antiunitary \(J\) commuting with pullback, with \(J^2=-1\).` | Real rotation alone does not construct this operator |
| `II/paper.tex:308` | `We make no claim about unrestricted sheaf cohomology.` | Explicit scope |
| `VI/paper.tex:200` | `It preserves simple multiplicities, dimensions,` | Geometric reciprocity requires much more |
| `VI/paper.tex:201` | `weights, sums, tensors, duals and Schur` | Categorical structure |
| `VII.A/paper.tex:147` | `\(pM\subset N\subset M\) and \(M/N\) is a line.` | Elementary step |
| `VII.A/paper.tex:162` | `Frobenius. Over a number field this identification` | Periodic identification in lines 160-163 |
| `IX/paper.tex:346` | `\simeq Z_S(V_1^\vee\otimes V_2).` | Extension group in lines 343-347 |
| `guide/guide.tex:1145` | `Synthetic arithmetic cohomology~\cite{SyntheticComparison} at \(\ell\)` | Comparison used by the guide |
| `guide/guide.tex:1146` | `bounds their common rank above by twice the Selmer dimension, and` | Upper estimate |
| `guide/guide.tex:1147` | `harmonic forms at infinity bound it below by twice the order.` | Separate lower estimate |
| `XII/paper.tex:339` | `synthetic arithmetic cohomology with Galois cohomology` | Imported comparison |
| `XII/paper.tex:344` | `Read a finite interval of orders of a Laurent expansion` | Band of local coefficients |
| `XIV/paper.tex:9569` | `with identity differential. Write \(d=d_0+\Delta\), with` | Paired recurrence on faces |
| `XIV/paper.tex:9814` | `synthetic arithmetic cohomology in degree one is that of` | Scope of the port comparison |
| `XIV/paper.tex:9815` | `\eqref{based:port-system}.` | Identifies the cited system |
| `XV/paper.tex:216` | `D_A^*(0)=\frac{\vol G_2}{\vol G_1}` | Arithmetic volume, beyond a finite Gram matrix |
| `XVIII/paper.tex:221` | `skew for \(S\), with simple eigenvalues` | Skew convention, simplicity is extra |
| `XVIII/paper.tex:227` | `s_j(u)=u\lambda_j .` | Linear branch formula |
| `XVIII/paper.tex:236` | `\sum_{j=1}^r\|P_j\|^2=2\widehat h_{[0]}(P).` | Orthogonal identity in Section 4 |
| `guide/guide.tex:1340` | `For real \(u\), opposite crossings by \(u\lambda_j/i\) cancel in` | Signed count differs from squared norm |
| `XXI/paper.tex:184` | `test in terms of one adjoint Satake eigenvalue.` | Automorphic temperedness |
| `XXII/paper.tex:186` | `parameters at all places, including monodromy at the finite places.` | Global realization |
| `XXIII/paper.tex:187` | `one system of local weights for the cuspidal and discrete spectra.` | Multiplicities |
| `XXIV/paper.tex:188` | `Neither assertion is settled here.` | Two split group tests in lines 182-187 |
| `XXV/paper.tex:191` | `Over each completed residual profile, a coherent sheaf and its endomorphism` | Completed packets |
| `XXVI/paper.tex:187` | `infinite set of ranks, with specified wild inertia operators` | Reconstruction hypothesis |
| `XXVI.A/paper.tex:185` | `\(E_6,E_7,E_8\) under explicit integral Hecke identities.` | Conditional exceptional cases |
| `XXVII/paper.tex:181` | `in completed cohomology attached to an absolutely irreducible` | Completed cohomology |
| `XXVIII/paper.tex:183` | `pairing on a stack of Galois parameters.` | Shimura cochains |
| `XXIX/paper.tex:225` | `Moving the endpoint to \(5\) changes the extension class` | Loss of information |
| `XXIX/paper.tex:226` | `and the period, leaving all Galois traces unchanged.` | Trace data alone are insufficient |
| `XXIX/paper.tex:31873` | `systems of \cite[\S\S13--14]{S2}. Write \(M_S\) for meromorphic` | Formal star systems |
| `XXIX/paper.tex:31876` | `compact complex is the fibre of \(M_S\to\bigoplus_{v\in S^+}L_v\).` | Compact localization |
| `XXIX/paper.tex:31878` | `local cochains also at infinity.` | Extra place |
| `XXIX/paper.tex:31884` | `\(f:G^{j+1}\to V\) with \(f((g_i h))=h^{-1}f((g_i))\) for` | Continuous cochains and equivariance |
| `XXIX/paper.tex:32713` | `The synthetic arithmetic cohomology of the compact complex` | Protected Tate line |
| `XXIX/paper.tex:32714` | `for the protected Tate line is $W$ in degree three alone, in the Ind-category of amplified` | Different category and degree |
| `XXIX/paper.tex:32715` | `positive primitive quotients. A column realizing this` | Quotient qualification |
| `XXIX/paper.tex:38322` | `Take tests in an ultrapower along a free ultrafilter on \(N\).` | Nonstandard scaling |

### Exact matches and where the constructions separate

1. **Sections and elementary steps.** In a Smith basis each positive unit of an exponent replaces one generator by \(\pi\) times that generator. The quotient is one residue line, exactly the elementary shrinking operation. Negative units reverse it.

   An interval of orders \([a,b)\) in split coordinates gives \(\pi^aO_v/\pi^bO_v\), length \(b-a\), hence the linear count for a finite band. A1 determines these lengths and no coefficients of a global section.

2. **Localization.** The guide cites the earlier synthetic works separately in its bibliography at lines 2984-2989. Part XII uses the comparison, and Part XXIX gives a concrete construction for a finite Galois module killed by a power of \(\ell\), with ramification, \(2,\ell\) in the allowed set.

   In lines 31869-31895 it uses meromorphic sections, local completions allowing poles, completion before increasing pole bounds, and continuous equivariant cochains including the infinite place. Its compact complex is a homotopy fiber. The protected Tate calculation at lines 32712-32733 concerns amplified quotients, separated rows and sufficiently large test moduli.

   Its \(W\) is unrelated to our Wronskian.

3. **The exact algebra in common.** For any map \(f:A^0\to B^0\) of degree-zero modules its homotopy fiber \(\operatorname{Cone}(f)[-1]\) is the two-term complex \([A^0\xrightarrow{f}B^0]\) up to a differential sign. Take \(A^0=\bigoplus P_v/\pi_v^{b_v}P_v\), \(B^0=\bigoplus \pi_v^{-b_v}P_v/Q_v\), \(f=\bigoplus d_v\).

   This proves the identical fiber operation and computes its kernel and cokernel in Section 1. Local ranks alone do not specify a global section space. Apply the example from `XII/paper.tex:348-352` over \(\mathbb F_5\). Two linear maps out of a plane given by rows \((1,0),(1,0)\) have joint kernel dimension one, whereas \((1,0),(0,1)\) give zero.

   All local ranks are one in both cases. The direct sum above supplies no global compatibility comparison.

4. **Price and flow.** The exact identities transferred are the two-site normalization and matrix estimate of Section 3, and the orthogonal decomposition, paired slopes and squared norms of Section 4. Reflection of the unlabelled multiplicities is weaker than the representation-indexed formula of Part I.

   The rational skew block supplies the conjugate branches with a chosen metric. It cannot recover the polarizing arithmetic class or make all branch projections of a nonzero input nonzero.

| Boundary | What is established here | Status beyond it |
|---|---|---|
| Krichever and Drinfeld | Rational wave, H1 transport, two-step regularity, Smith modification | `NO_FORCED_LINK` to continuous KdV evolution, a global spectral sheaf or a moduli equivalence |
| Absolute shtukas | Split jet calculation and one full three-cut flag predicate | `NO_FORCED_LINK` to the Galois-lattice `ShtukaOf` package or a general extension of local types |
| Gestalten and the arithmetic tensor curve | Ordered modifications and dimension counts | `NO_FORCED_LINK` to a Stefanich ring, analytic stack, transmutation, global flow or local comparison |
| Synthetic cohomology | Two-term fiber, valuation bands and image lengths | `NO_FORCED_LINK` to stars, Selmer comparison, amplified quotients, compact Tate trace or cup products |
| Limits and prices | Matrix case and an elementary sequence of minor bounds | `NO_FORCED_LINK` to general admissibility, real scaled ranks, ultrafilters or nonstandard comparison |
| Positivity and zeros | Gram form, orthogonal split, finite crossing count | `NO_FORCED_LINK` to canonical heights, arithmetic spectral realization, unconditional RH, BSD or Weil positivity for global test functions |
| Reciprocity | Elementary ranks and traces | `NO_FORCED_LINK` to unconditional Langlands, monodromy, Hecke actions, packets, periods or transfer |
| Number fields | Finite multiplicities and the exact missing absolute-value bound | `NO_FORCED_LINK` to archimedean completion of \(\mathrm{Spec}\,\mathbb Z\), integer \(abc\) or a number-field Szpiro inequality |
