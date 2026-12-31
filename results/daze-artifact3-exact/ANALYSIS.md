# DAZE artifact 3 · From the arithmetic divisor to a closed state

20 December 2026 · Source audit and exact finite tests

**Finding.** The continued occupation terminal sees every zeta zero in the open strip with its order. The package even supplies a nonzero scalar bordered null vector and, separately, a nonzero prime vector on the strict right. The former has no proved transport to the physical boundary. The latter fails the closed equation everywhere on that side and has infinite norm on the line. This distinguishes three claims that the last sentence of the image compresses into one.

| Step | Verdict for the supplied sources | What survives |
|---|---|---|
| 1. Shallow diagonal to Fibonacci | **EXACT** | Word counts, ordered transfer and Cassini pairing. A “ballot” convention needs a definition. |
| 2. Fibonacci to totient half-density | **BRIDGE_GAP** | Primitive residues are an additional input in §4. Below is a reversible formal construction with an explicit marking and divisor filter. |
| 3. Weights to log measure and Mellin quotient | **EXACT** | Atomic readout, absolutely convergent for $\sigma>1$. The compensated scalar continues to $\sigma>0$ away from 1. |
| 4. Measure to prime flight, windings and mode | **EXACT** for the flight sample and arithmetic transforms, **OBSTRUCTED** for the claimed direct mode | The two logarithms differ by the shifted term. The physical kernel needs a separate theorem. |

Here $s=\sigma+it$, $\delta=\sigma-1/2$, and $p$ always denotes a prime. “Obstructed” refers to an identified construction or inference. No off-line zero is assumed to exist. This is neither a proof nor a disproof of RH.

## Evidence and scope

I compared the supplied image with the supplied text, checked the relevant sections of the 53-page PDF, checked the second note and compared all 233 regular archive members byte for byte with the extracted tree. No mismatches. PDF equation numbers and paths under that tree are used below. Lean basenames refer to `DAZE/`. The Lean audit is source-level. I did not run a build of the peer package or treat its progress labels as kernel receipts.

The PDF starts with the fixed Green response and uses a determinant line. The later `DAZE_NATIVE_CHAIN_IO.md` and `DAZE_RH_PROOF_RECORD.md` put the real AB and Selberg steps before Green elimination. The two routes require separate checks. `DAZE_RH_TRANSLATION_LEDGER.md` rows (24)–(25) flag the fixed-operator characteristic and its spectral state. Its row numbers differ from the proof record, whose (24) is an adjacent scalar quotient and whose (37)–(39) make the Fredholm claim.

Prior work checked against source includes the companion half-log audit, the full DAZE excavation, the counting analysis, the unified peel and the corresponding cartography entries. The counting sentence is the peer follow-up. The PDF's own distinction between winding and registration is at (11.4) and after (12.33).

## 1. What Pascal supplies

In PDF pp. 3–4, (2.1), $m$ in the image is the paper's total size $n$. A word of total size $m$ with $k$ double units has $m-2k$ single units and $m-k$ slots. Choose the $k$ double slots. Splitting on the first unit gives
$$
A_m(u)=\sum_{0\le k\le m/2}\binom{m-k}{k}u^k,\quad
A_m=A_{m-1}+uA_{m-2},\qquad A_0=A_1=1.
$$
Hence $A_m(1)=F_{m+1}$ for $F_0=0,F_1=1$. For $v_m=(F_{m+1},F_m)^T$ the matrix $T=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$ gives $v_{m+1}=Tv_m$. With $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$, $T^TJT=-J$ and $v_{m+1}^TJv_m=(-1)^m$. Thus the consecutive frame is unimodular. See `PascalVariational.lean` 45–65, 183–265. Its `pascalIncidence` at 522 is separately the path difference $x_{i+1}-x_i$.

The shear $(i,j)\mapsto(i+j,j)$ sends $i+2j=m$ to an antidiagonal. The additional anchor $r_0=\sum_k\binom Nk^2=\binom{2N}N$ follows by taking coefficient $N$ in $(1+x)^N(1+x)^N$. The two oriented half-disks in (2.3) have area $\pi(R-r_0)^2$. With the paper's choice $u=(R-r_0)^2$ and measure $u^{-1/2}du$, $f\mapsto\sqrt2 e^{x/2}f(e^{2x})$ is unitary to $L^2(dx)$ by substitution. It conjugates $e^{\tau/2}f(e^{2\tau}u)$ to translation by $\tau$. Thus on the generalized mode $u^{-s/2}$ one obtains
$$
\lambda(s)=-i(s-\tfrac12),\quad e^{-i\lambda(s)\log p}=p^{1/2-s}=z_p(s).
$$
The power is a generalized eigenfunction. Its squared norm would integrate $u^{-\sigma-1/2}$ at both ends, requiring incompatible inequalities. Geometry supplies the centered flight **once this density and the distances $\log p$ are specified**. Neither the counting recursion nor the area alone chooses the primes.

### What could “ballot moments” mean here?

I found no definition under “ballot” in the PDF, archive source and accompanying notes or `2/2.md`. The image adds that name. The word count imposes no prefix condition. For example, at size 3 both 12 and 21 occur at $k=1$, whereas requiring singles to lead weakly at each prefix leaves only 12. Possible factorial moments $A_m^{(j)}(1)$ are well defined but are an interpretation.

There is a specific **Abel moment** in the package. Put $q(n)=\varphi(n)/n$, $c_0=1/\zeta(2)$, $E(x)=\sum_{n\le x}q(n)-c_0 x$. `CompleteFiniteCompositeInletBound.lean` 691–695, 708–735, 6230–6254 uses the profile $E(\min(p,X))/\sqrt p$ and
$$
sI_X=X^{-s}E(X)-\sum_{j=1}^{X-1}((j+1)^{-s}-j^{-s})E(j)
+c_0\left(\sum_{n=1}^X n^{-s}-1-\int_1^X u^{-s}\,du\right).
$$
The declaration `finitePascalMoment_conormal` gives $s(1-s)I_X-c_0s=(1-s)\Phi_X$ for $X\ge1,\ \sigma>0,\ s\ne1$. This follows by telescoping the differences of $E$. The pair uses $I_X(s),I_X(1-s)$. **This moment consumes the totient count.** It cannot serve as its derivation from the Fibonacci total.

## 2. Test the arithmetic bridge and construct a repair

PDF (4.1) starts with primitive classes of a row of length $n$. Counting by gcd gives $\sum_{d\mid n}\varphi(d)=n$, including $\varphi(1)=1$. Inclusion–exclusion gives
$$
q(n)=\sum_{d\mid n}\frac{\mu(d)}d=\prod_{p\mid n}(1-p^{-1}).
$$
In `FiniteOccupation.lean` 22–49, `occupationCoefficient` starts with `Nat.totient`. At 2811–2825 the operator `finitePascalIncidence` subtracts a weighted **largest-prime parent**. At 2857–2905 `finitePascalOccupation` already contains $q(n)n^{-s}$. `CompleteFiniteSourceFullTransport.lean` 149–162 groups this column by prime prefixes. The two sampled rays in `ResolvedMeridionalGreen.lean` 3273–3277 enter a meridian. They supply no primitive-residue filter there. The separate formal series in `2/2.md` §1 give a unitriangular substitution and $(1-X)/(1-pX)$, the latter with $p$ already inserted.

Plain equality fails at $m=n=2$ ($2$ versus $1/(2\sqrt2)$). More structurally, every fixed linear observation of $T^n v_0$ obeys the Fibonacci recursion. The proposed weights start with $1,1/(2\sqrt2),2/(3\sqrt3)$ at $n=1,2,3$ and violate it. This excludes that restricted model. It leaves plenty of room for a transform.

### An explicit additional operator, proposed here

Keep the full series $B(t)=\sum_{m\ge0}F_{m+1}t^m=(1-t-t^2)^{-1}$. Restore the double-unit marker using the known tiling rule. Then
$$
A(t,u)=\frac{B(t)}{1+(1-u)t^2 B(t)}=\frac1{1-t-ut^2},\qquad
[u]A=t^2\left(\frac{B}{1+t^2B}\right)^2.
$$
For $n\ge1$, $g_n=[t^{n+1}u]A=n$. One domino can start in any position $j=1,\dots,n$ of length $n+1$. Retain starts with $\gcd(j,n)=1$, or apply the divisor Möbius filter to $g$. The result is exactly
$$
\boxed{w_n=n^{-3/2}\sum_{d\mid n}\mu(d)g_{n/d}
          =\frac{\varphi(n)}{n\sqrt n}.}
$$
This even has a formal inverse after removing the half-density. Recover $g_n=\sum_{d\mid n} d^{3/2}w_d$, take $H=\sqrt{\sum_{n\ge1}g_nt^{n-1}}$ with constant 1, and recover $B=H/(1-t^2H)$. All formal operations after unweighting use rational coefficients here. The construction acts on the **whole sequence**. The marking, index shift and coprimality rule are explicit new choices. Specialization at $u=1$ alone does not determine a bivariate extension, since adding $(u-1)C(t,u)$ leaves it unchanged. A proof that the native DAZE readout implements this marking would settle this interpretation of arrow 2. The state question below persists even if this repair is adopted.

## 3. The occupation measure and the sharp convergence boundary

Write $c(n;s)=q(n)n^{-s}$. PDF (4.4) removes $p=P^+(n)$ and multiplies by $p^{-s}$, including $1-1/p$ only at the first copy of $p$. The resulting shift $S_X$ is strictly lower triangular, so $(I-S_X)^{-1}=\sum_{j=0}^{X-1}S_X^j$ produces $c_X$ from $e_1$. Equations (5.1)–(5.3) give the same column in the orthonormal basis $\sqrt n\,\delta_n$ of $\ell^2(1/n)$ with coefficients $c(n;s)/\sqrt n$ and a product cutoff $\prod p^{k_p}\le X$.

Define, in the notation of the image,
$$
\mu_{\rm prime}=\sum_{n\ge1}w_n\delta_{\log n}.
$$
This is the locally finite measure reconstructed from (4.1)–(4.3) and (5.3). I did not find this named measure or a separate ballot measure specified in the PDF. Its atoms include the unit and all composites. It is an amplitude convention. At $s=1/2$, $c(n;1/2)=w_n$, while the orthonormal coefficient there is $q(n)/n$. At $s=0$ the **finite** orthonormal coefficients equal $w_n$. Squaring amplitudes would change the measure.

Evaluating the Mellin kernel at $x=\log p$ gives $z_p(s)$. The mass-weighted contribution is $w_p z_p(s)=(1-1/p)p^{-s}$. Extracting primes from the support is also precise. The positive additive indecomposables of $\{\log n\}$ are $\log p$ by unique factorization. One can recover them from the support, then sample the known kernel. This is different from integrating it over the entire measure.

For $\sigma>1$, dominated by $\sum n^{-\sigma}$, one obtains
$$
\begin{aligned}
\int e^{-(s-1/2)x}\,d\mu_{\rm prime}
 &=\sum_{n\ge1} q(n)n^{-s}
 =\zeta(s)\sum_{d\ge1}\mu(d)d^{-s-1}\\
 &=\frac{\zeta(s)}{\zeta(s+1)}=:b^*(s)
 =\prod_p G_p(s),\\
G_p(s)&=1+(1-p^{-1})\sum_{k\ge1}p^{-ks}
       =\frac{1-p^{-1-s}}{1-p^{-s}}.
\end{aligned}
$$
The Möbius series in the first line is absolutely convergent for $\sigma>0$. On that half-plane $\zeta(s+1)$ is finite and zero-free by its absolutely convergent Euler product. At **every** point of the open strip it is a holomorphic unit. Thus $\operatorname{ord}_\rho b^*=\operatorname{ord}_\rho\zeta$, including multiplicities. The pole at $s=1$ is outside the open strip. No state occurs in this proof.

### Why the raw integral diverges but compensation works

The elementary floor sum
$$
A(X)=\sum_{n\le X}q(n)=\sum_{d\le X}\frac{\mu(d)}d\lfloor X/d\rfloor
     =c_0 X+E(X),\qquad |E(X)|\le3+\log X
$$
follows by bounding floor errors by the harmonic sum and the omitted tail by $X\sum_{d>X}d^{-2}$. A further partial summation yields $\sum_{n\le X}\varphi(n)=c_0X^2/2+O(X\log(2X))$ with $c_0=6/\pi^2$. For fixed $\sigma>0$ and $s\ne1$, integrate against $dA$ from $1^-$ to obtain
$$
\begin{aligned}
S_X(s)&=\sum_{n\le X}q(n)n^{-s}
       =\frac{c_0 X^{1-s}}{1-s}+\Phi_X(s),\\
\Phi_X(s)&=\frac{c_0s}{s-1}+s\int_1^\infty E(x)x^{-s-1}dx
 + E(X)X^{-s}-s\int_X^\infty E(x)x^{-s-1}dx .
\end{aligned}
$$
The first two terms of $\Phi_X$ are holomorphic away from 1, agree with $b^*$ on $\sigma>1$, and hence give its continuation. The last two are $O_K(X^{-\inf_K\sigma}\log(2X))$ on compact subsets $K$ of the punctured half-plane. This is PDF (4.8), (4.12)–(4.17), `FiniteOccupation.lean` 112–136, 310–433 and `DualSheetCompletion.lean` 538 ff.

It follows that $|S_X(s)|\sim c_0X^{1-\sigma}/|1-s|$ throughout the open strip, even at a zero. The integral lacks absolute convergence there and the ordered truncations diverge as well. At $s=1$ growth is $c_0\log X+O(1)$, and at $1+it,\ t\ne0$, $X^{-it}$ oscillates without a limit. Both ordinary and absolute abscissae are 1. In particular the measure has infinite mass and even $\sum_n w_n^2=\infty$ by Cauchy–Schwarz on dyadic blocks and $A(X)\sim c_0X$. The weighted occupation column itself has finite squared norm $\sum q(n)^2 n^{-1-2\sigma}$ for $\sigma>0$. The raw cap $f\mapsto\sum_{n\le X} f_n$ on $\ell^2(1/n)$ has norm $\sqrt{\sum_{n\le X}n}$. Strong column convergence cannot justify taking this cap in the limit.

### Local positivity and its precise scope

Put $r=p^{-1/2}$, $d^2=1-r^2$, $z=z_p(s)$ and $w=rz=p^{-s}$. In PDF (3.1)–(3.6) the involution $\left(\begin{smallmatrix}-r&d\\d&r\end{smallmatrix}\right)$ with feedback $b=z\eta$ gives $\eta=da/(1-rz)$, $a'=\Theta a$ and $a+rdb=f_p(z)a$. In particular
$$
\Theta=\frac{z-r}{1-rz},\quad
f_p(z)=1+r^2+r\Theta=\frac{1-w/p}{1-w}
      =\frac1p+\frac{1-1/p}{1-w}.
$$
For $|w|<1$ both numerator and denominator are nonzero, and
$$
\Re f_p=\frac{1+1/p}{2}
+\frac{1-1/p}{2}\frac{1-|w|^2}{|1-w|^2}>\frac{1+1/p}{2}.
$$
Thus $f_p$ is positive-real (Carathéodory), $if_p$ has positive imaginary part, and the Cayley transform $(f_p-1)/(f_p+1)$ is Schur by $|f_p+1|^2-|f_p-1|^2=4\Re f_p$. The domain $|z|<\sqrt p$ is exactly $\sigma>0$. $f_p$ itself exceeds 1 on the real positive $s$ axis. In contrast the **scattering** defect is
$$
1-|\Theta|^2=\frac{(1-r^2)(1-|z|^2)}{|1-rz|^2},\qquad
|z|=p^{1/2-\sigma}.
$$
It changes sign at $\sigma=1/2$, positive to the right. No multiplication of positive-real functions preserves this bound in general. Even at a common $s$, take $p=2,3,5$ and $s=\epsilon(1+i)$. Each factor is asymptotic to $(1-1/p)/(s\log p)$, so their product has negative real part for sufficiently small $\epsilon>0$. A finite diagonal direct sum retains the real-part bound. A finite product is holomorphic and zero-free on $\sigma>0$, with modulus at most $\prod_{p\in P}(1+p^{-1-\sigma})/(1-p^{-\sigma})$. This bound depends on the cut.

## 4. AB circulation, HP spikes and the Euler product

### Three scalar readouts, with exact conversions

The native proof record (20)–(24) keeps angular winding one while allowing repetition $k\ge1$. Its cancellation
$$
\frac{1-p^{-k}}{2\sinh(k\log p/2)}=p^{-k/2},\qquad
p^{-k/2}z_p(s)^k=p^{-ks}
$$
is immediate. See `SelbergFirstWinding.lean` 132–157, 187–209, 238–273, 280–352, 594–600. The sewn cone row on $(1,1)$ is $P_p=1-p^{-s}$. Its flux is $-\arg P_p$, its amplitude is $|P_p|$, and the real first energy is $4(1-\mathrm{flux}/(2\pi))^2$. Since $\Re P_p>0$ for $\sigma>0$, the square root recovers the chosen branch. The test reconstructs $(1-|P_p|e^{-i\,\mathrm{flux}})^k/k=p^{-ks}/k$. The amplitude and flux already depend on $s$. A real energy for each input parameter does not establish that $\lambda(s)$ is an eigenvalue of one fixed self-adjoint operator.

In `NativeABHamiltonian.lean` 91–144 and 183–205 the repeated operator is $(p^{-ks}/k)P_+$ where $P_+=(I-iJ)/2$ is the trace-one first-winding projector (`ResolvedMeridionalGreen.lean` 11116 ff., $J$ the quarter turn). Lean indexes it by $k-1$. In particular for $n=\prod p^{k_p}$,
$$
c(n;s)=\prod_{p\mid n}(1-p^{-1})\,k_p\operatorname{tr}T_{p,k_p}(s).
$$
The empty product is 1. This is a genuine reverse reconstruction from orbit traces, `selbergIntegerOccupation_eq`. For a finite set $C$ of $(p,k)$ and a test $\psi$, the HP operator `nativeABSpikeTrain` is
$$
P_+\sum_{(p,k)\in C}\psi(k\log p)(\log p)p^{-ks}.
$$
It is the negative derivative of the weighted trace sum after taking the trace. Thus the underlying uncentered spike distribution is $\sum_{p,k}(\log p)\delta_{k\log p}$, or with centering multiply each atom by $p^{-k/2}$. It gives no mass at $\log6$ while $\mu_{\rm prime}$ gives $1/(3\sqrt6)$. Equality of the measures would be false.

On $\sigma>1$ normal convergence permits products, logarithms normalized at $+\infty$, and differentiation. With $L(s)=\sum_{p,k}p^{-ks}/k$,
$$
\begin{aligned}
L(s)&=\log\zeta(s),\qquad -L'(s)=\sum_{p,k}(\log p)p^{-ks}=-\zeta'/\zeta(s),\\
\log b^*(s)&=L(s)-L(s+1)=\sum_{p,k}(1-p^{-k})p^{-ks}/k,\\
-\frac{(b^*)'(s)}{b^*(s)}&=\sum_{p,k}(1-p^{-k})(\log p)p^{-ks}.
\end{aligned}
$$
The derivative weights are $\Lambda(n)$ and $(1-1/n)\Lambda(n)$ respectively, consistent with `selbergRelativePrimePowerCoefficient` and [DLMF 27.4.12](https://dlmf.nist.gov/27.4.E12). At $2^2$ the two log coefficients are $1/2$ and $3/8$. Conversely $L(s)=\sum_{j\ge0}\log b^*(s+j)$ by telescoping. At the measure level take the convolution logarithm about $\delta_0$, divide the positive-station weights by $1-e^{-x}$, then multiply by $x$. This yields the centered spike distribution. The log series is locally finite coefficientwise since every nonunit station is at least $\log 2$. Invert by undoing those two weights and convolution exponentiation. These are precise senses of “same arithmetic datum”.

### Ordinary prime sums diverge at every interior point

The totient estimate alone would leave the prime sums unproved. Use the [prime number theorem with remainder](https://dlmf.nist.gov/27.12.E5). For fixed $0<\sigma<1$, partial summation against $\pi(x)$ gives
$$
\sum_{p\le X}p^{-s}
=\int_2^X\frac{x^{-s}}{\log x}\,dx+o_s(X^{1-\sigma}/\log X)
=\frac{X^{1-s}}{(1-s)\log X}+o_s(X^{1-\sigma}/\log X).
$$
Indeed the endpoint and the integrated error from $\pi(x)-\mathrm{li}(x)=o(x/\log x)$ are little-oh at this scale by splitting at a fixed large point. Integrating the main integral by parts leaves $O_s(1+X^{1-\sigma}/\log^2 X)$. The entire $k\ge2$ contribution through $p\le X$ is bounded by $(1-2^{-\sigma})^{-1}\sum_{2\le n\le X}n^{-2\sigma}=o_\sigma(X^{1-\sigma}/\log X)$, also for the cutoff $p^k\le X$. The shifted logarithm converges absolutely.

Consequently both the AB log sum and the **sum of chosen local logs** of the quotient have the displayed leading term. Their moduli diverge. Exponentiation needs a separate argument. For $t=0$ the quotient product tends to $+\infty$. For $t\ne0$, choose $X$ along alternating phases of $e^{-it\log X}/(1-s)$ attaining its positive and negative real extrema, rounding to integers with phase error $o(1)$. The real parts of the log sums go to $+\infty$ and $-\infty$ on the two subsequences. The product moduli therefore have limsup infinity and liminf zero. This concerns the ordinary increasing prime order. Neither this result nor the abscissa 1 forbids continuation. The logs have branch singularities at zeros, while the logarithmic derivatives are meromorphic, with residue $-m$ for the negative derivative at an order-$m$ zero.

### What regularization can and cannot supply

On $\sigma>1/2$, $P_s=\mathrm{diag}(p^{-s})$ is Hilbert–Schmidt. The product
$$
D_2(s)=\prod_p(1-p^{-s})e^{p^{-s}},\qquad
U_2(s)=\frac{D_2(s+1)}{D_2(s)}
=\exp\sum_{p\ \mathrm{prime}}\sum_{k\ge2}(1-p^{-k})p^{-ks}/k
$$
uses all primes and repetitions $k\ge2$. It is a holomorphic unit by the quadratic tail bound above. This is the diagonal regularized determinant and the relative repeated unit of `FirstWindingSpikeDecimation.lean` 81–191. On the convergence half-plane,
$$
b^*(s)=U_2(s)\exp\sum_p (1-p^{-1})p^{-s}.
$$
On the strict right the file defines `fwContinuedPrimitive` by $b^*/U_2$. This carries the entire divisor. It supplies no independent zero-free continuation of the primitive exponential. A proof that it extends as a **unit** away from the pole would already exclude every strict-right zero. This isolates where a regularization must do actual arithmetic work.

## 5. Why would a scalar zero produce a physical state?

### L0. What would be enough?

A holomorphic trace-class family $K(s)$ with $\det_F(I-K(s))=u(s)b^*(s)$, $u$ a unit, would give a kernel at each zero by the Fredholm alternative and the determinant product over eigenvalues. It would still require an identification with the physical equation and a nonzero boundary readout. A compact analytic family can instead use local finite-dimensional Fredholm reduction. An explicit equation-preserving boundary lift also suffices. The ordinary determinant uses trace class. The boundary-lift approach can work without a determinant. Neither a zero of an arbitrary matrix coefficient (take the $(1,1)$ entry of $\left(\begin{smallmatrix}b^*&1\\1&0\end{smallmatrix}\right)$, determinant $-1$) nor an auxiliary determinant supplies this identification. Determinant order also need not equal kernel dimension, as the one-dimensional pencil $(s-\rho)^m$ shows.

### L1. What does the arithmetic state actually solve?

In (4.7)–(4.11), $\gamma=c_0/(1-s)$ and $\tau_X$ sums the coordinates. Direct multiplication gives
$$
\begin{pmatrix}I-S_X&0&-e_1\\0&1&-\gamma\\ \tau_X&-X^{1-s}&0\end{pmatrix}
\begin{pmatrix}c_X\\\gamma\\1\end{pmatrix}=(0,0,\Phi_X)^T.
$$
Unitriangular reduction gives a scalar terminal without division. The prime cut $g_j=\prod_{i\le j}G_{p_i}$ retains every exponent. The integer cut $U_{j,X}$ discards powers above $X$. In (5.4)–(5.11) the missing geometric tails $E_{j,X}=G_{p_j}U_{j-1,X}-U_{j,X}$ give
$$
g_m-\Phi_X=\sum_{j=1}^m(g_m/g_j)E_{j,X}+\gamma X^{1-s}.
$$
Thus even the exact finite product requires corrections. At a zero the source residual tends to zero with the inlet fixed. `FiniteGate.lean` 105 ff. actually defines the scalar limit $\left(\begin{smallmatrix}1&-1\\b^*&0\end{smallmatrix}\right)$ with null vector $(1,1)$ there. `NativeABHamiltonian.lean` 154–178, 273–312 uses the limit of $\Phi_X(s)$ times the **shifted** exponential of orbit traces at $s+1$. That exponential converges to $\zeta(s+1)$ on $\sigma>0$. Hence `selbergOccupationDeterminant_germ` computes $\zeta(s)$, and `NativePascalConeChain.lean` 1363–1429 obtains the scalar divisor and set equality. All of this works without a strip Euler product. The definition contains no determinant of a completed physical return.

### L2. Which physical operator is fixed in the PDF?

On $\mathcal K=\ell^2(\mathbb P)$, $L=\mathrm{diag}(\log p)$ and $\mathcal K_{1/2}=\operatorname{Dom}L^{1/2}$. PDF (6.2)–(6.10) use a positive Dirichlet form $A_G$ and a first-mode trace
$$
(\Gamma_G v)_p=r_pd_p\int_{-\pi}^{\pi}v(\log p,y)\pi^{-1/2}\cos(y/2)\,dy .
$$
The row bound $\|J_G^*e_p\|^2\ll1/(p\log^2p)$ for $J_G=\Gamma_G A_G^{-1/2}$ is summable, so $Q=J_GJ_G^*\ge0$ is trace class. The Cayley return $V=(Q-iI)(Q+iI)^{-1}$ is unitary. With $R,D,Z,\Theta$ diagonal in the lower-case cell data, (8.1)–(8.3) define
$$
F=I-RZ,\quad C=I+VR,\quad W=R+DC^{-1}VD,\quad
S=I-V\Theta,\quad H=I-WZ,\qquad HF^{-1}D=DC^{-1}S .
$$
The block involution and the unitary feedback give norm conservation for $W$. Inverting the cell uses $(V+R)^{-1}$, which exists since $\|R\|<1$, giving surjectivity. These maps really do carry solutions of $S$ to solutions of $H$ in their bounded domain. They do not include the source terminal.

For $\delta>0$ let $a=2^{-\delta}<1$ and $k=(2^{-1/2}+a)/(1+2^{-1/2}a)<1$. The maximum of $|(z-r)/(1-rz)|$ for $|z|\le a$ occurs at $-a$ (compare squared moduli at fixed $|z|$). Thus $\|Z\|\le a,\ \|\Theta\|\le k$ even on the infinite boundary. Consequently
$$
\|H\eta\|\ge(1-a)\|\eta\|,\qquad
\|Sx\|\ge(1-k)\|x\|.
$$
Both inverses are given by Neumann series. The closed state condition $\eta=WZ\eta\ne0$ would imply
$$
0=\|\eta\|^2-\|Z\eta\|^2=\sum_p(1-p^{1-2\sigma})|\eta_p|^2 .
$$
Every nonzero term has the same strict sign off the line. On the left $Z$ is unbounded, so the calculation requires $\eta\in\operatorname{Dom}Z$. PDF Theorem 10.3 avoids that issue by reflecting via $\xi(s)=\xi(1-s)$. The archimedean prefactor $\frac12s(s-1)\pi^{-s/2}\Gamma(s/2)$ is a unit inside the strip. It transfers scalar symmetry. The record's Euclidean $e^{-\pi}$ and phase $e^{i\pi}=-1$ also do not turn a nonzero residual into zero.

### L3. What survives the Green elimination?

For the literal three-row differential (8.4)–(8.11) set $Q_c=ZD$, $H_c=RD$, $G=I+H_cF^{-1}Q_c$. On $b=F^{-1}Q_c x+\Delta b$ and observation $Gx-E_N$ the three outputs are
$$
(F\Delta b,\ -E_N-H_c\Delta b,\ Sx-VD\Delta b).
$$
Adding $VDF^{-1}$ times row one to row three leaves $Sx$ exactly. A coordinate shear can expose the little terminal while keeping a different nonzero row.

There is an explicit checksum for this in the tarball. With $a_X$ the inlet-one chronological input, $T_X$ its chronological boundary matrix, $S_X^{\rm phys}=I-V_X\Theta_X$, define
$$
t_X=T_Xa_X=e_{\rm last}\Phi_X,\qquad
b_X=(S_X^{\rm phys}-T_X)a_X .
$$
The restored physical Green row is $(I-V_X)^{-1}(t_X+b_X)$. This is `FirstWindingNativeRootRows.lean` 12–40, with the difference defined in `ResolvedMeridionalGreen.lean` 6580–6598. `SourceTransport.lean` 4554–4563, 4923–4955 distinguishes the two residuals. For $X\ge2$,
$$
\boxed{\|b_X\|\ge(1-k)\|a_X\|-|\Phi_X|\ge1-k-|\Phi_X|.}
$$
At a hypothetical strict-right zero the liminf is at least $1-k>0$, regardless of the unitary $V_X$. Compare `not_tendsto_norm_canonicalVariationalFullWarpClosureCorrection_zero` at line 7543. The restored row itself has norm at least $(1-k)/2$ since $\|I-V_X\|\le2$. The older `NativeRootComposition 2.lean` 48–73 tries to replace this by the single-$\Phi_X$ row. The rewrite at `ResolvedMeridionalGreen.lean` 5054–5070 actually retains the physical closure.

This is a **quantitative obstruction for that finite passage**. In particular, the source discrepancy $E(X)$, the carry in (5.7), the closure correction $b_X$ and the counting shortfall below are four different quantities. It neither rules out a different explicit lift nor asserts existence of a strict-right zero. Lemma 7.1 on pp. 15–16 correctly explains how compactness could help given a uniform physical form bound, convergence of operators, a vanishing physical residual and a fixed bounded nonzero inlet. The paper explicitly distinguishes those hypotheses from its Fock bound (4.6).

### L4. Does the determinant argument bypass that finite obstruction?

There is a real infinite-dimensional relative determinant. On $\Omega=\{\sigma>1/2\}\setminus\{1\}$ take $B=-i(I+\Theta)(I-\Theta)^{-1}$ and $M=B-Q$. Using the PDF convention linear in the first slot, (8.25)–(8.33) yield
$$
-\Im\langle Mx,x\rangle=\sum_p\frac{1-|\Theta_p|^2}{|1-\Theta_p|^2}|x_p|^2
\ge c_\sigma\|x\|^2,\quad c_\sigma=\frac{1-k}{1+k}.
$$
The same bound applies with opposite sign to the adjoint and to orthogonal compressions. A lower bound gives closed range, and the adjoint kernel is zero, so the range is all. Split at $e_0=e_2$ (first prime) and eliminate the complement. Then
$$
x_s=(1,-M_{\perp\perp}^{-1}m_{\perp0}),\quad Mx_s=f_1e_0,\quad
f_1=m_{00}-m_{0\perp}M_{\perp\perp}^{-1}m_{\perp0},\quad
-\Im f_1\ge c_\sigma\|x_s\|^2\ge c_\sigma .
$$
Both $B$ and $M$ are invertible, and $B^{-1}Q$ is trace class. Consequently
$$
\Delta_{\rm phys}=\det_F(I-B^{-1}Q)=(f_1/B_{00})\Delta_\perp
$$
is a holomorphic **unit** there. The determinant reduction uses triangular factors with off-diagonal rank-one nilpotents. In the current coordinates (8.29)–(8.31) this is $H\eta_s=j f_1$, $[P_{\rm out}\eta_s]_0=1$ and $1=f_1 T$ for a holomorphic response $T=[P_{\rm out}H^{-1}j]_0$. These are substantive global results.

**The precise question for Theorem 9.2** is whether the already fixed physical section has a holomorphic nowhere-vanishing frame $e_{\rm bord}$ on $\Omega$ with $\delta_{\rm FW}=b^*e_{\rm bord}$ on $\Omega_A=\{\sigma>3/2\}$. If so, the identity theorem extends the equality and (9.30)–(9.38) do give the normalized state at a hypothetical right zero. The problem is establishing that hypothesis.

1. Equation (9.4) changes the Schur face of the **physical** bordered block $\left(\begin{smallmatrix}C&-VDZ\\-D&F\end{smallmatrix}\right)$ from $S\oplus F$ to $C\oplus H$. Equation (9.5) reduces $S$ with its full tail. Neither has the compensated source differential (4.7) on a side. In finite dimensions their determinant content is $\det S\det F=\det C\det H$. The separate arithmetic coordinate (9.8) is $\det F(s+1)/\det F(s)$. The first equation retains the $S,C$ factors. One must account for their sections and every complement. Even one prime with $V=-1$ gives $H=1+z$, $S=1+\Theta$, $C=1-r$, satisfying the whole square for arbitrary $s$ in the right domain. The square alone places no arithmetic marking.
2. Equations (9.9)–(9.12) correctly distinguish frame arrows from section arrows by the shell $b_{P'}/b_P$. An abstract frame limit carries the **chosen** marking $b^*$ by linearity. The full physical section is independently fixed. In (9.13)–(9.21), (A.10)–(A.17), the needed complementary Euler coefficient frame $\varepsilon^\vee_{F_{P^c}}$ and common-source maps are named. Cancelling $\sigma_\alpha^j$ in (9.15) proves a composition identity. It does not construct a normalized complement satisfying both the refinement identity (9.18)/(A.14) and the marked anchor evaluation (9.25)–(9.26)/(A.24)–(A.25).
3. A concrete test is to multiply every complementary coefficient insertion by a common holomorphic unit $h$ (even 2), using the reciprocal on the inverse. This preserves the frame refinement, chart gluing, invertibility and holomorphy equations through (A.19), while multiplying the placed frame by $h$. With the physical section fixed, the anchor normalization cannot follow from those compatibilities alone. Fixing the scale by the **ordinary Euler** frame on the anchor requires proving that this very normalization extends as a unit over $\Omega$. Appendix A.3 itself computes the ordinary canonical-tail scale $\delta_{\rm FW}/b_P$, which collapses at $s=3/4$ as the prime cut grows. Appendix A.4 uses (A.25) in deriving (A.28), so (A.28) cannot supply missing evidence for (A.25). The repeated-unit calculation in §4 above identifies the primitive term lost by using a quadratic regularization.

The test demonstrates underdetermination by the displayed compatibilities. It does not falsify an independently normalized comparison. In a physical coordinate the required frame **must** equal $\Delta_{\rm phys}/b^*$ off the divisor. At a putative order-$m$ right zero the quotient has a pole of order $m$. Equivalently $f_1=E_0 b^*$ with $E_0$ regular there would contradict $-\Im f_1\ge c_\sigma$. The existence of *some* holomorphic unit multiplier on $\Omega$ is equivalent to zero-freeness of $b^*$ there, since $\Delta_{\rm phys}$ is a unit. The comparison must be proved independently. Calling it a frame does not reduce that burden. No application of (9.29) on the critical line is available from this open domain.

**Appendix B check.** B.2 assumes Theorem 9.2. B.3 samples roots $\rho_N\to\rho$ by Rouché, a valid consequence of local uniform convergence. Its central step is (B.21)–(B.25),
$$
D_{A,\alpha}Y_\alpha^0=Y_\alpha^1(D^\sharp\oplus I).
$$
The rank-one source in (B.15) is introduced as $D^\sharp u=\kappa b^* h$, $u=R_0h$. Equation (B.21) calls the isomorphism to this **limiting** source a defining chain identity. The formulas in §9 for physical Schur reductions and finite occupation shears give no such invertible normalization of $D^\sharp\oplus I$ through its potential singularity. Under the claimed holomorphic transport and bounded inlet assumptions one can also pass to the limit at $\rho$ using (B.16). The physical inverse would give $Y^0(u,0)=0$, contradicting the inlet. Taking roots along a sequence does not supply that square. More quantitatively (B.27)–(B.37) require
$$
1\le\|L_\alpha(\rho_N)\|\,\|D_{A,\alpha}(\rho_N)^{-1}\|\,\|g_N\|\,|d_N|.
$$
If $d_N\to0$ and the physical inverse stays bounded, a noncollapsed inlet and uniformly bounded transport of the forcing cannot coexist. This identifies the precise test for any replacement construction.

### L5. Does the later native completion change the answer?

**There are actual completed spaces and operators.** `CompletedFredholmTarget.lean` 49–84 defines a four-component state. Put $I=\mathbb P\sqcup\{*\}$. Bulk is $\ell^2(I\sqcup I)$, boundary $\ell^2(\mathbb P)$, chronology and correction each $\ell^2(I)$. `CompletedStateMetric.lean` 139–171 gives the product norm and the boundary projection. `CompletedDAZEReturn.lean` 46–56, 115–165 composes this projection with a piecewise boundary return $T(s)$. The equation is $q_{\rm boundary}=T(s)q_{\rm boundary}$. A nonzero bulk vector with zero other slots satisfies it vacuously. The source's own comments at `CompletedFredholmTarget.lean` 98–165 recognize the need for **nonzero boundary** and a domain satisfying the other rows.

* In the strict right branch, `CompletedJuliaReturn.lean` 34–45 and `AllPrimeGate.lean` 116–136 give $T=\mathrm{diag}(\omega_p\Theta_p)$ with $\omega_p=2r_p/(1+r_p^2)+i(1-r_p^2)/(1+r_p^2)$ from `NativeABHamiltonian.lean` 3019 ff. It has norm at most $k<1$. The left branch uses inverse Julia propagation. On the line the choice is $\mathrm{diag}(\omega_p e^{-it\log p})$ by `NativeCompletedABCrossing.lean` 203–208. The PDF's $W$ comes from its fixed $Q$. Identifying these constructions would require a map.
* In the open right half of the strip, $|\Theta_p|\sim p^{-\delta}$ since $r_p/|z_p|=p^{\sigma-1}\to0$. The diagonal right return is compact. It fails the Hilbert–Schmidt test since $\sum_p p^{-2\delta}=\infty$ there. Likewise $WZ$ has singular values $p^{-\delta}$. At the line $T$ is unitary on infinite dimension. The formula $\Theta_p-z_p=r_p(z_p^2-1)/(1-r_pz_p)$ shows a jump already at $p=2$ for $t=\pi/(2\log 2)$. In fact no right norm limit can be the line unitary, since compact operators are norm closed. Thus the literal branches do not give an analytic trace-class determinant through the line. The PDF relative determinant of §8.5 is a different construction.
* The **specific prime vector** in `CompletedSpikeLimit.lean` 41–42 and `CompletedSpikeHalfStrip.lean` 33–55, 220–241 has
$$
h_p(s)=\sum_{m\ge1}(\log p)p^{-ms}
=\frac{(\log p)p^{-s}}{1-p^{-s}},\qquad
\frac{(\log p)p^{-\sigma}}{1+p^{-\sigma}}\le |h_p|\le
\frac{(\log p)p^{-\sigma}}{1-p^{-\sigma}} .
$$
For $\sigma>1/2$ the squared upper bounds sum even over all integers $\ge2$. For $0<\sigma\le1/2$ the squared lower bounds dominate a constant times $1/p$ eventually and $\sum_p1/p$ diverges by the Euler product at 1. Thus $h$ belongs to the boundary **exactly** on the strict right within $\sigma>0$. There $\|(I-T)h\|\ge(1-k)\|h\|>0$. On the line, normalizing larger cuts of $h$ to norm one forces every fixed coordinate to zero. These unit vectors converge weakly to zero by density of finite support, so no subsequence converges strongly. This rules out the literal spike and its scalar normalization as direct nonzero modes.
* `NativeABSelbergRoot.lean` 121–126 currently calls `occupiedFrameAgreement_of_gateZero`. In `RootCollisionAssembly.lean` 105–127 the proof obtains $b^*=0$, unit aperture, a two-ray field, and $h\ne0$. It ends with a `show` of the original existential goal and no witness or closing proof. Agreement requires $p^{-it}\eta_p=p^{-\delta-it}\eta_p$ on every coordinate. At any nonzero coordinate this already forces $\delta=0$. Lines 64–87 prove the contradiction **given** agreement. The older `FullRootAttempt.lean` replaces $t$ by $-i(s-1/2)=t-i\delta$, the same issue. `LaunchRoot.lean` imports `NativeRootComposition.lean`, whose last result concerns generated norms. The acceptance files `DAZE.lean` and `CheckDAZERoot.lean` listed in the translation ledger are absent. Some ledger descriptions predate the current root. The gap here follows from the actual last goal, independent of build layout.

The native record's (37)–(39) requires a square endomorphism with a defined determinant and a nonzero occupied kernel. The named `completedDAZEReturn` maps the larger state **to the boundary**. Subtracting it from identity on the whole state is ill-typed without another map. Restricting to its square boundary branch exposes precisely the obstructions above.

## 6. The counting alternative and the critical line

PDF Theorem 12.1 takes $\mathcal H=\bigoplus_p L^2(0,\ell_p)$, $\ell_p=\log p$, with $i\partial_x$ on the square-summable $H^1$ domain satisfying $f(0)=W f(\ell)$. The Green boundary form cancels by unitarity and arbitrary endpoint data are realized by ramps shorter than $(\log2)/2$, giving the self-adjoint domain. At real $t$, $f_p(x)=e^{-itx}\eta_p$ gives a mode exactly for $\eta=WZ\eta$ with $\sum_p\ell_p|\eta_p|^2<\infty$. The weighted condition matters. Positive crossing form (12.33) is the restriction of $L$ to an already registered finite event space. As the paragraph after it states, order matching needs registration.

**Two independent checks of discreteness.** For the tarball's diagonal line return, $e_p$ is fixed at every
$$
t_{p,j}=(\arg\omega_p+2\pi j)/\log p,\qquad j\in\mathbb Z.
$$
Spacing tends to zero. Every open interval contains events for infinitely many primes, hence infinite raw count with multiplicities, and the set of ordinates is dense. `completedNativeABClosedZeroSet` at `NativeCompletedABCrossing.lean` 324–341 builds the real part $1/2$ into its parametrization. Its inclusion in the line says nothing about covering every zeta zero. There cannot be a full equality of these unfiltered crossings with the locally finite zeta divisor.

For the **PDF** one cannot infer that diagonal crossing formula. But the unbounded edge lengths themselves give a test. For any fixed real $t$, take a smooth unit $L^2(0,1)$ bump $\chi$ compactly supported inside the interval and on one edge set
$$
f^{(p)}_p(x)=\ell_p^{-1/2}\chi(x/\ell_p)e^{-itx}
$$
with all other components zero. Both traces vanish, so every such vector belongs to the domain for every $W$. These vectors are orthonormal with $\|(i\partial_x-t)f^{(p)}\|=\|\chi'\|/\ell_p\to0$. Thus every real $t$ is in the essential spectrum by the Weyl criterion. Approximate states are available even away from zeros. This excludes a discrete-spectrum argument for the entire graph, while leaving selected embedded eigenvalues possible.

There is a boundary version for this particular $W$. Since $V+I=2Q(Q+iI)^{-1}$ is trace class and $W(-I)=R-D(I-R)^{-1}D=-I$, the bounded inverse difference identity in (8.2) gives $W+I$ trace class. For fixed $t\ne0$ choose primes with $\log p=(2j+1)\pi/|t|+o(1)$ as $j\to\infty$. They exist by the prime number theorem, which puts a prime in $(X,(1+\epsilon)X)$ eventually for each $\epsilon>0$. Then $\|(I-WZ)e_p\|\to0$ since $z_p\to-1$ and compact operators send $e_p$ to zero in norm. A Fredholm operator is bounded below off its finite-dimensional kernel, and the projection of $e_p$ onto that kernel tends to zero. Thus this boundary pencil is non-Fredholm at every such line point. This assertion concerns the ordinary $\ell^2$ boundary, without a new relative regularization.

**Counting with multiplicity.** Let $N,N_0,R$ count strip, line and strict-right zeros in $0<\Im s\le T$. Reflection $s\mapsto1-\bar s$ gives $N=N_0+2R$ ([DLMF §25.10](https://dlmf.nist.gov/25.10)). There are no real strip zeros since the positive alternating eta series equals $(1-2^{1-s})\zeta(s)$ on $0<s<1$. The input count follows from the argument principle for $b^*$, with zero-free contours inside the strip enclosing the desired zeros. PDF (11.4) reads the local order exactly. A locally finite integer count $C(T)=\sum_{0<t\le T}c(t)$ with $0\le c(t)\le\operatorname{ord}_{1/2+it}\zeta$ gives
$$
N-C=2R+(N_0-C)\ge2R.
$$
An independent bound $N-C\le1$ at unbounded heights would suffice by monotonicity of $R$. Neither projecting all inputs onto their ordinates nor counting the unfiltered modes gives that sound count. The registered events must preserve location and have a proved multiplicity bound. This is the content of the peer's counting suggestion that still needs proof.

## 7. Law 5 · What transfers at the operator level?

### Local math0 and the prime-power filtration

The local `../math0` work is on branches. At `444b8df`, `studies/prime-mirror-cayley-scattering/lean/PrimeMirrorCayley/Basic.lean` 45–169 gives the totient seam, Julia involution, pivot and defect. Its `reflS r z` is exactly $\Theta_p$ under $r=p^{-1/2},z=z_p$. At `16d44fa`, `studies/daze-conserved-current/lean/DazeConservedCurrent.lean` 162, 204, 260, 276 gives summable and finite confinement and the injective obstruction. Equation (8.3) intertwines the two residuals with invertible left and right multipliers. The [Schur extension](../lpi163_daze_full_paper/DazeSchurDichotomy.lean) spells out why division by a vanishing scalar cannot preserve a normalized inlet. The [continuum seam](../lpi163_daze_full_paper/DazeContinuumSeam.lean) proves the finite dissipative sign, and [counting lemmas](../lpi163_daze_full_paper/DazeCounting.lean) supply the arithmetic squeeze.

For the digit theory, `../math0` at `0b4a960`, `studies/abc-curvature-rigidity/lean/UniversalCurvatureRigidity.lean` 23–50 uses `X.HasFullNorm a V` to identify squared distances of digit points for $b,c\le a$ with $\langle b,b\rangle+\langle c,c\rangle-2\langle b,c\rangle$ in the profile metric. The underlying definitions are in `scratch/portal_lsernau_abc_lean/repo` at `6b1a33c` under `src/New/`.

* `ModP/DigitProfile/Basic.lean` 51–59 and `Integral.lean` 35, 161 use nonnegative weights antitone in digit depth with pairing $\sum_{\kappa,j}\int a_{\kappa j}(\mu)b_{\kappa j}(\mu)d\mu/\mu$ on positive windows.
* `Lift/DigitPoint/DigitFiltration.lean` 328–334, 422, 685 gives compact support, finite dependence, and at zero tolerance equality of the limiting filtration norm squared with the profile energy. `Lift/FullNorm/Rules.lean` 385–400 requires a period sum, uniformity modulo $p^m$ and the splitting data. `ModP/DigitProfile/Window.lean` 284–300 gives the $m$-digit window $(1,p]$ as such a period sum. This $p$ is the period ratio prime. The ambient digit-base limit is separate.

**Exact window map.** Fix one period prime, one site and $m$ digit slots. Complexify the ambient $L^2$ space of arrays on $(1,p]$, retaining the distinction from the nonnegative profile cone. For $0<x\le m\ell_p$, set
$$
(\mathcal U_p a)(j\ell_p+y)=a_j(e^y),\qquad
0<y\le\ell_p,\quad 0\le j<m.
$$
The inverse reads $a_j(\mu)=f(j\ell_p+\log\mu)$. Substitution gives a unitary onto $L^2(0,m\ell_p]$. Truncating to the first $r$ digits becomes multiplication by $1_{(0,r\ell_p]}$. Slot shift with zero fill becomes translation by $\ell_p$ with zero fill. Constant window energy is $m\log p$. For $\delta\ge0$ choose the admissible profile $a_j(\mu)=p^{-j\delta}\mu^{-\delta}$ on this window, zero outside these slots. Its image is $e^{-\delta x}$ and
$$
\|a\|^2=\int_0^{m\ell_p}e^{-2\delta x}dx
=\frac{1-p^{-2m\delta}}{2\delta}
$$
with continuous value $m\log p$ at zero. Thus, under the specified full-norm assumptions on the dominating window, the same energy is obtained by its digit point (per site, summing over sites when present). Multiplying in the ambient space by $e^{-itx}$ recovers the bare flight. The one-step propagation ratio on successive segments is exactly $z_p(s)$. This transfers a norm and the truncation projections, with the complex phase added only after the real-profile calculation. Uniform arithmetic residues, a choice of global exterior return and the closed boundary condition do not follow from this unitary.

For the generally noncommuting system in `2/2.md` §3 put $u=s-1/2$, $Z_u=\mathrm{diag}(e^{-u\ell_p})$, $U_u=WZ_u$, $(E_u x)_p(y)=e^{-uy}x_p$ on $(0,\ell_p)$. Direct integration and telescoping give, for $\Re u,\Re v>0$,
$$
\begin{aligned}
I-U_v^*U_u&=(u+\bar v)E_v^*E_u,\\
I-(U_v^*)^m U_u^m
 &=(u+\bar v)\mathcal G_{m,v}^*\mathcal G_{m,u},\qquad
\mathcal G_{m,u}x=\bigoplus_{j<m} E_u U_u^j x .
\end{aligned}
$$
The powers stay in this order. On the line use finite cuts or the common weighted form domain of all the iterates. The diagonal limit gives $\sum_{j<m}\|L^{1/2}U_{it}^j x\|^2$. Linear equality to $m\|L^{1/2}x\|^2$ needs invariance of that energy. A swap of primes 2 and 3 sends $e_2$ to the other station, yielding $\log2+\log3$ at depth two. Nor does the bare shift intertwine an arbitrary $W$ with the same prime labels. For a diagonal phase, twists can be absorbed by multiplying slot $j$ by its $j$th power. With mixing the stacked map is the valid replacement. Its ordered norm identity still bounds $\|(I-U_u^m)x\|\ge(1-2^{-m\Re u})\|x\|$. This proves the useful part of the proposed transfer while exposing the extra hypotheses behind a global identification.

### Continuum · Schur, Plücker and Krein tests

The inspected package is `../continuum` at `1f61088`, `packages/kahler-schur-ptkrein/KahlerSchurPTKrein/`. Its Lean ring is $\mathbb Z[i]$. Gaussian rationals can be cleared of denominators. For general complex samples the following arguments give the corresponding identities over $\mathbb C$ independently.

1. **Finite operator transfer.** On a prime cut take $U=WZ$ or $V\Theta$. The Hermitian block $\left(\begin{smallmatrix}I&U^*\\U&I\end{smallmatrix}\right)$ has quadratic form $\|y+Ux\|^2+\langle(I-U^*U)x,x\rangle$. The invertible shear $(x,y)\mapsto(x,y+Ux)$ diagonalizes it by congruence. The Schur complement is exactly $\mathrm{diag}(1-|z_p|^2)$ or $\mathrm{diag}(1-|\Theta_p|^2)$ respectively. This instantiates `KahlerSchur.lean` 441, 548 with unit pivot, yielding positivity on the right and strict loss there. For the direct sum $A=\mathrm{diag}(f_p)$ the accretive bound implies $\Re A\ge I/2$ and its Cayley transform $C_A$ satisfies $I-C_A^*C_A=4(A+I)^{-*}(\Re A)(A+I)^{-1}$. These are finite operator bounds. The scalar Euler product counterexample in §3 precludes transferring the same sign by multiplication.
2. **Polarized kernel.** In PDF (B.5), take
$$
\Psi_s(p,y)=\frac{\sqrt{2\kappa_p}\,x_s(p)}{1-z_p(s)}e^{-(s-1/2)y},
\qquad\kappa_p=(1-r_p)/(1+r_p).
$$
Subtract the two inlet equations in the pairing. The $Q$ terms cancel, $B_p=-i\kappa_p(1+z_p)/(1-z_p)$, and integration gives $K(s,w)=i(f_1(s)-\overline{f_1(w)})/(s+\bar w-1)=\langle\Psi_s,\Psi_w\rangle$. The synthesis map $(a_i)\mapsto\sum_i a_i\Psi_{s_i}$ gives the Gram form. For two vectors $u,v$ its determinant is $\sum_{i<j}|u_i v_j-u_j v_i|^2$ in an orthonormal basis, by expanding products on finite truncations and passing to the limit. This is `kahler_schur_lagrange_sos_universal` and its saturation test (240, 349). Here it is **strictly positive for distinct samples**. Already on edge 2 the inlet is one and the exponentials of distinct parameters are independent by their Vandermonde derivatives at zero. This argument applies to any finite list of distinct samples, giving a strictly positive Gram matrix. In particular a proposed multiplier $f_1=E_0b^*$ must pass all these tests. Positivity for $f_1$ supplies no such multiplier.
3. **Metric obstruction.** `PTKrein.lean` 35–53, 90–100, 302 requires $JH=H^*J$ and the relevant block hypotheses for reduction. A nonreal eigenvector would have zero $J$-norm. Only a definite metric rules it out by that argument. For finite $M=B-Q$ on the right every eigenvalue has imaginary part at most $-c_\sigma$, so $M$ cannot be similar to $M^*$ via any invertible $J$ on a nonempty cut. For the return, even the different invariance $U^*JU=J$ gives $\|J\|\le\|U\|^2\|J\|$, forcing $J=0$ if $\|U\|<1$. The Julia **transfer matrix** $d^{-1}\left(\begin{smallmatrix}1&-r\\-r&1\end{smallmatrix}\right)$ does preserve $\mathrm{diag}(1,-1)$ by multiplication (`SU11Transfer.lean` 105 ff.). This identity on two ports has a different operator and metric. It cannot furnish a closed vector for the strictly contractive return.

## 8. Recursive stopping tests and the remaining lemma

| Recursive test | Attempted rescue | Certificate or remaining boundary |
|---|---|---|
| T1 · Prototype, scale or error | Enlarge integer and prime cuts. Keep the full Green correction. | $\|b_X\|\ge1-k-|\Phi_X|$ at every cut. Increasing $X$ cannot erase it at a putative right zero. |
| T2 · Change of coordinates or metric | Restore the marked domino, change to the log window, use the full four-slot norm. | A primitive filter repairs the coefficient calculation. A full state may still have zero boundary. Invertible changes of domain and range preserve nullity. |
| T3 · Dual, quotient or inversion | Compensate the sum, remove higher repetitions, use an inlet resolvent or count line events. | Compensation and $U_2$ preserve the divisor. For boundedly invertible $M$, $Mx=b^*g$ with bounded $g$ forces $x\to0$ at a zero. Counting needs independent soundness and coverage. |
| T4 · Exact stopping certificate | Try the actual spike, the projected boundary return, and a determinant on the line. | The spike fails either closure or membership. The raw line crossings overcount. The PDF graph has essential spectrum. These rule out specified routes. A different arithmetic comparison remains open. |

**Minimal state lemma for the location argument.** On the fixed strict-right domain, construct, from the arithmetic source and the specified degree maps, a holomorphic physical inlet-one lift $x_s$ and a locally bounded residual factor $g_s$ with
$$
(B(s)-Q)x_s=b^*(s)g_s,\qquad \langle x_s,e_0\rangle=1.
$$
This sufficient formulation is weaker in structure than the particular determinant-line comparison. Even a construction local to each proposed right zero would suffice for exclusion. For the paper's distinguished $x_s$ it is precisely the regular divisibility $f_1=E_0 b^*$ in (9.31), with $g_s=E_0 e_0$. The indispensable evidence is an independent construction through possible zeros, for instance the normalized comparison in §9 or an explicit bounded chain square (B.25) preserving that inlet. Without the construction, the strict gap makes the asserted implication from right zeros to nonzero closed states logically equivalent to excluding those zeros. One cannot cite the implication as independent evidence. For the stronger claim of an actual mode **at every line zero**, one also needs line-domain registration in $\mathcal K_{1/2}$ and a multiplicity theorem if counting. A right-half-plane contradiction would not provide either.

**Lean recommendation.** Stage a small quantitative result extending `DazeSchurDichotomy.lean`. For an isometry $V$, $\|\Theta\|\le k<1$, $\|a\|\ge1$, and $t+b=(I-V\Theta)a$, prove $1-k\le\|t\|+\|b\|$, then the impossibility of both residuals tending to zero uniformly in changing finite dimensions. This abstracts the package's concrete correction theorem. A second independent target is the marked-dimer identity plus `Nat.sum_totient`. No Lean RH theorem is justified. No novelty claim is made for the classical identities.

## 9. Exact replay

[Verifier](verify_daze_artifact3.py) · [Executive receipt](RECEIPT_DAZE_ARTIFACT3.md) · [Unsent peer draft](PEER_REPLY_DRAFT.md)

Run from the artifact directory with Python 3. The verification run used Python 3.14.8.

```sh
python3 -I -B verify_daze_artifact3.py
python3 -I -O -B verify_daze_artifact3.py
python3 -I -B -W error verify_daze_artifact3.py
```

All three exited 0 with byte-identical stdout. The script SHA-256 is `4009b8879a754f7b6bde77817a462fc951a65695566b08a84a39fbd3f00da736`. Each stdout SHA-256 is `1d688f8cc00f1fc64771e8595181c6d22dfab2c892b89d1a222f55c2d899e299`.

* Pascal $m=0,\ldots,201$ includes the requested $0,\ldots,40$. The power series inverse for the proposed marking and the primitive positions are checked through 200 against a gcd count.
* The truncated Dirichlet algebra discards indices $>200$. They cannot re-enter by multiplication. The ideal of zero constant coefficient has eighth power zero since $2^8>200$. The checker computes the actual convolution exponential on 46 primes and 60 prime powers, both absolute and shifted, and checks the logarithmic derivative on independent formal $\log p$ coordinates. It verifies $q*(n\mapsto1/n)=\mathbf 1$ (constant-one sequence).
* The 7,546 samples have **rational $z$**, with 1,150 below, 184 on and 6,212 above the unit circle, all strictly inside $|z|<\sqrt p$. The script represents $a+b\sqrt p$ by two rationals. Conjugate products give the numerator of $\Re f_p$ and the Cayley defect. Signs reduce to rational comparisons after checking which terms have opposite signs.
* Growth for $S_X(\sigma)=\sum_{n\le X}\varphi(n)n^{-1-\sigma}$ is exact in $\mathbb Q$ for the integer columns. The half-power sum is a rational vector on squarefree radicals, $n=d^2 k$ contributing $\varphi(n)\sqrt k/(ndk)$. Integer square roots enclose each radical. The table reports floors of $10^4 S_X$ in the integer columns and enclosing integers for $10^4S_X(1/2)$.

| $X$ | $\sigma=0$ | $\sigma=1/2$ | $\sigma=1$ | $\sigma=2$ |
|---:|---:|---:|---:|---:|
| 10 | 62238 | [33317,33318] | 21118 | 13091 |
| 25 | 155889 | [55980,55981] | 26697 | 13447 |
| 50 | 306767 | [80781,80782] | 30812 | 13563 |
| 100 | 608326 | [116034,116035] | 34973 | 13623 |
| 200 | 1219522 | [166617,166618] | 39202 | 13654 |

A rational two-prime rotation at $s=3/2$ checks the ordered loss and the Gram identity to depth 6. It is a test unitary, independent of the PDF's $Q$. Deliberately corrupted terms test rejection. Finite checks illustrate the formulas. The estimates in §§3–7 establish the infinite claims. Eight temporary mutations were also rejected under optimization. They disabled the comparison or changed the Pascal seed, prime-power coefficient, winding denominator, derivative factor, positivity identity, half-power weight or order of flight and rotation.

