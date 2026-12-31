# What can prime sums see of the Birch–Swinnerton-Dyer leading coefficient?

For an elliptic curve $E/\mathbb Q$ of rank $r$, write $L(E,1+z)=z^r(c_r+c_{r+1}z+c_{r+2}z^2+\cdots)$ and

$$
Q(E)=\frac{\Omega_E\cdot\operatorname{Reg}(E/\mathbb Q)\cdot|\text{Ш}(E/\mathbb Q)|\cdot\prod_p c_p}{|E(\mathbb Q)_{\rm tors}|^2}.
$$

The strong conjecture says $c_r=Q(E)$. **This study does not prove it for any curve of rank at least two.** It answers a narrower question. A proof of the rank statement that reads the order of vanishing from a triangular prime sum, and that only ever uses normalised height data, stops short of $c_r$. Can it be repaired by keeping the unnormalised Gram determinant of the points?

The answer has three parts.

1. **No, for the triangular sum.** Its exact expansion contains the rank, the conductor and $\sum\gamma^{-2}$, and nothing else. The leading coefficient appears at no order.
2. **No, for $\operatorname{Reg}\cdot|\text{Ш}|$ as a target.** That product is not a function of the $L$-function. It differs between isogenous curves. Only the whole quotient $Q(E)$ is invariant.
3. **Yes, for a different weight.** Dividing the same prime sum by $\log n$ gives $\log c_r$ with an explicit error bar under the Riemann hypothesis for $L(E,s)$. What remains open is one identity between that limit and $\log Q(E)$.

Three Lean 4 modules (54 theorems, `Init` only) prove the algebra. A Python verifier (162 checks, integer and rational arithmetic, 256-bit fixed point for transcendental quantities) tests every numerical claim.

## 1. The triangular prime sum, exactly

Write $-L'/L(E,s)=\sum_{p,j}A(p^j)\log p\cdot p^{-js}$ and

$$
S(T)=-\sum_{p^j<e^T}\frac{A(p^j)\log p}{p^j}\,(T-j\log p).
$$

**Theorem A.** For every $T>0$,

$$
S(T)=\frac r2T^2+\alpha_1T+\ell_1+\sum_{\rho\ne1}\frac{e^{(\rho-1)T}}{(\rho-1)^2}+\sum_{m\ge1}\frac{e^{-mT}}{m^2},
$$

where $\rho$ runs over the nontrivial zeros other than the centre, and

$$
\alpha_1=\frac{c_{r+1}}{c_r}=\log\frac{2\pi}{\sqrt N}+\gamma_{\rm Euler},\qquad
\ell_1=\frac{2c_{r+2}}{c_r}-\Big(\frac{c_{r+1}}{c_r}\Big)^2=Z_2-\frac{\pi^2}6,\qquad Z_2=-\sum_{\rho\ne1}(\rho-1)^{-2}.
$$

If all zeros are on the line, $\rho=1+i\gamma$, then

$$
R(T):=S(T)-\frac r2T^2-\alpha_1T+\sum_{m\ge1}\frac{1-e^{-mT}}{m^2}=\sum_{\gamma\ne0}\frac{1-\cos\gamma T}{\gamma^2}\in[0,2Z_2].
$$

*Proof.* $S(T)$ is the Perron integral of $(L'/L)(1+z)\,e^{Tz}z^{-2}$. At $z=0$ the Laurent series $r/z+\alpha_1+\ell_1z$ times $1+Tz+T^2z^2/2$ has residue $rT^2/2+\alpha_1T+\ell_1$ (`riesz_is_residue`). Each other zero contributes $e^{(\rho-1)T}/(\rho-1)^2$; the trivial zeros are simple and sit at $s=0,-1,-2,\dots$. For the constants, $(\Lambda'/\Lambda)(1+z)=\log(\sqrt N/2\pi)+\psi(1+z)+(L'/L)(1+z)$ is odd in $z$. Its constant term gives $\alpha_1$. Its linear coefficient is $\pi^2/6+\ell_1$ and, from the Hadamard product, $Z_2$. The window is `window`. $\square$

So $2S(L)/L^2=r+2\alpha_1/L+2\ell_1/L^2+\cdots$ (`normalised_deviation`). The slope is the rank, the next term is the conductor, the next is $\sum\gamma^{-2}$. All three are unchanged when $(c_r,c_{r+1},c_{r+2})$ is multiplied by a constant (`jet_scale_invariant`, `slope_blind_to_leading_coefficient`). The same holds for every weight that is a polynomial in $\log n$, since such a sum is a residue of $L'/L$ against a kernel meromorphic at the centre.

For four curves and all 1280 prime powers below $10^4$ the verifier confirms the window, and confirms that it fails when $r$ is replaced by $r\pm1$:

| curve | $r$ | $Z_2$ | $\min R$ | $\sup R$ | $2Z_2$ |
|---|---|---|---|---|---|
| 11a1 | 0 | 0.25518 | 0.13129 | 0.36377 | 0.51036 |
| 37a1 | 1 | 0.37922 | 0.18789 | 0.53096 | 0.75844 |
| 389a1 | 2 | 0.81410 | 0.35543 | 1.20482 | 1.62819 |
| 5077a1 | 3 | 1.45184 | 0.87083 | 2.27877 | 2.90368 |

The window pins the rank. It contains no information about $c_r$.

## 2. The covolume is not an invariant of the $L$-function

Let $\varphi:E\to E'$ be an isogeny of degree $d$ and let $i$ be the index of $\varphi(E(\mathbb Q))$ in $E'(\mathbb Q)$ modulo torsion. Heights scale by $d$, so the Gram matrices satisfy $M^{\mathsf T}G'M=dG$ and

$$
\operatorname{Reg}'\cdot i^2=d^r\operatorname{Reg},\qquad i\cdot i'=d^r
$$

(`gram_covolume`, `regulator_law`, `dual_index`, for ranks 1, 2, 3 over any commutative ring). Isogenous curves have the same $a_p$, hence the same $L$-function and the same prime sums of every kind.

**Theorem B.** $\operatorname{Reg}\cdot|\text{Ш}|$ is not constant on isogeny classes. For a 2-isogeny between curves of odd rank it always changes.

*Proof.* When finite, $|\text{Ш}|$ and $|\text{Ш}'|$ are squares by the Cassels–Tate pairing. So the ratio of the two products is $d^r$ times a rational square. For $d=2$ and $r$ odd that is never 1 (`reg_sha_not_invariant`, which includes the irrationality of $\sqrt2$). For even rank the conductor-2454 pair below has ratio 4. $\square$

Hence no functional of the Euler product equals $\operatorname{Reg}\cdot|\text{Ш}|$, or any single factor of $Q(E)$. The data, with isogenies computed exactly by Vélu's formulas:

| class | rank | curve $[a_1,a_2,a_3,a_4,a_6]$ | $\Omega/\Omega_0$ | $\operatorname{Reg}/\operatorname{Reg}_0$ | $\prod c_p$ | tors | $\text{Ш}$ |
|---|---|---|---|---|---|---|---|
| 11a | 0 | `[0,-1,1,0,0]` | 1 | | 1 | 5 | 1 |
| | | `[0,-1,1,-10,-20]` | 1/5 | | 5 | 5 | 1 |
| | | `[0,-1,1,-7820,-263580]` | 1/25 | | 1 | 1 | 1 |
| 37b | 0 | `[0,1,1,-3,1]` | 1 | | 1 | 3 | 1 |
| | | `[0,1,1,-23,-50]` | 1/3 | | 3 | 3 | 1 |
| | | `[0,1,1,-1873,-31833]` | 1/9 | | 1 | 1 | 1 |
| 681b | 0 | `[1,1,0,-1154,-15345]` | 1 | | 4 | 4 | 9 |
| | | `[1,1,0,-2369,20862]` | 1 | | 4 | 4 | 9 |
| | | `[1,1,0,-19,-42812]` | 1/2 | | 2 | 2 | 9 |
| | | `[1,1,0,-1149,-15480]` | 1 | | 1 | 2 | 9 |
| 777 | 0 | `[1,1,0,-21,0]` | 1 | | 8 | 4 | 1 |
| | | `[1,1,0,-16,19]` | 2 | | 1 | 2 | 1 |
| | | `[1,1,0,84,105]` | 1/2 | | 4 | 4 | 4 |
| | | `[1,1,0,-206,-1221]` | 1/2 | | 4 | 2 | 1 |
| 65a | 1 | `[1,0,0,-1,0]` | 1 | 1 | 1 | 2 | 1 |
| | | `[1,0,0,4,1]` | 1/2 | 1/2 | 4 | 2 | 1 |
| 2454 | 2 | `[1,1,0,-6,0]` | 1 | 1 | 4 | 2 | 1 |
| | | `[1,1,0,24,30]` | 1/2 | 4 | 2 | 2 | 1 |

In every class the quotient $Q$ is the same (`class11a_invariant` through `class2454_invariant`). The order of $\text{Ш}$ moves from 1 to 4 in the class of conductor 777. $\operatorname{Reg}\cdot|\text{Ш}|$ moves by $1/2$ in 65a and by $4$ in the rank-two class. For 65a the isogeny sends the generator to $-2$ times the generator, index 2, dual index 1. For 2454 it sends each generator to minus a generator, index 1, and the dual doubles, index 4. The two regulator ratios do not depend on the listed points being full generators: a 2-isogeny identifies the odd parts of the two index defects, and the points are certified saturated at 2.

The $\text{Ш}$ column is $c_r|\mathrm{tors}|^2/(\Omega\operatorname{Reg}\prod c_p)$, which agrees with a square integer to 30 digits. In rank two this is the analytic order only. The ratio 4 does not depend on it: with the other columns exact, invariance of $Q$ forces $|\text{Ш}'|=|\text{Ш}|$ for the conductor-2454 pair once $\text{Ш}$ is finite.

**The same gauge inside one curve.** Replace generators $P_i$ by $k_iP_i$. Every normalised quantity is unchanged (`correlation_rescale`) and the Gram determinant is multiplied by $(\prod k_i)^2$ (`det_rescale`). A method that takes "$m$ independent points" and orthonormalises cannot tell a basis from a sublattice. The verifier recomputes heights from scratch on sublattices of index 2, 3 and 5 of 37a1, 389a1 and 5077a1 and confirms the factor.

## 3. Invariance of the whole quotient

**Theorem E** (`quotient_isogeny_invariant`). Let $k,k'$ be the orders of the kernels of $\varphi,\varphi'$ on rational points, $c,c'$ the orders of the cokernels, $s=|\text{Ш}(E)[\varphi]|$, $s'=|\text{Ш}(E')[\varphi']|$ and $P=\prod_v|\operatorname{coker}\varphi_v|/|\ker\varphi_v|$. Assume

- the Selmer-ratio formula $c\,s\,k'=c'\,s'\,k\,P$,
- Cassels–Tate duality $|\text{Ш}|\,s'=|\text{Ш}'|\,s$,
- the local formula $\Omega'\prod c'_p=P\cdot\Omega\prod c_p$,
- the index relations $c\,t=i\,t'k$, $c'\,t'=i'\,t\,k'$ and $\operatorname{Reg}'i=\operatorname{Reg}\,i'$.

Then $Q(E')=Q(E)$.

These four inputs are classical theorems of Cassels and Tate. They are hypotheses of the Lean statement, which proves the cancellation $P\,i'\,s'\,t^2=i\,s\,t'^2$ (`index_core`) and the conclusion. The last index relation follows from the regulator law (`reg_index`).

## 4. The logarithmic weight

Put

$$
G(T)=\sum_{p^j<e^T}\frac{A(p^j)}{j\,p^j}\Big(1-\frac{j\log p}{T}\Big).
$$

**Theorem C.** Assume the Riemann hypothesis for $L(E,s)$. For every $T>0$,

$$
\Big|\,G(T)+r(\log T+\gamma_{\rm Euler}-1)-\frac{\alpha_1}T-\log c_r\Big|\le\frac{Z_2}{T^2}+\frac{2e^{-T}}{T^2}.
$$

*Proof.* Apply Theorem A to $L(E,s+\sigma)$ for $\sigma>0$. The point $z=0$ is now regular and contributes $T(L'/L)(1+\sigma)+(L'/L)'(1+\sigma)$; the central zero moves to $z=-\sigma$ and contributes $re^{-\sigma T}/\sigma^2$. Integrate over $\sigma\in(\varepsilon,\infty)$. The left side tends to $-TG(T)$. The three terms just named integrate to $-T\log L(1+\varepsilon)-(L'/L)(1+\varepsilon)+r\,(e^{-\varepsilon T}/\varepsilon-TE_1(\varepsilon T))$, whose limit is $-T\log c_r-\alpha_1+rT(\log T+\gamma_{\rm Euler}-1)$. A zero $1+i\gamma$ contributes at most $\int_0^\infty e^{-\sigma T}\gamma^{-2}d\sigma=1/(\gamma^2T)$ and a trivial zero at most $e^{-mT}/(m^2T)$. Divide by $T$. $\square$

This is a smoothed form of Goldfeld's observation about $\prod_{p\le x}\#E(\mathbb F_p)/p$. The unsmoothed asymptotic is known to need more than the Riemann hypothesis. We expect the smoothed statement to be known in essence and claim no novelty for it. It is written out because the verifier tests the explicit constants.

At every prime power below $10^4$ the enclosure holds, both for $\log c_r$ and for $\log Q(E)$ computed from the arithmetic side:

| curve | $r$ | $\exp\widehat G$ at $n=9973$ | half-width | $c_r$ and $Q(E)$ | worst deviation / half-width |
|---|---|---|---|---|---|
| 11a1 | 0 | 0.25375 | 0.00076 | 0.253841860856 | 0.481 |
| 37a1 | 1 | 0.30600 | 0.00137 | 0.305999773834 | 0.497 |
| 389a1 | 2 | 0.75891 | 0.00729 | 0.759316500288 | 0.529 |
| 5077a1 | 3 | 1.74163 | 0.02983 | 1.731849900119 | 0.546 |

At the same height the triangular sum reads $1.859$ and $2.582$ for ranks 2 and 3.

## 5. What is missing

**Theorem D.** Let $E/\mathbb Q$ have rank $r$. Assume $\operatorname{ord}_{s=1}L(E,s)=r$, the Riemann hypothesis for $L(E,s)$, and that $\text{Ш}(E/\mathbb Q)$ is finite. The following are equivalent.

1. $c_r=Q(E)$.
2. $c_r=Q(E')$ for one curve $E'$ isogenous to $E$, equivalently for all.
3. $\lim_{T\to\infty}\big[G(T)+r(\log T+\gamma_{\rm Euler}-1)\big]=\log Q(E)$.
4. For one subgroup of index $m$ modulo torsion spanned by $r$ points with Gram matrix $H$, equivalently for all: $c_r=\Omega\det H\cdot|\text{Ш}|\prod c_p/(m^2|\mathrm{tors}|^2)$.
5. $c_r/(\Omega\operatorname{Reg})$ is rational, and for each prime $p$ its valuation equals that of $|\text{Ш}|\prod c_\ell/|\mathrm{tors}|^2$.

The proof is Theorem E, Theorem C, the covolume law, and the fact that a positive rational is determined by its valuations.

The rationality in (5) is the analytic content. To our knowledge it is not known for a single curve of rank at least two. In rank 0 it comes from modular symbols and in rank 1 from the Gross–Zagier formula, each of which expresses the leading coefficient through one explicit point. A rank-$r$ analogue would need a height matrix of $r$ explicit points or cycles with determinant $c_r/\Omega$.

The three hypotheses of Theorem D are the statements of three December 2026 preprints: *On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over* $\mathbb Q$, *The Riemann hypothesis for elliptic curves over* $\mathbb Q$ *and their symmetric powers*, and *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields*. They are used here as hypotheses only. We have not checked their proofs. With the October 2026 preprint *Exact Birch–Swinnerton-Dyer Formula from Low Selmer Corank*, which treats Selmer corank at most one, the open range is rank at least two.

## 6. Why the function-field proof does not transport

*The Tate conjecture for divisors in positive characteristic* (preprint, 2026) proves the leading-coefficient formula for abelian varieties over $\mathbb F_q(B)$. Its mechanism, following Geisser and Suzuki, is the following.

- $L(A,s)$ is a ratio of characteristic polynomials of Frobenius in $t=q^{-s}$.
- The arithmetic side is $q^{\chi}$ times the inverse Euler characteristic of the Weil-étale groups $W^i=H^i(\langle\gamma\rangle,R\Gamma_{\rm et}(\bar B,\mathcal A))$ with differential cup product by the character $e:\langle\gamma\rangle\to\mathbb Z$.
- That Euler characteristic is a product of $|\operatorname{coker}(1-\gamma)|/|\ker(1-\gamma)|$ over geometric cohomology groups. Its torsion part is $|\text{Ш}|\prod c_v/(I\,|A_{\rm tors}||A^\vee_{\rm tors}|)$ and its free part is $I\cdot\operatorname{Reg}/(\log q)^r$, a determinant of the integer-valued degree pairing. The index $I$ cancels (`weil_etale_index_cancel`).
- The analytic side is the value at $t=1/q$ of a cofactor polynomial $\det(1-qt\Phi\mid V_\ell D)$. The two sides are two computations of the determinant of one operator on one module of finite rank.

The operator $\gamma$ is used as the generator of the Weil group, as the map whose $1-\gamma$ has finite kernel and cokernel, and as Frobenius in the characteristic polynomial. Over $\mathbb Q$ there is no such operator. The height pairing is real valued, so the regulator is not an index. $L(E,s)$ has infinitely many zeros and is not the characteristic polynomial of anything of finite rank, so no finite set of $a_p$ determines $c_r$ and the limit of Theorem C replaces evaluation of a polynomial.

The simplest case shows what is lost. For a curve $E_0/\mathbb F_q$ with $q+1-a$ points, viewed over its own function field, the rank is 2 and

$$
\frac{L^*(1)}{(\log q)^2}=\frac{4q-a^2}{\#E_0(\mathbb F_q)^2},\qquad
\det\begin{pmatrix}2&-a\\-a&2q\end{pmatrix}=4q-a^2,
$$

the matrix being the Gram matrix of the degree form on $\mathbb Z[\pi]$ (`constant_curve_leading_term`). The leading term is a polynomial in two point counts (`leading_from_power_sums₂`). The verifier checks this for all 328 curves over $\mathbb F_5,\mathbb F_7,\mathbb F_{11},\mathbb F_{13}$ by brute-force counts. Here the unnormalised Gram determinant is the leading coefficient. Over $\mathbb Q$ the corresponding statement is item 5 of Theorem D.

## 7. A consistency check on congruent numbers

For $E_n:y^2=x^3-n^2x$, Tunnell's theorem expresses $L(E_n,1)$ through two counts $R_8,R_{32}$ of representations by ternary forms, and Monsky's matrix gives the 2-Selmer rank $s(n)$. A squarefree $n$ with $R_8=2R_{32}$ and $s(n)=0$ would have analytic rank positive and rank zero. For all 1215 squarefree $n\le2000$, in exact integers:

- $n\equiv5,6,7\pmod 8$ forces $R_8=2R_{32}$, and $s(n)$ has the parity of the root number;
- 719 values have $R_8=2R_{32}$, and all of them have $s(n)\ge1$;
- the 106 of these with $n\equiv1,2,3\pmod8$ all have $s(n)\ge2$;
- when $L(E_n,1)\ne0$, $(R_{32}-R_8/2)/2^{\omega(n)}$ is an integer whose square is the analytic order of $\text{Ш}$, odd exactly when $s(n)=0$.

No counterexample to the rank statement appears. This says nothing about rank two.

## Scope

- Not proved: the leading-coefficient formula for any curve of rank at least two, or item 5 of Theorem D.
- Proved here without hypotheses: Theorem A as an identity, the scaling and commensurability statements, the algebra of Theorems B and E, the equivalences of Theorem D given its hypotheses.
- Proved here under the Riemann hypothesis for $L(E,s)$: the window of Theorem A, and Theorem C.
- Classical inputs: Cassels' Selmer-ratio formula, the Cassels–Tate pairing, the local Euler characteristic formula, Mazur's bound on torsion orders, Tunnell, Monsky.
- Numerical only: values of $\Omega$, $\operatorname{Reg}$, $c_r$ and the analytic order of $\text{Ш}$. Period and regulator ratios are identified with small rationals by 80-bit closeness. Mordell–Weil indices of the isogenies are exact.
- The Lean modules formalise the algebra: determinant identities, rational cancellations, invariance of the Laurent data, the finite window inequality, and the class tables. They do not formalise elliptic curves, $L$-functions, heights or $\text{Ш}$.

## Files

| file | content |
|---|---|
| [GramCovolume.lean](GramCovolume.lean) | covolume, regulator and dual-index laws for ranks 1–3; index of a sublattice of $\mathbb Z^2$ in Hermite normal form (21 theorems) |
| [BsdQuotientIsogeny.lean](BsdQuotientIsogeny.lean) | invariance of $Q$ from the four classical inputs; class tables; $\operatorname{Reg}\cdot\lvert\text{Ш}\rvert$ not invariant; index cancellation (21 theorems) |
| [ExplicitFormulaSeparation.lean](ExplicitFormulaSeparation.lean) | scale invariance of the Laurent data; the window; finite-degree identities; the constant-curve model (12 theorems) |
| [CheckAxioms.lean](CheckAxioms.lean) | `#print axioms` for all 54 theorems |
| [verify_strong_bsd_cr.py](verify_strong_bsd_cr.py) | 162 checks; standard library only |
| [verification/](verification) | recorded build, axiom, kernel-replay and verifier outputs |

## Reproduce

Run `./check.sh` with Lean 4.36.0, `leanchecker` and Python 3. It builds with warnings as errors, audits the axioms of every theorem, replays the three modules in the kernel (`leanchecker -v` and `leanchecker --fresh`), and runs the verifier in three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`), requiring byte-identical output. The recorded SHA-256 of that output is in [verification/parity.txt](verification/parity.txt). The verifier takes about seven seconds.

The verifier contains no floating-point literal or call and no `assert`; its first section checks this on its own source. Logarithms, exponentials, periods (arithmetic–geometric mean), canonical heights (Tate's series at the real place, applied to a multiple of the point that has nonsingular reduction at every prime), and the derivatives $L^{(r)}(E,1)$ (incomplete-gamma series) are computed in integer fixed point at 256 bits and repeated at 320 bits. Torsion subgroups are determined exactly by a finite divisibility search. Saturation of the generators at small primes is certified by exact membership tests in $\ell E(\mathbb F_q)$.
