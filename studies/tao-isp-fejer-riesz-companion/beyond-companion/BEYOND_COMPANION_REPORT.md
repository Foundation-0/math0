# Beyond companion blocks in the finite shielding problem

**Exact results for the three requested targets** · 16 December 2026

The coefficient **2 fails even with the entire subdiagonal fixed at \(\varepsilon\)**. With arbitrary nonzero links the sharp leading coefficient is **\(2/4^M\)**. The exponent \(M\) survives. For the exact endpoint actions at \(d=6,\varepsilon=1/2\), the sharp dimension is **13** with the simultaneous endpoint powers in §15 and **11** with the strong pair itself. The algebraic core alone has minimum **8**. The scalar disk still costs **38**.

At \(d=3,5,7\) the discrete disk optima just below \(1/2\) are respectively **12, 38, 146**. In particular, 143 middle slots fail at \(d=7\) even with complex, nonsymmetric configurations. The proof below gives a finite exact rule for all subsequent phase endpoints, with bounded real dimension independent of the number of slots. Closed formulas cover all \(d=3\) thresholds and three of the four residue classes of counts at \(d=5\). The remaining thresholds are specified algorithmically.

## 1. Which definition is being optimized?

The source concerns the **invariant subspace problem**. See [Tao, §§13–15](https://arxiv.org/pdf/2612.21477#page=24), in particular (13.4)–(13.6), Definition 14.3 and (15.1)–(15.5). The comparison numbers come from the [companion analysis](../COMPANION_AND_KMS_ANALYSIS.md) and the [Fejér–Riesz report](../FEJER_RIESZ_ISP_REPORT.md) one folder up. The two reports' convention about the count is essential.

* \(T^d=0\) on a \(d\)-dimensional space with cyclic vector \(e\). Write \(R=\mathbb F[t]/t^d\) over \(\mathbb R\) or \(\mathbb C\), with \(t=T\). The commutant of \(T\) consists of polynomials in \(T\), since an intertwiner is determined by its value on \(e\). Thus \(X=I_D\otimes T\) and \(XY=YX\) allow **all** \(Y\in M_D(R)\). The rational examples use the rational subring.
* \(D=n+2\) counts slots, \(dD\) counts scalar dimensions. Put \(K=2M,\ M=\lfloor(d-1)/2\rfloor,\ r=\varepsilon^{-2},\ B=2\varepsilon\). The **core** has \(Y^D=0\) and the \(dD\) vectors \(X^iY^jg\) as a basis for \(0\le i<d,\ 0\le j<D\). Equivalently the \(Y^jg\) form an \(R\)-basis. In that basis \(Y\) is a single shift. Consequently \(\det(I-wY)=1\) and every positive power has zero \(R\)-trace. Nilpotence alone over this ring would be insufficient for that inference.
* Write \(A_0=\operatorname{diag}(-T,0,\ldots,0,T)\) and \(E=Y-A_0\). The **strict benchmark** asks for \(\|E\|<B\) uniformly for nilpotent contractions of index \(d\). It uses the original Hilbert norm. This fixes the normalization of the earlier strict-norm comparison. Tao uses a big-O estimate, allows constants depending on the old block, and gives no intrinsic least dimension or integer-matrix problem. The 1,933 baseline in the [parent README](../README.md) is a padded comparison.
* **Exact endpoint actions** mean the entire first row and last column of \(E\) vanish. They imply
  \[
  (1-w^2t^2)\det(I-wF(t))=1 \quad\text{in }R[w],
  \]
  where \(F\) is the \(n\)-slot middle compression. This is the polynomial target shared by the 38 and 42 examples. With **approximate endpoints** only the norm compares \(Y\) to \(A_0\). Those cases can change this polynomial.
* The **strong pair** uses a gap of two in the ordered chain of §13. The sufficient **whole-row test** of §15 asks for one \(1<k\le D\) for which the first row of \(Y^{D-k}\) and the last column of \(Y^{k-1}\) vanish. Verifying two powers separately at exponent \(d\) does not automatically supply that \(k\).
* The **disk problem** uses \(n\) individual complex numbers \(u_j\) of modulus at most \(\varepsilon\). It requires
  \[
  Q(z)=\prod(1-u_jz),\qquad (1-z^2)Q(z)=1\bmod z^d,
  \qquad \sum u_j^k=-2\,{\bf1}_{2\mid k}\quad(1\le k<d).
  \]
  The last two conditions are equivalent by the formal logarithm. \(D^*_{\rm int}\) minimizes the **integer number** of unit atoms plus two, with repetitions allowed. I use \(d\) for the input called \(n=3,5,7\) in the question. The old Schur argument excludes the **middle count** \(n=2M+1\).

### An exact finite norm test

Let \(J=J_d\) shift forward on \(1,t,\ldots,t^{d-1}\) in the orthonormal basis. For a contraction \(T^d=0\) put \(L=(I-T^*T)^{1/2}\). The map \(h\mapsto(LT^{d-1}h,\ldots,Lh)\) is isometric by telescoping and intertwines \(T\) with \(J\otimes I\). Applying this on every slot proves \(\|E(T)\|\le\|E(J)\|\). The shift itself is allowed. Thus \(B^2I-E(J)^*E(J)\succ0\) is necessary and sufficient. This proof introduces no square roots into the certificates. It also explains why testing a periodic symbol in place of a finite nilpotent shift can lose dimensions. A bound for one prescribed much smaller \(T\) has different quantifiers.

## 2. Target 1 · Sharp leading constant

### Lower bound for arbitrary architectures

First require exact endpoint actions. In the ring, \(\operatorname{tr}F^K=-2t^K\). At \(J\), the coefficient of \(t^K\) of any entry is its matrix element from degree 0 to degree \(K\). Each diagonal contribution has modulus at most \(\|F(J)\|^K<B^K\). Hence
\[
                      n>2B^{-K}=\frac{2}{4^M}r^M .
\]
For approximate endpoints use the same matrix-element trace \(\tau_K(Z)=\sum_i \langle Z(e_i\otimes 1),e_i\otimes t^K\rangle\), in the convention linear in the first input. Expand \((A_0+E)^K\) into ordered words. The all-anchor term contributes 2 and the all-error term has modulus at most \(D B^K\). Any mixed word with \(j\) errors has rank at most \(2d\) and norm at most \(B^j\), so its compressed trace has modulus at most \(2dB^j\). Therefore
\[
                   2\le D B^K+2d((1+B)^K - 1-B^K).
\]
For fixed \(d\) this gives the same leading lower bound. It covers nonhomogeneous couplings and arbitrary real or complex blocks. No sub-\(r^M\) family fits these uniform core hypotheses.

**Why spectral arguments alone lose information.** The disk lower bound is valid for every scalar matrix with the prescribed traces and spectral radius \(\le\varepsilon\), regardless of diagonalizability. A Hermitian multiplier cannot give trace of its square equal to \(-2\). Normal complex multipliers and normal real rotation blocks are compatible with the disk. The full nilpotent \(Y\), if normal, would be zero. The norm constraint on \(E\) provides a scale \(2\varepsilon\) and includes links. A fixed resolvent estimate \(\|(zI-E)^{-1}\|\le1/(|z|-B)\) outside \(B\) yields no radius \(\varepsilon\). On the shift the spectrum of \(E\) in the constructions below is just zero. Bauer–Fike needs a diagonalizing basis with controlled conditioning. The trace coefficient survives even when that basis does not exist. The determinant gives a stronger obstruction at small dimension in §3.

### Upper bound with balanced packets

For \(\mu\) copies take
\[
 g(w)=\sum_{j=0}^M a_j w^{2j},\qquad
 a_0=1,\quad a_j=a_{j-1}(j-1+1/\mu)/j.
\]
Then \(g^\mu=(1-w^2)^{-1}\bmod w^d\). Each \(K\)-slot block has internal subdiagonal \(s>0\) and entries \(-a_j t^{2j}/s^{2j-1}\) in the last column, row \(K - 2j\) in zero-based indexing. The blocks and endpoints are joined by a nonzero link \(\beta\). Every displayed Hessenberg construction has a cyclic first vector since reduction modulo \(t\) gives a weighted shift with nonzero links. Expansion of the companion determinant gives \(g(wt)\). Cayley–Hamilton gives \(Y^D=0\). The same argument works with nonzero rational links of different sizes.

At \(t=1\) the internal block differs from a scaled orthogonal cyclic permutation in one column. On \(|t|=1\) its singular values are unchanged, by diagonal unitary conjugation and a scalar phase. Indeed entry \((i,j)\) has degree \(1+j-i\). On \(J\) the degree plus slot index increases by one, so each input level maps by a submatrix of the \(t=1\) block. This gives the required bound without a functional calculus. Eliminating the first \(K - 1\) columns of the Gram matrix gives the exact internal test for \(0<s<B\)
\[
 \mathcal C=\frac{(a_M/s^{K - 1})^2}{B^2}
      +\sum_{j<M,\ j\ge1}\frac{(a_j/s^{2j-1})^2}{B^2-s^2}<1 .
\]
The last pivot is \(B^2(1-\mathcal C)\). The verifier repeats the positive-pivot test with \(B-\beta\), choosing \(\beta>0\) dyadically. Links cost at most \(\beta\) in total since their initial and final coordinates are separately orthogonal. This certifies strict positivity of the full Gram matrix for arbitrary repetition counts. Equivalently apply weighted Cauchy–Schwarz to the internal part and link part with weights \((B-\beta)/B,\beta/B\).

For any fixed \(\eta>0\) choose \(\mu=\lceil(1+\eta)/(MB^K)\rceil\), \(s=\lambda B\) with \(\lambda<1\) close enough to 1 that \((1+\eta)\lambda^{K - 1}>1\). As \(B\downarrow0\), \(a_j\sim1/(j\mu)\), the first term tends to \(((1+\eta)\lambda^{K - 1})^{-2}\) and the remaining terms vanish. All inequalities have slack, so rational choices suffice, also by approximating \(B\) from below. Taking \(\eta\downarrow0\) proves
\[
                 \boxed{\displaystyle\lim_{\varepsilon\downarrow0}
                   (D_{\min}-2)/r^M=2/4^M.}
\]
For small enough \(\varepsilon\) the whole-row condition is automatic here. The same leading constant even follows over complex scalars by allowing a disk just below \(2\varepsilon\) and shrinking links. The balance of the budget is decisive. This theorem does not attribute the entire gain to nonnormality.

### A construction with all links fixed

For \(n\ge K\), put \(s=\alpha\varepsilon\) on every subdiagonal entry, including the two ends. In the middle use the \((2j-1)\)-st superdiagonal \(-h_j t^{2j}\). Set \(b_j=h_js^{2j-1}\). In the variable \(w\) counting half the degree, the characteristic coefficients of a length-\(N\) middle block obey
\[
 P_0=1,\qquad P_N=P_{N-1}+\sum_{2j\le N} b_j w^j P_{N-2j}.
\]
Here the sum uses \(1\le j\le M\). Expand the first row of the Hessenberg determinant with \(w=(zt)^2\). Its cofactors force the intervening subdiagonal links. Equivalently count disjoint tiles of lengths \(2j\) and singletons. Choose \(b_k\) successively to give \([w^k]P_n=1\). The new coefficient has multiplier \(n-2k+1\), so this is rational and unique.

After removing the zero first row and last column of \(E\), the operator is \(sI-\sum h_j Z^j\), where \(Z\) is backward shift by two slots tensored with \(T^2\). Here \(\|Z\|\le1,\ Z^{M+1}=0\). The isometric embedding above reduces certification to a single triangular matrix \(sI-\sum h_j J_{M+1}^j\), or its transpose. This is the source of the small exact Gram tests for the huge examples.

For fixed \(k\), \(b_k=1/(kn)+O(n^{-2})\). To see it, a term with counts \(q_j\), \(\sum j q_j=k,\ L=\sum q_j\), has coefficient
\[
 \frac{(n-2k+L)!}{(n-2k)!\prod q_j!}\prod b_j^{q_j}.
\]
Insert the induction estimates for \(j<k\). The limiting sum without \(k\) is \([w^k]\exp(\sum_{j<k} w^j/j)=1-1/k\) with error \(O(1/n)\). This proves the estimate including its base case.

At \(n\sim c r^M\) the norm test divided by \(\varepsilon\) tends to \(\alpha I-hJ_{M+1}^M\) with \(h=1/(Mc\alpha^{K - 1})\). Its only nontrivial part is a two-dimensional shear. The test at cap 2 is strict exactly when \(0<\alpha<2,\ h<(4-\alpha^2)/2\), by the determinant \((4-\alpha^2)^2-4h^2\). Thus every
\[
                  c>\frac{2}{M\alpha^{K - 1}(4-\alpha^2)}
\]
works eventually. With **\(\alpha=1\)** this is \(c>2/(3M)\). The optimized sufficient constant uses \(\alpha^2=4(K - 1)/(K+1)\) by differentiation. Sharpness with all links fixed is not asserted. Since the limit has a strict interior for every larger \(c\), rounding \(n\) up is harmless.

### Exact grid

All entries below count middle slots. Add 2 to obtain \(D\). The trace column is a strict lower threshold. Packet optimization uses \(s/B=j/256,\ 1\le j\le255\). The cost is convex in \(x=(s/B)^2\) by the positive terms \(x^{-p}\) and \(x^{-p}/(1-x)\) for \(p>0\), and decreases with \(\mu\). Neighbor comparisons therefore certify the best grid multiplicity. For overlapping blocks the listed \(n\) passes and its predecessor fails the **sufficient** test. No global monotonicity of that test is assumed. The last column uses the rational \(\alpha=2-1/M\).

| M | q | \(2B^{-K}\) | balanced | fixed links | scaled overlap |
|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 32 | 64 | 92 | 50 |
| 2 | 6 | 162 | 228 | 439 | 227 |
| 2 | 8 | 512 | 628 | 1,372 | 701 |
| 2 | 10 | 1,250 | 1,428 | 3,340 | 1,700 |
| 3 | 4 | 128 | 264 | 930 | 193 |
| 3 | 6 | 1,458 | 2,046 | 10,398 | 2,012 |
| 3 | 8 | 8,192 | 9,972 | 58,298 | 11,172 |
| 3 | 10 | 31,250 | 35,532 | 222,284 | 42,495 |
| 4 | 4 | 512 | 1,064 | 11,018 | 753 |
| 4 | 6 | 13,122 | 18,624 | 280,340 | 18,063 |
| 4 | 8 | 131,072 | 161,136 | 2,797,436 | 178,750 |
| 4 | 10 | 781,250 | 895,712 | 16,669,649 | 1,062,823 |
| 5 | 4 | 2,048 | 4,370 | 140,697 | 2,986 |
| 5 | 6 | 118,098 | 171,050 | 8,071,918 | 162,510 |
| 5 | 8 | 2,097,152 | 2,608,760 | 143,220,242 | 2,860,483 |
| 5 | 10 | 19,531,250 | 22,536,370 | 1,333,541,733 | 26,577,076 |
| 6 | 4 | 8,192 | 18,072 | 1,874,723 | 11,905 |
| 6 | 6 | 1,062,882 | 1,572,744 | 242,133,815 | 1,462,552 |
| 6 | 8 | 33,554,432 | 42,394,248 | 7,638,182,869 | 45,772,724 |
| 6 | 10 | 488,281,250 | 569,266,824 | 111,127,113,743 | 664,515,106 |

### Similarity, integrality and the metric

For a single finite matrix \(C\), \(\inf_S\|S^{-1}CS\|_2=\rho(C)\) over invertible real or complex similarities over the corresponding field. For \(a>\rho(C)\) the positive matrix \(P=\sum_{j\ge0}a^{-2j}(C^*)^j C^j\) converges by Jordan form and \(C^*PC=a^2(P-I)\). Use \(S=P^{-1/2}\) and let \(a\downarrow\rho(C)\). The reverse inequality is spectral. Nonzero nilpotents show the infimum need not be attained. Diagonal powers \(S_{jj}=\rho^j\) divide subdiagonal entries by \(\rho\) and multiply the \(k\)-th superdiagonal by \(\rho^k\). This is precisely the trade in the packet cost. For example \(\left(\begin{smallmatrix}0&-2\\1/8&0\end{smallmatrix}\right)\) goes from norm 2 to \(1/2\) under \(S=\operatorname{diag}(4,1)\).

An arbitrary similarity of the full \(Y\) may move \(X\), the endpoints, the inner product or the measured perturbation. A change of Hilbert coordinates preserving all metric data is unitary. A slot similarity commuting with the anchors can give a different admissible construction, provided the norm and endpoint tests are proved anew. The packet proof directly certifies the resulting operator.

No integral lattice is prescribed in the source. If \(E\) itself is an integer matrix of norm \(<1\), every column vanishes. This also applies to integer polynomial coefficients on the shift. If an integer matrix is required for the full \(Y\) at \(J\), then \(A_0\) is integral there and the same conclusion prevents cyclicity. The integer entries of \(S^{-1}(2e_{12})S\) for \(S\in GL_2(\mathbb Z)\) are all even and at least one is nonzero. Its unimodular infimum is 2 despite spectral radius zero. For a monic integer polynomial with all roots of modulus \(<1\), remove the zero roots. Any remaining constant term is a nonzero integer of modulus \(<1\), impossible. In the anchored polynomial version one first divides out the monic integer factor \(\lambda^2-1\). Thus the literal integer alternatives in the question cannot supply these witnesses. The certificates use rational entries and integer dimensions.

## 3. Target 2 · What is minimal at \(d=6,\ B=1\)?

| Endpoint requirement | Core | Strong pair in the §13 chain | Whole rows (d),(e) |
|---|---:|---:|---:|
| Exact first row and last column | **8** | **11** | **13** |
| Only approximation to the two anchors | **3** | **4** | **5** |

All six entries are exact for the uniform strict norm experiment. The two rightmost entries in the exact row are attained even with every link fixed at \(1/2\). The 8-slot construction uses variable links. With all links fixed the verifier also gives a 9-slot core. This leaves 8 versus 9 for that additional restriction on the core alone. The separate root-disk optimum is 38, proved in §4. All of these are finite auxiliary problems. No minimum over arbitrary extensions \(S\) outside this framework is implied.

### A determinant and kernel obstruction

For the exact actions and \(n<4\) the required middle determinant has degree at least 4, impossible. For \(n=4,5\) its characteristic polynomial over \(R\) is
\[
       \chi_F(\lambda)=\lambda^{n-4}(\lambda^4+t^2\lambda^2+t^4).
\]
Choose a sixth root of unity \(a\ne\pm1\), working over the complexification if needed. Then \(\det(atI-F)=0\bmod t^6\). A square matrix over \(\mathbb C[t]/t^6\) whose determinant vanishes has kernel of complex dimension at least 6 on the regular module. Indeed pivot at an entry of smallest \(t\)-order, remove its unit, and clear its row and column by invertible operations since it divides every entry. Continue to diagonal powers \(t^{b_i}\), with \(b_i=6\) for zero. Their kernel dimension is \(\sum b_i\), at least 6 by the determinant. But \(aI_n\otimes J\) is isometric on the subspace missing degree 5, of codimension \(n\). Agreement there with a strict contraction is impossible on a nonzero vector. Thus the kernel has dimension at most \(n\), a contradiction. This proof allows arbitrary nonhomogeneous \(F\). The same argument excludes \(n=2M,2M+1\) at \(B=1,\ d=2M+2\), using the geometric sum in \(a^2\).

For attainment use a two-slot block and a four-slot block, with links \(1/100\) between blocks and at the anchors. Give the following scalar entries in row \(i\), column \(j\) the factor \(t^{1+j-i}\) wherever nonzero. Set \(s=93/100,\ b=83/100\).
\[
 C_2=\begin{pmatrix}0&-5/7\\7/10&0\end{pmatrix},\qquad
 C_4=\begin{pmatrix}
 0&-1/(4s)&0&-11/(16bs)\\
 s&0&0&0\\0&b/s&0&-1/(4s)\\0&0&s&0
 \end{pmatrix}.
\]
The reciprocal determinant factors are \(1+z^2/2\) and \(1+z^2/2+3z^4/4\), giving \(Q=1+z^2+z^4+3z^6/8\). All 48 Gram pivots are positive. The full rank is 48. This dimension is below the strong-pair minimum.

### The two endpoint tests

Order the chain from index zero by \(dj+i\) on \(X^iY^jg\). Write \(L\) for the last index whose vector has a nonzero first slot and \(R_+\) for the earliest chain index used by any last-slot vector. Nonzero row scale factors from \(S^d=\delta Y\) preserve both indices. Definition 14.3 holds precisely when \(R_+-L\ge2\), by taking the tail starting at \(L+1\) and the smaller tail starting at \(L+2\). This is Tao's own example after the definition, where coordinate projections form a strong pair exactly when \(i<j-1\). An earlier draft of this paragraph stated the threshold as 3. No number in this report changes, for the reason given next.

Under exact actions the first coordinate of \(g\) is a unit since the coordinate map is surjective and on the \(j\)-th row gives \((-t)^j g_1\). Thus \(L=d(d-1)\). Expand the last-slot module generator as \(\sum_{j=0}^{D-1}c_j Y^jg\). Because \(Y\) acts there as \(t\), \(c_{j-1}=t c_j\) and \(c_{D-1}\) is a unit by reduction modulo \(t\). This requires \(D\ge d\) and gives \(R_+=d(D-d)+d-1\). Hence the gap is \(R_+-L=d(D-2d+2)-1\equiv-1\pmod d\). For \(d\ge4\) it jumps from \(-1\) to \(d-1\) at \(D=2d-1\), so the thresholds 2 and 3 select the same minimum. They would differ only at \(d=3\), with minima 5 and 6. For \(d=6\) the first admissible \(D\) is 11. Both row and column annihilation exponents are exactly \(d\), so the whole-row test requires and suffices that \(D\ge2d+1=13\). In particular, the two separate exponent checks in the companion verifier one folder up do not by themselves prove the simultaneous condition for small \(D\).

For a particularly simple 13-slot realization take the overlapping construction with \(n=11,\ s=1/2,\ h_1=1/5,\ h_2=16/25\). The two coefficients are \(10sh_1=1\) and \(8s^3h_2+\binom92(sh_1)^2=1\). All 78 pivots pass. At \(D=12\) with \(s=1/2\) the uniquely forced pair \(2/9,424/567\) fails with a pivot \(-34903/555660\). At \(D=11\) the same two-band design works with \(s=2/3\).

**Fixed-link repair at 11.** Use \(1/2\) on every link and a band on the first seven middle slots. For each entry \(v\) at zero-based position \(i\) of list \(k\) below put \(v t^k\) in global slot position \((i+1,i+k)\), and \((-1)^k v t^k\) at \((8-i-k,7-i)\), with the first global slot numbered 0. All other non-anchor, non-link entries vanish.
\[
\begin{array}{c|l}
 k&\text{list}\\\hline
 1&1/5,\ 13/25,\ 13/25\\
 2&-14/25,\ -13/25,\ -313/625\\
 3&-2/25,\ -4/25\\
 4&-13/25,\ -107844/390625\\
 5&-6/25
\end{array}
\]
The last two middle slots contribute zero diagonal blocks. The verifier checks the ring traces through power 6, \(Y^D=0\), rank and strict positivity directly with and without this padding. The odd degree reflection signs force odd trace cancellation by transpose and reversal with alternating diagonal signs.

### What changes when the anchors can move?

For the approximate core \(D=2\) fails. The shift-basis requirement gives rank 6 for \(Y\), whereas \(A_0\) is isometric on a ten-dimensional subspace. For \(D=3\) set \(u=1/8\), take diagonal \((-ut,0,ut)\), subdiagonal \(u\) and first superdiagonal \(-ut^2/2\). This is cyclic, has cube zero and passes the strict Gram test.

The norm \(<1\) forces both corner polynomials to have nonzero linear coefficient by testing the degree \(0\to1\) matrix element. In particular the first row and last column of \(Y\) do not vanish, so each whole-row height is at least 2. For a strong pair the first corner has order at most 1. As the first slot of the image of \(Y\) is generated by the first coordinates of \(Y^jg\) for \(j\ge1\), at least one of those has order at most 1. This gives \(L\ge2d-2\). Likewise applying \(Y\) to the last-slot generator shows that some \(c_j\) with \(j\le D-2\) has order at most 1, so \(R_+\le d(D-2)+1\). At \(d=6\) these require \(D\ge4\) for the strong pair and the height sum requires \(D\ge5\) for whole rows.

For \(D=4,5\) place the same square-zero corner block
\[
               u\begin{pmatrix}-t&-t^2\\1&t\end{pmatrix}
\]
at each end, with \(D-4\) zero singletons between and all links \(u=1/8\). The two heights are 2. These witnesses would not solve the exact-action polynomial problem. They demonstrate why the source's choice of anchors needs to be stated when reporting a minimum.

| Construction | \(D\) | Rank | Heights | \(L\) | \(R_+\) |
|---|---:|---:|---:|---:|---:|
| Paired factors | 8 | 48 | 6,6 | 30 | 17 |
| Reflected band | 9 | 54 | 6,6 | 30 | 23 |
| Reflected band or overlap | 11 | 66 | 6,6 | 30 | 35 |
| Overlap, link \(2/3\) | 12 | 72 | 6,6 | 30 | 41 |
| Overlap, link \(1/2\) | 13 | 78 | 6,6 | 30 | 47 |
| Approximate tridiagonal | 3 | 18 | 3,3 | 15 | 2 |
| Approximate corners | 4 | 24 | 2,2 | 10 | 13 |
| Approximate corners | 5 | 30 | 2,2 | 10 | 19 |

The witnesses extend to the old block by the \(R\)-basis argument. To construct \(S\), advance each column \(i<d-1\) by \(X\), and send its final column to \(\delta Y^{j+1}g\) as in the source. Then \(S^d=\delta Y\) and \(S-X=O(\delta)\). Taking \(\delta\) sufficiently small and using \((Y^2\pm XY)/2\) gives the source's big-O splitting estimate by polynomial continuity. This makes no claim of a unit constant in that separate estimate.

## 4. Target 3 · Integer counts in the closed disk

The old Schur–Cohn argument excludes \(n=2M+1\) below radius 1. Near \(1/2\) the simpler bound \(n\ge 2r^M\) already excludes \(2M+2\). Thus none of the three proposed wall dimensions \(6,8,10\) occurs anywhere on \(0<\varepsilon\le1/2\). The following sharper results concern the original unit-atom problem without a conjugacy or antipodality restriction. The witnesses happen to admit rational polynomials.

| Input \(d\) | Exact \(D^*_{\rm int}\) | Certified range |
|---|---:|---|
| 3 | 10 | \(r=4\) |
| 3 | 12 | \(4<r\le5\) |
| 5 | 38 | \(4\le r\le\sqrt{81/5}\) |
| 5 | 40 | \(\sqrt{81/5}<r\le\sqrt{180/11}\) |
| 7 | 146 | \(4\le r\le4027/1000\) |

The last endpoint is a rational witness cutoff, not a claim that the next transition occurs there. At \(d=9\) and \(r=4\) the [cross-check](CROSSCHECK_AND_D9.md) proves \(554\le D^*_{\rm int}\le558\). For \(d=3\), writing \(u_j/\varepsilon=x_j+iy_j\) gives \(2r\le\sum y_j^2\) and \(\sum y_j=0\). On that slice of the cube a maximizing vertex has all but at most one coordinate equal to \(\pm1\), hence the maximum is \(2\lfloor n/2\rfloor\). Taking \(\lceil r\rceil\) imaginary opposite pairs of modulus \(1/\sqrt{\lceil r\rceil}\) proves the exact formula \(D=2+2\lceil r\rceil\).

### Four-sector harmonic rounding for \(d=5\)

Write \(R_n\) for the largest feasible \(r\) at count \(n\), using zero padding. For \(N=4j,\ j\ge1\),
\[
\boxed{R_N^2=R_{N+1}^2=\frac{N^2}{2(N+4)},\qquad
       R_{N+2}^2=\frac{N(N+4)}{2(N+8)},\qquad
       R_{N+2}^2\le R_{N+3}^2\le\frac{(N+2)^2}{2(N+6)}.}
\]
The phase rule in §5 handles \(N+3\). In particular these formulas settle the \(n=6,d=5\) optimum over unrestricted complex atoms, and the first jump at \(d=5\) as the radius falls below \(1/2\).

Normalize \(z_j=u_j/\varepsilon\). For \(-1/2\le c\le0\) use the harmonic function
\[
 H_c(z)=1/2+c^2-2c\operatorname{Re}z^2+\operatorname{Re}z^4/2,
 \quad \sum H_c=n(1/2+c^2)+4cr-r^2.
\]
On \(|z|=1\) this is \((\cos2\theta-c)^2\). It is nonnegative in the disk. On the real and imaginary diameters its respective minima are \(1/2+c^2\) and \(1/2-c^2\).

Let \(X=\cos\theta,\ Y=\sin\theta\) on the circle. Use the harmonic polynomial extensions of the following three trigonometric polynomials, obtained by replacing each frequency by its real or imaginary monomial.
\[
 f_X=\frac{3X/a-(X/a)^3}{2},\quad a^2=(1+c)/2,\qquad
 f_Y=\frac{3Y/b-(Y/b)^3}{2},\quad b^2=(1-c)/2,
\]
\[
 f_{XY}=\sin(2\theta)\frac{1-2c^2+c\cos(2\theta)}{(1-c^2)^{3/2}} .
\]
Each sum over the atoms vanishes, by the odd moments or the imaginary parts of the even moments. Set \(\sigma_X,\sigma_Y\) to the respective coordinate signs in the disk, assigning either sign at zero, and \(\sigma_{XY}=\sigma_X\sigma_Y\). Then
\[
 H_c\ \ge\ C_j(1-\sigma_j f_j),\quad
 C_X=C_{XY}=1/2-c^2,\quad C_Y=1/2+c^2 .
\]
For the first two on the circle put \(v=|X|\) or \(|Y|\) and \(b_0=a\) or \(b\). The loss \(1-\sigma f\) is \((v-b_0)^2(v+2b_0)/(2b_0^3)\) and \(H_c=4(v-b_0)^2(v+b_0)^2\). Their ratio is at most \(1/(4b_0^4)\). The constants above are at most \(4b_0^4\). For the third set \(x=\cos 2\theta\). Then \(\sigma f\ge0\) on the circle and
\[
 (1-c^2)^3(1-f_{XY}^2)=(x-c)^2
 (1-c^2-c^4+2cx-2c^3x+c^2x^2).
\]
The convex quadratic in parentheses is positive on \([-1,1]\) for the specified \(c\) (its minimum is at \(x=1\), or it is constant). Its maximum is at an endpoint. Thus \(0\le1-\sigma f\le1-f^2\le H_c/(1+c)^2\). Finally \((1+c)^2\ge1/2-c^2\). All three \(|f|\le1\) on the circle and disk. The axis values of the corresponding odd extensions vanish. The harmonic minimum principle on each half disk or quadrant, using the diameter minima, proves the inequalities throughout.

It follows that \(\sum H_c\ge C_j|\sum\sigma_j|\). Odd \(n\) gives the stronger \(Y\) bound \(\sum H_c\ge1/2+c^2\). For \(n=2\bmod4\), some one of the three sign sums has magnitude at least 2, since all three vanishing would give four equal quadrant counts. Thus \(\sum H_c\ge1-2c^2\). At \(N\) use mere positivity, and at \(N+1\) subtract the odd bound. In both cases choose \(c=-2R/N\) at the proposed threshold \(R=N/\sqrt{2(N+4)}\). At \(N+2\) choose \(c=-2R/(N+4)\) at \(R=\sqrt{N(N+4)/(2(N+8))}\). Each choice lies in the specified range, makes the inequality tight at \(R\), and excludes larger \(r\) by strict decrease. Use the odd bound with \(N+2\) replacing \(N\) for the last upper bound.

For the two even thresholds the exact witnesses in \(w=z^2\), where \(z\) now denotes the original polynomial indeterminate, are
\[
 Q_N=(1+4w/N+w^2/R_N^2)^j,\qquad
 Q_{N+2}=(1+4w/(N+4)+w^2/R_{N+2}^2)^j (1+4w/(N+4)).
\]
The conjugate reciprocal roots in the squared variable have modulus \(1/R_n\), by product and negative discriminant. The extra pair lies in the disk since \(4R_{N+2}\le N+4\). The coefficients through degree two in \(w\) are all 1. Padding gives the \(N+1\) example. At \(N=36\) the first polynomial is exactly \((1+z^2/9+5z^4/81)^9\), so the 38-slot disk record cannot be reduced.

### Six-group obstruction at \(d=7\)

At \(r=4\), \(z_j=2u_j\) have moments \(0,-8,0,-32,0,-128\). The continuous bound \(68+20\sqrt{13}\) lies strictly between 140 and 141. It is the larger eigenvalue of the KMS reflection block \(\left(\begin{smallmatrix}128&40\\40&8\end{smallmatrix}\right)\). The following integer obstruction rules out 143. Since zeros can always be added, this suffices for the lower bound.

Take \(a=231/281,\ b=160/281,\ c=a^2-b^2\) and the six ordered unit nodes
\[
 (a+ib,\ i,\ -a+ib,\ -a-ib,\ -i,\ a-ib).
\]
Use the real harmonic basis \(1,\operatorname{Re}z,\operatorname{Im}z,\ldots,\operatorname{Re}z^6,\operatorname{Im}z^6\). Omit \(\operatorname{Re}z^6\) when interpolating. For each node \(i\) let \(G_i\) take value 1 there and zero at the other five nodes, with zero angular derivative at all six. The rational \(12\times12\) interpolation matrix has an inverse checked by exact substitution. Write \(G=(G_i)\). The \(G_i\) sum to 1. Define
\[
 H(z)=\tfrac12-c+c^2+(\tfrac34-2c+c^2)\operatorname{Re}z^2
       +(\tfrac12-c)\operatorname{Re}z^4+\tfrac14\operatorname{Re}z^6 .
\]
On the circle this is \((1+x)(x-c)^2\), \(x=\cos2\theta\), with precisely the six contacts. At 143 atoms the moments force
\[
 m=\sum G=(p,q,p,p,q,p),\quad p=\frac{2274796529515}{91116682272},\
 q=\frac{982624861709}{45558341136},\qquad
 h=\sum H=\frac{9814224915}{12469679042}.
\]

**Finite covering lemma.** For every point \(z\) of the closed disk there exists a **single** label \(i\in\{0,\ldots,5\}\) such that for all 40 cuts \(\ell\)
\[
                      \ell\cdot(G(z)-e_i)\le1000H(z).
\]
The cuts are the reflections in both axes of the following 13 integer rows. The displayed order is the node order above.

~~~text
 305    0    0    0    0   0
-471    0    0    0    0   0
   0  915    0    0    0   0
   0 -239    0    0    0   0
1117  625  -90 -338   55   0
 704  394  693  411  176   0
 112 -140 -385  -20  985   0
 484 1661  484    0  218   0
 905  494  -41  346   77   0
 187  -37  187    0  842   0
 824  472  824    0  123   0
 493   80 -513 -654 -275   0
 200  -65  200    0 -207   0
~~~

**Exact proof of the lemma.** The verifier checks equivariance as coefficient identities and covers the first quadrant by
\[
 z=\rho(1+it)^2/(1+t^2),\qquad
 0\le\rho\le1,\quad t\in[0,5/16]\ \text{or}\ [5/16,1].
\]
For each possible label and cut multiply the slack \(1000H-\ell\cdot G+\ell_i\) by \((1+t^2)^6\). Its bidegree is at most \((6,12)\). For harmonic order \(k\) the numerator uses \(\rho^k(1+it)^{2k}(1+t^2)^{6-k}\). Convert both variables onto the unit interval of a box and use the exact degree-\(N\) Bernstein coefficients \(\binom{i}{j}/\binom{N}{j}\) of the monomial \(x^j\) (zero if \(i<j\)). These follow from the binomial theorem. The basis is nonnegative and sums to 1. A label survives only if **all 91 controls for every cut** are nonnegative. Otherwise bisect alternately in radius and angle by the midpoint de Casteljau rule with common positive denominators cleared. The exhaustive recursion finishes with **41 leaves, maximum depth 13**. Both children must pass at every split. The certificate contains the depth-first leaf depths and labels, so there is no sampling assumption even on axes or contacts.

**Independent replay.** A second check reconstructs the leaf rectangles from the depths alone. On a box \([a,b]\times[c,d]\) it substitutes \(\rho=(a+bX)/(1+X),\ t=(c+dY)/(1+Y)\) for \(X,Y\ge0\). Multiply by the positive common denominator \((1+X)^6((1+Y)^2+(c+dY)^2)^6\). Angular order \(k\) uses \((1+Y+i(c+dY))^{6+k}(1+Y-i(c+dY))^{6-k}\). Gaussian integer multiplication after clearing the dyadic endpoints gives 149,240 ordinary polynomial coefficients across all boxes and cuts. Exactly 240 are zero and all the others are positive. Continuity includes the upper edges. This check shares the interpolation data and labels but no subdivision or Bernstein conversion code.

**Integer conclusion.** With any such assignments let \(k_i\) be the counts. Then \(\ell\cdot k\ge\ell\cdot m-1000h\) for every cut. The coordinate cuts restrict \(k_0,k_2,k_3,k_5\) to 23 through 26 and \(k_1,k_4\) to 21 through 24. Among the 580 vectors summing to 143, the minimum over \(k\) of the largest violation \(\ell\cdot(m-k)-1000h\) is
\[
          \frac{667929302006306975969}{51645262877442333792}>0 .
\]
One minimizing vector is \((24,22,25,25,22,25)\). This is the contradiction. An unrestricted positive measure would have no integer label counts.

### Matching rational polynomial at 144 middle slots

Set \(r_0=4027/1000,\ A=3123303/5000000\). Define
\[
 x=\frac{42+2A-2r_0}{100},\quad v=\frac{100-2r_0^2-42-2A^2}{2}-100x^2,\quad
 b_3=\frac{42+2A^3-2r_0^3+300x}{4}-100x^3-3xv .
\]
With \(w=z^2,\ L=1-2xw/r_0+w^2/r_0^2,\ U=2w/r_0\), use
\[
 Q(z)=(1+w/r_0)^{21}(1+Aw/r_0)L^{22}
                   (L^3-(v/8)U^2L-(b_3/12)U^3).
\]
The cubic \(y^3-vy/8-b_3/12\) has alternating signs \(-,+,-,+\) at \(-1/4,-1/100,1/100,1/4\). Its three roots \(y_j\) give the last three factors \(L-y_j U\), each with \(-1<x+y_j<1\). All reciprocal roots have modulus at most \(1/\sqrt{r_0}\). The degree is 144 and multiplication gives \([w^j]Q=1\) for \(0\le j\le3\). This proves attainment for every \(4\le r\le r_0\). There is no numerical root test. The 73 rational coefficients in \(w\) are included in the certificate.


## 5. Exact transition rule over the full open interval

Here is an algebraic phase diagram indexed by \(n\). It avoids a search over \(2n\) coordinates. It is a finite algorithm for each transition, not a claim to have tabulated an infinite sequence. The explicit thresholds in §4 replace the algorithm wherever they apply.

Use \(K=d-1=2M\) for these odd inputs. Write \(s=\varepsilon^2\). Generate algebraic numbers \(s_n\) by the following rule, with \(s_n=+\infty\) for \(n<K\).

1. Take all lists of positive integer multiplicities of total \(n\) on \(p\le 2K\) boundary sites and \(q\le K - 1\) interior sites, \(p\ge1\). Within either group sort the multiplicities. Use one complex coordinate \(z_\nu=x_\nu+i y_\nu\) per site.
2. Form the polynomials \(\sum m_\nu z_\nu^j+2{\bf1}_{2\mid j}\) for \(1\le j\le K\), requiring both components zero. Require \(0\le s\le1\), \(x_\nu^2+y_\nu^2=s\) at the first \(p\) sites, and \(x_\nu^2+y_\nu^2<s\) at the others. Repeated coordinates can be allowed. All coefficients are integers.
3. Apply the sign elimination below to all variables except \(s\) and take the union over the lists. From the real roots of the resulting univariate sign polynomials and the endpoints 0 and 1, select the smallest point satisfying the union, or infinity if empty. This defines \(s_n\). A constant zero sign polynomial needs no roots.

Then the exact phase of dimension \(n+2\) is
\[
       \boxed{\quad [\sqrt{s_n},\sqrt{s_{n-1}})\ \cap\ (0,1/2).\quad}
\]
Identical successive thresholds give empty phases. For \(d=5\) the only thresholds needing this rule are \(n=3\bmod4\). In the notation of §4, \(s_n=1/R_n\). For \(d=7\), \(s_{143}>1/4\) and \(s_{144}\le1000/4027\). These bounds suffice to certify the full displayed interval at 146.

**Proof of the reduction.** For \(n\ge K\) the geometric polynomial \(\sum_{j=0}^M z^{2j}\) and padding give feasibility at \(s=1\). Compactness attains the minimum, positive by the second moment. If the differential of all real and imaginary moments in the free interior coordinates and the boundary angles has rank \(2K\), keep an invertible selection of \(2K\) columns. The implicit function theorem then continues the configuration to a slightly smaller common boundary radius, with all strict interior inequalities still strict. This is impossible. There is thus a nonzero real combination of the moments with zero differential in these directions. It is the sum of \(\operatorname{Re}P(z)\) at the atoms for some nonconstant polynomial \(P\) of degree at most \(K\), with no constant term. Each interior point satisfies \(P'(z)=0\), giving at most \(K - 1\) distinct sites. Each boundary angle satisfies \(\operatorname{Im}(zP'(z))=0\). This is a nonzero trigonometric polynomial of degree at most \(K\) since the analytic polynomial has no constant term. Multiplication by \(e^{iK\theta}\) gives at most \(2K\) roots. Counting the original atoms by multiplicity proves the reduction, even at singular configurations. In particular there are at most 11 sites for \(d=5\) or 17 sites for \(d=7\). Feasible configurations produced by the lists are genuine configurations. Their union contains the actual minimum, so a possibly open individual stratum causes no lost endpoint. Padding proves monotonicity.

**A fully specified sign elimination.** This part makes the transition rule independent of a numerical optimizer or an unspecified feasibility oracle. It is an application of real algebraic sign determination, as in [Basu, Pollack and Roy, Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2). To remove a real variable \(y\) in any Boolean sign formula, branch on degrees of the finitely many input polynomials in \(y\), including identically zero cases. Retain their parameter signs where constant. Multiply the nonconstant polynomials to \(P\). Test the signs at \(\pm\infty\) by leading coefficients and degrees. If \(P\) is nonconstant, also test sign patterns at all real zeros of \(P P'\). This suffices by Rolle's theorem between consecutive distinct zeros of \(P\), including the zeros themselves through the \(P\) factor.

For clarity, eliminate even these root tests by the following rational operations. Form the square-free part \(f\) of \(P P'\) by Euclidean gcd, branching on vanishing leading coefficients at every division. In \(\mathbb R[y]/f\) compute the matrices of multiplication by \(y\) and by each input \(f_i\). For every exponent vector \(e\in\{0,1,2\}^m\) form
\[
  H_e(i,j)=\operatorname{tr}\!\left(
  \text{multiplication by }y^{i+j}\prod f_\ell^{e_\ell}\right),
       \qquad 0\le i,j<\deg f .
\]
Its signature is the sum over real roots of \(f\) of \(\prod \operatorname{sign}(f_\ell)^{e_\ell}\), with \(0^0=1\). Indeed the square-free real algebra is a product of real and complex fields. Each real factor contributes its sign and a complex pair contributes zero by the indefinite or zero real trace form. Symmetric pivoting computes the signature by rational signs, replacing a zero diagonal by a sum of two basis vectors when a nonzero off-diagonal remains. These data recover the number of roots with each sign pattern by tensor powers of the inverse of the three-point evaluation matrix of \(1,x,x^2\) at \(-1,0,1\). Retain a branch exactly if a positive count satisfies the formula, or one of the two tails does. Denominators have known nonzero status on each branch and can be cleared by their squares. This recursively gives only univariate polynomial signs in \(s\), whose distinct roots are isolated by Sturm division. Thus each \(s_n\) is specified by finite integer arithmetic and real-root selection. This is an exact but potentially expensive description. The certificate does not run large elimination jobs.

**Finite lookup bound.** For any specified \(r\), start at \(\lceil2r^M\rceil\). A simple stopping index uses antipodal pairs \(\pm\varepsilon\sqrt z\) with \(|z|\le1\). If \(L\) squared points have been chosen, the residual in moment \(j\) of the squared points has modulus at most \(r^j+L\). Add \(j\lceil(r^j+L)/j\rceil\) points in identical regular \(j\)-gons by taking the \(j\)-th roots of the residual divided by this number, with zero multiplicities interpreted as repeated zero points. Their lower moments vanish. Iterate for \(j=1,\ldots,M\). Twice the final \(L\) bounds the middle count and is \(2r^M+O_M(r^{M-1})\). Thus the rule terminates at each requested radius. The original disk exponent and leading constant hold even before the KMS refinement.

## 6. Self-audit and neighboring cases

The selection question was which constraint an optimal finite construction would actually have to spend dimension on. The answer changes when the ordered chain is read a row at a time, or when a whole continuous mass is replaced by individual points. The following tables give the recursive why-checks and five neighbouring lenses for each result family. A verified lower bound stops only its own branch.

### Recursive checks, levels L0–L5

| Level | Norm constant and fixed links | Benchmark and endpoint conditions | Disk walls, rounding and phase rule |
|---|---|---|---|
| L0 | Same \(2r^M\) in both prior constructions | 38 disk, 42 sufficient column test | Schur excludes \(2M+1\) atoms |
| L1 | Why budget only half the norm for feedback? Free internal and external links | Why do two exponent-\(d\) tests suffice? They must share one \(k\) | Why expect a wall near half? The highest moment already exceeds it |
| L2 | Why assume choices of links cause the gain? Hold them fixed and overlap the cycles | Why use full rows? Compute the last first-slot index and earliest last-slot index | Why round a continuous measure blindly? Use exact sign sums and six labels |
| L3 | Why control the whole circle? \(Z^{M+1}=0\) reduces the test to finite matrices | Why impose a scalar characteristic spectrum? Use a ring determinant and dimensions of kernels | Why trust fitted labels? Prove a common label for 40 cuts on every rationally parametrized box |
| L4 | Why assume fixed corners in the lower bound? Mixed words have bounded rank | Why keep corner actions for the approximating problem? Square-zero pairs change the target and expose smaller minima | Why use a variable for every atom? Moment differential rank bounds the number of distinct sites |
| L5 | Trace compression meets the variable-link construction. Fixed-link global optimality remains open | Kernel codimension, chain separation, height sums and rank give matching bounds under the stated conventions | Integer count exclusion meets rational witnesses near half. The later thresholds have a finite sign rule, with closed forms still missing in some classes |

### Neighbouring lenses U-1–U-5

| Lens | Trace, similarity and overlap | Core, strong pair and whole rows | Odd wall and exact phases |
|---|---|---|---|
| U-1 · thresholds | Sweep \(M=2,\ldots,6\), four \(q\)'s, adjacent multiplicities and shear cap | Check \(D=8,9,11,12,13\) and \(3,4,5\). The two-band negative pivot at 12 is family-specific | Test counts \(N,N+1,N+2,N+3\) at 50 multiples of four, the boundary \(r=4\) and its right-hand side, and 143 versus 144 |
| U-2 · dual transforms | The ring trace gives the lower bound. The powered polynomial and exact Schur complement give its upper match | Determinant vanishing translates to kernel dimension instead of a scalar root bound | Newton sums give linear harmonic data. The cubic converts deviations back into a rational product |
| U-3 · modes | The highest cycle becomes a two-dimensional shear. Lower degrees cost \(o(1)\) on the scaled grid limit | Constant-link reflection removes odd trace modes. Krylov inverse coordinates detect partial rows | Axis signs alone miss the modulo-four effect. The product sign repairs it. The order-six sine term completes interpolation |
| U-4 · failures | The old column bound rejects the new successes. Ordinary similarity reaches norms unavailable over a lattice | The 8-slot core has a negative separation gap. Two approximate slots violate strict norm | The continuous value permits 141. Zero padding directs the exclusion to 143, and rejecting different labels for different cuts prevents a false certificate |
| U-5 · opposite tests | Shrink the connecting links, then pin every link. Both beat 2. Integer unimodular changes preserve content | Exact actions force heights 6. Allowing the diagonal to move reduces attainable heights to 2 | The harmonic lower exclusion and the explicit 144-point product meet. An integer-coefficient polynomial would instead have only zero interior roots |

**Correspondences.** The identity between moments and coefficients of \(-\log Q\) is an exact map to exterior multipole cancellation through the retained degree. The chain calculation and multiplication by \(t\) in \(R\) are an exact basis identification. Both are exact isomorphisms at the specified level. Scalar radius versus perturbation norm is a structural analogue with an obstruction, with the finite shear and interblock links furnishing the defect. Reading an integer count as a coefficient lattice, or reading the KMS Hermitian dual as Hermiticity of \(Y\), is rejected.

**Novelty scope.** Known inputs are the source construction, the KMS and Schur baselines one folder up, elementary similarity, polynomial sign determination and classical linear algebra. Derived here, relative to that comparison, are the sharp norm constant, the fixed-link construction, the scope-dependent minima, the sign bounds, the six-group certificate and the support reduction. Worldwide priority has not been established. See [the error log](AUDIT_LOG.md) for controls and discarded trials.

## 7. Reproduction

The [standalone verifier](verify_tao_beyond_companion.py) reads only the [plan](PREREGISTRATION.md), whose SHA-256 is pinned. It writes [the JSON certificate](TAO_BEYOND_COMPANION_CERT.json). All scalar arithmetic in the verifier is integer or rational. For positive definiteness it records the exact pivots of symmetric elimination without square roots. Each leading determinant is the product of pivots so far. The benchmark powers and inverse bases are direct matrices of size up to 78. The grid uses the proved compressed Gram tests, a placement expansion and a separate small-length recurrence with exact Newton interpolation. Numerical optimization selected trial data only. The analytic statements in the report are proved on paper and are not machine-formalized.

~~~sh
python3 -I -B verify_tao_beyond_companion.py
python3 -I -O -B verify_tao_beyond_companion.py
python3 -I -B -W error verify_tao_beyond_companion.py
python3 -I -B verify_tao_autopeel_crossfamily.py
~~~

Run these from this directory with Python 3 and its standard library. The [cross-check](CROSSCHECK_AND_D9.md) has its own verifier and certificate and imports nothing from the first.


| Reproducibility item | Result |
|---|---|
| Verifier SHA-256 | `20c6007bfb5f9c7e027f348f929fe1fd499c0cc26d116137a16dffa7472226b6` |
| Certificate SHA-256 | `75c4f8ffb2677df6467decd20e6f12a0d4edcfef6814fc9598bc76b891c61855` |
| Plan SHA-256 | `4de90c2c567da990ae0a540d014e65241a7f0e4d59523c4142a229e02dce6609` |
| Cross-check verifier SHA-256 | `11b761544860bfdbf761740112955157aaa8d58978f9cc57546a1ec061dad178` |
| Cross-check certificate SHA-256 | `3c2d6753c05c327a0c0afd13512af1ccca148967fe2ec11e15d87243fbaac0fe` |
