# Higher-Rank Shtuka Integral Functoriality | Integral functoriality, trace orders and effective comparison of flags

**Status.** Mathematical proofs below, finite exact certificates in [certificates.json](certificates.json), and [compiled_verified](HigherRankShtukaComparison.lean) for Lean 4.37.1 (`lake build` + `leanchecker --fresh` exit 0, zero custom axioms, zero `sorry`/`native_decide`). The [receipt](R4.txt) records CPU-only verification.

## Results and boundaries

* The natural map from divided to ordinary powers loses at most \(v_\ell(\operatorname{lcm}(1,\ldots,m+1)/(m+1))\) digits. The raw norm loses \(v_\ell(m!)\). Already at \(m=3,\ell=2\) the first map is invertible and the second vanishes modulo 2.
* For two integrally isogenous realizations of **the same lift**, conjugation over the fraction field identifies their actual generated orders integrally. All seven fields transport at the same real exponents and the same intrinsic levels. This applies even when their ambient reductions are inequivalent.
* For the full adjoint image in rank \(r\ge3\) the generated order in dimension \(d=r^2-1\) has index \(r^{d-1}\). Its trace Gram has \(2(d-1)\) factors \(r\), all others 1. In the binary sixth power even the choice between the full integer and full local group matters. The order quotients are \(\mathbf F_2\) and \(\mathbf F_5^{18}\) at 2 and 5, respectively.
* Equations (4) through (8) give a finite comparison using actual shear distances, heights, place mass, and an integral tensor decomposition. A positive-mass Frobenius basis gives field 6 directly from fields 1 and 5, without a prior witness or a noise functor. Degree one suffices in that case. This includes finite images and extends to certain infinite images.
* A cutoff \(U_0(r,\theta,\Delta)\) for all indices is impossible under the displayed filter hypotheses. The polynomial height exponent has no sharp threshold in this definition. Section 6 gives the exact counterexamples, including a failure of the bare implication outside the assumptions of the existence statement. There is no assertion of a general Langlands transfer or unconditional global existence here.

### Reference convention

C denotes the local MIT copy `raw/mit_gln_challenge.lean` of [constantterm/gln, Challenge.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean), SHA-256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`. References use one-based lines. GF denotes the [flag sources at the same revision](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Flag). Foundation-0/math0#456 denotes the prior rank-two study [Foundation-0/math0#456](https://github.com/Foundation-0/math0/pull/456), especially its SHTUKA §§1 to 5 and TENSOR §1. Portal audits distinguish this author's structures from classical names. I use the definitions and identify external mathematical inputs explicitly.

## 1. Binary powers over a commutative ring

Let \(m\ge1\), \(V=Rx+Ry\). Every integral identity here base changes to \(\mathbf Z_\ell\) and \(\mathbf Z/\ell^n\). Let \(S=\operatorname{Sym}^m V\) be the coinvariants of place permutations and \(G=\Gamma^m V\) the invariants. Use the class \(s_j\) of one word with \(j\) letters \(y\), and the sum \(z_j\) of its distinct translates, \(0\le j\le m\). These are bases over any \(R\) by the permutation description. Put
\[
 b_j=\binom mj,\quad f=m!,\quad L=\operatorname{lcm}_{0\le j\le m} b_j .
\]
In the indicated bases,
\[
 D:G\to S,\quad [D]=\operatorname{diag}(b_j),\qquad
 N:S\to G,\quad [N]=\operatorname{diag}((m-j)!\,j!),\qquad
 P:S\to G,\quad [P]=\operatorname{diag}(L/b_j).
\]
The projection counts the orbit, the permutation sum counts stabilizers. Hence
\[
 DN=ND=fI,\qquad DP=PD=LI,\qquad N=(f/L)P.                 \tag{1}
\]
The map \(P\) is defined over the integers before base change.

For \(g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\), column \(j\) of \(S(g)\) is the coefficient list of \((a+cX)^{m-j}(b+dX)^j\). The pairing of one word against an orbit sum gives
\[
 (\Gamma^m V)^*=\operatorname{Sym}^m(V^*),\qquad
 G(g)=S(g^t)^t.
\]
Equivalently, at row \(i\), column \(j\), the coefficient of \(a^A b^B c^C d^E\), for \(A+C=m-j,\ B+E=j,\ C+E=i\), is
\[
 \binom{A+C}{C}\binom{B+E}{E}\quad\text{or}\quad
 \binom{A+B}{B}\binom{C+E}{E}
\]
respectively, zero outside these margins. Multiplying the first by \(b_j\) and the second by \(b_i\) gives \(m!/(A!B!C!E!)\). This proves \(S(g)D=DG(g)\). The reverse identities follow either from the same count or by clearing denominators in the torsion-free universal polynomial ring. Tensor composition descends and restricts, so all actions respect products and identity. For a triangular matrix the diagonal weights are \(a^{m-j}d^j\). Triangularize over an algebraic closure of the fraction field of the generic integer polynomial ring, then descend the polynomial equality to obtain
\[
 \det S(g)=\det G(g)=(\det g)^{m(m+1)/2}.
\]

In highest-weight terminology \(G\) is the one-row Weyl lattice dual to the symmetric construction on \(V^*\). The alternating determinant pairing identifies \(V^*\) with \(V\otimes\det^{-1}\). Thus the mixed matrix \(J_{ij}=(-1)^i[i+j=m]\) satisfies \(S(g)^tJG(g)=\det(g)^m J\). It is unimodular even at 2. Restricting via \(D\) on the divided side gives \(D^tJ\), and using \(P\) on the ordinary side gives \(JP\). These have exactly the Smith factors of \(D,P\). A literal kernel model is the common kernel of the adjacent contractions \(V^{\otimes m}\to V^{\otimes(m-2)}\otimes\det V\) obtained by wedging two neighbors. Vanishing says the coefficients of the two words differing by an adjacent swap agree. Adjacent swaps generate all permutations. For \(m=1\) take the empty intersection. For \(m=2\) the determinant twist gives the trace kernel of Foundation-0/math0#456. There is no general identification with the trace kernel in \(M_2\), which has rank three.

### Smith factors and the exact splitting tests

For a diagonal list \(b\) of length \(q=m+1\), put \(g_0=1\) and \(g_i=\gcd_{|J|=i}\prod_{j\in J} b_j\). The Smith factors are \(s_i=g_i/g_{i-1}\) by the nonzero minors. Equivalently, sort the valuations independently at every prime and recombine the \(i\)-th valuations. In particular \(s_q=L\). Reversing the factors and dividing \(f\) or \(L\) by them gives the factors of \(N\) or \(P\), respectively. This also proves \(\gcd_j(f/b_j)=f/L\).

| \(m\) | \(D\) | \(N\) | \(P\) | determinant exponent |
|---:|---|---|---|---:|
|2|1,1,2|1,2,2|1,2,2|3|
|3|1,1,3,3|2,2,6,6|1,1,3,3|6|
|4|1,1,2,4,12|2,6,12,24,24|1,3,6,12,12|10|
|5|1,1,5,5,10,10|12,12,24,24,120,120|1,1,2,2,10,10|15|
|6|1,1,1,3,30,30,60|12,24,24,240,720,720,720|1,2,2,20,60,60,60|21|

Write \(h=\max\{a:\ell^a\le m+1\}\), \(e=v_\ell(m+1)\). Counting multiples of prime powers in the factorials gives
\[
 v_\ell(b_j)=\sum_{a\ge1}[j\bmod\ell^a>m\bmod\ell^a],
 \quad \max_j v_\ell(b_j)=h-e,\quad
 L=\frac{\operatorname{lcm}(1,\dots,m+1)}{m+1}.
\]
Terms with \(a\le e\) or \(a>h\) vanish. At \(j=\ell^h-1\) every other comparison succeeds. This proves the formula, also [Farhi's identity](https://arxiv.org/abs/0906.2295).

1. \(D\) and \(P\) are isomorphisms locally exactly for \(h=e\), equivalently \(m+1=c\ell^e,\ 1\le c<\ell\). Over any base a natural group-scheme intertwiner \(G\to S\) is a scalar times \(D\). Indeed the formal diagonal torus forces diagonal entries by coefficient comparison. The shear \(x\mapsto x+t y\) applied to \(z_0\) forces entry \(j\) to be \(b_j\) times entry 0. This proves necessity for a group-scheme isomorphism. Over characteristic-zero integral domains the reverse Hom is generated by \(P\), by inverting \(D\) over the fraction field and using primitivity. Over the integers the minimum positive scalar composite is \(L\).
2. \(N\) is invertible locally exactly for \(\ell>m\) by its endpoint \(f\). Averaging by \(1/m!\) is defined on that same range. For \(m=3,\ell=2\), \(D=(1,3,3,1)\) on the diagonal, while \(N=(6,2,2,6)\).
3. The projection \(V^{\otimes m}\to S\) has an equivariant group-scheme section precisely when \(D\) is invertible. Such a section must carry \(s_0\) to the unique word of weight \((m,0)\). Comparing the shear coefficients forces \(b_j\,\mathrm{section}(s_j)=z_j\), so each \(b_j\) must be a unit. Conversely use \(D^{-1}\) followed by inclusion. This section need not use a unit factorial. There is no assertion about all abstract finite-group intertwiners. Foundation-0/math0#456 §A3 gives a counterexample to that inference.

## 2. Higher ranks

### 2.1 Adjoint representations

Let \(r\ge2,\ d=r^2-1,\ M=M_r(R),\ L_0=\ker\operatorname{tr},\ Q=M/RI\). Trace has section \(tE_{rr}\), and the quotient has section \(X-X_{rr}I\) on classes. Thus both sequences \(0\to L_0\to M\to R\to0\) and \(0\to R\to M\to Q\to0\) are exact for conjugation, with underlying module splittings. Define
\[
 D_0(X)=[X],\qquad N_0([Y])=rY-\operatorname{tr}(Y)I.
\]
The latter is independent of the representative and has trace zero. Conjugation preserves the trace and scalars. It commutes with both maps, both composites are \(rI\), and the determinant of either adjoint action is 1 since conjugation on \(V\otimes V^*\) has determinant 1 and the removed line or quotient is trivial. More precisely,
\[
 0\to\operatorname{Ann}_R(r)I\to L_0\xrightarrow{D_0} Q
 \xrightarrow{\operatorname{tr}\bmod r} R/rR\to0 .
\]
Indeed a trace multiple of \(r\) can be eliminated by subtracting a scalar, and \(E_{rr}\) proves surjectivity. Consequently \(D_0\) has factors \(1^{[d-1]},r\), while \(N_0\) has \(1,r^{[d-1]}\) by (1)'s reverse-factor argument. Here \([k]\) denotes multiplicity. The results for ranks 2,3,4 use \(d=3,8,15\) and \(r=2,3,4\), respectively.

The pairing \(([Y],X)\mapsto\operatorname{tr}(YX)\) is perfect. Off-diagonal units pair by transposition, and the classes \(E_{ii}\) for \(i<r\) are dual to \(E_{jj}-E_{rr}\). The restricted radical is precisely \(\operatorname{Ann}_R(r)I\). At level \(n\) its generator is \(\ell^{\max(0,n-v_\ell(r))}I\) when \(\ell\mid r\). In particular the three level-one witnesses are \(I_2\bmod2,\ I_3\bmod3,\ I_4\bmod2\). Every trace-zero probe misses them and \([E_{rr}]\) detects each with value 1. In the rational trace-zero space the dual lattice is exactly
\[
 L_0^\#=\{Y-\operatorname{tr}(Y)I/r:Y\in M_r(\mathbf Z_\ell)\}.
\]
This follows from the mixed dual basis, and \(Y=E_{rr}\) attains the denominator. The repair at level \(n\) is the mixed pairing with \(Q/\ell^n Q\), or reduction of this dual lattice in its own basis. Dividing by \(r\) inside a residue ring would lose information. Only \(D_0\) is used for the restricted Gram. Neither \(L_0\) nor \(Q\) is the unital algebra required in field 7.

### 2.2 Three further constructions

* **Ternary square.** Order the six coordinates \(11,22,33,12,13,23\). Column \(ij\) of \(S(g)\) is the product of the two column linear forms. \(G(g)=S(g^t)^t\). In this order \(D=(1,1,1,2,2,2)\) and \(N=(2,2,2,1,1,1)\) diagonally. Both have factors \(1^{[3]},2^{[3]}\), both composites are \(2I\), and both determinants of the actions are \((\det g)^4\). The orbit and triangular arguments of §1 apply verbatim. Pair with the divided square on the dual defining module for a perfect pairing. The natural self-comparison through \(D\) loses the three mixed coordinates modulo 2.
* **Exterior square in rank four.** In order \(12,13,14,23,24,34\), use \(B_{ij,kl}=g_{ik}g_{jl}-g_{il}g_{jk}\). The map \(e_i\wedge e_j\mapsto e_i\otimes e_j-e_j\otimes e_i\) identifies the exterior module with the alternating lattice with zero diagonal and skew entries over every base. Reading upper coefficients is inverse, factors all 1 in both directions. If the reverse map is instead the ambient exterior projection, its restriction has six factors 2 and both composites equal \(2I\). In characteristic 2 a skew equality alone does not impose zero diagonal. Cauchy-Binet gives composition and the weights give \(\det B=(\det g)^3\).
* **Ordered tensor product.** For \(a=2,\ b=2,3\) use \(K_{ij,kl}=g_{ik}h_{jl}\). The comparison with the reverse tensor order is the flip with inverse flip, factors \(1^{[ab]}\). There is no permutation quotient. Matrix multiplication separates the two summations, so \(K\) composes, \(\det K=(\det g)^b(\det h)^a\), and \(\operatorname{tr}((A\otimes B)(C\otimes D))=\operatorname{tr}(AC)\operatorname{tr}(BD)\). Tensor products of dual bases are dual bases. For \(2,2\) the determinant on reshaped vectors \(X\mapsto gXh^t\) has multiplier \(\det g\det h\). The general dual involves the two dual spaces.

For the exterior square the integral quadratic form and polar form are
\[
 q(x)=x_{12}x_{34}-x_{13}x_{24}+x_{14}x_{23},\qquad
 b(x,y)=q(x+y)-q(x)-q(y).
\]
The polar Gram is a signed reversal, determinant \(-1\). Since \(x\wedge x=2q(x)\,\mathrm{vol}\), comparison over the universal integer polynomial ring and cancellation **there** gives \(q(Bx)=\det(g)q(x)\) including in characteristic 2. Thus \(GL_4\) acts by proper orthogonal similitudes. Over characteristic zero this follows from the multiplier and determinant, and the morphism lies in the identity component also in characteristic 2 by geometric connectedness of \(GL_4\). The formula describes the exterior-square map into split \(GSO_6\).

Take \(w=e_{12}+e_{34}\), so \(q(w)=1\). The symplectic similitude subgroup for this bivector preserves its line, \(Bw=\mu w\), whence \(\det g=\mu^2\). The line stabilizer gives the \(GSp_4\) restriction. An identification of the groups \(GSp_4\) and \(GSO_6\) would even have inconsistent dimensions, 11 and 16. In \(w^\perp\) use \(e_{12}-e_{34}\) and the four other mixed units. The restricted polar factors are \(1^{[4]},2\) and the inclusion \(Rw\oplus w^\perp\to\Lambda^2\) has \(1^{[5]},2\) by its two-coordinate determinant. The correct perfect partner of \(w^\perp\) is \(\Lambda^2/Rw\) by the dual basis argument. The six-dimensional polar form stays perfect at 2. Compare the [classical five-dimensional quotient construction](https://lesesvre.perso.math.cnrs.fr/newforms-references/tsai1.pdf#page=88).

## 3. The unital order and all seven fields

### 3.1 A comparison on the actual lifted image

Fix a Galois representation \(\rho\) with stable integral lattice, or a pair on the same group for the tensor product. A continuous representation of a compact group admits such a lattice by taking the sum of the translates of one lattice, all inside a fixed enlargement. Apply the indicated functor to the group matrices. Write \(\sigma,\sigma'\) for two realizations of the resulting rational representation with integral matrices and an intertwiner \(D\) invertible over \(\mathbf Q_\ell\). Examples are the divided and ordinary lift, the two adjoint models, the exterior and zero-diagonal alternating models, and the two tensor orders. Set
\[
 A=\mathbf Z_\ell[\sigma(G_K)],\quad A'=\mathbf Z_\ell[\sigma'(G_K)],
 \quad e(a)=DaD^{-1}.
\]
These are precisely the `Spanned` objects in C 28643 to 28648. The integral linear span of the group is already a unital algebra. Thus \(e\) takes each integral combination of group elements to **the same combination** of their partners and conversely. Relations match by rational conjugacy. It follows that \(e:A\to A'\) is an integral algebra isomorphism preserving the rational matrix trace, with no lattice index hypothesis. In particular
\[
 e_n:A/\ell^n A\xrightarrow{\sim}A'/\ell^n A',\quad
 [a]\mapsto[e(a)],\qquad \tau'(e(z)e(x))=\tau(zx).          \tag{2}
\]
For a general linear \(\tau\) transport it by \(e^{-1}\). A rational conjugation formula is never evaluated on ambient residues at bad primes. The two representations have identical inertia kernels, hence identical good primes and `FrobAt` tests.

For boxes use the levelwise `move` along \(e_n\), for every scale. Here is the specialization of Foundation-0/math0#456 SHTUKA §2 that makes (2) useful. Intrinsic down maps and all reduced linear maps commute with these bijections on representatives. This includes level zero and the source convention of zero for an upward down map. Order isomorphisms on flag lattices preserve joint quadrant ranks and hence laws, pairings, \(d_2\), sums and clipping. They carry the chart of a quotient subgroup to the corresponding quotient chart by equality of its threshold relations. Products commute with product moves. At **each** \(c,i\), C 27906 to 27916 moves through reduction and
\[
 (u\times v)(z,w+fz)=(uz,vw+(vfu^{-1})uz)
\]
identifies both sides of the reduced shear distance. Thus for input and output changes \(u,v\) as above,
\[
 \phi.\mathrm{Bdd}(Y,B,f,a)\iff
 \phi.\mathrm{Bdd}(u_*Y,v_*B,vfu^{-1},a).                  \tag{3}
\]
The common quantifiers are all moduli \(n_i=O_{\mathcal U}(U_i)\), all \(t,t'\le n\), and `SizeLE` of \(\ell^{t_i-t_i'}\) at **\(-a\)**. The distance test takes every tolerance, eventually \(c\downarrow0\), then eventually in \(\mathcal U\). These are unchanged pointwise. The scalar \(\beta\) uses the identity change. The assertions use C 27747, 27796 to 27810, 27879 to 27916 and 28118 to 28157.

| C 28665 to 28682 | Verification |
|---|---|
|1. low|State tests, down kernels, opposite equation, scalar and down morphisms are preserved as above. Height is invariant at each step by `ht_map`. Push the actual existential `HeightLE` witness separately for every negligible scale multiplier.|
|2. scale|At \(m_i s_i\) and \(s_i\) use the same \(e_n\).|
|3. value|Use the box and lattice argument for every \(\omega,F,\Delta\).|
|4. frobenius|Conjugation by \(\sigma(F_i^{j_i})\) intertwines by (2), also for its inverse. Both directions of (3) use exponent 0, the original fibre at \(s\), and the two scales \(p_i^{j_i}s_i,s_i\) in their respective orders.|
|5. short|The marked element moves by \(e\). Keep \(p,a\), the eventual good test, the nearly-everywhere place quantifier and then every Frobenius lift, at \(\theta a\).|
|6. unique|Pull an arbitrary target competitor back, use 1 and 5, then move generic `Same` forward. The converse uses \(e^{-1}\).|
|7. algebra|The unit, product and right trace functional satisfy (2). The vector tests at \(0,a,b,a+b\) and the trace equivalence at \(a\) follow by (3), for every family of elements.|

This gives an equivalence for the two realizations of each lift. A change from \(\rho\) to the new representation itself need not identify the generated algebras. For example the standard two-dimensional rational representation of the dihedral group of order eight has span \(M_2\) by its signed permutations. Its symmetric square splits into three distinct lines generated by \(x^2+y^2,x^2-y^2,xy\), with rational span of the actions of dimension three. Just applying a nonlinear polynomial to a sum in `Spanned` does not define a linear map. The coefficient formula at C 2622 to 2623 is in another namespace. It supplies no global field-6 or automorphy theorem.

### 3.2 What a lost digit measures

For a full-rank inclusion with nonzero Smith factors \(a_j\), write \(d_j=v_\ell(a_j)\). At level \(n\) each coordinate has kernel and cokernel of size \(\ell^{\min(n,d_j)}\) in the square case. The exact uniform ambient depth for recovery of intrinsic level \(n\ge1\) is \(n+\max d_j\). Cancel the unit and \(\ell^{d_j}\) coordinatewise. At one digit less, \(\ell^{n-1}\) in a maximizing coordinate collides with zero when the maximum is positive. Unimodular changes preserve congruences in both directions. For the full endomorphism lattices a diagonal rational change scales \(E_{ij}\) by \(a_i/a_j\). Thus the smallest power clearing all denominators is \(\ell^{\max d-\min d}\), with both bounds attained by matrix units. A suborder may improve it, as (2) shows.

| Comparison | Exact extra ambient digits |
|---|---:|
|Binary \(D,P\) | \(h-e\) |
|Binary raw norm | \(\sum_{a\ge1}\lfloor m/\ell^a\rfloor\) |
|Adjoint \(D_0,N_0\), \(r\ge2\)| \(v_\ell(r)\) |
|Ternary \(D,N\), exterior projection on alternating tensors, primitive inclusion with line| \(v_\ell(2)\) |
|Exterior inverse pair, full polar, tensor flip, mixed dual bases, intrinsic (2)| 0 |

The shift for a specific coordinate is its own valuation. Adding a fixed number of digits to a modulus preserves the modulus bound. Changing admissible cutoffs by bounded amounts multiplies the size ratio by a bounded factor. The slack \(b>-a\) in `SizeLE` absorbs any factor with positive values and \(\log m_i=o_{\mathcal U}(U_i)\), by spending half the slack on each bound. This argument concerns sizes only. It cannot construct a morphism of unrelated flags. For (2) there is **zero real exponent loss**, with no level change. In coordinate digit boxes the carry estimate of Foundation-0/math0#456 SHTUKA §3 proves `Bdd` at zero for each fixed integer comparison matrix. For a nonzero fixed matrix the exact threshold is 0 under the noise hypothesis by Foundation-0/math0#456 §5. For arbitrary ambient lattices Foundation-0/math0#456 §4 requires boundedness at zero of the comparison in the relevant fibres, in addition to noise. If the degree varies, \(\log m_i=o(U_i)\) alone does not control \(v_\ell(m_i!)\). For example \(m_i=U_i=i\) has factorial valuation of linear order.

### 3.3 Exact adjoint image order

Here the group is the full \(GL_r(\mathbf Z)\) or \(GL_r(\mathbf Z_\ell)\). Work on \(L_0\) over the corresponding domain. Write \(T_{ij}(t)=\operatorname{Ad}(I+tE_{ij})\). For three distinct indices let \(C_{i,jk}\) be the action for \(I+E_{ij}+E_{ik}\) minus \(T_{ij}(1)+T_{ik}(1)\) plus identity. Expansion gives
\[
 C_{i,jk}(X)=-X_{ji}E_{ik}-X_{ki}E_{ij},\qquad
 C_{k,ij} C_{i,jk}(X)=X_{ji}E_{kj}.
\]
Thus an integral rank-one map lies in the order without a factor 2. Independent left and right composition by permutations supplies every off-diagonal output times every off-diagonal coordinate. Conjugates of \(E_{ij}\) span \(L_0\) integrally since conjugating by \(I+E_{ji}\) gives \(E_{ij}+E_{jj}-E_{ii}-E_{ji}\). The same is true on the probing side by cyclicity of trace. Hence the order contains all \(X\mapsto u\operatorname{tr}(vX)\), \(u,v\in L_0\).

Choose a basis of \(L_0\) in which the image of the restricted trace map in the dual has generators \(e_1^*,\ldots,e_{d-1}^*,r e_d^*\). These rank-one maps span the matrices with last column divisible by \(r\). Adding the identity allows the last diagonal entry to be arbitrary. Conversely the radical of the trace form on \(L_0/rL_0\) is exactly the last line and is stable. Therefore for \(r\ge3\) the order is exactly
\[
 \{A\in M_d(R)\mid A_{id}\in rR\ (i<d)\}.
\]
Its inclusion factors are \(1^{[d^2-d+1]}, r^{[d-1]}\). The trace Gram pairs a scaled unit with its transpose, giving \(1^{[d^2-2d+2]}, r^{[2d-2]}\). For \(r=3,4\) the nonunit counts are 14 and 28 on the trace side. In rank 2 the triple argument is unavailable. The divided square twisted by determinant inverse has the same trace profile as the ordinary square by (2), since the extra determinant factors are units. Its inclusion has the same factors as well, by transpose and \(g\mapsto g^t\). See the first row below.

For the full exterior group the order is \(M_6\). The difference from identity for \(I+E_{ij}\) replaces \(j\) by \(i\) on two-subsets containing just \(j\) of this pair, with the wedge sign. Follow it by the reverse replacement to get a diagonal indicator. The product over the two members \(j\) of a desired subset and \(i\) outside it isolates one coordinate. Permutations give all units. For the full product group \(GL_2\times GL_b\) the differences of shears give off-diagonal units separately in each factor, their products give diagonal units, and tensors give \(M_{2b}\). The corresponding matrix trace pairings are unimodular. A joint Galois image may be much smaller than the product group.

### 3.4 Exact full-group power orders

Let \(A_{\rm int}\) be the \(\mathbf Z_\ell\)-span of \(S(GL_r(\mathbf Z))\) and \(A_{\rm loc}\) the span using \(GL_r(\mathbf Z_\ell)\). The same results hold for divided powers by transpose. For binary powers the full order in the ambient endomorphisms occurs exactly at \(\ell>m\). Indeed at such a prime interpolate in the shear parameter \(0,\ldots,m\) to isolate the top coefficient \(s_m\mapsto s_0\) killing all other basis elements. Left and right translates span all units by Vandermonde interpolation on pure powers and the corresponding evaluation functionals, since all binomials are units. For the ternary square use \(I+tE_{ij}\) and the pure powers of individual vectors and pair sums, with 2 a unit on the mixed outputs. Conversely at \(m=\ell\) pure powers give a proper stable subspace in the binary reduction. At \(m>\ell\) the nonzero polynomial \(x^\ell y-xy^\ell\) transforms by determinant for \(GL_2(\mathbf F_\ell)\), so its multiples in degree \(m\) give a proper nonzero stable subspace. Full matrix algebras cannot preserve one. The full rational span follows from the interpolation argument over the fraction field. A proper order of full rank has nonunit trace determinant, the square of its index up to a unit. Thus this third threshold is distinct from invertibility of \(D\).

Here \(v^k\) means **\(k\) copies of valuation \(v\)**, including \(0\) for units. The unmarked rows serve both groups. The last column gives the Smith valuations of \(x\mapsto(z\mapsto\operatorname{tr}(zx))\) on the order itself.

| \(r,m,\ell\) | inclusion | trace |
|---|---|---|
|2,2,2|0^5 1^2 2^2|0^5 3^4|
|2,3,2|0^6 1^10|0^4 1^4 2^8|
|2,3,3|0^12 1^4|0^8 1^8|
|2,4,2|0^5 1^10 2^2 3^2 4^6|0^1 1^8 3^4 5^8 7^4|
|2,4,3|0^12 1^10 2^3|0^11 1^2 2^6 3^6|
|2,5,2|0^6 1^14 2^4 3^4 4^8|1^12 2^8 6^8 7^8|
|2,5,3|0^20 1^16|0^8 1^24 2^4|
|2,5,5|0^28 1^8|0^20 1^16|
|2,6,2 int|0^6 1^15 2^2 3^16 4^6 5^2 6^1 7^1|0^1 1^8 2^2 3^8 4^8 5^2 6^12 9^4 10^2 11^2|
|2,6,2 loc|0^6 1^15 2^2 3^17 4^5 5^2 6^1 7^1|0^1 1^8 2^2 3^8 4^8 5^2 6^12 9^4 10^4|
|2,6,3|0^19 1^15 2^12 3^3|0^19 2^6 3^18 5^6|
|2,6,5 int|0^22 1^18 2^9|0^10 1^15 2^15 3^9|
|2,6,5 loc|0^31 1^18|0^19 1^24 2^6|
|3,2,2|0^27 1^9|0^18 1^18|

**Finite proof of the table.** The verifier's `order_profiles` enumerates all 24 cases by the following terminating lattice calculation. Elementary shears with coefficient one, a transposition and one sign generate the integer group as a group by Euclidean elimination. In finite reductions inverses are positive powers. Over the local ring unit pivots give elimination, shears lift at each level by powers, and a single variable diagonal unit position suffices by permutations. On each progression \(u=c+\ell t\), \(1\le c<\ell\), the representation matrix is polynomial of degree at most \(m\) in \(t\). Its first \(m+1\) values span every value integrally by the finite-difference expansion in \(\binom tj\), also over \(\mathbf Z_\ell\) by continuity. Thus all required generators are included.

In the flattened matrix space start from the identity and close the span under right multiplication by these generators modulo \(\ell^{16}\). At each column choose a least-valuation pivot, normalize its unit part, clear the column below and append its annihilator multiple for the remaining columns. This extra row retains precisely the multiples whose pivot vanishes. For a missing pivot use \(\ell^{16}e_j\) in the preimage. Induction on the columns proves that the triangular rows generate the full preimage over \(\mathbf Z_\ell\). Equal diagonal product on an inclusion proves stabilization. There are 105 rounds including terminal checks. Each preimage \(B=A+\ell^{16}M\) has largest inclusion valuation strictly below 16, checked by separate minimum-valuation pivot elimination. Thus \(\ell^{16}M\subset\ell B\), so \(A=B\) by Nakayama on \(B/A\). This certifies the lift beyond the computed precision.

For row basis \(H\) and matrix-unit transpose permutation \(J\), the Gram is \(HJH^t\). Eliminate at increasing precision until every pivot is visible. A minimum valuation divides all remaining entries in the local ring, so each clearing is invertible and gives a Smith step. The independent rank checks modulo \(\ell\) and double-index identities agree. Rational triangular substitution expresses the integer-group basis in the local one. The quotient factors at \(m=6\) are \(2\) once and \(5\) eighteen times at the respective primes. Explicit missing diagonal actions come from \(u=3\) at 2 and \(u=2\) at 5. The denominators of their coordinates in the smaller basis have maximum valuation one. For the ternary square the index also proves the order equals the block order preserving the three-square subspace modulo 2, since that condition already imposes nine binary restrictions.

**Scope of field 7.** For any specified order basis \(a_i\) and trace, apply the minor rule to \(H_{ij}=\tau(a_i a_j)\) itself, counting a zero Smith factor as valuation infinity. This determines every finite-level kernel and cokernel. There is no rank-only trace profile for arbitrary images. Even a trivial representation of dimension \(r\) gives a rank-one order with Gram \((r)\). Field 7 is an equivalence of asymptotic vector and functional bounds plus unit and product tests. Singular reduction alone cannot refute it. For example with noises Foundation-0/math0#456 SHTUKA §§4 to 5 gives fixed-integer scalar cancellation, so even that Gram \((r)\) gives the equivalence for digit boxes at \(\ell\mid r\). More generally an integral multiplication table and nonsingular integer Gram suffice there by applying its adjugate and cancelling its determinant. This argument applies to the indicated finite integral images in their integer-span bases. It does not presume that arbitrary \(\ell\)-adic coefficients have small ordinary height.

## 4. A finite height and tensor inequality for the challenge distance

Use a generic exact system of a heighted place system \(W\). Write \(d_2\) for the challenge distance, \(\langle\ ,\ \rangle\) for flag pairing, and \(\|\ \|\) for distance to zero. Fix \(U\ge1,\ s>0,\ 0\le t\le n\), and a basis of the order of rank \(d\le r^2\). The carrier is \(M=(\mathbf Z/\ell^n)^d\). Fix a target flag \(B\) on \(M\), and let \(A=\beta_d(n,t)\) read low and high digits with weights \((-1,0)\). Thus \(A\) has mean zero and squared norm \(dt\log\ell\). We use normalized distances divided by \(\sqrt U\) where explicitly stated.

The following are finite statements. No finite object called a Banach-Mazur distance or an index of two `Boxes` occurs in C. The lower bound below is for an explicitly defined integral decomposition of a tensor power. It separates the arithmetic cost of expressing columns from the rank of abstract multiplication.

### 4.1 Flag calculus and a one-way estimate

The inputs from GF are the joint quadrant law and norm formula ([JointLaw](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Flag/JointLaw.lean)), the threshold and sum law ([Sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Flag/Sum.lean)), pairing superadditivity [Subquotient 115 to 143](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Flag/Subquotient.lean#L115-L143), and specialization contraction [Map 173 to 203](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Flag/Map.lean#L173-L203). In particular
\[
 d_2(X,Y)^2=\|X\|^2+\|Y\|^2-2\langle X,Y\rangle,\qquad
 \langle X,Y+Z\rangle\ge\langle X,Y\rangle+\langle X,Z\rangle .
\]
Addition by a fixed flag contracts distance by expanding the squares. Pairing against \(V\) is \(\|V\|\)-Lipschitz. Indeed compare the distances to \(aV\) for \(a>0\), use the triangle inequality on their difference, multiply by their sum, divide by \(2a\) and send \(a\to\infty\). Positive homogeneity follows by scaling thresholds.

**Common factor lemma.** In the generic system the joint law of \(F\oplus C,G\oplus C\) is the law of \((F'+C',G'+C')\), with \((F',G')\) having the joint law of \(F,G\) and \(C'\) independent. In particular adjoining a common factor preserves distance. Here primes designate scalar random variables realizing those laws.

To prove this for step flags, let \(0=C_0\le\cdots\le C_k=1\) be the right thresholds in decreasing weight order \(c_j\). Suppress embeddings in the product lattice. The threshold at \(s_0\) of \(F\oplus C\) is
\[
 W(P)=\bigvee_j(P_j\wedge C_j),\qquad P_j=F(s_0-c_j)
\]
with \(P_j\) decreasing. Each term lies below the sum threshold by the sum law. The join through \(j-1\) meets the new term exactly in \(P_j\wedge C_{j-1}\), by nesting. Modular rank and exact independence give rank \(\sum_j\Delta\operatorname{rk}(C_j)\operatorname{rk}(P_j)\), the full required threshold rank. For the other flag at any second threshold write \(Q_j\) similarly. Then
\((P_j\wedge C_j)\vee(Q_j\wedge C_j)=(P_j\vee Q_j)\wedge C_j\)
by inclusion and equality of ranks, using independence for \(P_j,Q_j,P_j\wedge Q_j,P_j\vee Q_j\). Thus \(W(P)\vee W(Q)=W(P\vee Q)\), and subtracting ranks gives the desired meet probabilities. This proves the joint law. The same distributive identity for one independent factor and a finite join gives associativity on independent carriers by expanding both sides into triple meets, using C 27879 to 27889 for reindexing. Step approximation by clipping and rounding converges in \(d_2\) by square integrability. Contraction and the pairing bound extend the distance and pairing formulas to arbitrary flags. Coordinate permuting and grouping here only use independent product embeddings.

On \(M^2\) write \(S(x,y)=(x,y+x),\ T(x,y)=(x+y,y),\ H(x,y)=(x,-y)\) and \(J(x,y)=(y,x)\). Also denote their moves by the same letters. Set
\[
 X=A\oplus B,\quad Z=A\oplus A,\quad P=A\oplus0,\quad Q=JP,
\quad f=d_2(SX,X),\quad h=d_2(SZ,Z),\quad e=d_2(TP,P).
\]
Then
\[
 \boxed{d_2(A,B)^2\le \|B\|^2-\|A\|^2+
       2\|A\|f+2\|X\|(h+2e).}                            \tag{4}
\]
Indeed \(TJ=SHT,\ HP=P\), giving \(d_2(TQ,SP)=e\). Also \(T=JSJ\) and \(JZ=Z\). Since \(TZ=TP+TQ\), the pairing estimates give
\[
 \langle X,Z\rangle\ge \langle X,TZ\rangle-h\|X\|
 \ge 2\langle X,P\rangle-f\|P\|-(h+2e)\|X\|.
\]
Here \(\langle X,SP\rangle=\langle S^{-1}X,P\rangle\). By the common factor lemma and mean zero of \(A\), the left side is \(\|A\|^2+\langle B,A\rangle\), and \(\langle X,P\rangle=\|A\|^2\). Rearrangement proves (4). The error \(e\) is essential to the reasoning since a general flag on one factor need not be invariant under a shear changing the other factor.

In this application \(e,h\le C_d=\sqrt{2\cdot10^8d\log4}\). In fact for a shear of integer row sum at most \(L\) from cutoff \(t_0\) to cutoff \(t_1\) the bound for the squared displacement of digit boxes with \(d\) output coordinates is
\[
 2\cdot10^8 d\log(3+L\ell^{t_0-t_1}).
\]
As in Foundation-0/math0#456 §3, given the high blocks the low variation has width at most \(\ell^{t_1}-1+L(\ell^{t_0}-1)\). Take floors and use the entropy bound for that many possible high readings per coordinate, C 27897 to 27898, and common whole-flag contraction. Apply with \(L=1\) and \(t_0=t\) or 0. For \(\Lambda\) reading the quotient by the down kernel, \(\|\Lambda\|=\|A\|\), and \(|\|B\|-\|A\||\le\|B+\Lambda\|\) by Cauchy-Schwarz. Thus the first term of (4) is controlled by the actual opposite defect.

### 4.2 From local shortness to generic displacement

Let \(v\in M\) be a marked column and \(S_v(z,x)=(z,x+zv)\) for \(z\in\mathbf Z/\ell^n\). Write \(D_B(v)\) for the displacement of \(Y=\beta_1(n,t_0)\oplus B\) under this shear, divided by \(\sqrt U\). Suppose on a measurable set of places of mass \(w>0\) the reduced displacement, normalized the same way, is at most \(\delta\) at depth \(cs\), \(c>0\). It is enough that every mark there has the same residue \(v\). The reduced flags are reductions of the two whole expressions as in `Same`. Let \(B_0\) satisfy \(\operatorname{height}(B_0)\le s\sqrt U/m_0\) with \(m_0>0\). Let \(E\sqrt U\) bound the sum of the distances from \(\beta_1\) to its clip and from \(B\) to the clip of \(B_0\), both clipped at \(\pm b\sqrt U\). Then
\[
 \boxed{ D_B(v)\le
  2E+\sqrt{(\delta+2E)^2+\frac{16 b}{c m_0 w}}=:L_B(v). }      \tag{5}
\]
For a field-5 instance choose the input and output cuts under `SizeLE` at \(-\theta a\), for example \(t-t_0\ge\theta a U/\log\ell\). At a fixed good prime take \(a=0,\ t_0=t\). The finite input \(\delta\) is measured. `Vec` gives no uniform rate.

**Proof.** For a finite step flag \(F\) bounded by \(K\), let \(F'\) be its move by a fixed bijection. Reductions preserve individual laws. The difference of generic and reduced squared distances is twice the integral over \([-K,K]^2\) of the increase in the joint upper-tail rank. This follows by shifting both variables by \(K\), integrating the two tails and cancelling identical marginals. The increases are nonnegative by monotonicity and rank preservation on each meet before specialization. Apply C 28007, `liouville`, at constant depth \(cs\) to every pair of thresholds. These integrals are finite step sums. On a set of mass \(w\) the average discrepancy is at most
\[
 \frac{8K\operatorname{height}(F)}{csw},
\]
since the threshold heights integrate to the same total for \(F,F'\).

For completeness, the needed step height bound is independent of the grid size. Round the two clipped flags to a common mesh \(\eta\sqrt U\) with separate offsets. Use sample thresholds spaced by one mesh so the output differs by at most one mesh. Averaging mesh times the sum of threshold heights over one offset interval gives the clipped height by integrating the samples. Thus one can achieve no increase, or an arbitrarily small excess. Clipping discards nonnegative portions of the height integral. The source chart has height zero. Translate each grid by a constant so both start at zero in mesh units, which does not change height.

For superlevels \(P_j\) of the first flag insert the superlevels \(Q_k\) of the second flag one at a time in descending inclusion order. An insertion changes the existing superlevels \(C_j\) to \(C_j\vee(C_{j-1}\wedge Q_k)\), with \(C_0=\top\). Indeed after \(k-1\) insertions \(C_{j-1}=\bigvee_{a=0}^{k-1}P_{j-1-a}\wedge Q_a\), with \(Q_0=\top\) and the evident endpoint conventions. Its meet with \(Q_k\) equals \(P_{j-k}\wedge Q_k\) by the last term and the nesting upper bound. This produces the sum thresholds of §4.1. Submodularity bounds the height increase at \(j\) by
\(\operatorname{ht}(C_{j-1}\wedge Q_k)-\operatorname{ht}(C_j\wedge Q_k)\).
Summing telescopes to \(\operatorname{ht}(Q_k)\). The product embeddings preserve height by C 27994 to 27997. Thus the product approximation has height at most \(s\sqrt U/m_0\) and bound \(K=2(b+\eta)\sqrt U\).

By contraction, before and after reduction either endpoint of the shear moves by at most \((E+2\eta)\sqrt U\) on making this approximation. Insert these errors in the discrepancy bound, divide by \(U\), and let \(\eta\downarrow0\). This proves (5) without exchanging two filter limits. If \(J\) residue marks divide a place window into cells, the integrated price for the sum of their discrepancies can be as large in this estimate as \(J\) times the displayed price before division by mass. A mark need not have positive uniform mass in a general infinite image.

### 4.3 An arithmetic lower bound for decompositions of the tensor identity

Take \(t_0=t\). Fix any dictionary of marked columns \(v\) with data for (5). Write \(a_0=\|A\|/\sqrt U,\ b_0=\|B\|/\sqrt U,\ x_0=\sqrt{a_0^2+b_0^2}\), \(d_B=d_2(A,B)/\sqrt U\), and
\[
 R_B=\big[d_B^2-b_0^2+a_0^2-6x_0 C_d/\sqrt U\big]_+ .
\]
Use \(n\ge1,\ k\ge1\). Consider **any** exact integral decomposition modulo \(\ell^n\)
\[
 I_d^{\otimes k}=\sum_{\nu=1}^{T} c_\nu
 \bigotimes_{j=1}^k(v_{\nu j} u_{\nu j}^t),                 \tag{6}
\]
where \(u_{\nu j}\in\mathbf Z^d,\ c_\nu\in\mathbf Z\). Choose any integer representatives \(\widetilde v\) and put \(H(v,u)=\sum_i|\widetilde v_i u_i|\). Then
\[
 \boxed{\quad T\ge d^k,\qquad d^{k-1}R_B\le
 2a_0\sum_\nu |c_\nu|\,L_B(v_{\nu1})\,\|u_{\nu1}\|_1
 \prod_{j=2}^k H(v_{\nu j},u_{\nu j}).\quad}                \tag{7}
\]
Any leg may be first. The weight is an explicit cost of the displayed integral expression. No definition of tensor complexity is added to C.

**Proof.** Reduce modulo \(\ell\) for the rank bound. Fix a tail of coordinate indices \(i_2,\ldots,i_k\) and contract input and output at each tail index with the same basis vector and covector. This expresses \(I_d\) as a sum of rank-one matrices with the first factors in (6) and coefficients \(c_\nu\prod_{j>1}\widetilde v_{\nu j,i_j}u_{\nu j,i_j}\). Shears add by composition, hence displacements are subadditive, invariant under negating the shearing map, and scale by at most \(|c|\) for an integer multiple. Splitting the first row form into coordinates and adjoining the other independent digit factors shows that each elementary column shear costs exactly \(D_B(v)\) in normalized distance, by §4.1. Thus \(f/\sqrt U\) in (4) is bounded by the resulting sum of absolute coefficients times \(\|u_{\nu1}\|_1 L_B(v_{\nu1})\). Sum over the \(d^{k-1}\) tails and use (4). This proves (7). The rank part is sharp on the coordinate dictionary. Taking only matched input and output indices across all legs instead gives the corresponding entrywise product identity by restriction. A general Hadamard power is basis dependent and is not an operation on an abstract `Spanned` order.

For actual inclusions of free lattices with local exponents \(e_j\), the exponents of a tensor power are all sums \(e_{j_1}+\cdots+e_{j_k}\), since the two Smith basis changes tensor to units. Thus the largest is \(k\max e_j\), and the index is \(\ell^{k d^{k-1}\sum_j e_j}\). These are exact for inclusions. They cannot be used as the index of two flags.

### 4.4 Effective comparison and passage to field 6

Write \(M_B\) for the sum on the right of (7) **without** \(2a_0\), divided by \(d^{k-1}\). By (4) and the contraction proof, for a second target \(Y\) with its own corresponding data,
\[
 \boxed{\frac{d_2(B,Y)}{\sqrt U}\le
 \sum_{F=B,Y}\sqrt{|b_F^2-a_0^2|+2a_0 M_F+
                   6\sqrt{a_0^2+b_F^2}\,C_d/\sqrt U}},       \tag{8}
\]
where \(b_F=\|F\|/\sqrt U\). This also holds when \(a_0=0\). For example, if \(a_0,b_F\le K_0\) with \(K_0>0\), each squared-norm mismatch is at most \(\varepsilon^2/12\), and each \(M_F\le\varepsilon^2/(24K_0)\), then
\[
 U\ge(72\sqrt2 K_0 C_d/\varepsilon^2)^2
\]
suffices for normalized distance at most \(\varepsilon\). These extra finite inputs are essential.

**Theorem.** Suppose a fixed \(\mathbf Z_\ell\)-basis of \(A=\mathrm{Spanned}\,\rho\) consists of Frobenius matrices each realized on a measurable positive-mass set of places over some fixed good rational prime, with lifts to \(G_K\) as in C. Assume \(s_i>0\). Any two families satisfying 1 and 5 are generically `Same` at all tested levels. In fact each is generically `Same` as the coordinate digit boxes in this basis.

Fix a modulus and cut. At \(a=0\), field 5 tests equal cutoffs for each such mark. For a fixed positive tolerance the displacement bound holds over at least half the original window mass, for every sufficiently small fixed \(c>0\) and eventually in \(i\) for that \(c\). To justify the quantifiers, remove the exceptional sets of vanishing mass supplied by `nearly`. If the conclusion fails, choose \(c_j\downarrow0\) with a violating large set of indices for each \(j\). On each of those sets choose one violating place outside the exceptions, completing a sequence in the fixed window. The displacement for a fixed marked column is nondecreasing in positive \(c\) since the joint upper-tail ranks are nonincreasing by C 28092 to 28093 and the marginal laws are fixed. Apply the tail calculation first with clipping and then take its limit. At each index choose a place violating at the smallest among the first \(\lfloor U_i\rfloor\) applicable \(c_j\), and otherwise choose any place outside the exceptions in the window when possible. For each fixed \(j\) this single sequence violates at \(c_j\) eventually in \(\mathcal U\). Choose the lifts at those places. This contradicts field 5 for that sequence. The test sets are measurable by finite step approximation and C 28000 to 28007. Exceptional sets of outer measure zero in the limit may be enlarged to measurable covers with arbitrarily small excess.

Take \(b\) large by tameness of the target and digit source. The representative \(B_0\) for `HeightLE` can be taken with any fixed \(m_0>0\), so the normalized error \(E\) is arbitrarily small eventually, by generic `Same` and clipping. Choose \(c\) small for the desired local tolerance and **then** \(m_0\) large for (5). The place tests are on \(B\), independent of the witness \(B_0\). Thus each \(D_B(v)\) tends to zero in \(\mathcal U\). Use (6) at \(k=1\) with the coordinate basis, \(T=d\), and arbitrarily small bounds (5). The opposite equation of `Box` gives \(\|B+\Lambda\|^2/U\to0\) in the generic fibre by the sum norm formula, since the reduction is identity and normalized pairings are bounded by tameness. Hence \(b_0^2-a_0^2\to0\) and \(a_0,b_0\) remain bounded. Equations (4) and (8) finish the proof. No use was made of fields 2,3,4,6,7 or of a noise functor.


## 5. Where the basis hypothesis holds

For a continuous representation unramified away from finitely many primes, suppose the centralizer of every image element is open in the image. This includes finite and abelian images. Then the basis hypothesis holds. Indeed the group matrices span \(A\), so their residues span \(A/\ell A\). Select \(d\) independent residues **in that intrinsic quotient**. Reduction of the representation into \(A/\ell A\) is continuous since the lattice topology on \(A\) agrees with its subspace topology. Identify \(G_K\) with the open subgroup of \(G_{\mathbf Q}\) from C 27685. Take an open normal subgroup of \(G_{\mathbf Q}\) contained in the kernel of this finite reduction in \(G_K\), by taking the core. In the resulting finite Galois quotient choose a good rational prime for each selected conjugacy class by the [Chebotarev density theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6). The excluded primes are finite, and the chosen class may be oriented by the anchor. A conjugate of a Frobenius lift then lies in \(G_K\) with the required residue. Vary the anchor by left multiplication by the open preimage in \(G_K\) of its image centralizer. This keeps the **exact** matrix fixed. The coset has positive Haar mass and C 27998 transfers that mass to the place window. The obtained matrices form an integral basis by reduction. This uses the usual existence of Frobenius lifts and their conjugacy in unramified finite quotients. No effective Chebotarev estimate is needed.

Thus the theorem of §4.4 applies to every pair satisfying 1 and 5 in these cases. It does not assert that the resulting digit boxes themselves satisfy 5 for every infinite image. For a finite image in ordinary integral matrices one gets more. In the integer-span basis of Foundation-0/math0#456 SHTUKA §5, the constant digit family satisfies 1 to 5 for \(\theta\ge0\). The proof only uses finite sets of integer conjugation matrices and marked vectors, so applies in every fixed dimension, including the functorial lifts here. Theorem 4.4 now supplies 6 for this family. With noises, Foundation-0/math0#456's proof of 7 applies as well. Its nonsingularity input follows by using \(\sum_{g\in G}g^tg\) as a positive definite inner product, which makes \(g^*=g^{-1}\) and \(\operatorname{tr}(XX^*)>0\) for \(X\ne0\) in the real group span. Thus this case has all seven fields under the stated noise assumption without invoking a pre-existing `ShtukaOf` witness.

For an arbitrary image satisfying the stronger hypotheses of C 28684 to 28689, a witness to `RepresentationHasShtuka` already gives uniqueness by applying its field 6 twice and using the triangle inequality. That conditional observation is distinct from the proof in §4. In the local source `Motives_RepresentationHasShtuka.lean`, `theoremD` assumes `StateTheory`, `ElementFunctorNoiseTheory`, `HeightAverageLaws` and `W.HasShtukas`. Its uniqueness step calls `Equal.of_le` and `Z_out` at a negligible prime window with \(a=0\). The cached `Motives_ShortConditionDefs.lean` uses an asymptotic upper bound on a spread flag under frame and smallness hypotheses. Neither statement gives a finite rate for all indices. No such machinery is assumed in (4) to (8).

## 6. Sharpness and counterexamples

### 6.1 The polynomial height scale cannot be sharp

C 28182 to 28190 defines `Low` by **every** positive-eventual \(m_i\) with \(\log m_i/U_i\to0\), allowing an existential generically equivalent representative for each test. Replace \(\sqrt{U_i}\) in the height allowance by any positive \(h_i\) with \(\log(h_i/\sqrt{U_i})=o_{\mathcal U}(U_i)\). The substitution \(m_i\mapsto m_i\sqrt{U_i}/h_i\) is a bijection on the allowed tests and leaves the numerical allowance identical. In particular every fixed power \(U_i^\alpha\) gives exactly the same field 1 when the other definitions are unchanged. A separating example for such a relaxation is logically impossible. An exponential relaxation falls outside this equivalence.

### 6.2 Removing shortness gives a height-zero phantom

Take \(K=\mathbf Q\) and the trivial representation of any positive dimension. The generated order is rank one, the smallest possible positive order rank. Take a free ultrafilter on positive integers, \(U_i=i,\ s_i=1,\ q_i=\ell^i,\ u_i=1+q_i\). Let \(Y_i=\beta_1\) and let \(B_i\) be its move by multiplication by \(u_i\) at **every** cutoff and level. This is an invertible additive map commuting with scalars and down maps and preserving the down kernels. Thus Foundation-0/math0#456 §3 and intrinsic relabelling give both lattice conditions. All chart heights are zero. The competitor in 6 is an index family, so it is allowed to vary this way. \(Y\) is short for \(\theta\ge0\).

At \(n_i=2i,\ t_i=i\) write \(x=L+q_i H,\ 0\le L,H<q_i\). The two high readings are \(H\) and \(V=H-L\bmod q_i\), since \(u_i^{-1}\equiv1-q_i\bmod q_i^2\). The map \((L,H)\mapsto(H,V)\) is bijective with \(L=H-V\bmod q_i\). In the common chart \((H,V)\) the flags have weights \((0,-1)\) and \((-1,0)\) by equality of threshold relations. Therefore
\[
 d_2(Y_i,B_i)^2=2\log q_i=2i\log\ell .
\]
This is an exact discrepancy in the generic system and after every chart reduction. Its positive normalized value excludes `Same`. In fact 5 fails for \(B\) at \(p=5,\ a=0\), since the single marked column is 1 over a place window of mass one and §4.4 would give equality. Directly, (4) has equal norms and bounded \(e,h\), forcing \(\liminf f/\sqrt i\ge\sqrt{\log\ell}\). All endpoints are charts with their joint comparison unchanged by `meet_neutral`, since all step heights vanish. The verifier enumerates the two readings and the inverse-shear borrow, including \(q=2\).

### 6.3 Why no uniform \(U_0\) or tensor degree can give the requested cutoff

In the same trivial representation choose an unbounded set of indices outside the ultrafilter, for example the discarded parity class. Use \(B_i\) from §6.2 there and \(Y_i\) otherwise. Every hypothesis in 1 and 5 still holds, including all nested `nearly` and `Same` assertions. They agree on a single ultrafilter-large set and the pointwise carrier finiteness still holds everywhere. Yet the discrepancy above persists at arbitrarily large \(U_i\), for fixed \(r,\theta\) and fixed depth parameters. This refutes even a universal pointwise eventual small-distance conclusion. The same device works past any proposed cutoff on a singleton. Taking any fixed tensor degree does not change the filters.

An ordinary index is undefined for the two box flags. In the phantom even the underlying module is identical. If one adds ordinary sublattices as external data there is no constraint on their index in 1 or 5. For instance in rank \(d\ge2\) the inclusion with diagonal \(1,\ldots,1,\ell^i\) has index \(\ell^i\) and elementary-divisor spread \(i\) even up to homothety. Its tensor index grows as in §4.3. This illustrates why specifying another lattice and its relation to the flags would be additional input. It is not a counterexample to generic `Same` with shortness in the trivial representation.

### 6.4 Even the unrestricted logical implication needs hypotheses on the representation

The declaration `ShtukaOf` itself imposes no cofinite-unramified hypothesis. Here is a continuous example for which 1 and 5 together fail to force 6. Use \(K=\mathbf Q,\ell=2\), and enumerate all rational primes \(p_j>3\) starting at \(j=0\). Choose compatible roots \(p_j^{1/2^n}\) and compatible roots of unity. Define the Kummer cocycle \(c_j(g)\in\mathbf Z_2\) by
\[
 g(p_j^{1/2^n})/p_j^{1/2^n}=\zeta_{2^n}^{c_j(g)\bmod 2^n}.
\]
With cyclotomic character \(\chi\), the action on the roots of unity gives \(c_j(gh)=c_j(g)+\chi(g)c_j(h)\). The series \(c=\sum_{j\ge0}2^j c_j\) converges uniformly. Therefore
\[
 \rho(g)=\begin{pmatrix}\chi(g)&c(g)\\0&1\end{pmatrix}
\]
is an integral continuous representation. At \(p_j\), inertia fixes all prime-to-\(p_j\) roots of unity and all the \(2\)-power roots of the other primes, since their defining polynomials have separable unit roots in residue extensions which lift by Hensel. Inertia moves \(\sqrt{p_j}\) because its valuation is \(1/2\) and an unramified extension keeps integral value group. Thus \(c\) has some inertia value of valuation exactly \(j\). There are no good primes. The example uses just the elementary [local Kummer ramification criterion](https://math.ucla.edu/~sharifi/notes/algnum-ch10.html) in this unit and uniformizer case.

In any integral basis of its nonzero free generated order take digit boxes and twist the first coordinate as in §6.2. Both are low. Field 5 holds vacuously, while the common-factor lemma gives the same nonzero discrepancy. The reference family may be constant in scale. This is a counterexample for the raw predicates, explicitly excluded from `IsNumberFieldGaloisRepresentation` by C 15305 to 15307 and outside the semisimple existence claim. It gives no contradiction to the source's existence theorem. Adding trivial blocks extends this example to each \(r\ge2\).

## 7. Rank and border rank

Work over \(\mathbf Q\) with border statements valid after extension to \(\mathbf C\). Use unital associative multiplication on the rational span. In particular the full adjoint algebra from §3.3 is \(M_{r^2-1}\) rationally. A Lie bracket on \(\mathfrak{sl}_r\) is a different tensor. For comparison, a split torus with \(D\) distinct weights spans the diagonal algebra in its weight coordinates. Linear independence of distinct Laurent monomials on the infinite split torus gives the span, ignoring repeated copies of a weight. The product \(\Delta_D\) has both ranks exactly \(D\), by its \(D\) terms and the full flattening. Nonsplit abelian algebras need not have this exact rational rank.

For \(M_h\) restrict the first argument to \(I,X,Y\), where \(X_{i,i+1}=1,\ Y_{i+1,i}=i\) for \(1\le i<h\), other entries zero. The commutator is \(\operatorname{diag}(1,\ldots,1,1-h)\), invertible for \(h\ge2\). Writing \(L\) for left multiplication, form
\[
 \mathcal K=\begin{pmatrix}0&L_Y&-L_X\\-L_Y&0&I\\ L_X&-I&0\end{pmatrix}.
\]
A kernel triple obeys \(w=L_Yu,\ v=L_Xu,\ [L_Y,L_X]u=0\), so the rank is \(3h^2\). A simple product contributes a skew three-by-three matrix times a rank-one slice by Kronecker product and hence rank at most two. Matrix rank upper bounds are closed by minors, so this yields the exact obstruction \(\underline R\ge\lceil3h^2/2\rceil\) also for border rank. This is [Strassen's classical commutator bound in Koszul form](https://rendiconti.dmi.units.it/volumi/54/011.pdf#page=4).

| Algebra | \(D\) | matched split ranks | proved lower bound for both ranks |
|---|---:|---:|---:|
|ordinary \(M_3\)|9|9|14|
|ordinary \(M_4\)|16|16|24|
|full rank-three adjoint span \(M_8\)|64|64|96|
|full rank-four adjoint span \(M_{15}\)|225|225|338|

These integers certify separation. Exact matrix multiplication ranks are left open. The exact ladder optimum under Foundation-0/math0#456 TENSOR34 §1's sufficient budget and singleton fourth port is still \((1+\rho)\log D\) for both unital tables, by the two flattenings and right-slice construction. There is no inference from CP rank to the challenge's `Same` predicate.


## 8. Law 4 audit and reproducibility

N0 means an inherited fact or a standard deduction. N1 records a checkable extension of the named local baseline. N2 would require a broader priority audit and a demonstrated advance against comparable work.

| Tag | Result and comparison |
|---|---|
|N0|Invariants, coinvariants, one-row Weyl duality and their possible modular difference are classical. Compare [McDowell, chapter I §3](https://pure.royalholloway.ac.uk/ws/portalfiles/portal/43055840/Thesis_Eoghan_McDowell.pdf#page=34) and [McDowell and Wildon](https://ma.rhul.ac.uk/~uvah099/Maths/ModularPlethysmArxiv9.pdf). The row lcm identity is Farhi's. The determinantal divisor rule, exterior and tensor identities, and commutator obstruction have classical proofs.|
|N0|Foundation-0/math0#456 §§A2 to A6 already contain the rank-two repair, the general trace radical, additive gluing profiles, the distinction between 2 and \(r\), and the distinction between ambient precision and intrinsic transport. Its SHTUKA §§2 to 5 supply the flag relabelling, digit box and noise inputs. C defines the seven predicates. I assign no priority to these inputs.|
|N1|The comparison of **lifted generated orders** in (2), the integral mixed differences producing the full adjoint order, and the certified integer-group versus local-group trace tables go beyond Foundation-0/math0#456's module and triangular-order profiles. In particular the degree-six quotient and missing units concern the order before ambient reduction.|
|N1|The explicit finite estimates (4) to (8), positive-mass basis argument for uniqueness without a prior witness, and height-zero phantom refine Foundation-0/math0#456 SHTUKA §5's conditional uniqueness. The source's stronger global hypotheses and its different tensor and averaging argument are identified in §5. The tensor estimate here uses the particular decomposition (6).|
|N1|The pairing of the explicit adjoint order with equal-dimensional split products extends Foundation-0/math0#456 TENSOR34's comparisons to the two rational adjoint spans. The rank method itself is N0. The counterexamples identify exact logical boundaries of the cached statement.|
|N2|None claimed. No record rank bound, new general existence theorem or priority for classical representation theory is asserted.|

### What can be replayed

[HigherRankShtukaComparison.lean](HigherRankShtukaComparison.lean) contains 140 theorem declarations and only `import Init`. [lakefile.toml](lakefile.toml) and [lean-toolchain](lean-toolchain) specify the single module and version. The standalone source is marked `compiled_verified`. The [static grammar receipt](SYNTAX.txt) is separate from any elaboration or kernel check. No Lean or Lake process was used.

* `Adjoint` develops finite matrix sums, cyclic trace, sections, the kernel and image calculation, both composites, mixed separation, radical witnesses, conjugation and rank 2,3,4 specializations.
* `Symmetric.General` gives the Pascal and factorial proof of (1) for the raw norm, the two coefficient counts, all-degree entrywise equivariance and concrete diagonal lists through degree 6. `Cube` and `Quartic` give the polynomial matrices, both compositions, determinant, transpose duality and comparison over `Lean.Grind.CommRing`.
* `Tensor` gives arbitrary rectangular factor sizes for the ordered tensor action, composition, flip and trace factorization. `Six` proves ternary comparison and composition, exterior composition, Plücker and Pfaffian laws, the polar dual basis and the symplectic line multiplier. `Order` proves closure, recovery and trace identities for matching endomorphisms. `Precision` and `Shear` give integer divisibility, a collision, and the finite shear and reading identities.
* General determinants, Smith sorting, full-order calculations, finite flag inequalities, and existence arguments in this report have mathematical proofs or the indicated finite certificates. In particular no analytic flag formalization, full-order saturation proof in Lean, or all-degree Lean determinant proof is claimed.

[verify_higher_rank_shtuka.py](verify_higher_rank_shtuka.py) uses standard-library integer and rational arithmetic. Its representation oracle enumerates words independently of the Lean polynomial formulas. It treats the 41 cubic and quartic entries and their diagonals as data for comparison, never as code for computing the oracle answers. Sparse integer polynomial arithmetic uses disjoint six-bit exponent slots with total degree checked below 64. Composition tests use independent indeterminates. The determinant routine uses a signed subset recurrence. Ordinary Smith elimination, gcds of minors, modular pivot elimination, integral span closure and rational substitution have separate roles.

The [JSON certificate](certificates.json) contains 45 Smith profiles with 720 local level checks, and 24 order profiles. Every normal run recomputes the certificate and checks its bytes, compares the two printed power tables, verifies 15 bad-prime witnesses, 408 adjoint mixed differences, four border flattenings, 77,171 phantom input pairs, 75 tensor contractions and ten negative controls. The finite flag-related checks concern algebraic identities, chart counts and bounds. They do not simulate ultrafilters, Galois groups, heights or Gaussian systems. The [R4 receipt](R4.txt) records the three exact invocations, exit codes and byte comparisons. [SHA256SUMS](SHA256SUMS) covers the deliverables except itself.

