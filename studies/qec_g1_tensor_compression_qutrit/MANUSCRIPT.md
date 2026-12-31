# Direct tensor compression of G1 for qubits and qutrits

The G1 moment matrix of a quantum code yields small positive semidefinite matrices by contraction against explicit tensor vectors. This note proves the block inequalities directly and extends the relaxation to qutrits, where odd overlap can have a nonzero orbit mean.

Anglès Munné, Nemec and Huber established the binary G1 condition in Theorem 22 of *SDP bounds on quantum codes*. The three binary exclusions in Section 5 are prior results.

## 1. The moment matrix

Let $n\ge 1$, $q\in\{2,3\}$, $D=q^n$ and $V=(\mathbb F_q^2)^n$. Write $0$ for the all-zero word and $|a|$ for the number of nonzero letters of $a\in V$. Let $P$ be an orthogonal projector of rank $1\le K\le D$ and put $\rho=P/K$. In particular, $\operatorname{Tr}\rho=1$ and $\rho^2=\rho/K$.

Use the Weyl operator basis convention described below (see Schwinger, 1960, for unitary operator bases). For qubits use the tensor products of $I,X,Z,Y$ with labels $(0,0),(1,0),(0,1),(1,1)$, respectively. For qutrits let $X|j\rangle=|j+1\rangle$, $Z|j\rangle=\omega^j|j\rangle$ and $\omega=\exp(2\pi i/3)$, with basis indices in $\mathbb F_3$. Set
$$
 W_{(x,z)}=\omega^{xz/2}X^xZ^z,\qquad
 [(x,z),(y,w)]=zy-xw.
$$

Here $1/2$ in an exponent is the inverse of $2$ in $\mathbb F_3$. The identity $Z^z X^y=\omega^{zy}X^yZ^z$ gives $W_aW_b=\omega^{[a,b]/2}W_{a+b}$. For words take tensor products and sum the local alternating forms. The formula with $b=-a$ gives $W_{-a}=W_a^\dagger$. The same adjoint relation holds for the binary labels since the Pauli matrices are Hermitian and $-a=a$.

In both cases $W_0=I$, $W_a$ is unitary and $\operatorname{Tr}(W_a^\dagger W_b)=D\,\delta_{a,b}$. Distinct binary labels give a traceless Pauli product up to phase. For qutrits a nonzero shift gives zero on the diagonal and a nontrivial clock sums to zero in the trace. Multiplying the local traces establishes orthogonality for words. These $D^2$ operators form a basis of the $D$ by $D$ matrices.

Define
$$
 f(a)=\operatorname{Tr}(\rho W_a),\qquad T_a=f(-a)W_a,\qquad
 G_{a,b}=\operatorname{Re}\operatorname{Tr}(\rho T_a^\dagger T_b).
$$

Hermiticity gives $f(-a)=\overline{f(a)}$ and $f(0)=1$. The matrix $G$ is real symmetric because interchanging $a,b$ conjugates the trace. For real coefficients $v_a$, set $T=\sum_a v_a T_a$. Then $v^\mathsf T Gv=\operatorname{Tr}(\rho T^\dagger T)\ge0$. This proves positive semidefiniteness.

The norm of $T_a$ in this trace form gives $G_{a,a}=|f(a)|^2$. Since $T_0=I$, the entry $G_{a,0}$ also equals $|f(a)|^2$. Orthogonality gives $\sum_b T_b=D\rho$, so
$$
 \sum_b G_{a,b}
 =D\operatorname{Re}\operatorname{Tr}(\rho T_a^\dagger\rho)
 =\frac{D}{K}\operatorname{Re}\operatorname{Tr}(\rho T_a^\dagger)
 =\frac{D}{K}|f(a)|^2.
$$

The middle equality uses trace cyclicity and $\rho^2=\rho/K$. Define $A_i=\sum_{|a|=i}|f(a)|^2$. These are the $A$ enumerators of Shor and Laflamme (1997) and Rains (1998), with $A_0=1$. Orthogonal expansion also gives $\sum_i A_i=D\operatorname{Tr}(\rho^2)=D/K$.

## 2. Averaging and cyclic symmetry

Average $G$ by simultaneous permutation of its row and column labels. The group permutes sites and independently permutes the nonzero letters at each site, fixing the zero letter. Each term in the average is a conjugate by a real permutation matrix, so the average $\bar G$ is positive semidefinite.

The permutations fix the zero word and preserve weight, so the diagonal and zero column still agree, the row-sum identity still holds and the weight sums are still $A_i$.

For a pair $(a,b)$ write $(i,j,t,p)$ for the weights of $a,b$, the number of sites occupied by both, and the number of sites where the two letters agree and are nonzero. At each site the pair has one of the following types.

| Type | Number of sites |
| --- | --- |
| Both zero | $n-i-j+t$ |
| Left only | $i-t$ |
| Right only | $j-t$ |
| Equal nonzero letters | $p$ |
| Distinct nonzero letters | $t-p$ |

The group acts transitively on the local choices of each type. Site permutations move between any two configurations with the same type counts. Thus $(i,j,t,p)$ indexes an orbit, and $\bar G$ has a single entry $g_{i,j,t,p}$ on that orbit.

Put $w=|a-b|=i+j-t-p$ and $s=t-p$. The three weights and $s$ determine $t$ and $p$ through $t+p=i+j-w$ and $t-p=s$.

The exchange $(a,b)\mapsto(b,a)$ swaps the first two weights and preserves the real entry. The map $C(a,b)=(-b,a-b)$ sends the ordered weights $(i,j,w)$ to $(j,w,i)$ and satisfies $C^3=1$.

At each site the triple of letters $(0,a,b)$ goes to $(0,-b,a-b)$ by translating the original triple by $-b$ and reordering. In particular, $s$ counts sites with three distinct letters and is preserved. The inverse $C^2$ proves the map between the two orbit sets is bijective.

For qubits $G_{a,b}$ is the real part of $f(a)f(b)f(a+b)$ times the Pauli phase of $W_aW_b$ relative to $W_{a+b}$. All three $f$ values are real. At a site with distinct nonzero letters the product phase is $\pm i$, and at every other site it is $1$. Thus $G_{a,b}=0$ for odd $s$.

For even $s$, $W_a$ and $W_b$ commute because there are an even number of local anticommutations. The operator $W_{a+b}$ is a scalar multiple of their product and commutes with each. The real phase is $D^{-1}\operatorname{Tr}(W_aW_bW_{a+b})$. Under $C$ the three Pauli factors cycle, so the phase and the product of their moments are preserved by trace cyclicity and commutativity of scalar multiplication.

For qutrits the product law gives
$$
 G_{a,b}=\operatorname{Re}\bigl(f(a) f(-b) f(b-a)\,\omega^{-[a,b]/2}\bigr).
$$

The three moment factors cycle under $C$. Bilinearity and alternation give $[-b,a-b]=-[b,a]+[b,b]=[a,b]$. Thus the phase and the real entry are preserved for every pair, including pairs with odd $s$.

The bijections carry these entry identities to orbit averages. Exchange and cycle generate all permutations of the three weights, so an orbit value depends only on their sorted triple and on $s$. The binary parity constraint also passes to the average. The qutrit check enumerates all $9^2=81$ local pairs, including the cases where one letter is zero or the two letters are equal.

### Odd overlap for a qutrit

Take $n=K=1$, $\rho=|0\rangle\langle0|$, $a=(0,1)$ and $b=(0,2)$. For this state $f(x,z)=1$ if $x=0$ and $0$ otherwise, as seen from the shift and clock action on $|0\rangle$. The three moment factors are all $1$, and $[a,b]=0$. Hence $G_{a,b}=1$ at $(i,j,t,p)=(1,1,1,0)$.

There are $8\cdot7=56$ ordered pairs of distinct nonzero letters in this orbit. A nonzero moment product requires both letters to have zero shift. Only the displayed pair and its exchange qualify, each with entry $1$. The orbit mean is $2/56=1/28$. An odd-overlap zero constraint would exclude this physical moment matrix even after averaging.

## 3. Tensor compression

Schrijver (2005) developed the block structure of the binary Hamming scheme. Gijswijt, Schrijver and Tanaka (2006) extended it to larger alphabets. The tensor vectors below give the needed block inequalities directly, without invoking the complete block diagonalisation of either paper.

Put $\ell=q^2-1$ and let $e_0,e_1,\ldots,e_\ell$ be the standard orthonormal basis indexed by letters. Set $u=\ell^{-1}\sum_{r=1}^\ell e_r$.

Mark a local ordered pair by $\xi$ for occupied left, $\eta$ for occupied right, $\zeta$ for jointly occupied and $\epsilon$ for equal nonzero. The marker matrix $\mathcal M$ has entries $1,\xi,\eta,\xi\eta\zeta\epsilon,\xi\eta\zeta$ for the five site types in Section 2.

For words, $\mathcal M^{\otimes n}$ has entry $\xi^i\eta^j\zeta^t\epsilon^p$ on the orbit $(i,j,t,p)$. The sum of its entries is
$$
 \bigl[1+\ell(\xi+\eta+\xi\eta\zeta(\epsilon+\ell-1))\bigr]^n.
$$

On one site there is one zero pair, there are $\ell$ choices for either single occupation or equal nonzero letters, and there are $\ell(\ell-1)$ choices for distinct nonzero letters. Therefore each coefficient $N_{i,j,t,p}$ in this polynomial is the number of ordered pairs in the orbit.

Write $H=\zeta(\epsilon+\ell-1)/\ell$. Averaging the local matrix against $u$ on both sides gives $u^\mathsf T\mathcal M u=\xi\eta H$. The other contractions are $e_0^\mathsf T\mathcal M e_0=1$, $u^\mathsf T\mathcal M e_0=\xi$ and $e_0^\mathsf T\mathcal M u=\eta$. These identities use the uniform coefficients $1/\ell$ of $u$.

Take $u_\Delta=(e_1-e_2)/\sqrt{2\ell}$. The two equal-letter and two distinct-letter terms give
$$
 u_\Delta^\mathsf T\mathcal M u_\Delta
 =\frac{2\xi\eta\zeta\epsilon-2\xi\eta\zeta}{2\ell}
 =\frac{\xi\eta\zeta(\epsilon-1)}{\ell}.
$$

On two sites take $v=(e_0\otimes u-u\otimes e_0)/\sqrt2$. The two diagonal terms in $v^\mathsf T(\mathcal M\otimes\mathcal M)v$ are each $\xi\eta H$ before the factor $1/2$. Each cross term is $\xi\eta$ and enters with a minus sign. This gives $v^\mathsf T(\mathcal M\otimes\mathcal M)v=\xi\eta(H-1)$.

For integers $0\le \nu\le k$ and $2k\le n+\nu$, reserve $\nu$ contrast sites and $k-\nu$ disjoint pairs, leaving $m=n+\nu-2k$ free sites. Form the tensor polynomial
$$
 F(\tau)=u_\Delta^{\otimes \nu}\otimes v^{\otimes(k-\nu)}
          \otimes(e_0+\tau u)^{\otimes m}
     =\sum_{r=0}^{m} \tau^r V_r.
$$

The vectors $V_r$ have support at word weight $k+r$ because a contrast site and a pair each contribute one occupied site.

With free-site symbols $\tau,\sigma$ on the two sides, the free contraction is $1+\tau\xi+\sigma\eta+\tau\sigma\xi\eta H$. The coefficient of $\tau^{r_L}\sigma^{r_R}$ in $F(\tau)^\mathsf T\mathcal M^{\otimes n}F(\sigma)$ has marker degrees $\xi^{k+r_L}\eta^{k+r_R}$. Setting $\tau=\sigma=1$ preserves the separation by those degrees.

The contraction at $\tau=\sigma=1$ is
$$
 [\xi\eta\zeta(\epsilon-1)/\ell]^\nu
 [\xi\eta(H-1)]^{k-\nu}
 [1+\xi+\eta+\xi\eta H]^{n+\nu-2k}.
$$

In each monomial replace $\xi^i\eta^j\zeta^t\epsilon^p$ by the entry $g_{i,j,t,p}$, keeping its scalar coefficient. Place the resulting term in row $i-k$, column $j-k$ of an $(m+1)$ by $(m+1)$ matrix $L_{\nu,k}(g)$. The replacement sends each entry of $\mathcal M^{\otimes n}$ to its entry in $\bar G$, so
$$
 L_{\nu,k}(g)_{r_L,r_R}=V_{r_L}^\mathsf T\bar G V_{r_R}.
$$

For every real vector $\boldsymbol\beta=(\beta_r)_{r=0}^m$, its quadratic form under $L_{\nu,k}(g)$ equals that of $\bar G$ at $\sum_r\beta_r V_r$. It is therefore nonnegative for every allowed block.

## 4. The necessary condition

### Theorem (G1 necessity)

For every $n\ge 1$, $q\in\{2,3\}$ and rank-$K$ code projector $P$ as in Section 1, the averaged real Gram matrix has orbit entries $g_{i,j,t,p}$ with the sorted-triple symmetry of Section 2 and $g_{0,0,0,0}=1$. For $q=2$ the entries vanish on odd $t-p$. With $m_i=\binom ni\ell^i$, the entries satisfy
$$
 A_i=m_i g_{0,i,0,0}=m_i g_{i,i,i,i},\qquad
 \sum_{j,t,p}N_{i,j,t,p}g_{i,j,t,p}=\frac{D}{K}A_i.
$$

Every block $L_{\nu,k}(g)$ defined in Section 3 is positive semidefinite for $0\le \nu\le k$ and $2k\le n+\nu$.

**Proof.** Sections 1 and 2 give the averaged matrix, its normalisation, symmetry and binary parity. The first identity uses the zero column and diagonal. The second sums the row-sum identity over all rows of weight $i$. Section 3 proves the block inequality by contracting the averaged matrix against the tensor vectors.

These necessary conditions define the G1 relaxation and can be used alongside independently justified enumerator constraints. Arbitrary permutations of nonzero letters can change the Weyl group law, so constraints that depend on that law require a separate proof.

## 5. The three binary dual identities

The three exact duals and their linear programming witnesses come from Arifuddin (2026), *Exact nonexistence certificates for higher-distance binary and qutrit quantum codes*. The source files for $(7,1,4)$, $(8,9,3)$ and $(10,5,4)$, respectively, are `B_q2_n7_K1_d4_sdp.json.gz`, `A_q2_n8_K9_d3_sdp.json.gz` and `B_q2_n10_K5_d4_sdp.json.gz` in the pinned study's `certificates/` directory.

A binary code detects the Pauli error $W_b$ if $PW_bP=\mu_b P$ for some scalar $\mu_b$. Its distance is the largest $d\in\{1,\ldots,n+1\}$ for which this holds whenever $1\le |b|<d$. At rank one the bounds use the pure distance convention described below.

The binary MacWilliams transform is due to Shor and Laflamme (1997). In the normalisation used here,
$$
 B_j=\frac{1}{K}\sum_{|b|=j}\operatorname{Tr}(P W_b P W_b),\quad
 \mathcal K_j(i)=[\lambda^j](1-\lambda)^i(1+3\lambda)^{n-i}.
$$

Conjugation by $W_b$ changes a Pauli coefficient by the sign of its commutator. Summing signs over a local nonzero choice of $b$ gives $3$ on a zero letter of $a$ and $-1$ on a nonzero letter of $a$. Expanding $P$ in the orthogonal Pauli basis therefore gives $B_j=(K/2^n)\sum_i\mathcal K_j(i)A_i$.

On the code space, $\operatorname{Tr}((PW_bP)^2)\ge |\operatorname{Tr}(PW_bP)|^2/K$ by Cauchy-Schwarz. This gives $B_j\ge A_j$. For $j<d$ error detection makes $PW_bP$ a scalar multiple of $P$, giving equality.

When $K=1$ equality holds for every $j$. For a rank-one code of pure distance at least $d$, we additionally require $A_i=0$ for $1\le i<d$, which is equivalent to maximally mixed marginals on fewer than $d$ sites by Pauli expansion.

For Rains's binary shadow inequality (1999), use $S_j(i)=[\lambda^j](-1+\lambda)^i(1+3\lambda)^{n-i}$ and set $\widetilde P=Y^{\otimes n}\overline P Y^{\otimes n}$ with conjugation in the computational basis. This maps each Pauli coefficient of $P$ to itself times $(-1)^i$ in weight $i$. The matrix $\widetilde P$ is positive semidefinite. Each overlap $\operatorname{Tr}(P W_b\widetilde P W_b)$ is nonnegative.

Summing these overlaps in weight $j$ gives $(K^2/2^n)\sum_i S_j(i)A_i$. Indeed the factor $(-1)^i$ changes $(1-\lambda)^i$ into $(-1+\lambda)^i$ in the preceding transform. This proves the shadow inequality in the normalisation used by the data.

Each binary dual adds four kinds of terms.

- The rows $A_i\ge0$ and $\sum_i S_j(i)A_i\ge0$ with nonnegative multipliers.

- The rows $2^n(B_j-A_j)$ with unrestricted multipliers on equalities and nonnegative multipliers on inequalities. The applicable rank-one vanishing rows have unrestricted multipliers.

- The row-sum equalities in Section 4 with unrestricted multipliers, with the right side moved to the left.

- The matrix pairings $\operatorname{Tr}(Y_{\nu,k} L_{\nu,k}(g))$ with $Y_{\nu,k}\succeq0$. For real symmetric matrices this trace is the sum of the products of corresponding entries. It is nonnegative because it equals the trace of $Y_{\nu,k}^{1/2} L_{\nu,k}(g)Y_{\nu,k}^{1/2}$.

Substitute $A_i=m_i g_{0,i,0,0}$, use the symmetry of $g$ and discard terms on binary odd orbits.

The exact residual in each case has zero coefficient on every free variable except $g_{0,0,0,0}$. Its coefficient $\kappa$ on this variable is strictly negative. Feasibility would then give $0\le \kappa g_{0,0,0,0}=\kappa<0$.

The verifiers also check the three supplied $A$ vectors against all the linear enumerator rows with $A_0=1$. These vectors demonstrate linear programming feasibility for those rows.

| Binary parameters $(n,K,d)$ | Checked dual blocks | Published result reproduced |
| --- | ---: | --- |
| $(7,1,4)$ | 20 | No pure seven-qubit state with all three-body marginals maximally mixed (Huber, Gühne and Siewert, 2017) |
| $(8,9,3)$ | 25 | Dimension at most $8$ for $n=8,d=3$ (Anglès Munné, Nemec and Huber, Observation 25, and Anglès Munné and Huber, Table 4.1) |
| $(10,5,4)$ | 36 | Dimension at most $4$ for $n=10,d=4$ (Anglès Munné, Nemec and Huber, Observation 25, and Anglès Munné and Huber, Table 4.1) |

The last two bounds use that a subspace of an error-detecting code inherits the detection equations by compressing $PW_bP$.

The first row is an exclusion of pure states at rank one. Its purity equations are separate from the inherited detection equations.

## 6. Exact verification

The primary verifier expands sparse polynomials and compares every coefficient with a contraction of the explicit orbit matrices for $q=2$ at $n=1,2,3$ and $q=3$ at $n=1,2$. For each length it uses rank-one and rank-two projectors onto the first computational basis vectors.

It also averages the raw moment matrix by acting on each label pair with adjacent swaps of sites and of nonzero letters. Contracting that independent average against the tensor vectors checks the full sample blocks.

The second implementation constructs shift and clock matrices over the exact Gaussian or Eisenstein rational algebra. It counts orbit types and contraction coefficients by multinomial allocations of sites. The two programs share data and a result format. Each implements its own calculation and imports only Python's standard library.

Both engines also use non-diagonal projectors. The qubit projector has Bloch vector $(2/3,2/3,1/3)$ and is used on one site and in a product on two sites. The qutrit projectors are onto $(|0\rangle+|1\rangle)/\sqrt 2$ and the entangled state $(|00\rangle+|11\rangle+\omega|01\rangle)/\sqrt 3$. Their projector entries lie in the rationals with $\omega$ adjoined.

The tests use a two-site entry of $-16/729$ for the qubit product and $-1/54$ for the entangled qutrit projector. Both entries use a nontrivial local phase at each site. A second qubit entry checks odd-overlap vanishing with nonzero moment factors. The paired source tests require a failed mathematical check in each engine and compare its changed exact output with the other engine's live result.

For matrix positivity, the primary uses rational Schur elimination. For a positive pivot, completing the square reduces the test to the Schur complement. A negative pivot refutes positivity, and a zero pivot is allowed only if the rest of its row vanishes, by the determinants of the $2$ by $2$ principal submatrices.

The oracle clears denominators with a positive factor and applies fraction-free elimination. At a positive pivot it forms the integer update $pA_{ij}-A_{i0}A_{0j}$ divided by the preceding nonzero pivot. This is a positively scaled Schur complement. Division is checked exactly, and skipping a zero row leaves the preceding nonzero pivot in place.

The result file records the sample blocks, the phase witnesses and hashes of the ordered exact coefficient lists. Both programs reproduce its canonical bytes, including the full orbit and block coefficient hashes at the three binary dual lengths. Section 4 states the theorem for arbitrary length.

## References

- Peter W. Shor and Raymond Laflamme. *Quantum Analog of the MacWilliams Identities for Classical Coding Theory*. Physical Review Letters 78, 1600 (1997). [Article](https://doi.org/10.1103/PhysRevLett.78.1600)

- Eric M. Rains. *Quantum weight enumerators*. IEEE Transactions on Information Theory 44, 1388 (1998). [Preprint](https://arxiv.org/abs/quant-ph/9612015)

- Eric M. Rains. *Quantum shadow enumerators*. IEEE Transactions on Information Theory 45, 2361 (1999). [Preprint](https://arxiv.org/abs/quant-ph/9611001)

- Julian Schwinger. *Unitary Operator Bases*. Proceedings of the National Academy of Sciences 46, 570 (1960). [Article](https://doi.org/10.1073/pnas.46.4.570)

- Alexander Schrijver. *New code upper bounds from the Terwilliger algebra and semidefinite programming*. IEEE Transactions on Information Theory 51, 2859-2866 (2005). [Article](https://ir.cwi.nl/pub/14098)

- Dion Gijswijt, Alexander Schrijver and Hajime Tanaka. *New upper bounds for nonbinary codes based on the Terwilliger algebra and semidefinite programming*. Journal of Combinatorial Theory, Series A 113, 1719-1731 (2006). [Article](https://ir.cwi.nl/pub/13374)

- Gerard Anglès Munné, Andrew Nemec and Felix Huber. *SDP bounds on quantum codes*. arXiv:2408.10323v2 (2025). [Preprint](https://arxiv.org/abs/2408.10323v2)

- Felix Huber, Otfried Gühne and Jens Siewert. *Absolutely maximally entangled states of seven qubits do not exist*. Physical Review Letters 118, 200502 (2017). [Preprint](https://arxiv.org/abs/1608.06228)

- Gerard Anglès Munné and Felix Huber. *SDP bounds on quantum codes: rational certificates*. arXiv:2603.19901v1 (2026). [Preprint](https://arxiv.org/abs/2603.19901v1)

- Shahid Arifuddin. *Exact nonexistence certificates for higher-distance binary and qutrit quantum codes* (30 December 2026). [Study at commit `55cb41b855d23af0c30338d5c253f6edb6235f03`](https://github.com/Foundation-0/math0/tree/55cb41b855d23af0c30338d5c253f6edb6235f03/studies/qec-higher-distance-exact-sdp)
