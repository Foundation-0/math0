# What a six-site spectrum tells us about transversal gates

A real symmetric conference matrix of order six has the same squared spectrum on every balanced cut. Its complementary minors have determinant $\pm4$. Those integers survive reduction in every odd characteristic, which lets one construct six-coordinate maximum distance separable (MDS) codes.

**The same sign matrix produces both conductor dimensions.** With the shift specified in §5 it gives a projective logical group of order 3000 over $\mathbb F_5$, 7776 over $\mathbb F_9$ and 1210 over $\mathbb F_{11}$. The middle example detects a symmetry missed by a field-linear test.

The arithmetic question has its own invariant. Through height 1000 there are 105006 unordered pairs of distinct primitive sums with the same radical. Section 6 constructs a family that gives a lower bound of order $\sqrt X\log X$ through height $X$. It gives no pointwise bound on the height of a sum in terms of its radical.

The [four tests for each inference](RECURSIVE_WHY_PEEL_TAVISRUDD_SYNTHESIS.md), [exact verifier](verify_tavisrudd_synthesis.py), [Lean source](TransversalConferenceDichotomy.lean), [independent audit](TAVISRUDD_SYNTHESIS_ADVERSARIAL_AUDIT.md) and [replay receipt](TAVISRUDD_SYNTHESIS_RECEIPT.md) distinguish finite calculations, general proofs and imported estimates.

- Tavis Rudd's [transversal group paper](https://github.com/tavisrudd/mds-css-transversal-groups/blob/3446fbbadf7c97efe811b26fe273e59356a19a56/sections/01-introduction.tex#L22-L110)

- [Conference paper](https://github.com/tavisrudd/conference-cut-spectra/blob/1ce7f8f0454520cfb6387acfadbf6d0cfd5ceb0d/conference_cut_spectra.tex#L402-L483)

- [Equal radicals chapter](https://github.com/tavisrudd/init-working-notes/blob/af2c7e28b2e537a57cabceb6047bb7bf2ec69709/assembled/arithmetic-geometry-and-representation-theory/equal-radicals-of-primitive-triples.tex#L14-L62)

No priority claim is made for the deductions below.

## 1. The field-linear dichotomy

Write $F=\mathbb F_q$, $q=p^e$. An $[n,k,n-k+1]_q$ MDS code has every $k$ generator columns independent. For two such codes $E,D$, $0<k<n$, define

$$
\operatorname{Cond}(E,D)=\{s\in F^n:s\star E\subseteq D\}
=(E\star D^\perp)^\perp .
$$

Here $\star$ multiplies coordinates, products of spaces denote linear spans and duals use the ordinary dot product. The identity follows by testing against every word of $D^\perp$.

**Proof by systematic coordinates.** Use the same first $k$ positions to present the two codes as $[I\mid A]$ and $[I\mid B]$. Every entry of each right block is nonzero by a single column replacement. Writing a multiplier as $(x,y)$, inclusion holds precisely when

$$
A_{ij}y_j=x_iB_{ij}\qquad\text{for all }i,j.
$$

Any zero propagates to the whole vector. A nonzero solution is invertible, gives equality of codes after scaling and is determined by $x_1$. More explicitly, independently rescale each block by rows and columns to

$$
N(A)_{ij}=\frac{A_{ij}A_{11}}{A_{i1}A_{1j}} .
$$

This is the unique representative with first row and column all ones, since these entries determine all row and column factors up to a cancelling scalar. The operations are realised by coordinate scalings followed by restoring the left identity block. Rescaling source and target simply multiplies the multiplier space by their coordinatewise ratio.

On the two normalised blocks the border equations force all $x_i,y_j$ equal to a common $t$. The remaining equations are $t=0$ or $N(A)=N(B)$. This proves the zero or line dichotomy and gives a complete **fixed-coordinate diagonal equivalence** test.

Take $n=2m$, $k=m$ and $E=C$. The dual has the same MDS parameters, since a dual word of weight at most $m$ would be a dependence of at most $m$ columns. Put

$$
d=\dim_F\operatorname{Cond}(C,C^\perp)=2m-\dim_F(C\star C)\in\{0,1\}.
$$

The equal-phase Calderbank-Shor-Steane (CSS) state is the normalised sum over $C$. Its Pauli labels are $L=C_X\oplus C^\perp_Z$. The four blocks of any sitewise linear endomorphism preserving $L$ are the four conductors between the two codes. Both self-conductors are constant scalars. If $d=0$, both cross-conductors vanish because an invertible reverse multiplier would give a forward one.

If $d=1$, write $C^\perp=w\star C$. The reverse line is spanned by $w^{-1}$.

| $d$ | Local matrix at site $i$, parameters common to all sites | Algebra | Determinant-one image |
|---|---|---|---|
| 0 | $\operatorname{diag}(a,h)$ | $F\times F$ | $T=\{\operatorname{diag}(a,a^{-1}):a\ne0\}$ |
| 1 | $\left(\begin{smallmatrix}a&b/w_i\\c w_i&h\end{smallmatrix}\right)$ | $M_2(F)$ | conjugate of $\mathrm{SL}_2(q)$ |

The second row is simultaneous transport by $\operatorname{diag}(1,w_i)$ at each site. Projection to any one site is faithful. The determinant must be one because the alternating form on two coordinates scales by the determinant, and the trace pairing is nondegenerate.

There are $q-1$ torus elements and $q(q^2-1)$ special linear elements, with $q^2-1$ choices of nonzero first column and $q$ second columns of prescribed determinant.

## 2. From stabilisers to the exact group

We keep all parties in place, allow different factors and quotient unitaries by global phase. Fix one input site and $m\ge2$. The distinction between ordinary and additive conductors matters in [Rudd's prime-power statement](https://github.com/tavisrudd/mds-css-transversal-groups/blob/3446fbbadf7c97efe811b26fe273e59356a19a56/sections/03-diagonal-isoduality.tex#L329-L617).

### Why every factor is Clifford

Every projection of $C$ to $m$ coordinates is bijective. Across any balanced cut the state is therefore a normalised permutation matrix of amplitudes, hence absolutely maximally entangled (AME). The reference site gives an isometry encoding one site into $2m-1$. Any $m-1$ outputs together with the reference are maximally mixed, so those erasures reveal no logical information and are correctable.

A weight $m+1$ stabiliser involving the reference exists by shortening $C$ to an $(m+1)$-set through that site. Its output part implements a nonidentity Pauli of weight $m$. Thus the encoding has parameters $[[2m-1,1,m]]_q$.

A direct rigidity argument for any pure stabiliser AME state on $2m$ such sites. On an $(m+1)$-set $S$ the reduction is $q^{-|S|}$ times the sum of the stabilisers supported there, by the stabiliser projector formula and tracelessness of nonidentity Paulis. Orthogonality makes its purity the number of these stabilisers divided by $q^{m+1}$. Complementary purity is $q^{-(m-1)}$, so there are exactly $q^2$ terms.

No nonidentity stabiliser has support at most $m$. At each site of $S$ the labels of the terms are therefore distinct, since a coincident pair would cancel there upon division. They run through the full local Pauli basis.

Flatten this operator tensor with two sites on one side. The remaining $m-1\ge1$ sites give independent tensor factors indexed by the terms. Thus the image under contraction on those sites is the span of paired basis vectors $P_i\otimes Q_i$ on the first two. In these bases the coefficient matrix is diagonal, so the only nonzero simple tensors in this span lie on individual paired lines.

Product conjugation preserves this property and carries the span to the corresponding span for the target state. It must permute the paired lines and hence the local Pauli lines. Every site can be chosen, proving factorwise Clifford rigidity.

This supplies the step cited as [imported rigidity](https://github.com/tavisrudd/mds-css-transversal-groups/blob/3446fbbadf7c97efe811b26fe273e59356a19a56/sections/01-introduction.tex#L171-L192).

### Lifting the labels

On a single site use $X(a)|x\rangle=|x+a\rangle$ and $Z(b)|x\rangle=\zeta_p^{\operatorname{Tr}(bx)}|x\rangle$. Their commutator determines, up to sign, the alternating pairing $\operatorname{Tr}(xz'-x'z)$. A Clifford induces an additive symplectic map. Conversely, take a symplectic basis of the prime-field label space. Lift its images to Paulis, adjusting phases to give order $p$.

These generators obey the same commutation and power relations. Their ordered monomials form a basis of the full matrix algebra, so the assignment is a star automorphism. It is implemented by a unitary, as one sees by taking a unit vector in the image of the first diagonal matrix unit and applying the images of the first-column units. A lift of the identity acts by a character on Pauli labels.

Nondegeneracy realises that character by a Pauli, leaving only a scalar.

A product of local lifts preserving $L$ can change the stabiliser eigenvalues by a character of $L$. Extend its inverse to the full label space by extending a prime-field basis, then correct by a product Pauli using the same pairing. All input Paulis occur because $L$ projects onto both labels at every site.

For an encoding $V$, the identity $(U\otimes W)\sum_x |x\rangle V|x\rangle=\sum_x |x\rangle V|x\rangle$ means $WV=V\overline U$. The logical image is consequently conjugated by $R(x,z)=(x,-z)$ on the reference site.

**Conclusion.** The logical group is the full projective Clifford preimage of $R G_j R$, where $G_j$ is the additive label image on site $j$. Its order is $q^2|G_j|$. In odd characteristic the Weyl basis $\zeta_p^{\operatorname{Tr}(xz)/2}X(x)Z(z)$ has multiplication phases determined by the alternating pairing alone. Permuting it by symplectic maps gives a section in the projective group.

In particular over odd primes the exact groups for $d=1,0$ respectively are

$$
F^2\rtimes\mathrm{SL}_2(q),\qquad F^2\rtimes T
$$

of orders $q^3(q^2-1)$ and $q^2(q-1)$. This argument concerns projective gates. It does not remove the commutator phase of translations in a unitary representation.

### All additive possibilities for the seven fields

An additive scalar map has a unique expansion $\sum_{j=0}^{e-1}a_j x^{p^j}$. Polynomial uniqueness in degree less than $q$ gives independence and counting gives completeness. Apply a sitewise additive map to $\lambda u$ and pair with any target dual word. This polynomial in $\lambda$ vanishes identically precisely when every coefficient vanishes.

Thus each block is a direct sum of ordinary conductors from Frobenius twists of the source to the target. Each summand projects injectively to any one site, and independence of the powers retains injectivity for the entire block.

Normalise $C$ as in §1, transporting labels by $(x_i,z_i)\mapsto(s_i x_i,s_i^{-1} z_i)$ for the corresponding coordinate scaling. A self-twist contributes exactly when it fixes the normalised matrix. For $m\ge2$ the ratios of two rows in its $m$ columns are distinct nonzero elements by the two-column minors. Therefore $m\le q-1$. In particular $q=2$ supplies no such encoder.

At $m=1$ the conductor is a line over every field, but the Bell encoding admits every projective unitary, so its Clifford subgroup is not a classification of all gates.

All nonprime fields in the requested list have prime extension degree. A nonidentity self-twist would descend the normalised block to $\mathbb F_p$, requiring $m\le p-1$. The only possibility is $q=9,m=2$ with the second row $(1,-1)$ over $\mathbb F_3$. Its dual is diagonally equivalent over $\mathbb F_3$ by the normalised test. Scaling the second label by the inverse dual multiplier makes the two codes equal.

All four common additive blocks are then arbitrary $\mathbb F_3$-linear endomorphisms of $\mathbb F_9$, since the code is defined over $\mathbb F_3$. The local pairings differ only by nonzero prime-field factors. The group is $\mathrm{Sp}_4(3)$ of order $80\cdot27\cdot8\cdot3=51840$, by choosing successive symplectic pairs and their orthogonal complements.

Otherwise the only self-sector is the identity. There is at most one dual twist, since two would yield a self-twist. With none, the image is $T$. With the identity, it is $\mathrm{SL}_2(q)$. For a nonidentity dual twist $C^\perp=w\star\sigma C$, dualising and substituting yields $C=(\sigma w/w)\star\sigma^2 C$. Thus $\sigma^2=1$, possible here only for $q=4,9$. The ratio is constant by the self-conductor result.

Dividing $w$ by its first entry makes every $w_i$ fixed by $\sigma$.

In coordinates $(x_i,\sigma(z_i/w_i))$ the labels belong to $C\oplus C$. All site maps are now a common $F$-matrix. The transported pairing is the trace of $w_i H$ for

$$
H((x,y),(x',y'))=x\sigma(y')-y\sigma(x').
$$

Scaling the first vector arbitrarily shows that preserving the traced pairing is equivalent to preserving $H$. Write $U$ for this isometry group, also denoted $\mathrm{GU}_2(p)$ in the paper. There are $p+1$ isotropic lines by the fixed-field slope test. Each nonzero first column on one allows $p$ isotropic second columns paired to one.

Indeed the paired choices differ by multiples of the first column and isotropy fixes the difference of a scalar and its conjugate, with kernel of size $p$. Hence $|U|=(p+1)(q-1)p$, giving 18 and 96. The field-linear torus still has orders 3 and 8.

### Characteristic two and splitting

For $T$ with $q>2$, take a nonidentity torus element. For $U$ over $\mathbb F_4$, take a nonidentity norm-one scalar in the transported coordinates. Either gives a central label element $h$ with $1-h$ invertible on translations. Fix a lift of $h$. Every label element has a unique lift commuting with it, since changing a lift by a translation changes the commutation defect by $(1-h)$ times that translation up to sign.

The centraliser is a complement.

For $\mathrm{SL}_2(4)$ the verifier supplies a finite splitting certificate. Write $\omega^2=\omega+1$. Lift the two matrices with rows $((1,0),(1,1))$ and $((0,\omega^2),(\omega,1))$ by recording phases $i^{f(u)}$ on the 16 Paulis $X(x)Z(z)$. For the label action $M$ the check on every ordered pair is

$$
f(u)+f(v)+c(Mu,Mv)=c(u,v)+f(u+v)\pmod4,\qquad
c(u,v)=2\operatorname{Tr}(z_u x_v).
$$

These multiplication-preserving, unitary-basis maps are star automorphisms. The first lift is chosen to square to the identity. Closure by the two lifts gives exactly 60 actions and 60 different label permutations, certifying a section.

For $\mathrm{SL}_2(8)$ **the extension does not split**. A section restricted to shears $(x,z)\mapsto(x,z+tx)$ would act on $Z(b)$ by the sign $(-1)^{\operatorname{Tr}(bu_t)}$, with $u_t$ additive in $t$. It sends $X(a)$ to $i^kX(a)Z(ta)$, where squaring the operator forces $k\equiv\operatorname{Tr}(ta^2)\pmod2$. Applying the conjugation twice forces $\operatorname{Tr}(ta^2+tau_t)=0$ for every $a$.

Since $\operatorname{Tr}(ta^2)=\operatorname{Tr}(\sqrt t\,a)$, one gets $u_t=1/\sqrt t$ for $t\ne0$. Squaring would make inversion additive, forcing $x^2+x+1=0$ for all $x\ne0,1$ by adding $1$ to $x$. This is impossible over eight elements. The exact preimage description and order still apply.

## 3. Exhaustive small codes and the QEC boundary

The verifier builds the extension fields using $X^2+X+1$ over $\mathbb F_2$, $X^3+X+1$ over $\mathbb F_2$ and $X^2+1$ over $\mathbb F_3$, respectively. It checks the field tables, enumerates normalised systematic blocks for $m=2,3$ and tests every $m$-column subset. Interior entries exclude 0 and 1 by the border minors. For $m=1$ it checks the single normalised line separately.

Every ordinary block and every Frobenius sector for $m=2,3$ is recomputed by Schur-product kernels and compared with the normalisation test. The isometry orders come from determinant tests, skew-Hermitian pairings and symplectic basis enumeration.

The first two numeric columns below are **formula values** for the projective preimages of the field-linear images. A formula value alone asserts no realisation. The final columns count normalised matrices by their **full additive label image**. Here $S=\mathrm{SL}_2(q)$, $P=\mathrm{Sp}_4(3)$, and $T,U$ have $d=0$ while $S,P$ have $d=1$. For example $2U$ means two matrices with image $U$.

| $q$ | $q^2(q-1)$ | $q^3(q^2-1)$ | $m=2$ | $m=3$ |
|---:|---:|---:|---|---|
| 2 | 4 | 24 | none | none |
| 3 | 18 | 216 | $1S$ | none |
| 4 | 48 | 960 | $2S$ | $2U$ |
| 5 | 100 | 3000 | $3S$ | $6S$ |
| 7 | 294 | 16464 | $5S$ | $80T+60S$ |
| 8 | 448 | 32256 | $6S$ | $270T+120S$ |
| 9 | 648 | 58320 | $6S+1P$ | $660T+12U+210S$ |

The exceptional full projective orders are $16\cdot18=288$, $81\cdot96=7776$ and $81\cdot51840=4199040$. No enumeration over larger $m$ is implicit.

### Equivalence after moving coordinates

Starting from a normalised generator, swap adjacent columns, restore systematic form and normalise. These operations generate the orbit modulo arbitrary coordinate permutations and scalings, since scalings form a normal subgroup of the monomial group. Adding the prime Frobenius gives the semilinear monomial orbit. The verifier checks that each edge preserves the full type.

Every orbit has size at most $(2m)!$ or $e(2m)!$ respectively in this catalogue. Thus for $N$ normalised matrices of one type there are at least $\lceil N/(2m)!\rceil$ monomial orbits and $\lceil N/(e(2m)!)\rceil$ semilinear orbits of that type. The following are actual orbit sizes.

| $q$ | Four coordinates, monomial and semilinear | Six coordinates, monomial | Six coordinates, semilinear |
|---:|---|---|---|
| 2 | none | none | none |
| 3 | 1 | none | none |
| 4 | 2 | 2 | 2 |
| 5 | 3 | 6 | 6 |
| 7 | 2, 3 | 20, 60, 60 | 20, 60, 60 |
| 8 | 6 | 30, 30, 30, 120, 180 | 90, 120, 180 |
| 9 | 1, 6 | 12, 30, 120, 120, 180, 180, 240 | 12, 30, 180, 180, 240, 240 |

Already over $\mathbb F_7$ the five four-coordinate examples all have the same logical group but split into two monomial orbits. **NO_FORCED_LINK** from equal group order to code equivalence. The orbit computation concerns classical codes. It does not decide general local-unitary equivalence of states.

### A separate necessary test from marginal purity

We used the swap inequality from *Exact marginal purity gaps from swap inequalities*, §§2, 5, and reproduce the relevant calculation here. With $F_i$ swapping two copies of site $i$, take the product of $I-F_i$ on a $t$-set and $I+F_i$ elsewhere. The product is positive because the factors commute and are positive. The expectation of a swap on $J$ equals $\operatorname{tr}\rho_J^2$ by contracting the two copies.

Averaging over the $t$-sets therefore gives

$$
\sum_{j=0}^n [x^j](1-x)^t(1+x)^{n-t}\,p_j\ge0,
$$

where $p_j$ is mean purity on $j$ sites. Every nonempty catalogue passes every $t$ at $p_j=q^{-\min(j,n-j)}$, the AME value. As a control, $(n,q,t)=(12,3,12)$ gives $-480/3^6$ there. The positive interior coefficients total $2046$, the endpoints are fixed and all purity excesses are nonnegative by complementary purity and the rank bound.

Some marginal on at most six sites must therefore have excess at least $480/(3^6\cdot2046)=80/248589$. This rules out the corresponding AME state independently of CSS structure. Conversely the swap test only sees $n,q$ on AME states and cannot select a conductor branch.

## 4. Why six is the unique nontrivial order

Let $C$ now denote a real symmetric conference matrix of order $n\ge2$, with zero diagonal, off-diagonal entries $\pm1$ and $C^2=(n-1)I$. Two different rows have $n-2$ nonzero product terms summing to zero, so $n=2k$. For a $k$-set $S$ write $A=C[S,S]$, $B=C[S,S^c]$. The squared singular spectrum under discussion is that of

$$
G_S=BB^{\mathsf T}/(n-1)=I-A^2/(n-1).
$$

### The rational identity at six

For $S=(i,j,l)$ take $v=(C_{jl},C_{il},C_{ij})^{\mathsf T}$. Multiplication gives $A^2=I+vv^{\mathsf T}$, so $BB^{\mathsf T}=4I-vv^{\mathsf T}$. The line of $v$ and its orthogonal plane give eigenvalues 1 and 4 since $v^{\mathsf T}v=3$. In particular

$$
\det(tI-G_S)=(t-1/5)(t-4/5)^2=t^3-\tfrac95t^2+\tfrac{24}{25}t-\tfrac{16}{125},
\qquad \det(B)^2=16 .
$$

The **normalised squared spectrum is $\{1/5,4/5,4/5\}$**. The complementary halves give transposed cut matrices.

Simultaneously switch signs of corresponding rows and columns to make the first row positive off the diagonal. Each remaining vertex has exactly two positive neighbours among the five by orthogonality with the first row. The positive graph is a five-cycle, the only simple 2-regular graph on five vertices. Conversely a five-cycle works.

Two vertices among the five have one agreement and two disagreements on the other three positions, cancelling the contribution from the first column. There are $5!/(5\cdot2)=12$ labelled cycles, a single class up to permutation. Undoing the $2^5$ independent border signs yields 384 labelled matrices.

The verifier filters all $2^{10}$ possible interiors and checks 20 oriented halves on each survivor, including the entire characteristic polynomial.

### Excluding every larger order by an integer average

For a four-set $Q$ let $w(Q)$ be the sum of the three undirected cycle sign products of length four. Their product is one since each edge occurs twice. Hence $w(Q)$ is $-1$ or 3. A closed walk of length four without loops uses two, three or four vertices, giving

$$
\operatorname{tr} A^4=k(k-1)+12\binom{k}{3}+8\sum_{Q\subseteq S,\ |Q|=4} w(Q).
$$

There are two alternating walks per pair, twelve walks per triple and eight starts and orientations per four-cycle. Since $\operatorname{tr}A^2=k(k-1)$, even constancy of $\operatorname{tr}G_S^2$ forces constant four-set sums.

For completeness, if weights on $r$-sets have constant sums on all $k$-sets and $r\le\min(k,n-k)$, the weights are constant over $\mathbb Q$. Induct on $r$ from zero. Subtract the sums on $U\cup\{i\}$ and $U\cup\{j\}$ for every $(k-1)$-set $U$ avoiding $i,j$. The difference weights on $(r-1)$-sets have zero sums on that smaller ground set of size $n-2$. The same inequalities hold after reducing $r,k$ by one.

By induction all differences are equal and hence zero because their sum on a $(k-1)$-set vanishes. Single swaps connect all $r$-sets.

Apply the walk formula to the entire matrix, with $\operatorname{tr}C^4=n(n-1)^2$. For $n\ge4$ the mean weight is

$$
\frac{n(n-1)^2-n(n-1)-12\binom n3}{8\binom n4}=-\frac{3}{n-3}.
$$

At four this is below $-1$, excluding existence. At $n\ge8$ it is strictly between $-1$ and zero. The subset argument with $r=4$ would make this mean an integer. This contradiction excludes even constant second spectral moment. Order two has just one singular value. Thus six is the unique nontrivial order, without an external inclusion-rank or Ramsey theorem.

For a finite negative control, border the quadratic character table $(\chi(i-j))_{i,j\in\mathbb F_9}$ with ones and a zero corner. Direct multiplication verifies the conference identity. Among 252 oriented halves, 72 have $\operatorname{tr}G_S^2=145/81$ and 180 have $59/27$.

## 5. From the complementary determinant to a quantum code

Work in any odd finite field containing $t$ with $t^2=5$. Form $D=C+tI$ and $E=C-tI$ from one order-six sign matrix. Since $DE=0$ and both matrices are symmetric, their row spaces are orthogonal. Every three columns of either contain an invertible complementary minor by §4. Both ranks are at least three, so both are exactly three and their row spaces are dual $[6,3,4]$ MDS codes.

Let $s$ be a multiplier from the row space of $D$ to its dual. Then $D\operatorname{diag}(s)D=0$. Its diagonal entries give

$$
4s_i+\sum_j s_j=0\quad\text{for each }i.
$$

Thus $s$ is constant. If $t=0$, then $D^2=0$ and all constants work, so $d=1$. Otherwise $D^2=2tD\ne0$, hence $d=0$. Equivalently in this second case summing the diagonal equations kills the sum since $10\ne0$. The finite-field calculation uses the **integer** minors, so reduction at 5 never divides by 5.

| Field | Shift | $d$ | Additive label group | Projective order |
|---|---|---:|---|---:|
| $\mathbb F_5$ | 0 | 1 | $\mathrm{SL}_2(5)$ | 3000 |
| $\mathbb F_9$ | either square root of 2 | 0 | $U$ of order 96 | 7776 |
| $\mathbb F_{11}$ | $\pm4$ | 0 | $T$ of order 10 | 1210 |

Over $\mathbb F_9$ one has $t^3=-t$, so Frobenius exchanges $D$ and $E$. This is exactly the nonidentity dual twist in §2. Over $\mathbb F_{11}$ there is no such twist. The computations use all 12 normalised forms and every root, making 60 cases. Switching and permutation transport the construction since the shift commutes with signed permutations.

The rational cut spectrum alone cannot distinguish these three logical groups.

## 6. Equal radicals, exponent arithmetic and the abc boundary

Fix a finite prime set $E$ and let $R_E(n)$ multiply the distinct prime divisors of $|n|$ outside $E$. Rudd counts **ordered** pairs of primitive nonzero signed zero-sum triples of maximum absolute coordinate at most $X$, each modulo overall sign. Permutation-related pairs are excluded. The asserted bounds hold for $X\ge2$ with constants depending on $E$ and $\varepsilon>0$.

The [chapter's limits and bibliography](https://github.com/tavisrudd/init-working-notes/blob/af2c7e28b2e537a57cabceb6047bb7bf2ec69709/assembled/arithmetic-geometry-and-representation-theory/equal-radicals-of-primitive-triples.tex#L736-L778) place the Acta Arithmetica reference with Beukers and Schlickewei. It gives no publication evidence for the chapter.

### Which inequalities determine the exponents?

This is an independent optimisation of the stated counting estimates. The geometric and lattice estimates remain inputs. Here $R$ denotes the common value of $R_E$ on the two products. For larger height in $(H/2,H]$ split at common radical $Y=H^y$, $0\le y\le3$.

The [small radical estimate](https://github.com/tavisrudd/init-working-notes/blob/af2c7e28b2e537a57cabceb6047bb7bf2ec69709/assembled/arithmetic-geometry-and-representation-theory/equal-radicals-of-primitive-triples.tex#L155-L172) uses the lattice argument of [Kane, proof of Proposition 7](https://arxiv.org/abs/1104.2635v2).

The [large radical estimate](https://github.com/tavisrudd/init-working-notes/blob/af2c7e28b2e537a57cabceb6047bb7bf2ec69709/assembled/arithmetic-geometry-and-representation-theory/equal-radicals-of-primitive-triples.tex#L330-L420) recovers five common divisors. Up to subpower factors their combined exponent is

$$
\max\{3/2,\ y-1,\ 10/3-2y/3,\ 4-y\}.
$$

The increasing term and the first declining term cross at $y=13/5$, giving a lower bound $8/5$ on the maximum at any cutoff. The other terms there are $3/2$ and $7/5$, proving attainment.

For the refinement, fixing a product ratio gives a cubic surface.

[Salberger's uniform bound for points off the lines](https://doi.org/10.1017/CBO9781316106877.021) enters with $\rho=12/7$ as specified in the [surface reduction](https://github.com/tavisrudd/init-working-notes/blob/af2c7e28b2e537a57cabceb6047bb7bf2ec69709/assembled/arithmetic-geometry-and-representation-theory/equal-radicals-of-primitive-triples.tex#L431-L490). Set $y=1+\lambda$.

The [remaining boxes](https://github.com/tavisrudd/init-working-notes/blob/af2c7e28b2e537a57cabceb6047bb7bf2ec69709/assembled/arithmetic-geometry-and-representation-theory/equal-radicals-of-primitive-triples.tex#L495-L554) have small-range cost at most $\max(3/2,\lambda)$ and recovery remainder at most $3-\lambda$.

For the [shortest-vector cases](https://github.com/tavisrudd/init-working-notes/blob/af2c7e28b2e537a57cabceb6047bb7bf2ec69709/assembled/arithmetic-geometry-and-representation-theory/equal-radicals-of-primitive-triples.tex#L638-L731), a zero coordinate costs $4-2\lambda+\rho(5-3\lambda)$. Balancing this decreasing expression with $\lambda$ gives

$$
\lambda=\frac{4+5\rho}{3+3\rho}=\frac{88}{57}.
$$

For candidates spanning a line the upper exponent is $\rho-(\rho-1)(2\lambda-14/5)=86/57$. For those spanning a plane it is $3\lambda-4+\rho(4-9\lambda/4)=204/133$. Both are smaller, as are $3/2$ and $3-\lambda$. Summing dyadic ranges and absorbing subpower losses gives the reported exponents with $+\varepsilon$. Their exact difference is

$$
\frac85-\frac{88}{57}=\frac{456-440}{285}=\frac{16}{285}.
$$

This identifies the binding estimate in that argument. It does not establish optimality of either bound.

### Finite boxes with no omitted primes

Choose $1\le a\le b$, $a+b=c\le X$ and $\gcd(a,b)=1$. These are canonical representatives after sign and permutation. Pairwise coprimality makes the key $\operatorname{rad}(a)\operatorname{rad}(b)\operatorname{rad}(c)$. A sieve computes the three factors. For a bucket of size $k$, count $\binom k2$ distinct unordered pairs. To match the theorem give each representative weight $w=6$ except $(1,1,2)$ of weight 3.

The ordered count per bucket is $(\sum w)^2-\sum w^2$. The exceptional bucket is a singleton, since two coprime powers of two with coprime sum also a power of two must both be one. Thus the theorem count is 72 times the unordered count here.

| $X$ | Sums | Keys | Keys used twice or more | Largest bucket | Unordered pairs | Ordered, modulo sign | Constructed below |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 16 | 8 | 3 | 5 | 16 | 1152 | 3 |
| 100 | 1522 | 912 | 259 | 22 | 1921 | 138312 | 17 |
| 1000 | 152096 | 120888 | 14954 | 58 | 105006 | 7560432 | 79 |

For example $1+2=3$ and $1+8=9$ both give radical 6. Independently, the number of canonical sums equals $1+\frac12\sum_{c=3}^X\varphi(c)$ by pairing opposite reduced residues.

### An explicit family with a necessary and sufficient test

Put $N=\lfloor\sqrt X\rfloor$. For coprime $1\le a<b\le N$ compare

$$
(a,b,a+b)\qquad\text{and}\qquad (a^2,b^2-a^2,b^2),
$$

sorting the summands of the second triple if necessary. Both are primitive and $b^2>a+b$. The ratio of their products is $ab(b-a)$. Since $\gcd(b-a,ab)=1$ and $\gcd(b-a,a+b)$ divides 2, equality of radicals requires $b-a$ to be a power of two, including 1. This suffices because an even difference forces both numbers odd and $2\mid a+b$.

The smaller height identifies the first triple, so different choices give different unordered pairs. For $N\ge2$ write $K=\lfloor\log_2(N-1)\rfloor$. Difference one gives $N-1$ choices. Difference $2^j$ with $1\le j\le K$ permits precisely the odd $a\le N-2^j$, giving $\lceil N/2\rceil-2^{j-1}$ choices. Altogether there are

$$
N+K\lceil N/2\rceil-2^K=\Omega(\sqrt X\log X)
$$

such collisions. The lower bound survives any fixed omission set, though the necessity test was for full radicals. The verifier tests both directions on all coprime inputs in each box.

**NO_FORCED_LINK.** A pair count cannot by itself control $c$ for every single primitive sum, especially one whose radical has no other representative in the box. Neither the exponent difference nor these finite counts prove or disprove the abc conjecture. No implication from conference spectra, swap positivity or Clifford symmetry to radical collisions is used.

## 7. Formal scope

[TransversalConferenceDichotomy.lean](TransversalConferenceDichotomy.lean) is supplied as `uncompiled_source` for Lean 4.34.1 with Mathlib. `conductorDichotomy` classifies **all** solutions of the normalised grid equations over a field. `determinantDichotomy` gives the two determinant conditions given the off-diagonal restrictions.

`cutPolynomial` factors the expanded symmetric determinant for arbitrary rational sign entries. `contractionZero` proves the nonsingular scalar elimination step in §5 and `exponentGap` checks the rational subtraction. The reductions to these statements, the stabiliser argument, the all-order proof and the counting estimates are outside the Lean module.
