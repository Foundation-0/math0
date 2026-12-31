# The All-Prime Witt Carry Obstruction for Three-Factor Tensors

## Abstract

For every prime $p$, we construct a cancelling tuple of pure tensors over $\mathbb F_p$ with a nonzero Witt carry class. The Fano plane gives 28 terms in shape $3\times7\times7$ at $p=2$. The odd-prime family has $10p+2$ terms in shape $3\times(2p+2)\times(2p+2)$.

The differential of the ordered sum map has codimension one at each witness. A dual form detects the class with value $1$ at $p=2$ and $-1$ at odd primes. Both global loci fill the ambient space at the witness budget, so a nonzero class for a fixed tuple cannot imply global separation.

Every class vanishes if one factor span has dimension at most two. It also vanishes for every three-factor tuple of length at most seven.

## 1. The carry class of a fixed tuple

Let $V=V_1\otimes V_2\otimes V_3$ over $\mathbb F_p$. A pure term is a triple $(x,y,z)$ representing $x\otimes y\otimes z$. The factors may be zero, and the triple records their values even then. Write $\Phi$ for the ordered sum-of-pure-tensors map at a fixed length and $C$ for an ordered tuple with $\Phi(C)=0$.

Choose bases and integer lifts of the factors of $C$. Their sum of pure products is divisible by $p$. Write $K_C$ for the quotient reduced modulo $p$, and define
$$
T_C=\operatorname{im}(d\Phi_C),\qquad [K_C]=K_C+T_C\in V/T_C.
$$

The image $T_C$ is spanned by replacing each factor in turn by a basis vector while fixing the other two. The secant variety has its own tangent space in the target. In the binary shape the coordinate expansion in §2.2 fills the target at budget 28. The secant variety has tangent dimension 147 everywhere, while $T_C$ at the Fano tuple has dimension 146.

If we change the factor lifts by $p$ times vectors, the sum changes modulo $p^2$ by $p$ times their image under $d\Phi_C$. Thus $K_C$ is a lift-dependent representative and $[K_C]$ is the invariant Witt carry class. The fixed tuple lifts to a cancelling tuple modulo $p^2$ exactly when $-K_C\in T_C$, equivalently when $[K_C]=0$.

A linear functional $\Lambda$ on $V$ annihilating $T_C$ therefore pairs with $[K_C]$ by evaluating $\Lambda(K_C)$ in $\mathbb F_p$. One nonzero pairing proves that the class is nonzero. Conversely, if every functional annihilating $T_C$ gives zero, then $K_C\in T_C$ by finite-dimensional duality.

## 2. The binary Fano witness

Index the second and third factors by the seven nonzero binary triples, called normals $\ell_j$. For each nonzero triple $x$ take the row $(x,a)$ with $a_j=1$ when $\ell_j\cdot x=0$ in $\mathbb F_2$ and $a_j=0$ otherwise. Each point is incident with three normals, the nonzero vectors of its two-dimensional orthogonal plane.

For a row $(x,a)$ in either witness, write $y$ for the support indicator of $a$. Use the principal term $(x,y,a)$ and the filler $(x,e_j,-a+a_je_j)$ for every $j$ in its support. The sum of their last two factors, as matrices, is $\operatorname{diag}(a)$. The binary column sums $\sum_{(x,a)}a_jx$ vanish because each incident triple sums to zero. There are seven rows of four terms each.

Use the diagonal trilinear form
$$
\Lambda(x,y,z)=\sum_j(\ell_j\cdot x)y_jz_j.
$$

In a principal term its first-factor contraction is $\sum_j a_j\ell_j=0$, since the incident normals sum to zero. The first-factor contraction for a filler vanishes by disjoint support in the last two factors. The other two contractions vanish by incidence for every term. These three contractions show that $\Lambda$ annihilates $T_C$.

Use canonical integer lifts in $\{0,1\}$ for every factor, including the entries of $-a+a_je_j$ in each filler. The resulting representative $K_C$ has weight 90. If the filler entries are lifted to $0$ and $-1$ instead, the two representatives differ by an element of $T_C$. The weight belongs to the representative. The class and its pairing in $\mathbb F_2$ are invariant.

Among the supported integer dot products, six equal two for the three normals of weight two and another three equal two for the normal of weight three. All others vanish. Fillers have zero diagonal, so division of the lifted sum by two gives the pairing
$$
\Lambda(K_C)=\sum_{(x,a),j}a_j(\ell_j\cdot x)/2=9\pmod 2.
$$

Exact elimination on all $28(3+7+7)=476$ elementary differential columns gives rank 146. Since $\Lambda\ne 0$ annihilates the image, $T_C=\ker\Lambda$. The nonzero pairing implies $[K_C]\ne 0$.

### 2.1 The two affine fibers

At this fixed tuple $T_C$ and $K_C+T_C$ are the fibers of $\Lambda$ at zero and one. They are disjoint affine hyperplanes and together cover $V$. Direct membership tests on the coordinate vectors give 135 in the first fiber and 12 in the second.

### 2.2 The two global loci

For a budget $\Delta$, let $\mathcal C_\Delta$ be all cancelling tuples of length at most $\Delta$ in the given shape, with the zero-factor convention of §1. Define
$$
U_0(\Delta)=\bigcup_{C\in\mathcal C_\Delta} T_C,\qquad
U_1(\Delta)=\bigcup_{C\in\mathcal C_\Delta}(K_C+T_C).
$$

The second union is independent of the lifts. If all the classes vanish then the two contributions from each tuple agree and so do the unions. The converse fails at the binary and odd-prime witness budgets.

For any shape $3\times m\times m$, form one tuple $C_*$ consisting of the $3m$ terms $(e_i,e_j,0)$ with $0\le i<3$ and $0\le j<m$. Every term is zero and the lift with third factor zero has integer sum zero, hence $K_{C_*}=0$. The third-factor differential columns are $e_i\otimes e_j\otimes e_k$ for all $k$. These form a basis of $V$, giving $T_{C_*}=V$.

Both unions therefore contain $V$ for $\Delta\ge 3m$. The verifiers build this cancelling tuple, check its zero carry representative and count a full basis among its differential columns. At the binary witness budget, $3m=21\le28$. The coordinate basis calculation is the linear form of the expansion $X=\sum_{i,j} e_i\otimes e_j\otimes X_{ij}$ by third-factor slices.

## 3. The odd-prime family

Let $p$ be any odd prime and $m=2p+2$. Index the second and third factors by the normals
$$
v_i=(1,0,-i),\quad d_i=(1,-1,-i),\quad h_t=(0,1,-t)
\quad (0\le i<p,\ t=0,1).
$$

Use the following rows. The expressions in the right column specify the coefficients of $a$. The index $i-1$ wraps in $\{0,\ldots,p-1\}$.

| Point $x$ | Coefficients on the normals |
|---|---|
| $(i,0,1)$ | $v_i-d_i-h_0$ |
| $(i,1,1)$ | $-v_i+d_{i-1}+h_1$ |
| $(0,1,0)$ | $\sum_i v_i$ |
| $(1,1,0)$ | $-\sum_i d_i$ |

Each triple row has zero signed normal sum over $\mathbb F_p$ by substitution. In the last two rows all coordinates of the signed sum are multiples of $p$ or of $\sum_{i=0}^{p-1}i=p(p-1)/2$, which is divisible by $p$. This proves $\sum_j a_j\ell_j=0$ for every row.

In column $v_i$ the signed point sum is $(i,0,1)-(i,1,1)+(0,1,0)=0$. In column $d_i$ it is $-(i,0,1)+(i+1,1,1)-(1,1,0)=0$ over the field, with $i+1$ read cyclically. The $h_0$ and $h_1$ sums are $-\sum_i(i,0,1)$ and $\sum_i(i,1,1)$, both zero by the same divisibility.

Apply the row construction of §2. The off-diagonal contributions cancel within each row, and the diagonal cancels by the column sums. The first two row families have support size three and the last two size $p$, giving length $2p\cdot4+2(p+1)=10p+2$. By incidence and the row sums, the same diagonal form $\Lambda$ annihilates $T_C$.

### 3.1 Signed incidence and carry pairing

Use the displayed signed integer normals and point coordinates. In the first row family all three supported dot products are zero over the integers. In the second, the $v_i$ and $h_1$ dots are zero and the $d_{i-1}$ dot is $i-1-(i-1\bmod p)$. This is zero for $i>0$ and equals $-p$ for $i=0$. Both long rows are orthogonal over the integers to every supported normal.

Lift the principal coefficients $a$ with their displayed signs, the filler coefficients by least nonnegative residues, and the point and support factors as displayed. Every filler still has zero diagonal. The exceptional dot product has coefficient $+1$, so $\Lambda(K_C)=-p/p=-1$ in $\mathbb F_p$. This gives $[K_C]\ne0$ for every odd prime.

### 3.2 Codimension one for every odd prime

Write an arbitrary linear form annihilating $T_C$ as a collection of linear functionals $L_{jk}$ on the first factor, so that its value on a pure tensor is $\sum_{j,k}L_{jk}(x)y_jz_k$. Fix a row $(x,a)$ and $j$ in its support. Varying the third factor in the filler at $j$ gives $L_{jk}(x)=0$ for all $k$.

For each $k$ in the support of the same row, vary the second factor in the principal term and the filler at $k$ to the same $e_j$. Adding the two variations leaves $a_k x\otimes e_j\otimes e_k$. Since $a_k$ is nonzero, this gives $L_{jk}(x)=0$ for all $j$. Thus $L_{jk}$ vanishes on rows incident with $j$ and on rows incident with $k$.

For $v_i$ the points $(i,0,1),(0,1,0)$ span its orthogonal plane. For $d_i$ use $(i,0,1),(1,1,0)$. For $h_t$ use $(0,t,1),(1,t,1)$. Each pair consists of two independent incident points. The normals are pairwise nonproportional, by their first two coordinates and then their last coordinate within each family.

For $j\ne k$ the two planes span the first factor and force $L_{jk}=0$. For $j=k$ write $L_{jj}=c_j\ell_j$, identifying each normal with its dot-product functional. In the principal term of each row, variation of the first factor requires $\sum_j a_jc_j\ell_j=0$.

In a triple row the three normals span a plane and have a one-dimensional space of relations, generated by the displayed relation with all three coefficients nonzero. The two triple families therefore give
$$
c_{v_i}=c_{d_i}=c_{h_0},\qquad
c_{v_i}=c_{d_{i-1}}=c_{h_1}.
$$

All coefficients are equal, and the whole annihilator is spanned by $\Lambda$. This proves $T_C=\ker\Lambda$ and rank $3m^2-1$ for every odd prime. The finite replay checks $p\in\{3,5,7,11,13,17\}$.

### 3.3 Global fullness at the odd-prime budget

Here $3m=6p+6\le10p+2$. The tuple $C_*$ of §2.2 gives $U_0(10p+2)=U_1(10p+2)=V$ at every odd prime. The odd-prime family thus also refutes the global-locus converse.

## 4. Vanishing when one factor span has dimension at most two

**Theorem.** For any prime and length, a cancelling three-factor tuple whose span in some factor has dimension at most two has $[K_C]=0$.

Work inside the three spans. Lifts there give lifts in the ambient spaces by lifting the inclusions. Drop terms with a zero factor, since these lift with that factor zero. Permute the factors so the first span has dimension at most two. The zero-dimensional case is empty after dropping zero terms. In dimension one, add a zero second slice and project back after lifting.

Test against any annihilator $\Lambda$ of $T_C$. In first-factor coordinates write $\Lambda(x,y,z)=y^{\mathsf T}M(x)z$, where $M(a,b)=aM_0+bM_1$ is a rectangular pencil. Variation of $y$ gives $M(x)z=0$ at each term, and variation of $z$ gives $y^{\mathsf T}M(x)=0$. We will lift the pencil and all these right-kernel vectors at once.

### 4.1 A generic slice and two invariant subspaces

Use $R=(\mathbb Z/p^2\mathbb Z)[t]_S$, where $S$ consists of the polynomials whose reduction modulo $p$ is nonzero. The residue field is $k=\mathbb F_p(t)$. Multiplication by $p$ identifies $k$ with the ideal $pR$, using any lift of a residue class. An element with nonzero residue is a unit.

Set $A=M(1,t)$ and $B=M(0,1)$ over $k$. The rank $r$ of $A$ is the generic rank of the pencil, since a nonzero homogeneous minor stays nonzero on dehomogenising at the first coordinate. Each nonzero original parameter $x=(a,b)$ gives
$$
M(x)=(b-at)(B-\lambda A),\qquad \lambda=-a/(b-at).
$$

The denominator is nonzero in $k$. Fix lifts of the parameters in $R^2$, taking proportional lifts for equal projective directions. For each direction prescribe $\widehat\lambda=-\widehat a/(\widehat b-\widehat a t)$. Different directions have distinct residues $\lambda$. The same slice change over $R$ recovers the original lifted slices from any lifts of $A,B$.

By constant invertible row and column operations over $k$, put $A$ in the form with top-left block $I_r$ and all other blocks zero. Write $B$ in the corresponding blocks as $\begin{pmatrix}C&D\\ E&F\end{pmatrix}$. Here $C$ in the block formulas denotes the upper-left matrix of $B$.

The rank of $A+sB$ over $k(s)$ is at most $r$. Its upper-left block $I_r+sC$ is invertible. Eliminating that block gives the zero Schur complement
$$
sF-s^2E(I_r+sC)^{-1}D=0.
$$

Expand the inverse as $\sum_{j\ge0}(-s)^j C^j$ in $k[[s]]$. The coefficient of $s$ gives $F=0$ and all remaining coefficients give $EC^jD=0$ for $j\ge0$. These statements include the empty blocks in rank zero and in full row or column rank.

In the $r$-dimensional space define
$$
W=\sum_{j\ge0}\operatorname{im}(C^jD),\qquad
H=\bigcap_{j\ge0}\ker(EC^j).
$$

Both are $C$-invariant. The identities $EC^{i+j}D=0$ give $W\subseteq H$. Also $\operatorname{im}D\subseteq W$ and $E$ kills $H$. A right-kernel vector $(u,v)$ of $B-\lambda A$ satisfies
$$
(C-\lambda I)u=-Dv,\qquad Eu=0.
$$

Since $C^j u-\lambda^j u\in W$ for all $j\ge0$, by induction using $CW\subseteq W$, we have $EC^j u=0$. Hence $u\in H$, and its image in $H/W$ is in the $\lambda$-eigenspace of the induced endomorphism.

### 4.2 Simultaneous lifting and descent

Take a basis of the $r$-space adapted to $W\subseteq H$, using bases of the relevant eigenspaces in $H/W$ and extending them to a basis of that quotient. Eigenspaces for distinct eigenvalues form a direct sum. This basis change can act on the top row and column spaces by mutually inverse matrices, preserving $A$.

Use the same block dimensions over $R$, with free direct summands $\widehat W\subseteq\widehat H$. Keep the normalized lift of $A$ unchanged. Lift $B$ with $\widehat F=0$, $\operatorname{im}\widehat D\subseteq\widehat W$ and $\widehat E|_{\widehat H}=0$. Preserve the zeros expressing that $\widehat C$ preserves both summands.

In each basis column of a relevant eigenspace on $\widehat H/\widehat W$, prescribe the lifted endomorphism to multiply that basis vector by the chosen $\widehat\lambda$. This agrees with the residue columns and can be done in one lift of $\widehat C$ because the chosen eigenspace bases use disjoint columns.

For any kernel vector $(u,v)$ at $\lambda$, lift $u$ into $\widehat H$ with image in the prescribed eigenspace summand and lift $v$ arbitrarily. Its lower residual is zero. Its upper residual lies in $\widehat W$, since the quotient equation holds there, and reduces to zero. It therefore lies in $p\widehat W$.

There is a correction for every such residual. On $W$, reduction modulo $(C-\lambda I)W$ sends the image of $C^jD$ to that of $\lambda^jD$. Thus
$$
(C-\lambda I)W+\operatorname{im}D=W.
$$

Choose $w\in W$ and $v'$ in the domain of $D$ mapping to the negative residual under the identification $p\widehat W\simeq W$. Adding $p\widehat w$ and $p\widehat v'$ to the two components cancels the upper residual and leaves the lower one zero. Zero-dimensional summands obey the same equations. The pencil lift is common to all vectors and only these final corrections depend on the vector.

Undo the row and column changes using invertible lifts of the change-of-basis matrices, which exist since their determinants are units. Undo the slice change and the parameter normalisation. This gives a lifted pencil $\widehat M$ and, for every term, a lift of $z$ satisfying $\widehat M(\widehat x)\widehat z=0$.

With these factor lifts and arbitrary lifts of $y$, the lifted form pairs to zero with every product in the tuple, hence with their sum. That sum belongs to $p$ times the ambient free $R$-module by cancellation. Its pairing is $p$ times the pairing of $\Lambda$ with the associated carry representative over $k$.

Changing term lifts changes the representative by an element of the extended differential image. Changing the lift of the dual form changes the pairing with the lifted sum by a multiple of $p^2$. Thus the zero pairing over $k$ is also the pairing for the original integer lifts after scalar extension. Since $\mathbb F_p\hookrightarrow k$ is injective, it vanishes over $\mathbb F_p$. Duality now gives $[K_C]=0$.

### 4.3 Finite pencil replay

The proofs above apply to all primes and rectangular shapes with a thin factor span. The finite check is for binary $3\times3$ pencils. Row and column changes normalise the first slice to $\operatorname{diag}(I_r,0)$, leaving four choices of $r$ and 512 possible second slices for each.

For each of the three nonzero parameters $x$, take all nonzero left and right kernel vectors $y,z$. The residual pairing of the integer pencil with $u=x\otimes y\otimes z$ is even. Its half modulo two is the right-hand side of a linear equation in the 18 correction entries of the two slices. The primary solves these packed equations and substitutes the solution into the unpacked equations.

The independent checker fixes the normalised first slice over $\mathbb Z/4$ and searches the lifts of the second. A lift of the first slice admitting all its right-kernel vectors has zero lower-right correction block. Row and column changes congruent to the identity remove the other correction blocks and preserve simultaneous liftability, so fixing the first slice suffices.

For each right-kernel vector $z$, the independent test checks whether a correction $z+2w$ solves the equation modulo four. It computes the possible corrections from all eight binary $w$. Both checkers include inconsistent controls, and the independent checker tries a repaired pair of lifts as a positive control.

At rank $r$, a slice contributes $(2^{3-r}-1)^2$ null pairs. The numbers of binary matrices of ranks $0,1,2,3$ are $1,49,294,168$. Indeed one chooses two $r$-dimensional subspaces for the row and column spaces and then an invertible $r\times r$ matrix. Counting ordered bases gives 7 choices for each subspace at ranks one and two, and 6 invertible matrices at rank two.

For parameters $(0,1)$ and $(1,1)$ the residue slice ranges over all binary matrices once for each fixed rank of the first slice. Thus each of those columns has $4(49+49\cdot9+294)=3136$ equations. Parameter $(1,0)$ has $512(49+9+1)=30208$ equations. The carry entries below are counted on the integer slices $A,B,A+B$ before reduction.

| First-slice rank | Null pairs at $(1,0),(0,1),(1,1)$ | Nonzero carry bits in the same order | Pencils needing correction |
|---:|---|---|---:|
| 0 | 25,088 / 784 / 784 | 0 / 6 / 6 | 6 |
| 1 | 4,608 / 784 / 784 | 0 / 6 / 186 | 96 |
| 2 | 512 / 784 / 784 | 0 / 6 / 330 | 166 |
| 3 | 0 / 784 / 784 | 0 / 6 / 438 | 219 |
| Total | 30,208 / 3,136 / 3,136 | 0 / 24 / 960 | 487 |

All 2,048 pencils admit a lift. The table covers 36,480 equations and 984 nonzero carry bits. Both checks require 512 visits to each parameter at each first-slice rank.

## 5. Vanishing through length seven

**Corollary.** Every cancelling tuple of length at most seven has zero carry class, independently of shape and prime. The global loci agree at all those budgets.

Suppose a counterexample has minimum length $N\le7$. It has no zero terms, since deleting them leaves a tuple whose corrections can be used on the nonzero terms alone. Write each term as $x_i\otimes M_i$, where $M_i=y_i z_i^{\mathsf T}$. All factor spans have dimension at least three by §4.

The rows of the matrix with columns $x_i$ give at least three independent relations among the $M_i$. Therefore $r=\dim\operatorname{span}\{M_i\}\le N-3\le4$. The left and right factors of any $r$ basis matrices among the $M_i$ span the respective factor spaces, since every $M_i$ is a combination of the basis matrices. Hence $r\ge3$.

On the basis indices, join indices that occur together in the support of some $M_i$. If the graph is disconnected, project onto the spans of the basis matrices in its separate components. This splits the cancellation into shorter cancelling tuples. Their lifts can be concatenated, contradicting the minimality of $N$.

If a pure matrix uses a support $S$ of size $s$ with all coefficients nonzero, it is $Y_S\operatorname{diag}(c)Z_S^{\mathsf T}$. Its rank is at least $\operatorname{rank}Y_S+\operatorname{rank}Z_S-s$, since restriction to the image of $Z_S^{\mathsf T}$ loses at most the dimension of the kernel of $Y_S\operatorname{diag}(c)$.

For $r=3$ both sides are independent, so no support contains more than one index. For $r=4$ each side has at most one independent relation. If a relation exists, it contributes a loss of one exactly on supports containing its entire dependence set. Therefore a rank-one matrix can have support size at most three.

A three-element support must contain both dependence sets. Their union has at least three indices, since equal two-element dependence sets would make two basis matrices proportional. Every admissible triple contains the same union, and every admissible pair is a dependence set on one side. The fourth index is therefore isolated.

If there are no triples there are at most two distinct pairs, too few to connect four vertices.

The finite support check counts one pattern for $r=3$ and $12^2-6$ for $r=4$, with the six equal two-element pairs excluded by proportionality. For a fixed pair at $r=4$, one of the two ordered dependence sets must equal the pair, giving $2\cdot11$ patterns. This gives $6\cdot22=132$ admissible pair supports.

For a fixed triple, each dependence set must be one of its three pairs or the triple itself, with three equal-pair choices excluded. Hence there are $4(4^2-3)=52$ admissible triple supports. The two verifiers test all 139 patterns and these internal counts. Each pattern is disconnected.

The minimum length of a binary tuple with nonzero local carry class lies in $[8,28]$.

## 6. Verification

The primary uses integer arithmetic and exact elimination over finite fields. It checks the Fano representative and fibers, the signed incidences and structured differential ranks for the six odd primes, and a full-rank zero-carry tuple for both global loci at all seven primes. It serialises the recomputed witness data in deterministic JSON.

The independent program reconstructs the witnesses, computes echelon bases of the full differential lists by sparse modular cross-multiplication and checks the increase in rank when the carry is adjoined. It checks the binary coordinate fibers, the odd-prime signed incidences, the global coordinate bases, the short patterns by cuts and the pencils by direct mod-4 kernel lifting.

The mutation suite detects 14 changes to mathematical computation and two changes to output text. A semantic kill requires the expected verification failure identifier, its dedicated exit code and empty stderr. Ten classifier controls check that failures such as unrelated arithmetic exceptions or stdout changes cannot count as semantic kills.

## 7. Open questions

The exact minimum length of a binary tuple with nonzero local carry class is open, as is global separation at some other budget. Appending fixed nonzero factors extends the local examples to higher orders. Extend the dual by covectors taking value one on the appended factors. Variations in those factors pair to zero because each original term pairs to zero.
