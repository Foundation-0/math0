# What can a filtered operator recover?

A marked extension can measure a lattice defect exactly. A trace alone can miss the entire extension. A cubic can recover its own table from a small set of samples while missing which integral order supplies its rays. Even a unique trace self-dual order can carry periods of different signatures. We give precise observation maps for these phenomena and a common inverse problem for two flags.

## 1. Start with the operators

**Stage A.** Keep a square injection of finite free modules, an upper triangular lift, a symmetric cubic with a distinguished unit, a module with two turns, or a pair of filtrations. Specify which changes of basis are allowed. Ask whether the desired function is constant on every fibre of the observation. A single pair in one fibre with different answers disproves descent.

**Stage B.** The injections model integral legs. Composition models fusion with a chosen intermediate lattice. It does not merge strictly ordered jump labels. A closing operator is additional data. We use a central commutator as the algebraic part of a biextension and use a linking pairing for finite modules. We make no identification with a canonical global height. The compact cubic is the Albert norm. The two turns model a complex structure and an odd real descent operator. The two flags can be leg filtrations or split period filtrations. No general equivalence of these categories is assumed.

N0 marks prior results, background and arguments for which we claim no novelty. N1_prov marks proposed contributions within the stated scope. See the references below and the novelty discussion in the study report. All general proofs are written arguments. Computation checks finite instances.

## 2. The connecting map as a measuring device

Work over a discrete valuation ring $R$ with parameter $p$, field $K$, length $\ell$ and valuation $v(p)=1$. For a square injection $T:X\to Y$ write $C_T=Y/TX$ and
$$
I_T(n)=\ell(C_T/p^n C_T)=\sum_i\min(n,e_i)
$$
in terms of its Smith exponents. The first difference counts $e_i\ge n$ at positive depth $n$. Retain the rank for zero exponents. For another injection $U:Y\to Z$ there is an exact sequence
$$
0\to C_T\xrightarrow{U}C_{UT}\to C_U\to0.
$$
This follows by lifting to $Z$ and using injectivity. The middle module need not split.

**Theorem A (N0 exact sequence, N1_prov calibrated reading).** For a second square injection $V:P\to Q$ and $D:P\to Y$, put $E=\left(\begin{smallmatrix}T&D\\0&V\end{smallmatrix}\right)$. There is a natural exact sequence
$$
C_V[p^n]\xrightarrow{\partial_n} C_T/p^n C_T\to C_E/p^n C_E\to C_V/p^n C_V\to0,
\qquad \partial_n[q]=[-Du],\quad Vu=p^nq.
$$
The lengths of the images are precisely $I_T(n)+I_V(n)-I_E(n)$. With $P=Q=Y$, $V=p^r1$, $D=t1$ and $s=\min(r,v(t))$ including $v(0)=\infty$, the loss at depth $r$ is
$$
I_T(r)-I_T(s).
$$
Thus a unit closing class, probed with this family of lifts at every depth, reads the entire type. A fixed nonunit loses all contributions below its valuation.

**Proof.** Projection onto the second component gives an extension of $C_V$ by $C_T$. Lifting $q$ by $(0,q)$ and multiplying by $p^n$ gives $(-Du,0)$ modulo the columns. Changing $q$ by $Vw$ adds $p^nw$ to $u$. Conversely the same column calculation expresses every element of the kernel in this way. Splitting changes by $T H+J V$ leave the boundary unchanged. The free resolution by $V$ identifies the extension parameter space with
$$
\operatorname{Ext}^1_R(C_V,C_T)=
\operatorname{Hom}(P,Y)/(T\operatorname{Hom}(P,X)+\operatorname{Hom}(Q,Y)V)
$$
up to the sign of the presentation. The construction commutes with maps of the presentations, including compatible changes of basis. For the scalar lift the image is $t(C_T/p^r C_T)$. Subtract the length of its quotient. In particular for fixed $t$ the successive losses as $r$ increases detect precisely the tails above $v(t)$.

There is a perfect pairing
$$
C_{T^*}\times C_T\longrightarrow K/R,\qquad (f,y)\longmapsto f(T^{-1}y)\bmod R .
$$
Here $T^*$ is the dual map. Changes of representatives give integral terms. Smith reduction gives the cyclic pairings with denominators $p^{e_i}$, proving perfection. Pair the boundary with the $p^n$-torsion on the left. These are exactly the characters annihilating $p^n C_T$. On the free lifts the commutator of upper unipotent blocks in positions $12,23$ has corner equal to their product. Taking the row $fT^{-1}$ and column $-Du$ realizes this pairing modulo $R$. Pulling back the central multiplication law gives a bilinear reading with the two additive laws of a biextension. No metric enters.

**Closing class.** Over $R'=\mathbb Z_3[i]$ with $i^2=-1$, conjugation $\sigma$ and $F_c=(1+cE_{12})\sigma$, a splitting change adds $(\sigma-1)b$ to $c$. The quotient is $\mathbb Z_3$ by $t=c+\sigma c$, since $2$ is a unit and the kernel is the imaginary line. This also holds modulo every power of $3$. Taking $R=\mathbb Z_3$ in the scalar lift defines an additive map from these marked classes to the displayed extension group. Its kernel is $3^{\min(r,\max e_i)}\mathbb Z_3$ for positive rank, by the image formula. Scalar multiplication of the identification between the two copies of $Y$ is part of this experiment. Without it the map is unspecified. All $F_c$ preserve the standard lattice and $F_c^2=1+tE_{12}$ has constant power traces. For block upper triangular words, erasing strict blocks preserves the trace because diagonal blocks multiply separately. Testing against matrix units inside the diagonal blocks proves that the trace radical of the full block triangular algebra is precisely the strict part.

**Sharp failures.** At rank one on each side, $T=V=3$ and $t=0,1$ give respective types ((1, 1), (0, 2)). This is the smallest positive depth and smallest possible pair of nonzero ranks. Conversely varying $t$ leaves the original $T$ unchanged. There is no unmarked implication from trace blindness to a particular Smith loss.

For translations $1+aE_{12},1+bE_{23},1+zE_{13}$ the diagonal lattice of exponents $k_i$ is stable precisely when
$$
x\ge-v(a),\quad y\ge-v(b),\quad x+y\ge-v(z),\qquad
x=k_2-k_1,\ y=k_3-k_2.
$$
These are entrywise integrality tests. For nonzero entries the lowest sum gives a segment of $1+\max(0,v(ab)-v(z))$ vertices. We only use this apartment. Independent graded scalings preserve $z/(ab)$. With $a=b=3$ and $z=1,2$ both tips have three vertices, but the ratios are (1/9, 2/9). Insert the same strict entries above the constant diagonal $9$. The Smith types are ((0, 3, 3), (0, 2, 4)). Indeed the least entry valuation is zero and the second determinantal valuation is $\min(3,v(9-9z))$. The total is six. This is minimal in the constant diagonal family $3^d$ with fixed nonzero adjacent entries and unit corner. At $d=1$ cancellation requires $v(ab)=1$, so a unit adjacent entry already supplies a minor of valuation one. Otherwise the smaller of $v(ab)$ and one decides the minor. At $d=0$ the matrix is invertible. Three ranks are necessary for a composable pair of strict scalar steps. The fixed sector misses a unit change that affects this coupled type. Neither the sector nor an integral Smith list selects a real splitting norm.

**Two tests at three.** Take
$$
A=\begin{pmatrix}1&3&0\\0&3&0\\0&0&9\end{pmatrix},\qquad
B=\begin{pmatrix}9&0&0\\0&3&3\\0&0&1\end{pmatrix}.
$$
The types of $A,B,BA,A^2$ are ((0, 1, 2), (0, 1, 2), (2, 2, 2), (0, 2, 4)). Their last two unit loss profiles at depths one through four are ((3, 6, 6, 6), (2, 4, 5, 6)). One may check these by successive gcds of minors.

For the divided-power comparison on a binary module in degree $m$, orbit sums map to monomials with coefficients $\binom mi$. For evaluation of the cyclic group ring of order $p^a$ at the successive cyclotomic orders, divide by the last monic cyclotomic polynomial. The remainder gives an identity block of size $\varphi(p^a)$ and subtraction of its lower evaluations leaves $p$ times the previous comparison. Indeed the last polynomial evaluates to $p$ on every lower root. Starting at order one gives exponents $a-j$ with multiplicity $\varphi(p^j)$. Tensoring the two diagonalizations adds the exponents pairwise. At three, degree three and order three are the first simultaneous nontrivial cases for this prime since smaller positive degrees have unit binomials. The diagonal (1, 3, 3, 1) tensored with evaluation rows ((1, 1, 1), (1, 0, -1), (0, 1, -1)) gives type (0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2). The unit loss profile is (8, 10, 10, 10). Both tests use the same boundary, without equating the two input maps.

## 3. What the cubic remembers

**Real form and frame (N0).** On imaginary octonions with metric $g$, write $uv=-g(u,v)+u\times v$ and $\varphi(u,v,w)=g(u\times v,w)$. In the split Witt model the form is $123+2(567)+145+246+347$ in blade notation. Its metric pairs three hyperbolic pairs and has a negative middle line, of inertia $(3,4)$. Its diagonal torus has weights $a,b,-a-b,0,-a,-b,a+b$ in additive notation, by setting the five blade sums to zero. The compact metric is positive. There is no real isometry between these forms. In the compact case the positive prior $G$ selects $G^{-1}$ by minimizing $\operatorname{tr}(GX)-\log\det X$ on positive matrices, since each eigenvalue of $G^{1/2}XG^{1/2}$ minimizes $u-\log u$ at one. This selection forgets the alternating tensor.

Use the oriented compact multiplication lines $123,145,176,246,257,347,365$, with $e_0=1$. For background on the Albert algebra see [4, 5]. In this algebra let $d$ be the diagonal and $x_1,x_2,x_3$ the entries in positions $23,31,12$. Define
$$
N=d_1d_2d_3-\sum d_i|x_i|^2+2\operatorname{Re}((x_1x_2)x_3),\quad
D=\partial^3 N,\quad T(X,Y)=\sum d_i d'_i+2\sum\langle x_i,x'_i\rangle .
$$
For pure imaginary inputs in three separate slots $D=-2\varphi$. Together with the unit and metric this recovers multiplication. Conversely the metric and tensor define $N$ by the product rule. Thus simultaneous compact octonion automorphisms preserve the unit and cubic and act by Albert automorphisms, giving the diagonal $G_2$ inside $F_4$. This is a statement about framed slot evaluations.

On orientation preserving signed frames there are 240 compact forms in 30 supports. A reflection of the seventh coordinate translates the alternative convention $123+145+167+246-257-347-356$ to ours. Each support has eight sign patterns. To verify the counts, start at the displayed lines and close under adjacent quarter turns, which generate permutations with determinant corrected and all even sign flips by squaring and conjugation. Count distinct coefficient vectors. Each of the 35 basis triples meets six supports, so at least three hits per support to encode eight signs require at least 15 fixed queries. The list 123 124 125 127 134 135 137 145 147 237 247 267 347 367 467 gives distinct words by enumeration. Only the signed compact experiment has this query count.

**Theorem B (N1_prov, sharp regular compression).** Write $T(X\times Y,Z)=D(X,Y,Z)$ and $X\star Y=\tfrac12\operatorname{tr}(X\times Y)1-X\times Y$. Read $D$ on multisets of three entries from
$$
(1,A,B,C,A\star B,B\star C,C\star A)
$$
indexed from zero. In the normal chart $A=\operatorname{diag}(a_1,a_2,a_3)$, $B$ has diagonal $b$ and slots $s,t,u+iv$ with $i=e_1$ and $s,t,v>0$. Let
$$
h=(a_1-a_2)(a_2-a_3)(a_1-a_3)stv .
$$
For $h\ne0$, exactly 29 continuous scalar readings suffice and are necessary to recover the full 84 entries on this chart. The following fixed sublist works.

* Pair readings use $001,011,111,002,012,112,022,122,044,222$.
* Linear readings use 003 006 016 005 025 015 045 145 046.
* Quadratic readings use 033 055 035 056 155 036 156 456 066.
* The last reading is $333$.

With a known normal pair the optimum is 19. These counts concern recovery of the table, without claiming minimality for a single invariant or for singular charts.

**Proof.** The first three entries determine the characteristic polynomial of $A$ by expanding $N(X1+YA)$ with $N(1)=1$. Order the distinct roots. The next three give $D(A-a_j1,A-a_j1,B)$, hence each $b_j$ by the nonzero complementary product. Subtract diagonal terms from the following three. Up to nonzero row factors the coefficient columns for the squared slot lengths are $(1,a_j,a_j^2)$ since $A\star B$ has slots $a_j B_j$. The last pair entry gives $stu$ from $N(B)$. This recovers the chosen pair with ordered diagonal, or one can work throughout on the chamber $a_1>a_2>a_3$. For another ordering a simultaneous permutation of rows and columns of the complex Hermitian pair, with a phase correction as below, gives the ordered chart. Indeed diagonal unitary phases make the first two slots positive, and simultaneous complex conjugation if needed makes the last imaginary part positive.

Write $C=(H,Z)$ with complex Hermitian part $H$ and three rows of transverse complex coordinates in the basis $e_2,e_4,e_6$ with imaginary multiples $e_3,e_5,-e_7$. Then
$$
N(C)=\det H-\sum_{j,k}H_{jk}z_j\cdot\bar z_k-2\operatorname{Re}\det Z .
$$
To verify, the slot triple with three complex factors takes the real part of their product. With one complex slot $i$ and two transverse slots the contribution inside the real product is $-\operatorname{Re}(x_i z_{i+1}\cdot\bar z_{i+2})$ cyclically. Two complex factors give zero against a transverse one. Three transverse factors give the negative real determinant. Both computations check all 512 basis triples. This also proves invariance under $(H,Z)\mapsto(VHV^*,\bar V Z)$ for special unitary $V$, and simultaneous conjugation. A scalar phase corrects the determinant of a unitary change without affecting conjugation of $H$.

For complex $P$, polarization gives the transverse part of $P\star C$ as $P^t Z$, and its complex part depends only on $H$. Indeed the mixed term in the norm is $-\operatorname{tr}(H^t Z\bar Z^t)$ and the transverse metric is twice the real inner product. Consequently every real linear combination of the seven entries has complex part known from $H,A,B$ and transverse part $MZ$ with $M$ a real linear combination of $I,B^t,A^t$. **This matrix is Hermitian.** Its determinant is real, so the entire norm pencil uses only $H$, $Z\bar Z^t$ and $\operatorname{Re}\det Z$ beyond the pair. Polarizing recovers the entire table. In particular no imaginary determinant can reappear in a different cubic row.

The linear rows read the nine real coordinates of $H$ in diagonal then successive real and imaginary slot order. Subtract the quadratic rows evaluated with $Z=0$. The remaining rows read the Gram coordinates $11_R,12_R,12_I,13_R,13_I,22_R,23_R,23_I,33_R$ of $\bar z_i\cdot z_j$. In these orders the two determinants are
$$
-512h^3,\qquad -8192h^3 .
$$
We include the determinant argument (N0). Counting letters in each row gives total bidegree $(9,9)$ in the pair for each determinant. On each of the six factor hyperplanes the complex pair can be made real. For missing slots use phases on a forest, for $v=0$ it is real, and for a repeated diagonal eigenvalue first diagonalize the corresponding block of $B$. The special unitary transformation above changes both coordinate systems invertibly. Conjugation now kills the three imaginary columns in each system. Rank at most six on the hyperplane forces order at least three by column expansion in the normal direction. The degrees exhaust the product. At $a=(1,0,-1)$, $b=(2,3,4)$ and slots $(1,1,i)$ one has $h=2$ and determinants (-4096, -65536) by the two explicit matrices in the certificate. This fixes the factors. The last row $333$ gives the real determinant by the norm formula.

Conversely the ten pair parameters vary freely in an open chamber. So do the nine real coordinates of $H$ and nine of a positive definite Gram matrix. Given the latter, take its positive square root and multiply one column by a unit phase, letting the real determinant range over the open interval between the two extreme values. On one open semicircle this is a continuous section. These parameters are recovered by the displayed rows. Fewer continuous scalar readings would give a continuous injection of an open real set into a lower dimensional space, impossible by invariance of domain after padding with zeros. Fixing the pair removes ten parameters. At the calibration pair, transverse slots $(e_2,e_4,e_6\pm e_7)$ with zero complex part already give equal tables and opposite imaginary determinants. The two determinants of the reading systems vanish on the excluded locus. The proof makes no assertion of full recovery there.

**Finite rank check.** At the calibration pair take the three slots of $C$ to be $(e_2,e_4,e_6+e_7)$ with zero diagonal. The transverse determinant has nonzero imaginary part. The selected readings have Jacobian rank 29 over $\mathbb Q$. Removing any one gives rank 28 and holding the pair fixed gives rank 19. This checks a regular point. The preceding dimension argument covers arbitrary continuous readings.

## 4. A lattice input that the table cannot replace

**Theorem B, integral part (N1_prov for the probe bounds).** Fix the same multiplication frame. Among the coordinate order and the seven Coxeter orders below, three fixed binary tests suffice and are necessary to detect a change from the coordinate order. Four suffice and are necessary to identify the order. Among the 35 tests, 0 three-subsets and 140 four-subsets separate all eight orders. A test asks for membership of a specified half-unit ray in the eligible hull. This result allows a frame. No list of readings of the real cubic on common inputs, even including the full table, can identify an unreported lattice.

**Proof.** For integral octonions and maximal orders see [2, 3]. Label the eight basis positions by binary triples with integer labels zero through seven. Take the code of affine binary functions on these positions and exchange position zero with position $a$, $1\le a\le7$. Let $O_a$ consist of vectors with twice their coordinates integral and reducing to that code. Its 16 codewords are the empty and full supports and fourteen four-sets, the exchanged lines with zero adjoined and their complements. For closure it suffices to multiply the coordinate units and half-indicators of the exchanged planes through the original zero, which span modulo integers. With doubled inputs $u,v$, check $uv$ even and $(uv)/2$ in the code modulo two. Both finite calculations verify closure for every $a$. The norm is integral by the weights. The polar form twice the dot product has determinant $2^8/16^2=1$, hence no larger norm-integral lattice contains it. This gives explicit maximal orders. The slot units are signed axes and, in the enlarged orders, all sign choices on half of a weight four support. The two unit counts are (16, 240).

For the cube $6N$ and functional $12\operatorname{tr}$ impose $r\operatorname{tr}(g)=2$ on positive primitive rank one rays for some positive integer $r$. Diagonal entries are nonnegative integers and vanishing diagonal cofactors force $|x_i|^2=d_jd_k$. Trace one gives the three axes. Trace two on one axis is imprimitive. Two diagonal ones leave one unit slot, and conversely these two by two blocks are positive of rank one. Hence the counts are (51, 723). The coordinate hull is $d_i\ge\|x_j\|_1+\|x_k\|_1$ for all three indices by subtracting signed axes in each slot and retaining diagonal slack. Each of $3\cdot2^{16}=196608$ sign choices gives a distinct facet. The other two diagonal axes, the eight opposite slot directions from differences, and sixteen incident signed generators span dimension 26 in the wall. These facets concern the coordinate hull only.

Test a trace two block of this kind with slot $(e_0+e_i+e_j+e_k)/2$. In a convex combination at the same diagonal, the vanishing diagonal excludes both other slots. The triangle inequality and strict convexity of the Euclidean unit ball force the entire mass to be on that same unit. Thus the test reads a codeword. For a Fano line $ijk$ its positive answers are the three labels on the line. For a nonline the answer is the single label $i\mathbin{\mathrm{xor}} j\mathbin{\mathrm{xor}} k$, by the exchanged affine plane condition. Complements give identical tests. Two tests cover at most six labels, while the three lines through a point cover all seven. To distinguish eight candidates with three bits would require four positive answers per bit, impossible. The list 123 124 145 246 gives words 1010 1001 1000 0011 0010 0001 0100 0000 in label order followed by the coordinate case. Enumeration of the subsets gives the two counts in the theorem. After recovering the form, one may choose any compatible signed frame and relabel these probes. The change of frame permutes Fano lines and their complements, hence permutes the seven exchanged codes. Signs have no effect modulo two. This is a two-stage protocol, with separate costs for scalar and binary questions.

A stronger restriction applies to unframed point tests. Imaginary unit vectors are in one compact $G_2$ orbit, as is seen by extending a unit imaginary vector to a Cayley basis using an orthogonal second direction and a unit perpendicular to the quaternion span. Within an enlarged order take a purely imaginary half-unit from a complementary support. It and an imaginary coordinate axis give equivalent real blocks but only the axis is in the coordinate hull, by the one-norm inequality. Thus even all invariant scalar functions of a single real block fail to decide coordinate membership.

The mixed Cartan integer also has no lattice input. In fundamental coweight coordinates for $G_2$ the Cartan determinant is one. Expand
$$
[x y (x+y)(2x+y)(3x+y)(3x+2y)]^2=\sum c_i x^iy^{12-i}.
$$
The gcd of $i!(12-i)!c_i$ is 345600, with prime support $2,3,5$ through Coxeter number six. Indeed the terms are evaluations of the full polarization on basis tuples, spanning by multilinearity. This integer stays fixed while the order index is a power of two. A Coxeter number and a maximal order enter different operations.

## 5. Rigidity and the sign of a period

**Theorem C (N1_prov, finite lattice model).** Take a product of $m$ rational Hamilton quaternion algebras with coordinate order $Y$ on $1,i,j,k$ in each factor. Let $\tau$ sum scalar parts, half the sum of reduced traces. Use the following finite analogue of low height. A full lattice lies inside $Y$ and contains the separate copies of $1,j$. Equivalently its coordinate denominators and the denominators of these anchors in its basis all have bound one. Shortness is stability under $F$, right multiplication by $i$, an isometry of the coordinate norm. Then $Y$ is the unique low short lattice. For any positive integer $b$,
$$
x\in b^{-1}Y\quad\Longleftrightarrow\quad \tau(Yx)\subset b^{-1}\mathbb Z.
$$
Even requiring compatibility with both left turns $J=L_i$, $K=L_j$, a unimodular period alternating form invariant under $F$ may fail positivity up to overall sign. The minimum nonzero real dimension for this failure with both turns and nondegenerate form is 8.

**Proof.** Right translates of the anchors supply $i,-k$, completing a basis. The trace matrix on one copy is $\operatorname{diag}(1,-1,-1,-1)$ of determinant -1. This proves the equivalence by coordinate tests. The order is unital and multiplicatively closed with the usual product of bounds. The low condition alone permits proper sublattices, for instance by doubling both missing generators.

The turns satisfy $J^2=K^2=-1$ and $JK=-KJ$. Thus $K$ is an antilinear odd descent operator for $J$, both commuting with $F$. Require $S$ alternating and nondegenerate, $J$ symplectic and $K$ antisymplectic for $S$. Then $Q(x,y)=S(Jx,y)$ is symmetric and invariant under both turns. Conversely such $Q$ gives $S(x,y)=-Q(Jx,y)$. We test the weight one sign convention $Q>0$. Any nonzero vector generates a four-dimensional space on $x,Jx,Kx,JKx$ by the quaternion division law. The four vectors are pairwise orthogonal for $Q$, with equal squared value. A nonisotropic vector exists by polarization. Its span is nondegenerate and the orthogonal complement is stable, so induction gives a basis of such blocks. Thus positivity up to sign holds precisely when all block values have one sign. One block forces it. On two blocks take the coordinate metric with signs $+,+$ or $+,-$. Both give integral unimodular alternating forms and the same low short trace data, with inertias ((8, 0), (4, 4)). With fixed sign even negation on one block matters. Without the second turn the analogous orthogonal pairs have size two. This construction uses associative multiplication throughout. The failure needs no exceptional algebra. A positive rescaling of a real splitting metric cannot remove mixed signs.

**Scope.** The anchor and denominator bounds define the finite lattice problem here. The bound on trace functionals follows from the displayed trace matrix. We do not assert an instance of the full adelic axioms. The twistor descent relation alone supplies neither a polarization nor its scale.

**Averaging test (N0).** For equiangular lines and spherical codes see [6, 7]. The subset contradiction below concerns global realization of a spectrum. It leaves the primitive form positive. At $(a,d,n)=(7, 30, 75)$ take the proposed Seidel spectrum $(-7)^{45},9^9,11^{20},14^1$ for a zero diagonal symmetric sign matrix $S$. The power traces through degree four are (75, 0, 5550, 20490, 498330). The matrix $I+S/a$ would have rank $d$. Removing repeated indices gives triangle and four-cycle means
$$
t=\frac{\operatorname{tr}S^3}{n(n-1)(n-2)}=683/13505,\qquad
v=\frac{\operatorname{tr}S^4-n(n-1)(2n-3)}{n(n-1)(n-2)(n-3)}=-147/13505 .
$$
Switch the first vertex positive. Assign remaining signs $x,y,z$ the mass
$$
(1+t(x+y+z+xyz)+v(xy+xz+yz))/8 .
$$
The sums of signs are invariant sums over triangles and four-cycles. The probabilities are positive and sum to one, with the same triangle marginal by deletion. Multiplying the three orbit masses by $\binom n4$ gives (177705, 921510, 116235) in positive, mixed, negative order. On distinct labels the four by four Gram matrices are positive by diagonal dominance.

For unordered pairs of labels $P,R$ put $h_0=1-a^{-2}$ and let $\Pi_P$ be orthogonal projection onto their span. For background on Lorentzian polynomials see [8]. In the symmetric divisor determinant model the raw degree two pairing is $\det G_4$ on the four vectors with repetitions. Indeed this is the coefficient of the four rank one variables in $\det(I+\sum t_i x_i x_i^t)$ by the determinant lemma. Primitive projection gives
$$
K(P,R)=\det G_4-\frac{d-3}{d-2}h_0^2
\left(\frac d{d-1}-\operatorname{tr}(\Pi_P\Pi_R)\right).
$$
To see the normalization, take the fourth derivative at the identity. On a pair and $(I,X)$ it gives $(d-3)h_0\operatorname{tr}((I-\Pi_P)X)$ by restricting to the complement. On $(I,X),(I,Y)$ it gives $(d-2)(d-3)(\operatorname{tr}X\operatorname{tr}Y-\operatorname{tr}(XY))$ by homogeneity. Invert the trace operator by $Z\mapsto\operatorname{tr}(Z)I/(d-1)-Z$ and subtract the projection. The raw diagonal vanishes by repetition. The averaged projected entries for equal, intersecting and disjoint pairs are (62208/69629, -1626966/134334235, 2191428/6582377515). On constants, zero-sum vertex lifts $u_i+u_j$, and arrays with zero vertex sums the eigenvalues for entries $A,B,C$ are
$$
A+146B+2628C,\quad A+71B-72C,\quad A-2B+C .
$$
These follow by counting pairs adjacent to each fixed pair and using the vertex sums. The summands exhaust the space since the vertex lift is injective and its transpose takes vertex sums. The values (1620/18033911, 433350/45395707, 208360944/226978535) are strictly positive.

Yet switch to even negative degrees by switching the even set of odd vertices, possible at odd order. Let
$$
M=77I+4S-S^2,\qquad Q=(S+7I)(S-9I)(S-11I).
$$
Then $M_{ii}=3$ and $M\equiv3\mathbf1\mathbf1^t\pmod4$ by expanding $S=\mathbf1\mathbf1^t-I-2A$ with $A$ the negative adjacency. The diagonal of $S^3$ is $74\cdot73-4t_i$, with $t_i$ the number of negative triangles through $i$. Modulo two each $t_i$ equals the total negative edge count since incident edges contribute an extra $72$ times the degree. So the diagonal of $Q$ is constant modulo eight, necessarily one from its trace 315. On the four eigenvalues direct substitution gives
$$
Q\succeq0,\quad M\succeq-2Q/5,\quad M^2\preceq32M+19Q .
$$
At least 45 vertices have $Q_{ii}=1$ since all others cost at least nine. For their set $W$ of size $l$, positivity bounds the sum of its compressed entries by $l^2$. All $M_{ij}^2\ge1$ and on this square $M_{ij}^2\ge3+2M_{ij}$ by the congruence. Summing rows and applying both operator bounds gives
$$
75l+6l^2/5\le\operatorname{tr}_W M^2\le115l .
$$
The lower bound exceeds the upper by at least 630. The averaged pair test therefore cannot certify existence. This argument eliminates the specified spectrum only.

## 6. A common inverse problem for two filtrations

Take finite decreasing flags $P,Q$ over a field with grades $0,\ldots,d$. Let $m_{ij}$ be the dimension of $P^i\cap Q^j$ modulo the sum of the next intersections in either direction. Lifting bases of these quotients in decreasing total degree spans every intersection by induction. The dimension formula telescopes by inclusion-exclusion since the overlap of the next intersections is $P^{i+1}\cap Q^{j+1}$. The lifts therefore form a simultaneous basis. Conversely any nonnegative integral table occurs. Record
$$
f(x,y)=\sum m_{ij}x^iy^j,\qquad
\operatorname{pos}(P,Q)=\biguplus_{i,j}\{j-i\}^{[m_{ij}]}.
$$
The marginals give the two types. Difference and sum projections read position and total weight. A split rational mixed Hodge model realizes every symmetric table. Take conjugate lines on rational planes for paired off-diagonal entries and rational lines on the diagonal, with weight $i+j$ and the indicated Hodge bidegrees. This concerns split data, without an extension claim. In pure weight the difference already determines the bidegree once the weight is fixed.

**Unrestricted tables (N0).** L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), 119-128, Theorem 1 and Remark 1 [1], give the rectangular-grid kernel. For distinct primitive directions up to sign, the integer tables with zero line sums are unique integral combinations of shifts of
$$
\prod_d (1-x^{a_d}y^{b_d}).
$$
Clear negative powers by a monomial and take the shifts supported on the grid. This is the restriction of the principal Laurent ideal to the rectangle. On an $m$ by $n$ grid the kernel is nonzero exactly when $m>\sum_d |a_d|$ and $n>\sum_d |b_d|$. The product has precisely these two sums as its coordinate spans, which add under multiplication. Both the kernel and the sharp width criterion are established prior art.

The margins, position and weight correspond to $(1,0),(0,1),(1,1),(1,-1)$. The projection $sj-i$ and its transpose give $(s,1),(1,s)$. With both directions for each $s$ the unrestricted first square width is $3+\sum_{s\in S}(s+1)$ since a square of width $d$ has $d+1$ sites per side.

**Theorem D (N0 unrestricted kernel and width, N1_prov symmetric refinement, threshold rank and tensor calibration).** In addition to marginals and total weights, use position and any finite set $S$ of distinct integer slopes $s\ge2$ reading $sj-i$. Each difference reading, including slope one, may instead be made as follows. On the simultaneous basis use a leg with exponents $d+sj-i$, tensor with any known nonempty square injection, and retain just the scalar unit losses of Theorem A at every depth. In the symmetric class the smallest square width $d$ admitting two different tables with these same data is
$$
w=4+\sum_{s\in S}(s+1).
$$
At that width every signed difference is an integral multiple of
$$
B_S=(1-x)(1-y)(1-xy)(y-x)^2
\prod_{s\in S}(1-x^s y)(1-xy^s).
$$
More generally the kernel in width $d\ge w$ consists exactly of this polynomial times symmetric integral polynomials of separate degrees at most $d-w$. The minimum common rank of a collision at the threshold is half the coefficient one-norm of $B_S$.

**Proof.** In the split model, relative position records the differences of the two grades. The jet filtration here means truncation modulo successive powers of the parameter. For background on jets and local shtukas see [9, 10]. From the losses recover the Smith multiset by first differences and the known rank. Its generating polynomial is $t^d f(t^{-1},t^s)\sum_k t^{e_k}$, with $e_k$ the calibration exponents. Cancel the nonzero calibration factor in the Laurent domain. Conversely the projection gives this product and thus every unit loss by Theorem A. This identifies the ambiguity of the calibrated jet readings with that of the indicated line sums. Thus tensor defects can be arbitrarily large without affecting this inverse problem. The model uses chosen split bases over a valuation ring, without any change of characteristic of the original field.

For a difference polynomial the two margins force factors $1-x,1-y$. Position forces $1-xy$, weight forces $y-x$ and slope $s$ forces $1-x^s y$. For example the quotient by $1-x^s y$ is the Laurent ring in $x$ by substitution $y=x^{-s}$. Hence the kernel is exactly that prime ideal. The same substitution argument or evaluation handles the other factors. Symmetry forces the transposed slope factors. After division by $y-x$ the quotient is antisymmetric and vanishes on the diagonal, forcing a second copy. This adds exactly one to each coordinate span. The distinct primes multiply, and the remaining quotient is symmetric. Degree in each variable adds without cancellation. Conversely all these multiples vanish in the readings. At threshold the quotient is a constant. Splitting the primitive polynomial into positive and negative parts realizes a collision. Their masses agree by evaluation at $(1,1)$, and any common overlap only increases rank. This proves sharpness.

With only marginals and position the primitive product is $(1-x)(1-y)(1-xy)$, already symmetric. With weights but without symmetry add one factor $y-x$. The four successive experiments, ending with symmetry and then slope two, have widths (2, 3, 4, 7) and threshold ranks (3, 4, 8, 12). For the symmetric case without extra slopes one can inspect the signed table directly.

```
 0  0  1 -1  0
 0 -2  1  0  1
 1  1  0 -1 -1
-1  0 -1  2  0
 0  1 -1  0  0
```

Its two parts have the same marginals, positions and weights, while slope two separates them with projected one-norm 12. Tensor the last two symmetric examples with the degree three, order three comparison above. At slopes one, two and three in each case, the first depth of unequal unit losses is (0, 2, 2, 0, 0, 5), with zero denoting agreement at all depths. Both calculations go beyond the largest possible exponent. The certificate includes the signed tables and projection variations in order $i,j,j-i,i+j,2j-i,3j-i$. Independent integer elimination checks the kernel both at and one below each threshold.

**Boundary.** Recovering a pair of flags up to simultaneous basis change does not recover a closing map, a choice of integral order or a period pairing. The extra operators in the preceding sections specify exactly which fibres they test.

## References

1. L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), 119-128, Theorem 1 and Remark 1. DOI 10.1515/crll.2001.037.
2. H. S. M. Coxeter, *Integral Cayley numbers*, Duke Math. J. 13 (1946), 561-578.
3. J. H. Conway and D. A. Smith, *On Quaternions and Octonions*, A K Peters, 2003.
4. N. Jacobson, *Structure and Representations of Jordan Algebras*, AMS Colloq. Publ. 39 (1968).
5. T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*, Springer, 2000.
6. P. W. H. Lemmens and J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494-512.
7. P. Delsarte, J. M. Goethals and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6 (1977), 363-388.
8. P. Branden and J. Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), 821-891.
9. M. Mustata, *Jet schemes of locally complete intersection canonical singularities*, Invent. Math. 145 (2001), 397-424.
10. U. Hartl and E. Viehmann, *The Newton stratification on deformations of local G-shtukas*, J. reine angew. Math. 656 (2011), 87-129.
