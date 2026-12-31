# Relational operator atlas

**The universal cocycle claim fails.** Reduction of sums modulo a divisor commutes exactly with addition. Its chosen section can still have a nonzero carry. A quotient can also predict perfectly while concealing the initial state forever. Relative positions can lose even the information required to compose two steps.

The strongest transfers found here are three sharp results, derived below. They are contributions of this analysis without a claim of historical priority.

| Result | Input | Exact conclusion |
|---|---|---|
| A. Carry and reconstruction | A section modulo $b^2$ and a translating register | The separable length and delay have simultaneous minima. In base 12 the ordinary pair $(11,12)$ becomes $(3,3)$. |
| B. Return differences | A two-coordinate integral recurrence, observed modulo $m$ | The two Smith factors determine collision, identification and minimum squared error. Equal power traces can give errors $2$ and $5/2$. |
| C. Two missing measurements | $N$ unit sensing rows in dimension $d$ | Worst inverse-trace loss is at least $d^2(N-d+1)/(N(N-d-1))$. Equality at $(36,6)$ characterizes a complex SIC and gives $31/29$. |

## 1. What the operators remember

For $F:X^2\to X$, $G:Y^2\to Y$ and a surjection $\pi:X\to Y$, an abelian group structure on $Y$ makes
$$
R_{\pi,F,G}(x,y)=G(\pi x,\pi y)-\pi F(x,y)
$$
meaningful. Without subtraction one can test equality. A commuting $G$ exists exactly when $\pi F$ is constant on each fibre of $\pi\times\pi$, and is then unique. No cocycle identity follows merely from these types. For example on $\mathbb Z/2$ take $\pi$ the identity, $F$ addition and $G(x,y)=x$. Then $R(x,y)=y$ violates the additive cocycle identity at $(0,0,1)$.

A different diagram gives a genuine normalized cocycle. Write $R_b=\mathbb Z/b$, $b\ge2$, and choose $s:R_b\to R_{b^2}$ with $s(0)=0$ and $s(x)\equiv x\bmod b$. Identify $\ker(R_{b^2}\to R_b)$ with $R_b$ by $bu\mapsto u$. Then
$$
C_s(x,y)=\frac{s(x)+s(y)-s(x+y)}b\bmod b,\qquad
C_s(x,y)+C_s(x+y,z)=C_s(y,z)+C_s(x,y+z).
$$
Both sides telescope. Division uses integer representatives. Changing $s$ to $s+bh$ adds $h(x)+h(y)-h(x+y)$. The sum of $C_s(x,1)$ over $x$ equals $s(1)=1\bmod b$, so no section kills it. For prime $p$ the multiplicative section $\tau(x)=[x]_p^p\bmod p^2$ gives the Witt carry. Here $[x]_b$ denotes the least nonnegative residue. For example at $p=3$, $C_\tau(1,1)=1\bmod3$ while ordinary carry is zero.

The following seven entries specify the data compared in the table. Each entry can have several operators.

1. **Lifting an equation.** For $F(S)=\sum_i x_i\otimes y_i\otimes z_i$ and integer target $M$ with $F(S)=\bar M$ over $\mathbb F_p$, take $K=(F(\hat S)-M)/p\bmod p$. The invariant is $[K]\in\operatorname{coker}DF_S$. A scalar carry depends on a section. This class is independent of the lifts.
2. **Trace and flags.** A represented algebra $B$ has pairing $(U,V)\mapsto\operatorname{str}(UV)$ and radical equal to its nullspace. Fullness in an ambient algebra $E$ separately concerns $E/B$ as a vector space. For two split filtrations, $\mathrm{pos}(P,Q)$ lists weight changes $b-a$ with the multiplicities of the simultaneous graded pieces. Feasible sequences from and back to weight zero admit orderings with coordinatewise nonnegative partial sums ending at zero. That criterion concerns difference multisets alone.
3. **Terms and finite functions.** In a size-preserving pure-$S$ contraction the sum of total leaf depths changes by $-|x|$. On $R_{p^2}^n$, a Taylor map has $f(\tilde a+pu)=v_a+pL_a u$. In the falling factorial evaluation basis the diagonal valuations are $\nu_\alpha=\sum_i\lfloor\alpha_i/p\rfloor$ for $0\le\alpha_i<p^2$. These are three distinct tests.
4. **Returns.** Use $A=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$, $a\ge1$, and $U_0=0,U_1=1,U_{j+1}=aU_j+U_{j-1}$. A return is a kernel of $A^n-I$. Separate quantities are the excess of a periodic-state count over a mesh count and the least period of a point of a rational interval map.
5. **Observation.** A permutation $T$ and symbol map $\pi$ give histories $H_k=(\pi,\pi T,\ldots,\pi T^{k-1})$. Write $D_k=|\mathrm{im}\,H_k|$. Collision $\Delta_k$ is the probability of differing next symbols for two conditionally independent states in the same history cell, weighting cells by uniform state mass. Reconstruction requires singleton cells. In the linear model the corresponding information loss is a kernel, and noise amplification for full column rank $V$ is $\operatorname{tr}((V^*V)^{-1})$.
6. **Digits.** For raw nonnegative coefficients $a_i$ in base $b$, normalize by $a_i+c_i=d_i+b c_{i+1}$, $0\le d_i<b$, $c_0=0$, extending with zeros to finish. Then $\sum a_i-s_b(\sum a_i b^i)=(b-1)\sum c_{i+1}$. A budget of fewer than $b$ unit monomials prevents a carry. A small **final** digit sum does not imply this for a prescribed expansion. In base 12 the raw power $2^4=16$ carries to digits $14$ with sum 5. Conversely $(12+1)^4$ has sum 16 and all five binomial coefficients below 12. The threshold concerns what the budget permits.
7. **Extremal constraints.** The progression relation tests $x+z-2y$, cyclic difference tests $T-I$, and unit vectors give a Gram matrix. A supporting half-space, an integral cut and a forbidden spectral zero mask have different inputs. None by itself specifies a quotient law.

## 2. All 21 pairs

**T** gives a typed map or equivalence on the stated data. **S** disproves a specified identification by a structural obstruction. **L** rejects a proposed common interpretation lacking a map. These classify the displayed comparisons, with no implication that whole subjects are equivalent. There are 16 T, 4 S and 1 L.

| Pair | Class | Map or decisive test |
|---|---|---|
| 1-2 | S | Consecutive position labels cannot be multiplied like extension increments. On a fixed two-coordinate basis use weights $(1,0)\to(1,1)\to R$, with $R=(1,0)$ or $(0,1)$. Both lists of step multisets agree, yet endpoint multisets are $\{0,0\}$ and $\{-1,1\}$. |
| 1-3 | T | A factor perturbation $p h$ gives $K\mapsto K+DF_S h$. Vanishing in the cokernel is equivalent to solvability. For one-dimensional factors, $p$ copies of $1\otimes1\otimes1$ have $K=1$ and the first factor of one term can be changed to $1-p$. Thus even nonzero carry can disappear in this quotient. |
| 1-4 | T | Apply the same lift equation to $(A^n-I)x=0$ with $A$ fixed and $A^n\equiv I\bmod p$. The derivative in $x$ reduces to zero. With $W=(A^n-I)/p\bmod p$ the obstruction on $\bar x$ is $W\bar x$, giving $p^{4-\mathrm{rank}\,W}$ fixed lifts in all. |
| 1-5 | T | Under translation by $1$ the high coordinate of a section changes by $C_s(x,1)+(1-s(1))/b$. Its successive differences encode the hidden residue. See A. |
| 1-6 | T | On the subgroup $x=(b/q)u$, $q=p^e\parallel b$, restrict $C_s$ and reduce output modulo $p$. The result is ordinary $q$-carry plus a coboundary. This gives the sharp lower bound in A. |
| 1-7 | T | For $x+z=2y$ in $R_p$, the obstruction to the lifted progression is $(s(x)+s(z)-2s(y))/p=C_s(x,z)-C_s(y,y)$ modulo $p$. This only tests the progression relation. The folded recursion has additional acceptance conditions. |
| 2-3 | T | On the factorial basis put weight $\min(2,\nu_\alpha)$ on $e_\alpha$. Against the zero-weight flag the position multiset gives image log-size $\sum_\alpha(2-\min(2,\nu_\alpha))$ by diagonal evaluation. Permuting indices preserving weights transports the flag. Unit coefficients are forgotten. |
| 2-4 | S | All power traces of $A^n$ can agree while the integral cokernels of $A^n-I$ differ. In Theorem B the powers $A^n$ have the same characteristic polynomial but $A^n-I$ has first Smith factor 2 or 1. This rules out a trace-only reconstruction. |
| 2-5 | T | Represent functions on a finite set by diagonal matrices in even degree. Pullback by $H_k$ embeds cell functions. The adjoint for trace pairings on states and the induced weighted pairing on cells averages over each cell. Pullback after averaging is the optimal squared-error projection. The trace Gram is $\mathrm{diag}(\#\mathrm{cell})$ over $\mathbb Q$, even when reconstruction fails. |
| 2-6 | T | Send a normalization to the one-coordinate path with increments $c_{i+1}-c_i$. Suppress zero steps if needed. With the time slots retained, such a nonnegative closed path comes from some raw coefficients exactly when $c_{i+1}\ge\lfloor c_i/b\rfloor$. Choose $a_i=\max(0,b c_{i+1}-c_i)$. A step $b\to0$ fails this extra condition. |
| 2-7 | T | For $d^2$ unit vectors in $\mathbb C^d$ with squared overlaps $1/(d+1)$, set $P_i=u_i u_i^*$. The analysis map $X\mapsto(\operatorname{tr}(P_iX))_i$ has trace Gram $(dI+\mathbf1\mathbf1^t)/(d+1)$, invertible. Thus the projectors span the matrix algebra. This is a statement about ordinary matrix trace. |
| 3-4 | S | An intertwining map sending every edge of a periodic orbit to one or more size-preserving pure-$S$ contractions would strictly lower total depth around a loop. The five-cycle below already contradicts this. |
| 3-5 | T | For a fixed residue $a$, observe $u\mapsto(f(\tilde a+pu)-v_a)/p=L_a u$. This is a finite linear sensor. Every realized fibre has $p^{n-\mathrm{rank}\,L_a}$ elements by translation by the kernel. |
| 3-6 | S | A normalized multiplicative lift $R_b\to R_{b^2}$ exists exactly for squarefree $b$. If $p^e\parallel b$ with $e\ge2$, choose $x=p$ in that component and zero elsewhere. Then $x^e=0$ while every lift raised to $e$ has valuation $e<2e$ there. For squarefree $b$ combine the prime multiplicative sections. |
| 3-7 | T | For odd $p$, a congruence-preserving function is Taylor iff it takes all progressions in each residue fibre to progressions. After subtracting the centre and dividing by $p$, the midpoint identity gives $h(2u)=2h(u)$ and then additivity. At $p=2$, $h(u,v)=uv$ preserves every such progression and fails additivity. |
| 4-5 | T | Two observations of a return difference give exactly $A^n-I$ up to a row swap. Its kernel determines history cells and the coordinate projections of the kernel determine risk. See B. |
| 4-6 | L | The nonperiodic zero set of a higher-degree counting excess and the threshold on the number of raw monomials come with no common argument or map of zero sets. A denominator and a digit budget cannot be identified by their names. |
| 4-7 | T | Pull the digit observable on the rational five-cycle back to $\mathbb Z/5$ by orbit indexing. Shift becomes translation. The digit word is a point mass, so $D=T-I$ satisfies $D^5 f=0$ but $D^4 f=\mathbf1$ over $\mathbb F_5$ by binomial expansion. This realizes the sharp cyclic difference exponent. |
| 5-6 | T | The high digit of the register $z\mapsto z+1$ has delay $b$ for ordinary representatives. Local changes of section combine into a delay-optimal observer by the Chinese remainder theorem. See A. |
| 5-7 | T | Send the surviving sensing rows to their frame operator. Counting minors and testing squared overlaps gives the sharp two-erasure criterion C. |
| 6-7 | T | Encoding words with digits $0,\ldots,h$, $h<b$, preserves and reflects integer progressions exactly when $2h<b$ for length at least two. A first nonzero digit residual then has magnitude below $b$ and cannot be divisible by $b$. At $k=\lceil b/2\rceil$, the progression $b-k,b,b+k$ has low-digit residual $b$. |

**Why 2-3 is intrinsic.** For a map $D:V\to W$ of finite free $R_{p^2}$-modules, filter $V/pV$ by the images of $D^{-1}(p^jW)$ for $j=0,1,2$ and take zero thereafter. Any commuting square induces a filtration-preserving map on the sources modulo $p$, compatibly with composition. For evaluation on the representative grid, changing to falling factorials gives the diagonal $\prod_i\alpha_i!$ followed by the unit triangular matrix of binomial coefficients. The resulting weights are exactly the clipped valuations in the table. This construction retains the layer dimensions even without a chosen ordering of the basis.

A scalar sum of leg weights loses feasibility as well. The sequences
$$
((0,1),(-1,1),(-1,1),(-1,0)),\qquad
((0,1),(-2,2),(-1,1),(-1,0))
$$
have totals $(1,0,0,-1)$. The first can pass through $(0,1),(1,0),(0,1)$, the second cannot pay 2 at its second step. The one-coordinate construction in 2-6 thus provides no general classification of multiple legs, powers or seam branches.

## 3. Theorem A: Jointly optimal carry length and observation delay

Let $r(s)$ be the least $r$ for which
$$
 C_s(x,y)=\sum_{j=1}^r f_j(x)g_j(y)\quad\text{in }R_b
$$
with arbitrary $R_b$-valued functions. This is inner rank over a ring. Write each state uniquely as $z=s(x)+by$ and observe $y$ at times $0,1,\ldots$ under $z\mapsto z+1$ on $R_{b^2}$. Let $k(s)$ be the first injective history length. Set $Q=\max_{p^e\parallel b}p^e$.

**Claim.** A single normalized section attains both minima
$$
 \min_s r(s)=Q-1,\qquad \min_s k(s)=\min(3,b).
$$
Ordinary representatives have $(r,k)=(b-1,b)$. The measurement is allowed to change with the section. The underlying states, dynamics and observation alphabet are fixed.

**Lower bound for length.** Fix $q=p^e\parallel b$, $m=b/q$. Set $h(u)=(s(mu)-mu)/b\bmod p$ for $0\le u<q$. Restriction to this subgroup gives
$$
 C_s(mu,mv)\equiv \left\lfloor\frac{u+v}{q}\right\rfloor+
 h(u)+h(v)-h([u+v]_q)\pmod p.
$$
The binomial functions $B_j(u)=\binom uj\bmod p$, $0\le j<q$, form a basis by unit triangularity. They are periodic modulo $q$ on nonnegative inputs since $(1+Z)^q=1+Z^q$ over $\mathbb F_p$. For $0\le u+v<2q$ the coefficient of $Z^q$ in $(1+Z)^{u+v}$ is the ordinary carry modulo $p$. Thus its expansion is
$$
 \sum_{j=1}^{q-1} B_j(u) B_{q-j}(v).
$$
Expanding $h$ in the same basis and using the binomial addition formula, its coboundary contributes only mixed terms of total index below $q$ since $h(0)=0$. The positive-index coefficient matrix has unit anti-diagonal with zeros beyond it. Its rank is $q-1$, unchanged by the invertible basis evaluation. Any $r$ separate products restrict and reduce to at most $r$ rank-one matrices. Maximize over $q$. For ordinary base $b$, the nonzero rows and columns of carry give a triangular matrix of size $b-1$ with diagonal ones after reversing the columns, so $b-1$ terms are necessary and sufficient.

**Upper bound for length.** Choose any local normalized section $s_q:R_q\to R_{q^2}$. Define $s$ by $s(x)\equiv s_q([x]_q)\bmod q^2$ for every component. Then
$$
 C_s(x,y)\equiv m^{-1} C_{s_q}([x]_q,[y]_q)\pmod q .
$$
Indeed the numerator is taken modulo $q^2$ before division by $q$, and $m$ is invertible modulo $q$. Expand each local table by its $q-1$ possible nonzero rows. Pad with zero products to $Q-1$, then combine the left functions separately and the right functions separately by the Chinese remainder theorem. The bound holds for **every** such componentwise choice.

**Delay.** The first symbol gives $y$. The next differences give consecutive symbols of the cyclic word
$$
 w_x=(s(x)+1-s(x+1))/b\bmod b,\qquad \sum_x w_x=1\bmod b .
$$
Conversely every such word arises by recursion starting with $s(0)=0$. Closure is exactly the sum constraint. A two-symbol history distinguishes the residues only if $w$ is a permutation. The sum of the residues is $0\bmod b$ for odd $b$ and $b/2\bmod b$ for even $b$, ruling this out for $b>2$. In fact every section reconstructs by time $b$. A window of length $b-1$ determines the missing increment by the sum. A nontrivial rotation fixing the word would repeat a shorter block a number of times dividing $b$ and greater than one, impossible for sum 1 modulo $b$. For ordinary digits the increment word has one 1 and $b-1$ zeros. Windows of length $b-1$ first distinguish all starts, giving delay $b$.

For $q=2$ use the ordinary local word. For $q>2$ start with $0,\ldots,q-1$ and replace $0$ for odd $q$, or $q/2$ for even $q$, by $1$. The sum is 1 modulo $q$. Only 1 repeats. Its two successors differ since a repeated successor would also have to be 1 and the two positions would form a closed cycle of length two. All adjacent ordered pairs therefore differ. Construct $s_q$ by the recursion. The global word reduces modulo $q$ to $m^{-1}w^{(q)}_{[x]_q}$. Two increments recover every local residue and hence $x$. This proves simultaneous optimality.

**Witness.** At $b=12$ a joint minimizer in residue order is
$$
 (0,97,14,27,16,113,126,43,32,81,142,59).
$$
The lower bound comes from the component 4. This construction changes neither ordinary digit sums nor the admissible lifts of a fixed tensor equation. In particular, the separable length here does not give an improved bound on $L_p^*$. The scalar tangent example in 1-3 identifies the lost step.

## 4. Theorem B: Information and error in a return difference

Use the matrix in entry 4 with $n\ge1$, $m\ge2$. Let $X=R_m^2$ have the uniform prior and dynamics $A$. Write
$$
 B=A^n-I=\begin{pmatrix}U_{n+1}-1&U_n\\U_n&U_{n-1}-1\end{pmatrix},
 \quad g=\gcd(U_n,U_{n-1}-1),\quad h=|\det B|/g,\quad
 s=\gcd(m,g),\quad t=\gcd(m,h).
$$
Observe $\pi(x)=e_2^t Bx\bmod m$ with alphabet its image. This observer records the difference between the second coordinate now and $n$ steps ahead, with future value taken first. It is a fixed linear function of the current state. The state space is the **whole** torus. Restricting to $\operatorname{Fix}(A^n)$ would make this observer constant.

**Claim.** For $k\ge2$,
$$
 D_1=m/s,\qquad D_k=m^2/(st),\qquad
 \Delta_1=1-t/m,\qquad \Delta_k=0,\qquad
 \Pr(\text{optimal exact identification})=1/(st).
$$
Embed each coordinate by its representative in $\{0,\ldots,m-1\}$. The minimum expected sum of squared coordinate errors with unconstrained estimates is
$$
 \mathcal E_k=\frac{m^2}{6}\left(1-\frac1{t^2}\right).
$$

**Proof.** The recurrence gives the displayed matrix. The roots of $z^2-az-1$ have absolute values above and below one, so $B$ is nonsingular over $\mathbb Q$. Both columns and both rows have content $g$, by $U_{n+1}-1=aU_n+U_{n-1}-1$. The Smith factors are therefore $g,h$. As $AB=BA$ and $e_2^t A=e_1^t$, the first two readings equal the rows of $B$ in reverse order. All subsequent readings factor through $Bx$. Thus history cells are cosets of $K=\ker(B\bmod m)$, of size $st$ by Smith reduction. The first row of the observer has image of size $m/s$. Every initial symbol has $m/t$ equiprobable continuations by equal coset sizes. This proves the counting and collision claims.

On either coordinate axis $K$ has $s$ elements by column content. Each projection of $K$ thus has size $t$. In any coset the marginal in each coordinate is uniform on an arithmetic progression of length $t$ and spacing $m/t$. Its mean minimizes expected squared loss by completing the square. The variance is $(m/t)^2(t^2-1)/12$ by summing squares. Adding the two variances requires no independence. A different embedding or a circular loss would require a different calculation.

**Separation.** Take $m=4$. For $(a,n)=(1,3)$ and $(4,1)$ the matrices $A^n$ are respectively
$$
 \begin{pmatrix}3&2\\2&1\end{pmatrix},
 \qquad \begin{pmatrix}4&1\\1&0\end{pmatrix}.
$$
Both have characteristic polynomial $z^2-4z-1$, so all their power traces agree by the same recurrence. Both have four fixed points modulo 4.

| $(a,n)$ | $(g,h)$ | $D_1$ | $D_2$ | $\Delta_1$ | $\mathcal E_2$ |
|---|---|---:|---:|---:|---:|
| $(1,3)$ | $(2,2)$ | 2 | 4 | $1/2$ | $2$ |
| $(4,1)$ | $(1,4)$ | 4 | 4 | $0$ | $5/2$ |

The second system predicts perfectly at the first step and still has four possible initial states per complete history. A single scalar count also misses the error. A family of counts repairs this loss for the Smith factors. For each prime $p$, the base-$p$ logarithm of the fixed count modulo $p^j$ is $\min(j,v_p(g))+\min(j,v_p(h))$. Its first differences count valuations at least $j$, recovering both factors prime by prime. These counts are traces on permutation representations, distinct from the two-dimensional power traces.

**Period check for 4-7.** Let $\lambda=3722/2705$ and $T(x)=\{\lambda x\}$ on $[0,1)$. A positive periodic orbit has at least one digit 1. Rotating a length-$k$ word to start with 1 forces the starting value to be at least $\lambda^{k-1}/(\lambda^k-1)$ by iterating the recurrence. Therefore $\lambda^{k-1}(\lambda-1)>1$ is necessary. The signs at $k=4,5$ are negative and positive, respectively. At $k=5$, $x=1/(\lambda^5-1)$ has word $00001$, which is primitive. This calculation concerns the rational interval map alone. The higher-degree obstruction to an eventual quasi-polynomial concerns variation with the mesh denominator.

## 5. Theorem C: Worst amplification after two erasures

Let $u_1,\ldots,u_N$ be unit vectors in $\mathbb R^d$ or $\mathbb C^d$, with $d\ge2$, $N\ge d+2$. Their adjoints are sensing rows. Put $G=\sum_i u_i u_i^*$ and $G_{ij}=G-u_i u_i^*-u_j u_j^*$. Define $E_{ij}=\operatorname{tr}(G_{ij}^{-1})$, with value $+\infty$ at singularity.

For a surviving row matrix $V$ of full column rank, $E_{ij}$ is the mean squared error of least squares with zero-mean additive noise of identity covariance. Indeed $R=G_{ij}^{-1}V^*$ satisfies $RV=I$ and $RR^*=G_{ij}^{-1}$. If the noise has mean $\mu$ and the same covariance, the error becomes $E_{ij}+\|R\mu\|^2$. For example, erase one copy of each coordinate from two copies of the standard basis in dimension two. With $V=I_2$ and $\mu=(1,0)^t$ the error is $3$ while $E_{ij}=2$. The infinite loss at singularity records failure of unique reconstruction.

**Claim.**
$$
 \max_{i<j} E_{ij}\ \ge\
 \frac{N-d+1}{N-d-1}\frac{d^2}{N}.
$$
Equality holds exactly for an equiangular tight frame, meaning $G=(N/d)I$ and all off-diagonal squared overlaps equal $(N-d)/(d(N-1))$.

**Proof.** Singular erasures give strict inequality. Otherwise let $e_r$ denote the sum of principal minors of order $r$. By applying Cauchy-Binet to each principal minor, every squared $r$-row minor occurs for exactly $\binom{N-r}{2}$ choices of erased rows. Hence
$$
 \sum_{i<j} e_r(G_{ij})=\binom{N-r}{2}e_r(G).
$$
Use $r=d-1,d$ and $e_{d-1}(H)/\det H=\operatorname{tr}(H^{-1})$. The mean of the $E_{ij}$ weighted by $\det G_{ij}$ equals
$$
 \frac{N-d+1}{N-d-1}\operatorname{tr}(G^{-1}).
$$
Since $\operatorname{tr}G=N$, Cauchy-Schwarz on its eigenvalues gives $\operatorname{tr}(G^{-1})\ge d^2/N$, with equality exactly for tightness. The maximum equals the weighted mean only if all losses agree.

In the tight case put $\alpha=N/d$. The two removed vectors have Gram eigenvalues $1\pm|\langle u_i,u_j\rangle|$. Including a zero eigenvalue if they are dependent gives
$$
 E_{ij}=\frac{d-2}{\alpha}
 +\frac{2(\alpha-1)}{(\alpha-1)^2-|\langle u_i,u_j\rangle|^2}.
$$
This is strictly increasing in squared overlap on the nonsingular range. Equal overlaps must have the displayed value by expanding $\operatorname{tr}(G^2)$. Conversely that value is below $(\alpha-1)^2$ when $N>d+1$, so all erasures of such a frame are nonsingular and equal. This proves both directions.

**Tests.** At $N=36,d=6$ the overlap is $1/7$ and the bound is $31/29$. A complex family attaining it is precisely a symmetric informationally complete family of lines. This characterization requires no choice of symmetry group. Six copies of each coordinate have worst value $1/4+5/6=13/12$. Two copies of each coordinate in dimension two can lose rank entirely.

An independent equality witness uses the ten two-element subsets of a five-element set. Take the symmetric matrix $H$ with diagonal 3 and off-diagonal $+1$ for intersecting pairs, $-1$ otherwise. Direct multiplication gives $H^2=6H$. Thus $H/3$ is a positive Gram matrix of rank five and unit diagonal. All 45 erasures give $15/4$. For an eight-row survivor set $S$ the checker computes $3e_4(H_S)/e_5(H_S)$ since the nonzero Gram and frame eigenvalues coincide. No irrational coordinates are needed.

## 6. What would falsify the transfers

| Test | Refuting observation | Boundary that matters |
|---|---|---|
| A | A normalized section in base 12 of length at most 2, a two-reading inverse, or a collision at three readings for the listed section | Inputs range independently over all residues. Charging for the implementation of the section would change the optimization problem. |
| B | A history cell with a different size from $st$, or either coordinate taking fewer than $t$ distinct values inside one | This uses a uniform prior, standard representatives, and the particular return-difference sensor. |
| C | A full-rank unit frame with worst loss below the bound, or a non-equiangular equality case | The loss is the trace of the inverse after a known pair of erasures. Unknown corrupted rows pose a different estimation question. |

**Why the factorial shortcut fails.** The mixed terms of $C_\tau$ are
$$
 -\sum_{i=1}^{p-1}\frac{\binom pi}{p}x^iy^{p-i}\pmod p.
$$
Every coefficient is nonzero modulo $p$ since $\binom pi/p=\binom{p-1}{i-1}/i$. Each leading mixed index has **zero** factorial valuation, as both exponents lie below $p$. The change to falling factorials is unit triangular and cannot move a leading term into a single index of size $p$. Even an exact rank for the scalar table precedes quotienting by the image of the factor derivative. For a prescribed multiplication tensor one must subtract the target before division. The derivative acts by summing the three replacements $(\dot x_i,y_i,z_i)$, $(x_i,\dot y_i,z_i)$, $(x_i,y_i,\dot z_i)$ as tensors over all terms. All products of two perturbations carry a factor $p^2$ and vanish. For the shortest nonlifting zero sum $L_p^*$, these transfers leave the reported $14\le L_3^*\le32$ and $L_p^*\le(5+o(1))\log p/\log\log p$ unchanged.

**Additional rejected identifications.** The folded-seam bound $C<2.503256895$ requires range and integral inequalities beyond the progression relation in 1-7. The four-side obstruction in the specified homothety class of the worm problem concerns supports of a polygon. The repetition bound $5/2\to2$ in the subset-sum problem uses an integral cut. The conditional 99-vertex graph bounds use incidence restrictions, while the order-144 tiling calculation excludes zero masks. No identification of those certificates with leg multiplicities or a universal carry count is used here. Nor does a trace pairing on a finite matrix algebra construct a functor between the two geometric definitions of a shtuka.

## 7. Evidence and reproduction

The three staged full texts used are *Ternary Witt carries, prime-dependent thresholds and matrix multiplication* (lifting equation and fixed targets), *Weak combinators, first jets over a length-two ring, and Witt carry* (§§4, 6-8), and *Exact equilibrium, finite reconstruction, and observer inversion* (§§1-2, 4-6). The duodecimal audit receipt motivates the small-budget question. Its search targets are not hypotheses of the proofs.

The remaining receipts identify studies. I consulted the linked [realization and trace study](https://github.com/Foundation-0/math0/pull/574), [leg and lattice study](https://github.com/Foundation-0/math0/pull/578), [higher clocks study](https://github.com/Foundation-0/math0/pull/576) and [progression, worm and cyclic difference study](https://github.com/Foundation-0/math0/pull/579) for the definitions and scope used above. The [subset-sum](https://github.com/Foundation-0/math0/pull/577), [graph and tiling](https://github.com/Foundation-0/math0/pull/573) and [SIC](https://github.com/Foundation-0/math0/pull/580) study summaries supply context. These references report their own certificates. This atlas does not recertify the original large searches or the six-dimensional fiducial.

Run [verify_operator_atlas.py](verify_operator_atlas.py) with a standard Python 3 interpreter. It has no input files or external dependencies. It checks the CRT factorizations and delays through base 36, all normalized sections through base 5, 550 modular return observers, positive periodic words through length five, 45 exact equality erasures, 630 repeated-basis controls and small algebraic boundary examples. Its arithmetic uses integers and rational fractions. The proofs above supply the general quantifiers.
