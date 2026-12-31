# When quotient laws commute

## Three exact transfers and the limits of a common defect

A family of linear probes can hide every Witt carry. Among distinct projective probes in at least three variables the first cancellation takes **seven probes in characteristic two and $3p$ in odd characteristic**. Even complete cancellation leaves a separate lifting question. A ternary sum of fifteen cubes lifts modulo nine with independently moving factors and fails with tied factors. Dimension four is minimal for this separation under projective distinctness.

For a quadratic return clock, **one fixed coordinate is optimal for every sampling schedule**. A gcd gives its residual ambiguity and the least period of that ambiguity in the modulus. For two observable linear systems, the signed parts of the relative positions of their kernel flags give **the exact cumulative rank gains from combining observations**.

The theorems below are deductions within these models. No historical priority is claimed. Their proofs cover arbitrary parameters. The programs certify finite instances, rank calculations, small exhaustions and counterexamples by exact arithmetic.

## Theorem A. The comparison and its zero tests

Fix a diagram $\mathcal X$ of fine sets $X_i$, comparison objects $Y_i$, maps $\pi_i:X_i\to Y_i$, and paired laws $\Phi=(f,F)$ with $f:X_i\to X_j$, $F:Y_i\to Y_j$. Products serve as sources for operations of several arguments. When $Y_j$ is an abelian group put

$$
 \delta_\pi(f,F)=F\pi_i-\pi_j f.
$$

This vanishes exactly for a commuting square. When the next coarse arrow $G$ is additive, insertion of $G\pi_j f$ gives the composition law

$$
 \delta_\pi(gf,GF)=G\delta_\pi(f,F)+\delta_\pi(g,G) f .
$$

Intertwining maps of diagrams carry the residual to the residual if the map on the final comparison group is additive. This follows by applying it to the two summands. Without additivity one must keep both endpoints of the difference. Already $2^2-1^2\ne(2-1)^2$.

For an unspecified coarse law and surjective $\pi_i$, form the relation of pairs $x\sim x'$ in one fibre. Write $h=\pi_j f$. The descent test is $D(x,x')=h(x)-h(x')$, with $D(x,x')+D(x',x'')=D(x,x'')$. It vanishes precisely when the unique rule $F(\pi_i x)=h(x)$ is well defined. Sets admit this test after the injective embedding into the free abelian group on their elements. In vector spaces with linear maps this is the restriction $h|_{\ker\pi_i}$. In the other direction, a comparison may be a **section** of a quotient. It measures the cost of choosing representatives.

The composition and fibre identities have different domains. The additive two-input cocycle below requires the extra hypotheses of a central extension. Ranks, squared losses and multisets are invariants of comparison maps. They need not themselves obey a cocycle identity.

### A1. Arithmetic sections, first jets and factor lifts

Let $b\ge2$, $R_b=\mathbb Z/b^2$, $k_b=\mathbb Z/b$. Reduction is a ring homomorphism with zero commutation defect. A normalized section $s:k_b\to R_b$ has

$$
 c_s(x,y)=(s(x)+s(y)-s(x+y))/b\pmod b .
$$

Division means the inverse of $k_b\simeq bR_b$, performed on divisible integer representatives. The square commutes at a pair iff $c_s=0$ there. Every nonzero error has additive order $b/\gcd(b,c_s)$ in $bR_b$. Associativity gives
$c_s(x,y)+c_s(x+y,z)=c_s(y,z)+c_s(x,y+z)$.
Changing $s$ by $bu$ adds $u(x)+u(y)-u(x+y)$. Summing $c_s(x,1)$ over the $b$ inputs telescopes to $1\bmod b$. No normalized section has zero error everywhere.

For a prime $p$, put $k=\mathbb F_p,\ R=R_p$ and $\tau(x)=\tilde x^p\bmod p^2$. A change by $p$ in the lift disappears after powering. The section is multiplicative and

$$
 \kappa(x,y)=c_\tau(x,y)=-\sum_{j=1}^{p-1}
                  \frac{\binom pj}{p}x^j y^{p-j}.
$$

For polynomials on $R^d$, differences within a fibre satisfy
$f(a+ph)-f(a)=p\nabla f(a)h\bmod p^2$ since all higher terms contain $p^2$. Thus the derivative along $pR$ descends to polynomial functions. Its nonzero values have order $p$. For functions preserving residues the precise first-jet test is that the divided increment at each chosen fibre centre is $k$-linear in $h$. This is necessary and sufficient for an affine first-order law throughout each fibre by subtraction.

For the polynomial evaluation map, the falling factorial basis indexed by $0\le\alpha_i<p^2$ has columns
$\prod_i\binom{x_i}{\alpha_i}\prod_i\alpha_i!$.
Higher falling factorials vanish everywhere and the basis changes are unit triangular. The binomial matrix is unit lower triangular. The diagonal valuations are
$\nu_\alpha=\sum_i\lfloor\alpha_i/p\rfloor$
by counting multiples of $p$. A coefficient $u$ disappears exactly when $p^{\max(0,2-\nu_\alpha)}\mid u$, in these coordinates. Each column contributes a cyclic summand of order $p^{\max(0,2-\nu_\alpha)}$. For $d$ variables the counts at valuations zero and one are $p^d,dp^d$. These unit and nonunit factorials are essential in the polarization argument below.

For a list $S$ of tensor factors, let $f(S)=\sum_i x_i\otimes y_i\otimes z_i$ and prescribe an integer target $M\equiv f(S)\pmod p$. The first obstruction is the class

$$
 [K]=[(f(\widehat S)-M)/p]\quad\text{in}\quad
 \operatorname{coker} J,\qquad J=df_S \text{ over }k .
$$

Indeed a change by $ph$ adds precisely $Jh$ to the divided error. With $m$ correction parameters, the number of lifts in the given residues is zero for a nonzero class and $p^{m-\operatorname{rank}J}$ otherwise. Every nonzero class has order $p$. A tied factor means that the three variations must agree. This changes the domain of $J$.

### A2. Decreasing flags and trace tests

Use finite decreasing flags with $P^0=Q^0=V$ and zero tails. Set $r_{ab}=\dim(P^a\cap Q^b)$ and

$$
 m_{ab}=r_{ab}-r_{a+1,b}-r_{a,b+1}+r_{a+1,b+1}.
$$

This counts the dimension remaining in the intersection after quotienting by the sum of its two successors. Choosing bases for the successive complements, from largest indices down, spans each intersection by induction. The count telescopes to $\dim V$, giving a common adapted basis. Define $\mathrm{pos}(P,Q)$ to contain $b-a$ with multiplicity $m_{ab}$. For every $i$ compare $P^i\to V/Q^i$ and $Q^i\to V/P^i$. The sum of the two ranks over $i\ge1$ is

$$
 L(P,Q)=\sum_{a,b}|a-b|m_{ab}.
$$

Indeed each basis direction contributes at exactly the levels between its two weights. All maps vanish iff $P=Q$, equivalently iff every relative difference is zero. The loss is a nonnegative integer, and it is even whenever the two weight totals agree. The signed sum only records their difference.

For a linear realization $u:A\to E$, let $u':A'\to E'$ give the reverse tests with compatible trace pairing $\tau$. Write $B=uA,\ B'=u'A'$ and $N=\ker(u'^*\tau u)$, using $\tau:E\to(E')^*$. The realization $u$ descends to $A/N$ exactly when $u(N)=0$. In fact

$$
 \ker u\subseteq N,\qquad
 N/\ker u\simeq B\cap(B')^\perp,\qquad
 \dim u(N)=\operatorname{rank}u-\operatorname{rank}(u'^*\tau u).
$$

These follow by testing against every reverse image. The integer on the right measures the failure of descent. Fullness instead asks whether $E/B=0$. These are finite linear tests with specified reverse maps. No reconstruction of geometric objects from trace data is assumed.

### A3. Prediction, inversion and exact loss

For a permutation of $N$ states with a surjective observation, let $w$ range over realised histories of length $k$. Let $n_w,n_{wj}$ count states giving that word and its extensions by symbol $j$. Sample a history with probability $n_w/N$, then draw two states independently and uniformly from its fibre. The **collision defect** is the probability that their next symbols disagree

$$
 \Delta_k=\frac{2}{N}\sum_w\frac{\sum_{i<j}n_{wi}n_{wj}}{n_w}.
$$

This follows by expanding $n_w^2$. It is zero iff every realised word has one successor, the descent criterion for prediction. Otherwise it is at least $1/N$, since even a single split of $s\ge2$ states contributes at least $2(s-1)/(Ns)$. Inversion at depth $k$ instead requires $\sum_w\binom{n_w}{2}=0$, the exact count of indistinguishable unordered pairs.

For a rational linear observer with state map $M$ and sensor $O$, the delay stack $A_k$ has rows from $OM^i$, $0\le i<k$. Its hidden subspace $K_k$ has dimension $d-\operatorname{rank} A_k$. Its vanishing is equivalent to a left inverse. Cayley-Hamilton gives $K_k=K_d$ for $k\ge d$. A rank plateau gives invariance of the accumulated row space under multiplication by $M$, hence no later gain.

### A4. Radix powers

For a nonnegative integer $n=\sum d_i b^i$ and positive $k$, let $a_j$ be the coefficients of $(\sum d_i X^i)^k$. Set $c_{-1}=0$ and normalize by
$a_j+c_{j-1}=e_j+bc_j,\ 0\le e_j<b$, continuing with zero input until no carry remains. Evaluation at $b$ is unchanged. The other evaluation, at one, has the exact defect

$$
 s_b(n)^k-s_b(n^k)=(b-1)\sum_j c_j .
$$

Consequently vanishing is equivalent to every raw column being below $b$. The same proof works for any nonnegative raw list. Mass below $b$ guarantees vanishing. Mass at least $b$ permits coupling and has no converse. A final digit sum below $b$ also says nothing decisive about earlier carries. For $k=2,b=3$, both $n=2$ and $n=4$ have raw mass four. Their raw columns are $(4)$ and $(1,2,1)$, with losses two and zero. In particular the first square has final digit sum two.

## Theorem B1. How many linear probes hide a carry?

Take nonzero forms $\ell_i$ on $k^r$, weights $w_i\in k^\times$, and the numerical matrix indexed by $x,y\in k^r$

$$
 C(x,y)=\sum_i w_i\kappa(\ell_i x,\ell_i y),\qquad
 T=\sum_i w_i\ell_i^{\otimes p}.
$$

Equivalently $pC$ is the additivity defect of $x\mapsto\sum_i\tilde w_i\tau(\ell_i x)$ in $R$. This realizes the transfer by pullback along each probe and summation on the output. Precomposition by a linear map pulls back both the carry and the tensor, with $p$ copies of the map on the latter.

**Exact rank.** Write $T_{j,p-j}$ for the matrix obtained by grouping the first $j$ slots against the remaining slots. Then

$$
 \operatorname{rank}_k C=\sum_{j=1}^{p-1}\operatorname{rank}_k T_{j,p-j}.
$$

In particular $C=0$ iff $T=0$. A nonzero $C$ has rank at least $p-1$. If its low output $\sum w_i\ell_i$ vanishes, the nonzero rank is at least $2(p-1)$. Both bounds are attained.

**Proof.** For each $j$, remove duplicated rows and columns indexed by permutations of a multi-index. This preserves rank. The expansion of the carry in A1 places these entries in bidegree $(j,p-j)$, scaled on each side by nonzero multinomial coefficients and overall by $-\binom pj/p$, a unit modulo $p$. Both factorial degrees are below $p$. On the grid $k^r$ the monomials of degrees $1,\ldots,p-1$ together are independent. Successive univariate interpolation proves this since every individual degree is below $p$. Thus evaluation on the left and right preserves the coefficient rank. Ordering the column degrees backwards makes the matrix block diagonal.

A nonzero tensor has nonzero rank in every flattening. If one rank were one, its formal evaluation on the diagonal would be the product of two nonzero polynomials of degrees $j,p-j$. Each factor is nonzero because it is symmetric within its own slots and the corresponding multinomial coefficients are units. But the diagonal polynomial is $\sum_i w_i(\ell_i X)^p=(\sum_i w_i\ell_i X)^p$. This contradicts vanishing low output.

One probe attains the first bound. For the second take the forms $(1,t)$, $t\in k$, all with weight one, adding $(0,1)$ for $p=2$. The low output is zero. Power sums show only the entries having exactly one first coordinate and $p-1$ second coordinates survive. In each flattening the first coordinate can be on either side, giving rank two. $\square$

### The sharp support threshold

Require pairwise distinct projective directions. For $r\le2$ no nonempty cancellation exists. For $r\ge3$ the smallest nonempty family with $C=0$ has size

$$
 d_p=\begin{cases}7 & p=2,\\3p & p\text{ odd}.\end{cases}
$$

**Proof.** In a projective line, isolate one point by a homogeneous product of linear forms, one vanishing on each other point but nonzero on the chosen point. There are at most $p$ other points. Pad to degree $p$ with a form nonzero there. Contracting the tensor proves the claim, with the same argument in dimension one.

A smaller counterexample above dimension three would project to one in dimension three. Fix a support point. At least $p^2+p+1$ lines pass through it, more than the number of other support points. Choose a line meeting no other support and project from another point on that line, quotienting the space of forms by its one-dimensional span. The chosen support point stays isolated and nonzero. Combine proportional images with their scalar to the $p$-th power and discard zero weights. The relation survives, with no increase in support. Repeat.

In dimension three extend the weights to a function on the cone by
$F(\lambda\ell_i)=\lambda^{-p}w_i$ for $\lambda\ne0$, zero off the support away from the origin. For odd $p$ set $F(0)=0$. For $p=2$ set $F(0)=\sum_i w_i$. Then

$$
 \sum_{x\in k^3} F(x)x^\alpha=0\qquad (|\alpha|\le p).
$$

For odd $p$ the scalar sum kills all degrees except $1,p$. Degree $p$ is the tensor relation and degree one uses $x_j^p=x_j$. For $p=2$ the origin handles the constant and the same two degrees remain.

Represent $F$ uniquely with per-variable degrees at most $p-1$. Its total degree is at most $3(p-1)-p-1$. Indeed for a top monomial $X^\gamma$ of larger degree test against $X^{(p-1)\mathbf 1-\gamma}$. In the sum over the field each variable must have positive exponent divisible by $p-1$ to contribute. Only the chosen term can do so by maximality of total degree. Its coefficient times $(-1)^3$ cannot vanish.

For $p=2$ this leaves a nonzero constant and hence all seven directions. For odd $p$, scalar homogeneity restricts degrees to $p-2\bmod(p-1)$. Only degree $p-2$ remains. A nonzero homogeneous polynomial of degree $e=p-2$ has at most $ep+1$ zeros in the projective plane. If it vanishes on a whole line it contains the line factor by binary interpolation. Off that line the residual polynomial has at most $(e-1)p$ affine zeros by the elementary polynomial root bound. To see this, write the residual polynomial as a polynomial of degree $j$ in the second variable. The leading coefficient has degree at most $e-1-j$ in the first. At most $e-1-j$ exceptional slices lose that coefficient and the other slices have at most $j$ roots. If there is no such line, count along the $p+1$ lines through any zero, each contributing at most $e-1$ additional zeros. The conclusion follows also when there is no zero. Subtracting from $p^2+p+1$ leaves at least $3p$.

For odd $p$ take $(1,a,b)$ with $a=0,1,2$, respective weights $1,-2,1$, and every $b\in k$. Summing monomials of degree $p$ over $b$ leaves only exponent $p-1$ in $b$. The residual affine function of $a$ is killed by the second difference. In the binary case summing any quadratic monomial over all seven nonzero points gives zero. Embedding these families proves sharpness. $\square$

### A lift that distinguishes tied and independent factors

Over $\mathbb F_3$, weights can be absorbed into the vector of a cube since $w^3=w$. Every cancellation of projectively distinct nonzero cubes in dimension at most three lifts as a sum of cubes modulo nine. There is a dimension-four cancellation on fifteen directions which lifts as a sum of independent triples and admits no tied lift.

**Proof.** In dimension three the cone polynomial above is linear, say $L$. Absorbing the weight gives the unique representative with $L(v)=1$ on each supported direction. Thus after a basis change the nonempty family is precisely $(1,a,b)$ for all $a,b$. Lift using representatives $0,1,-1$. The diagonal cube sums are $9,0,0$. The squares $v^{\otimes2}$ span the symmetric matrices because a quadratic vanishing on this chart is zero by interpolation. The tied derivative sends a variation $h$ to the sum of the three placements of $h$ against $v^{\otimes2}$. Its image contains every off-diagonal symmetric orbit sum. For indices $i,i,j$ use the square $e_i^{\otimes2}$ and $h=e_j$. For three distinct indices use the symmetric cross term in two of them and $h$ in the third. Diagonal entries of the derivative are zero. Thus the whole divided error is correctable. Lifting a basis change by any integer matrix with that reduction preserves the result.

In dimension four start with the two charts
$(1,a,b,0),(a,1,0,b)$ for $a,b\in\mathbb F_3$.
Merge proportional rows by summing them and discard zero. One opposite pair disappears and a common row $(1,1,0,0)$ doubles. The resulting fifteen projectively distinct rows still have zero cubic tensor over the field. The diagonal sums of cubes modulo nine are $(6,6,0,0)$. Indeed the original charts have zero diagonal sums modulo nine and replacing two ones by the representative $-1$ changes their sum of cubes by $-3$. A change of lift by three cannot affect a cube modulo nine.

For independent factors the $64\times180$ derivative has rank 60. To see this, the squares span the nine-dimensional symmetric space missing only the cross term between indices 3 and 4. Each chart retains eight of its nine directions. A quadratic vanishing at eight vanishes at the ninth because its sum on the affine plane is zero by the power sums, and then interpolation applies. The two symmetric spaces on indices $1,2,3$ and $1,2,4$ give the stated span. A trilinear annihilator must therefore change sign under exchanges of any two labels except possibly 3 and 4, and vanish on repeats. With three distinct labels the exceptional exchange is a product of three exchanges using the third label. Thus the annihilator consists of alternating forms, of dimension four. These kill the symmetric divided error. The verifier constructs an actual independent lift, checks all 64 coordinates modulo nine and finds ranks $16,17$ for the tied derivative and its augmentation. This separates two deformation problems. It does not change the unrestricted minimum length of obstructed tensor cancellations. $\square$

## Theorem B2. Optimal sampling on a return grid

Let $a,n\ge1$, $q\ge1$, and $0\in S\subset\mathbb Z_{\ge0}$ be a finite schedule. Use column states and put

$$
 A=\begin{pmatrix}a&1\\1&0\end{pmatrix},\quad
 U_0=0,\ U_1=1,\ U_{j+2}=aU_{j+1}+U_j,\quad
 H_q=\ker(A^n-I\bmod q).
$$

These are residue states returning at time $n$, with shorter periods allowed. Define

$$
 g=g_n=\gcd(U_n,U_{n-1}-1),\quad
 h=|\det(A^n-I)|/g,\quad c=\gcd(g,U_t:t\in S).
$$

For a **single fixed linear row** $l$ over $\mathbb Z/q$, observe $(l A^t x)_{t\in S}$ on $H_q$. All nonempty fibres have the same size. The minimum possible size, the maximum possible number of words, and their respective **least periods in $q$** are

| Quantity | Exact value | Least period |
|---|---|---|
| Minimum fibre size | $\gcd(q,c)$ | $c$ |
| Maximum word count | $\gcd(q,g)\gcd(q,h)/\gcd(q,c)$ | $h$ |

The row $e_1=(1,0)$ attains both values for every schedule. For fixed $a,q$, a row $l=(u,v)$ attains the minimum for every $n,S$ iff $\gcd(q,u^2-auv-v^2)=1$.

**Proof.** Induction gives $A^t=U_t A+U_{t-1}I$ for $t\ge1$. The gcd of the entries of $A^n-I$ is $g$. The two real eigenvalues of $A$ have absolute values above and below one respectively, so the determinant in the formula for $h$ is nonzero. Smith reduction gives diagonal entries $g,h$ with $g\mid h$. Thus $|H_q|=\gcd(q,g)\gcd(q,h)$.

A difference hidden from $e_1$ at time zero has form $(0,y)$. Membership in $H_q$ imposes $U_n y=(U_{n-1}-1)y=0\bmod q$. A later sample adds precisely $U_t y=0\bmod q$. The common solutions are the multiples of $q/d$ with $d=\gcd(q,c)$. This proves attainment.

For optimality, $H_q$ contains the subgroup $(q/d)(\mathbb Z/d)^2$ and every sampled power acts by a scalar on it. Any single row takes at most $d$ values there, so at least $d$ elements remain hidden, with kernel size divisible by $d$. The fibres on the full return set are cosets of the kernel. This proves the two extremal formulas.

For the sensor criterion use the coordinate change with rows $l,\ lA-a l$, namely
$B=\left(\begin{smallmatrix}u&v\\v&u-av\end{smallmatrix}\right)$.
It commutes with $A$, has first row $l$, and is invertible iff the displayed gcd is one. It then permutes $H_q$. For necessity take $n$ equal to the finite order of $A\bmod q$, so $H_q$ is the whole grid, and sample at $0,1$. The two rows $l,lA$ have determinant $u^2-auv-v^2$. A nonunit precludes injection while $e_1$ is injective at these times.

Both claimed periods follow first as upper bounds from divisibility $c\mid g\mid h$. The minimum fibre size is maximal exactly on multiples of $c$. The ratio $\gcd(q,g)/\gcd(q,c)$ divides $g/c$ prime by prime. Thus the maximum word count reaches $hg/c$ exactly on multiples of $h$. A period must preserve each corresponding set of maxima. This proves minimality, even for eventual periods. $\square$

**Consequences.** For $e_1$ a new sample reducing the fibre from $d$ to $d'$ splits every old fibre into $d/d'$ equal classes. Under uniform sampling on the return set, the collision defect is exactly $1-d'/d$. Recovery is possible iff the final gcd is one. At uniform stride $s$ there is no gain beyond times $0,s$ since every power of $A^s$ lies in the span of $I,A^s$ by its quadratic identity. At $a=1,n=3,q=2$, stride one recovers all four states and stride three leaves two possibilities per word. At $a=2,n=2,q=2$, the primitive row $(1,1)$ leaves two possibilities at times $0,1$, where the optimum is one.

The functions of $q$ above are degree-zero quasipolynomials. When their least period exceeds one, neither can be the counting function of dilations of a single closed rational polytope. Positive-dimensional polytopes contain a nontrivial rational segment and have unbounded counts along multiples of a common denominator. A point has at most one lattice point per dilation. These functions are always positive and attain a value greater than one in the nonconstant case. This statement is confined to fixed $n,S$.

## Theorem B3. Rank gained by combining observations

For two observable systems on a common $d$-dimensional initial state space let $P^k,Q^k$ be their length-$k$ delay kernels, starting with the whole space at zero. Let $R_P(k),R_Q(k),R_{PQ}(k)$ be the ranks of the first, second and stacked histories. For $z_+=\max(z,0)$,

$$
 \sum_{k=1}^d (R_{PQ}(k)-R_P(k))=\sum_{s\in\mathrm{pos}(P,Q)}(-s)_+,\qquad
 \sum_{k=1}^d (R_{PQ}(k)-R_Q(k))=\sum_{s\in\mathrm{pos}(P,Q)}s_+.
$$

**Proof.** These are flags by observability and the cutoff in A3. The first gain at time $k$ equals $\dim P^k-\dim(P^k\cap Q^k)$, the rank of the quotient map $P^k\to V/Q^k$. A basis direction of weights $a,b$ contributes precisely at $b<k\le a$. Sum and interchange the two flags. Thus the sum of the two gains is $L(P,Q)$. No simultaneous splitting of three flags is used. $\square$

For the cyclic permutation of three coordinates, each coordinate sensor alone has ranks $1,2,3$. Two distinct coordinate sensors have ranks $2,3,3$ together. Both cumulative gains are two. Repeating the same sensor gives zero gains. Individual rank profiles alone therefore cannot determine the benefit of combining sensors.

## Theorem C. Sharp boundaries

**Section versus quotient.** The smallest nontrivial base is two. At $1+1$ addition commutes with reduction while the section has carry one. Even the ordinary and Witt sections differ. They coincide at two but at three the pair $(1,1)$ has ordinary carry zero and Witt carry one. Hence no zero-reflecting identification of raw reduction with section error is possible. The formal derivative into the entire ring has a separate descent failure. The polynomial $p(X^p-X)$ vanishes everywhere modulo $p^2$ and has constant derivative $-p$ there. At $p=2$ this is a quadratic example of smallest possible degree, since evaluation at zero and one detects an affine polynomial.

**Signed balance versus positions.** Two distinct lines in a plane with weights zero and one give position $(-1,1)$ and signed sum zero. No one-dimensional pair has a nontrivial balanced position. Moreover, for three successive line flags $P,Q,R$ the two adjacent multisets can both be $(-1,1)$ with either $R=P$ or $R$ a third distinct line. The final multiset is respectively $(0,0)$ or $(-1,1)$. The binary plane already has three lines. Thus there is no composition law on difference multisets alone recovering the endpoint position. In dimension one ordinary addition works.

**Trace versus fullness.** In the rational plane, scalars and diagonal matrices have nondegenerate ordinary trace pairings of ranks one and two. The scalar image inside the diagonal target still misses one dimension. Conversely the full image in the specified algebra $\langle I,E_{12}\rangle$ has trace Gram matrix $\operatorname{diag}(2,0)$, hence nonzero radical. Dimension one admits neither failure for unital rational subalgebras of endomorphisms with this pairing.

**Prediction versus identification.** With two states and one colour the identity map gives zero prediction error with two hidden states. This is the smallest possible proper quotient. Requiring at least two colours gives the smallest example on three states, coloured $0,0,1$. Identity dynamics still predict perfectly. On the three-cycle the same colouring gives collision defect $1/3$ and all two-letter histories are distinct. This attains the positive lower bound of A3.

**Radix mass versus location.** In the smallest base at the first possible mass, the columns $(2)$ and $(1,1)$ lose one and zero respectively. The normalization law therefore cannot factor through total mass. For the square examples in A4 this distinction persists on actual powers.

**Return torsion versus greedy dynamics.** For the rational greedy map $x\mapsto\beta x-\lfloor\beta x\rfloor$ with $\beta=3722/2705$, a positive periodic word must contain a one. Rotating it to start there gives $x\ge\beta^{k-1}/(\beta^k-1)$, so $\beta^{k-1}(\beta-1)>1$ is necessary. With $a=3722,b=2705$, the signs of $a^{k-1}(a-b)-b^k$ at $k=4,5$ are negative and positive respectively. A single one at length five meets the strict bound at every rotation, giving least positive period five. The verifier counts $1,1,1,1,6$ fixed points including zero. Divisibility alone can fail already for the ratio $3/2$ at denominator five. Although $5\mid3^2-2^2$, a safe numerator must be even and the next residue is its negative modulo five, which is odd as a least positive representative. An odd numerator introduces a factor two in the denominator that grows thereafter. Thus a modular return need not be a greedy return.

## Exact evidence and scope

The primary verifier loads `universal_defect_core.py` relative to its own file. It recomputes the following witnesses.

| Test | Scope or result |
|---|---|
| Polynomial evaluation | Two variables at $p=2,3,5$, image lengths $16,36,100$ over the residue field in the sense of composition length |
| Full plane moment kernels | Binary rank 6 with one nonzero vector of weight 7, ternary rank 10 with 26 nonzero vectors of weight 9 |
| Evaluated carries | For $p=2,3,5,7$, the cancelling family, one deletion and balanced line have ranks $0,p-1,2(p-1)$ |
| Tensor lifts | One ternary affine plane, then fifteen directions with both Jacobians and a verified unrestricted lift |
| Filtrations and observers | Nine ordered binary line pairs, three trace Gram matrices, rational delay kernels and nine ordered coordinate pairs |
| Return clocks | $1\le a\le3,\ 1\le n\le8,\ 2\le q\le8$, all scalar rows for each of five schedules, 840 cases before row enumeration |
| Greedy clock and radix | Every binary word through length five, and 1,298 powers for $2\le b\le12,\ 0\le n<b^2,\ k=2,3$ |

The schedules are $\{0\},\{0,1\},\{0,2\},\{0,3\},\{0,2,3\}$. Least periods are checked through a full proposed period by the unique maximum test. The separate oracle `verify_universal_defect_independent.py` uses its own arithmetic. These finite certificates accompany the proofs. They make no inference about general tensor thresholds from tied cubes, no identification of finite flags with a geometric equivalence and no assertion about the periodicity of unrelated higher-degree clocks.

The starting models are the supplied studies *Weak combinators, first jets over a length-two ring, and Witt carry* (sections 6-8), *Ternary Witt carries, prime-dependent thresholds and matrix multiplication* (first lifting step), and *Exact equilibrium, finite reconstruction, and observer inversion* (sections 1-4). The decreasing flag convention, reverse trace test, metallic return recurrence and digit normalization have been stated explicitly so that the proofs do not depend on a receipt standing in for a theorem.

