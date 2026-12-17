# Contact, multiplicity and the choice of coordinates

A nearest lattice map with step $\Delta=2h>0$ has coordinate errors in $[-h,h]$. Take closed cells, so neighbours share their common face. A deterministic map still needs a rule on that face. Below, a worst case ranges over the whole error box. Equivalently we can vary the lattice translation independently in each coordinate and admit either nearest point at ties. Indeed, translate the lattice to put a centre at the proposed perturbed point. For a fixed tie rule take closures to recover the endpoints.

## Theorem 1. The slab, its lattice points and the active walls

### Box support (N0)

Let $a\in\mathbb R^N$ be nonzero and $f(x)=a^\top x-c$. The values attained on $x+[-h,h]^N$ form precisely

$$
[f(x)-h\|a\|_1,\ f(x)+h\|a\|_1].
$$

Each summand of $a^\top\delta$ has absolute value at most $h|a_i|$. The displacements $\pm h\,\operatorname{sgn}(a)$ attain both bounds, and the line between them supplies all intermediate values. Thus the closed contact tube is $|f(x)|\le h\|a\|_1$. Both strict signs occur exactly in its interior. At $f(x)=0$ the initial point itself requires a tie rule. Projection along $a$ gives distance $|f(x)|/\|a\|_2$ to the hyperplane, hence half-width $w_2=h\|a\|_1/\|a\|_2$.

**N1.** For $a=(1/2,-3/4,0)$ and $h=1/2$ the extreme increments are $\pm5/8$ and $w_2^2=25/52$. In one dimension take the wall $x=1/8$. Both $1/4$ and $1/16$ lie strictly inside the contact tube of the unit lattice. Both round to zero. Only the first changes sign.

### Two exact counting formulas (N0)

Use integer centres $k\in\{0,\ldots,M\}^N$ for integer $M\ge0$. For a different step or origin, substitute the physical centre $o+\Delta k$ in the affine functional and rescale. Suppose the normal is rational. Clear denominators by a positive multiplier $L$ and reflect each negative coordinate by $k_i\mapsto M-k_i$. Write $w_i=|La_i|$ on the $d$ active coordinates and set

$$
C=Lc+M\sum_{a_i<0}|La_i|,\qquad H=h\sum_i w_i .
$$

Let $p_s$ be the coefficient of $z^s$ in $\prod_{i=1}^d(1+z^{w_i}+\cdots+z^{Mw_i})$, zero outside its support. The closed count is

$$
(M+1)^{N-d}\sum_{s=\lceil C-H\rceil}^{\lfloor C+H\rfloor} p_s .
$$

Expansion chooses one coordinate value from each factor. For strict crossings replace the limits by $\lfloor C-H\rfloor+1$ and $\lceil C+H\rceil-1$. Empty sums vanish. Rational levels and widths suffice for exact rational computation.

One can also evaluate the cumulative count without traversing the grid. Put $W=\operatorname{lcm}(w_i)$, $w(S)=\sum_{i\in S}w_i$ and

$$
F(t)=\sum_{0\le r_i<W/w_i}
\binom{\lfloor(t-w\cdot r)/W\rfloor+d}{d},
\qquad
\sum_{s\le t}p_s=\sum_{S\subseteq\{1,\ldots,d\}}(-1)^{|S|}F(t-(M+1)w(S)).
$$

The residues are integers and a top index below $d$ gives zero. Write each unrestricted nonnegative coordinate as $r_i+(W/w_i)q_i$. Adding a slack variable counts the $q_i$ by stars and bars. Exclude each violation $k_i\ge M+1$ by translation and inclusion-exclusion. This explains where residue classes enter the count.

### What the slice measures (N0)

On the active cube $[0,B]^d$ the volume below $w\cdot x=t$ is

$$
V_B(t)=\frac{1}{d!\prod_i w_i}
\sum_S(-1)^{|S|}(t-Bw(S))_+^d,\qquad s_+=\max(s,0).
$$

Scale coordinates by $w_i$ in the positive orthant. Repeated integration gives simplex volume $t_+^d/d!$ and the Jacobian contributes $1/\prod w_i$. Translate across each upper face as above. For $d\ge2$, differentiating gives section area divided by $\|w\|_2$, since changing level by $dt$ moves the plane by $dt/\|w\|_2$. More explicitly, eliminate the last coordinate. The projected indicator of $0\le t-\sum_{i<d}w_ix_i\le Bw_d$ integrates to the derivative after division by $w_d$. The endpoint sets have measure zero, and the graph area multiplier is $\|w\|_2/w_d$. Inactive coordinates multiply volume and area by $B^{N-d}$. For $d=1$ the active section is a single point at every level in the closed range and empty elsewhere.

For $d\ge2$ and unit cells, the contribution of a centre at level $s$ is $V_1'(C-s+\sum_i w_i/2)$ in normalised area. Sum with the multiplicities $p_s$ and the inactive factor. Overlaps on cell faces have zero section area. This must equal the section in the entire translated cube of side $M+1$. A tangency can contribute one to the closed count and zero to this identity.

### A period-two Ehrhart calculation (N1)

Take $x+2y-z=M$, integer $M\ge1$. For unit cells the half-width squared is $4/6=2/3$. Reflect $z$ to obtain weights $(1,2,1)$ and level $2M$. Write $q=M+1$, $E=\lceil q^2/2\rceil$, $O=\lfloor q^2/2\rfloor$. For offset $j=x+2y-z-M$, the counts at $0,\pm1,\pm2$ are respectively $E,O,E-1$ per level. Indeed $2y=M+j-x+z$. At zero the required parity of $x-z$ gives $E$ pairs, since when $M$ is odd the two parities occur equally often. At one the parity switches, and the only possible excess $2M+1$ is odd. At two exactly one pair gives $2M+2$. Complementing all coordinates negates $j$.

Consequently the strict count is $E+2O$ and the closed count is $3E+2O-2$. The three normalised cell areas from $V_1'$ are $1/2,1/4,0$. Their weighted sum is $(E+O)/2=q^2/2$, also obtained by projecting the entire plane onto the $xz$ square of side $q$ and dividing by two. Indeed $y=(M-x+z)/2$ stays in $[-1/2,M+1/2]$ throughout.

For an actual dilation, take $P=\{(x,y,z)\in[0,1]^3:|x+2y-z-1|\le1\}$. The fixed unit-cell count above keeps its thickness as $M$ varies. In $MP$ the thickness grows with $M$. The two excluded tails are congruent, and the lower one after reflection has $x+2y+z<M$. Thus

$$
\#(MP\cap\mathbb Z^3)=q^3-2\sum_{y=0}^{\lfloor(M-1)/2\rfloor}\binom{M+1-2y}{2}
=\frac{10M^3+27M^2+26M}{12}+
\begin{cases}1 & M\ \text{even},\\ 3/4 & M\ \text{odd}.\end{cases}
$$

For the last equality sum $2i^2+i$ for $M=2k$ and $2i^2-i$ for $M=2k+1$, with $i$ running from one to $k$ and $k+1$ respectively. Each continuous tail has volume $M^3/12$ by the simplex formula. The leading coefficient $5/6$ agrees with $\operatorname{vol}(P)$. At $M=8$ the lattice count is 589 and the volume is $1280/3$.

### Tropical walls (N0) and a ridge (N1)

Let $F=\max_i f_i$ with a finite list $f_i(x)=a_i^\top x+c_i$. A wall shared by $i,j$ lies in $(a_i-a_j)^\top x=c_j-c_i$ and also satisfies $f_i=f_j\ge f_k$ for all $k$. For a unique winner $i$ the distance in $\ell_\infty$ to loss of uniqueness is

$$
r(x)=\min_{j\ne i,\ a_j\ne a_i}
\frac{(a_i-a_j)^\top x+c_i-c_j}{\|a_i-a_j\|_1}.
$$

A parallel loser has constant positive gap. An empty minimum is infinity. The support formula keeps every gap positive below $r$ and nonnegative on the closed box of radius $r$ when finite. For a minimiser $j$, moving by $-r\operatorname{sgn}(a_i-a_j)$ closes its gap, so the tie is active. Moving farther makes this competitor beat $i$. A single minimiser gives a point with just two winners, relatively open on the equality plane. Several minimisers may require different displacements.

For $\max(0,x,y)$ label the forms $0,1,2$. From $(-1,-2)$ the first contact has indices $01$ at radius one. From $(-1,-1)$ the same radius permits $01$, $02$ and $012$. The last occurs at the origin, a codimension-two ridge because the two equality normals are independent. Each of the three indices uniquely wins arbitrarily close to it. Geometry alone assigns no preferred label there.
## Theorem 2. Orthogonal changes of the rounding lattice

### Two equalities (N0)

Quantise by $Q\mathcal Q_\Delta(Q^\top x)$ for $Q\in O(N)$. Pulling back the functional sends $a$ to $v=Q^\top a$ and the Euclidean length stays fixed. Thus

$$
\frac{w_2^{(Q)}}h=\frac{\|v\|_1}{\|a\|_2},\qquad
\|a\|_2\le\|v\|_1\le\sqrt N\|a\|_2.
$$

Squaring the first inequality leaves twice the sum of $|v_i v_j|$ over $i<j$. Equality for nonzero $a$ requires exactly one nonzero coordinate and suffices. Cauchy–Schwarz on $(|v_i|)$ and the ones vector gives the second inequality, with equality exactly when every $|v_i|=\|a\|_2/\sqrt N$.

Any two unit directions $s,t$ can be exchanged by the Householder reflection $I-2dd^\top/(d^\top d)$ with $d=s-t$ when $s\ne t$. The fraction without its factor two is an orthogonal projector, and $2d^\top s=d^\top d$. For equal directions use the identity. This realises either endpoint. An orthonormal basis of principal components obeys precisely the same bounds, including when the covariance has repeated eigenvalues.

The conserved quantity is the Euclidean norm. The width need not be conserved for a particular normal. If one rotation never increases width, apply it to each coordinate normal. Every transformed coordinate vector must be one-sparse, so orthogonality forces a signed permutation and every width stays fixed. In particular no rotation can improve one width without worsening another.

### Simultaneous Walsh–Hadamard extremes (N1)

Index the Sylvester matrix $W_N$ by binary strings of length $k$ for $N=2^k$, with entries $(-1)^{i\cdot j}$. It is symmetric. Different rows have dot product zero by pairing columns that differ in a bit on which the row indices disagree. Each row has squared norm $N$, so $H_N=W_N/\sqrt N$ is orthogonal. Its first column is constant. Therefore

$$
H_N e_1=\mathbf1/\sqrt N,\qquad H_N\mathbf1=\sqrt N e_1 .
$$

The width ratios to the original lattice are $\sqrt N$ and $1/\sqrt N$ in this order, simultaneously. The two equalities above rule out a larger factor in either direction. Here the flat vector is specifically the all-ones direction. An arbitrary choice of signs on a flat vector need not be a Walsh row.

### Inserting Rademacher signs (N0 identity, N1 comparisons)

Let $D$ have independent uniform diagonal signs. For the transform $Q^\top=H_ND$, every row sum has the same distribution after absorbing the fixed row signs. Linearity of expectation needs no independence between rows. Hence

$$
\mathbb E_D\|H_NDa\|_1=\sqrt N\,m(a),\qquad
m(a)=2^{-N}\sum_{\sigma\in\{-1,1\}^N}|\sigma^\top a|.
$$

For rational $a$, $m(a)$ is rational. The actual mean already equals $\sqrt2$ for $e_1$ in dimension two. Exact comparisons square the nonnegative sides and test $Nm(a)^2$ against $\|a\|_1^2$.

For $(A,B,\ldots,B)$ fix the first sign by global reversal. Counting $j$ minus signs in the tail gives

$$
m=2^{1-N}\sum_{j=0}^{N-1}\binom{N-1}{j}|A+(N-1-2j)B|.
$$

For even $N$ and all ones this is $N\binom{N}{N/2}/2^N$. Indeed, pair opposite signs and telescope the positive half using $(N-2j)\binom Nj=N(\binom{N-1}j-\binom{N-1}{j-1})$, with an out-of-range term zero. The means for $N=2,4,8$ are $\sqrt2,3,35\sqrt2/8$ respectively. Strict shrinkage holds for the all-ones vector in every such dimension $N>1$, since it starts at the upper bound and the all-positive realisation reaches the lower bound. A coordinate normal always goes from $1$ to $\sqrt N$ in units of $h$.

If $A\ge (N-1)|B|$, fixing the first sign makes the sum nonnegative, hence $m=A$. For $(2N,1,\ldots,1)$ this gives $2N\sqrt N>3N-1$ for $N\ge2$ (square at two, then use $2\sqrt N>3$ for $N\ge4$). In contrast, $(2,1,\ldots,1)$ gives $m=2,9/4,175/64$ at the three tested sizes, hence $Nm^2<(N+1)^2$. A large coordinate can reverse the conclusion even with full support. If steps can vary by coordinate, Theorem 1 instead gives support $\sum h_i|a_i|$, so only one step matters for an axis normal. Comparing different choices of steps requires a common precision budget.

## Theorem 3. Puiseux expansion and the precision exponent of a ramified root

### Local branches and rational bounds (N0)

Assume $n\ge1$, $c\ne0$ and, near $(0,0)$,

$$
P(u,\varepsilon)=u^n-c\varepsilon+\varepsilon u\,G(u,\varepsilon)
$$

with $G$ analytic, as for a polynomial with the indicated remainder. Work over the complex numbers, taking $\varepsilon>0$ for the bit calculation. Put $\varepsilon=t^n$ and $u=tz$. After cancellation the equation becomes

$$
z^n-c+t zG(tz,t^n)=0.
$$

Each solution $\alpha$ of $\alpha^n=c$ is simple since $n\alpha^{n-1}\ne0$. The analytic implicit function theorem gives a unique branch near it, so $u_\alpha=\alpha t+O(t^2)$. The difference of distinct branches has leading coefficient $\alpha-\beta\ne0$. For real coefficients the branch with positive leading coefficient is real when $c>0$, by uniqueness under conjugation. The order $n$ alone would not suffice. For instance $u^n-\varepsilon^n$ has linear splitting.

Here is a direct bracket valid even if one only knows the remainder bound. Choose rational $0<l\le|c|\le L$ and $K\ge0$ with $|G|\le K$ on a small closed bidisc. Shrink its $u$ radius $\rho$ until $K\rho\le l/2$. Every root there satisfies

$$
(l/2)\varepsilon\le |u|^n=\varepsilon |c-uG|\le (L+l/2)\varepsilon.
$$

Choose positive rational $A,B$ with $A^n\le l/2$ and $B^n\ge L+l/2$ by taking sufficiently small and large powers of two. Then $A\varepsilon^{1/n}\le |u|\le B\varepsilon^{1/n}$. For $b=qn+r$ with $0\le r<n$, rational endpoints are $A2^{-q-1}$ and $B2^{-q}$ at $\varepsilon=2^{-b}$. One can refine the factor $2^{-r/n}$ by comparing rational $n$th powers with $2^{-r}$. The bound also confines $z$ to a compact annulus. Any sequence of additional local roots with $t\to0$ would have a rescaled subsequence limiting to some $\alpha$, contradicting local uniqueness there. For a characteristic polynomial the argument applies to its local factor after removal of any nonvanishing analytic multiplier.

### Bits of displacement (N1)

Measure absolute resolution in fixed units by $B_u=-\log_2|u-u(0)|$. A perturbation from the coalesced value to $2^{-b}$ gives

$$
b/n-\log_2 B\le B_u\le b/n-\log_2 A,\qquad
B_u=b/n-(\log_2|c|)/n+O(2^{-b/n}).
$$

The expansion follows by factoring out $\alpha t$ and using smoothness of the real logarithm near one. For $u^n=\varepsilon$, the displacement has modulus $2^{-b/n}$ exactly. The loss is $(1-1/n)b$. This measures propagation of input uncertainty from zero. It places no ceiling on the arithmetic precision used to compute a root of a specified exact polynomial. A universal literal upper bound of $b/n$ fails even for $u^n=2^{-n}\varepsilon$, which gives one more bit. Pairwise separation likewise includes the factor $|\alpha-\beta|$.

### Jordan blocks and Sturm chains (N1)

Take $J_n$ with ones on the superdiagonal and zeros elsewhere, and $A_n=J_n+\varepsilon E_{n,1}$. For $n\ge2$ the determinant of $uI-A_n$ has only the diagonal term and the full cycle, because using one off-diagonal entry forces the next. The latter contributes $(-1)^{n-1}(-1)^n\varepsilon=-\varepsilon$. For $n=1$ the sole entry is $u-\varepsilon$. Thus all the monomial examples are also spectral. At zero there is a single Jordan block, since successive powers shift along a full basis chain. For $n=2,3$ these are defective double and triple eigenvalues. The $n=1$ case is transverse and has no discriminant singularity.

The quadratic projection $\varepsilon=u^2$ has a fold. For the cubic it is useful to distinguish the single parameter from the full discriminant. A repeated root $z$ of $u^3+pu+q$ forces $p=-3z^2$ by differentiation and $q=2z^3$ by substitution, and conversely these coefficients give a repeated root. This parameterises the cusp $4p^3+27q^2=0$ (recover $z=-3q/(2p)$ when $p\ne0$, and zero otherwise). The slice $p=0,q=-\varepsilon$ yields the cube-root law.

For each $n=1,2,3,4$ the generator expands the determinant over permutations. The verifier evaluates it by elimination at $0,\ldots,n$. Agreement at $n+1$ points proves equality of polynomials of degree at most $n$. For $b=12$ the positive roots are $1/4096,1/64,1/16,1/8$, retaining $12,6,4,3$ bits. The brackets in [the table](README.md#3-splitting-a-root) at $b=13$ also test $G=-1$.

For $p=u^n-2^{-b}(1+s u)$ with $s=0,1$, the verifier starts with $p,p'$ and appends successive negative remainders until a nonzero constant. The following sign argument explains the check. Adjacent members cannot vanish together since the recurrence would propagate a common zero to the constant. At a zero of an interior member its two neighbours have opposite signs. Ignoring zero entries, the number of consecutive sign changes therefore stays fixed there. At a zero of $p$ the sign of $p$ changes from opposite to that of $p'$ to equal, decreasing the count by one. This proves the endpoint difference counts the roots in each open interval with nonroot endpoints. Each difference is one. The positive root is unique globally. The derivative of $u^n/(1+s u)$ has the sign of $n+(n-1)s u$ for $u>0$. The function starts at zero and increases to infinity except when $n=s=1$, when its limit is one and it still crosses $2^{-b}$. Endpoints surround an exact dyadic grid point by one unit on either side or are consecutive grid points, in units of $2^{-16}$.
## Theorem 4. Pulling a boundary back through a chart

### The first-order comparison (N0)

Let $\Psi:U\to V$ be a $C^2$ diffeomorphism between open sets in $\mathbb R^d$. Let $v=\Psi(u)$, $J=D\Psi(u)$ and let a $C^2$ defining function $g$ have nonzero gradient $a$ at $v$. Use coordinate half-steps $\lambda h$ in $U$ and $h$ in $V$, with fixed $\lambda>0$. Compare maximum absolute changes in $g$ from the same starting point. The ratio, input rounding followed by $\Psi$ over direct output rounding, tends to

$$
R_\lambda(u,a)=\lambda\frac{\|J^\top a\|_1}{\|a\|_1}.
$$

Indeed, Taylor expansion on the two boxes gives linear terms $a^\top J\delta$ and $a^\top\eta$ with uniform remainders bounded by constants times $h^2$ for sufficiently small $h$. Theorem 1 bounds the linear terms and supplies maximising vertices. Subtracting the remainder bound at those vertices gives the matching lower estimate. Thus the maxima are $\lambda h\|J^\top a\|_1+O(h^2)$ and $h\|a\|_1+O(h^2)$. At a regular boundary point divide both by $\|a\|_2$ for widths along the same output unit normal. Equivalently, along the input unit normal divide both by $\|J^\top a\|_2$. These factors convert a first-order change in the level to a displacement by the one-variable inverse function theorem. The inverse chart pulls an input covector $b$ back by $J^{-\top}b$.

For output error measured in $\ell_p$ the analogous ratio is $\lambda\|J\|_{\infty\to p}/d^{1/p}$, with denominator one for $p=\infty$. Apply the same remainder estimate to the vector map and maximise its linear part on the cube. A convex norm of a linear map is bounded by its largest vertex value since the cube is their convex hull. For $p=\infty$ this is the largest absolute row sum. In dimension one either comparison gives $\lambda|\Psi'|$.

For rational $\Psi$ and constant or rationally varying $a$, the equality $R_\lambda=1$ is piecewise algebraic. On each sign region replace the absolute values by signed coordinates, clear nonvanishing denominators and retain the sign conditions. On a semialgebraic domain this gives a semialgebraic locus, which need not be a single algebraic variety. The exponential is a smooth example outside the rational class.

### Feasibility and sublevels (N0)

For a parameter set $D$, rounding map $T$ and feasible output set $\mathcal C$, zero violations on $D$ means exactly $T(D)\subseteq\Psi^{-1}(\mathcal C)$, including the requirement that $\Psi$ be defined on $T(D)$. This follows by evaluating $\Psi(T(u))$ for each $u$. In particular, closure of $D$ under rounding and $\Psi(D)\subseteq\mathcal C$ suffice. Smoothness alone gives neither. A rounded factor can lie on the boundary of the chart, in which case use its explicitly stated extension.

For a continuous ratio $R$ on $D$ the input domain loses strictly at every point of $D$ outside some compact subset of $D$ exactly when $\{u\in D:R(u)\le1\}$ is compact. Necessity follows by relative closedness inside that compact subset and sufficiency by choosing the sublevel itself. For a first-order ratio, strict preference persists for sufficiently small steps at each point of strict inequality. Uniformity away from equality on compact sets follows from bounded Taylor remainders and a positive minimum gap. No uniform step on an unbounded domain follows from the differential argument. The identity map on the real line already rules out a universal strict loss.

### Three finite comparisons (N1)

Use equal half-steps and unrestricted error boxes around the point. The exact ratio for a scalar monotone map is the greater of the two endpoint deviations divided by $h$, since direct changes range over $[-h,h]$. The formulas below compare worst errors. The realised error at a given lattice phase can vanish.

**Cayley.** For $y\ge0$ the map $S=(1-y)/(1+y)$ decreases onto $(-1,1]$, with the same fractional formula for the inverse. A zero-origin lattice rounds nonnegative inputs to nonnegative values. For $y\ge h$ the lower endpoint has the larger deviation, by subtraction of the two fractions. The differential and exact ratios are

$$
R_0=\frac{2}{(1+y)^2},\qquad R_h=\frac{2}{(1+y)(1+y-h)}.
$$

Here and below $R_0$ denotes the limit at equal steps. The input loses below $\sqrt2-1$ in the limit and below $(h+\sqrt{h^2+8})/2-1$ at finite step, by solving the quadratic on the positive branch. In particular it wins for large $y$. For $h=1/8$ the pairs at $1/4,7/16,1$ are $(32/25,64/45)$, $(512/529,512/483)$ and $(1/2,8/15)$.

The matrix version needs an endpoint qualification. Write $\operatorname{Re}Y=(Y+Y^*)/2$. If this is positive semidefinite then $(I+Y)z=0$ forces $-\|z\|_2^2\ge0$, so $I+Y$ is invertible. For $S=(I-Y)(I+Y)^{-1}$,

$$
(I+Y)^*(I-S^*S)(I+Y)=2(Y+Y^*),\qquad I+S=2(I+Y)^{-1}.
$$

Expansion proves both identities. Hence the image consists exactly of contractions with $I+S$ invertible, since the same fractional inverse and congruence prove the converse. The interiors give open charts. Differentiating $S=2(I+Y)^{-1}-I$ gives $DS[E]=-2(I+Y)^{-1}E(I+Y)^{-1}$. Rounding the entries of an accretive matrix need not preserve accretivity, as the real symmetric example below shows.

**Cholesky.** On $r>0$, $r\mapsto r^2$ is a diffeomorphism onto the positive half-line. Its extension takes every real input to a nonnegative output. For $r\ge h$ the upper endpoint gives the larger deviation. Expansion yields $R_0=2r$ and $R_h=2r+h$. The input loses above $1/2$ and $(1-h)/2$ respectively, intersecting each comparison with its domain. At $h=1/8$ the pairs for $1/4,15/32,1$ are $(1/2,5/8)$, $(15/16,17/16)$ and $(2,17/8)$. On the extended half-line the differential sublevel $[0,1/2]$ is compact. On the open chart $(0,1/2]$ is not compact.

For matrices restrict $R\mapsto R^\top R$ to upper triangular factors with positive diagonal for a chart onto positive definite symmetric matrices. To see the inverse, write the first diagonal entry of the target as $a>0$, the remaining first row as $b^\top$ and the trailing block as $C$. The first row of the factor must be $(\sqrt a,b^\top/\sqrt a)$. The remaining target $C-bb^\top/a$ is positive definite by evaluating the original quadratic form on $(-b^\top z/a,z)$ for $z\ne0$. Recursion proves existence, smoothness and uniqueness. The derivative is $R^\top E+E^\top R$. Arbitrary factors lose uniqueness under left orthogonal multiplication, but every rounded real factor still gives a positive semidefinite product by the squared norm identity.

**Logarithmic coordinates.** Write $t=\log v$ for $v>0$. Exponentiating any rounded finite $t$ gives a positive value. The upper endpoint dominates since $e^h+e^{-h}\ge2$. Thus $R_0=e^t$ and $R_h=e^t(e^h-1)/h$. The input loses above $0$ and $\log(h/(e^h-1))$ respectively. On the whole line the differential sublevel extends to $-\infty$.

At $h=1/8$ the floors of $1024(R_0,R_h)$ at $-1,-1/32,0,1$ are $(376,401),(992,1057),(1024,1090),(2783,2964)$. These give rational half-open intervals of width $1/1024$. The equality at zero follows directly. Generation uses the Taylor polynomial of degree 20 at zero with error at most $9|x|^{21}/21!$ for $|x|\le2$, since $e<3$ by summing the series with $k!\ge2^{k-1}$ for $k\ge1$ and strict inequality for $k\ge3$. Replay uses terms through degree 12 for $0\le x\le1$ and bounds the positive tail by term 13 divided by $1-x/14$, since subsequent ratios are at most $x/14$. Reciprocation gives negative arguments. The two approaches enclose the difference of exponentials and the factored expression independently. No transcendental value is rounded to a rational and treated as exact.

### Actual nearest points (N1)

1. With step $3/8$, $y=1/64$ rounds to zero, giving $S=1$. Directly $63/65$ rounds to $9/8$, outside the contraction interval.
2. With step one, $R=\left(\begin{smallmatrix}2/5&2\\0&1\end{smallmatrix}\right)$ gives $R^\top R=\left(\begin{smallmatrix}4/25&4/5\\4/5&5\end{smallmatrix}\right)$. Its determinant is $4/25$. Direct rounding gives $\left(\begin{smallmatrix}0&1\\1&5\end{smallmatrix}\right)$ of determinant $-1$. Rounding the factor first gives the product $\operatorname{diag}(0,5)$. This also illustrates why strict positive definiteness requires an extra condition on the rounded diagonal.
3. At $t=-1$ a unit step leaves $t$ fixed while $0<e^{-1}<1/2$ rounds to zero. The direct lattice loses strict positivity.
4. At $r=7/5$ the unit lattice sends the factor to one and the squared value $49/25$ to two. Both reconstructed values are feasible. The errors $24/25$ and $1/25$ give a realised ratio of 24. Even above a crossover, a lattice point in the input can have zero input error, which is why a uniform strict claim about all realised errors would fail.

## Combining the four calculations (N1)

Suppose $g(\Psi(u))=0$ with nonzero output normal $a$ and solve $z^n=g(\Psi(u+\delta))$ over the complex numbers. Maximising the modulus of a root over the input box gives

$$
\max_{\|\delta\|_\infty\le h}|z|
=\big(h\|J^\top a\|_1\big)^{1/n}(1+O(h)).
$$

Indeed $|z|^n$ is exactly the absolute change of the level. Theorem 4 gives a positive leading coefficient, and taking the $n$th root of the remaining factor $1+O(h)$ preserves its error order by the mean value theorem. For an affine wall and an orthogonal chart the equality holds without the error term. At a tropical wall take the gap of the two active forms. At a ridge each competing gap has its own normal.

In particular, for the two normals exchanged in Theorem 2, the simultaneous factors on root displacement are $N^{1/(2n)}$ and its reciprocal. With $N=4,n=2$ the coordinate normal has radius $\sqrt h$ before rotation and $\sqrt{2h}$ after. The all-ones normal goes from $2\sqrt h$ to $\sqrt{2h}$. The grid calculation decides which centres can reach a zero, and the power law decides what a change of level there costs in root precision.

## Why? (N0)

**Why does the same $\ell_1$ norm keep appearing?** The independent coordinates of a cube let us choose every sign separately. The support is the sum of the absolute coefficients. A chart changes the coefficients by the transpose of its differential. Taking the support afterwards accounts for both the orthogonal and the nonlinear calculation.

**Why can no better ellipsoid remove the factor $\sqrt N$?** Write $B_p$ for the unit balls. The inclusions $B_2\subset B_\infty\subset\sqrt N B_2$ give one direction. If $AB_2\subset B_\infty$ for invertible $A$, each row has Euclidean norm at most one. Thus $\|A\|_F^2\le N$. If $B_\infty\subset rAB_2$, average $\|A^{-1}\sigma\|_2^2$ over independent sign vectors. The cross terms cancel, giving

$$
r^2\ge\|A^{-1}\|_F^2\ge N^2/\|A\|_F^2\ge N,
$$

where the middle inequality is Cauchy–Schwarz applied to $\operatorname{tr}(AA^{-1})=N$. Taking the infimum over these inclusions gives the Banach–Mazur distance $\sqrt N$. For a translated inscribed ellipsoid $b+AB_2$, row $i$ has norm at most $1-|b_i|$. Successive orthogonal projections in the determinant formula bound $|\det A|$ by the product of the row lengths, at most one, with equality only at zero translation and orthonormal rows. This identifies the John ellipsoid as the Euclidean unit ball.

**Why does a power replace the differential?** For $n>1$ the derivative in $u$ vanishes at the coalescence. Solving locally for the parameter gives $\varepsilon=u^n/(c-uG)$, a zero of exact order $n$ because the denominator is a unit. On the root curve $u$ is a local coordinate since $P_\varepsilon(0,0)=-c$. The projection to the parameter has ramification index $n$. In a local coordinate transverse to the branch divisor its inverse therefore starts in degree $1/n$. For the monomial family the product of squared pairwise root differences scales as $\varepsilon^{n-1}$, because there are $n(n-1)/2$ pairs. This discriminant exponent and the inverse exponent measure different orders.

**Why can a convex constraint fail under coordinate rounding?** A nearest lattice map takes values in a discrete, generally nonconvex set and need not keep the weights of a convex combination. For example, the unit lattice rounds $0$ and $2/3$ to $0$ and $1$, while their midpoint $1/3$ rounds to $0$, not to the midpoint $1/2$ of the images. A curved manifold can already depart from its tangent line at second order. On $v=u^2$ the point $(2/3,4/9)$ rounds to $(1,0)$ off the curve. Even the convex epigraph loses that point. Rounding $u$ first and reconstructing gives $(1,1)$ on the curve, and the quadratic term in the change of $v$ explains the finite shift of the crossover. Feasibility depends on where the rounded points land. Precision depends on how far they move.
