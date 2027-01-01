# Finite defects and the price of positivity

## Exact obstruction duality for graded pairings, arithmetic modifications and tensor decompositions

**Abstract.** How many rational measurements suffice to guarantee both an exact balance and a nonnegative quadratic form on the vectors still invisible? We give the answer even when the available linear tests arrive in nested spaces at different prices.

At each level the negative index of a bordered form gives both the number of tests still needed and the maximum dimension of a subspace on which every nonzero vector fails. A single rational choice attains all these bounds simultaneously, including on isotropic boundaries.

We construct four functors to this problem, from labelled modifications, graded cycle images, reciprocal polynomials and finite libraries of simple tensors. A worked pullback combines all four on the same three variables. Four minimal failures specify what information is lost in passing to a degree, a restricted pairing, a Li prefix or a signed flip relation.

**Keywords** · rational quadratic forms, inertia, flags, Lefschetz decomposition, finite Weil forms, tensor rank, flip graphs

## 1. The question

A direction hidden by the current observations can fail in two ways. It can carry a nonzero exact charge. Even if its charge vanishes, its square can be negative. Counting both failures on the entire space can charge twice for the same direction. Counting only the larger failure can miss disjoint directions. A third difficulty arises when the cheapest measurements point the wrong way.

Consider $x,y,z$ with charge $x$ and square $-x^2-y^2+z^2$. Imposing $x=y-z=0$ suffices. Imposing $x=z=0$ leaves a negative line. In both cases two independent equations were available. Section 8 derives this calculation from all four constructions. First we solve the question without any arithmetic interpretation.

We use the observation quotient and the extension of nonnegative subspaces in [Operators, Stage A, §§1 and 2, Stage B, §4]. Our optimisation variable is a family of additional scalar observations. We combine an arbitrary symmetric form with exact equations and a filtration of allowed dual spaces. The simultaneous price statement below is the step that requires compatibility across the filtration.

No priority claim for the individual linear algebra identities is needed.

## 2. One typed object

Fix a set of grades. Only finitely many grades have nonzero spaces. In each grade use finite-dimensional rational spaces and data

$$
 U\xrightarrow{P}X,\qquad U\xrightarrow{E}D,\qquad
 H:U\times U\longrightarrow\mathbb Q,\qquad
 0=T_0\subseteq T_1\subseteq\cdots\subseteq T_s\subseteq U^\vee .
$$

Here $H$ is symmetric, possibly singular or indefinite. The pairings are evaluation of $Pu$ against $X^\vee$, evaluation of $Eu$ against $D^\vee$, and $H$ on $U$. The dual in each grade is the full rational dual. Finite support identifies the direct sum of the duals with the dual of the sum. Cross terms between grades vanish.

A scalar test is homogeneous and costs $c_i$ at level $i$ if chosen from $T_i$, where $0\le c_1\le\cdots\le c_s$ are rational. Any rational linear combination within that space is available for one test. A dictionary of individually priced vectors without that closure defines a different problem.

Write $H[u]=H(u,u)$. A vector is **safe** if $Eu=0$ and $H[u]\ge0$. A subspace is safe if every vector in it is safe. Given new rows $J$, success means safety on $\ker P\cap\ker J$. This tests differences of inputs giving identical observations. It makes no assertion about the sign of $H$ on nonzero fibres.

With no added rows the exact clause says that $E$ factors through $P$, by sending $Pu$ to $Eu$ on the image and extending linearly.

For a fixed number of levels and price schedule, a morphism to primed data consists of graded maps $a,b,d$ on $U,X,D$ such that

$$
 P'a=bP,\qquad E'a=dE,\qquad H'(au,av)=H(u,v),\qquad a^\vee T'_i\subseteq T_i.
$$

Identities and composites satisfy the same equations. Tests pull back. Safety of an image implies safety of the source vector when $d$ is injective. Isomorphisms preserve the entire optimisation problem. In the four applications we specify source categories, often groupoids of marked data. Unless specified, there is one unrestricted level $T_1=U^\vee$.

There is a useful construction even without a morphism between source categories. Given maps $a_j:V\to U_j$ into several problems, form $P=(P_j a_j)_j$, $E=(E_j a_j)_j$ and $H=\sum_j a_j^\vee H_j a_j$ on $V$, viewing a form as a map to the dual. Declare the available test spaces on $V$. This is restriction of a direct sum along the specified map, with a chosen test policy.

The sign concerns the **sum**. Requiring each summand to be nonnegative separately would change the problem.

## 3. Cross-pillar exact obstruction-duality theorem

Work first in one grade. Put

$$
 K_i=\ker P\cap T_i^\circ,\quad N_i=K_i\cap\ker E,\quad E_i=E|_{K_i},
 \qquad d_i=\dim E(K_i)+\nu_-(H|_{N_i}),
 \tag{1}
$$

where $T^\circ$ is the common kernel and $\nu_-$ is the maximum dimension of a negative definite subspace. Write $H_i$ for the restriction to $K_i$. Use the following border on $K_i\oplus D^\vee$,

$$
 \mathcal B_i[(u,\eta)]=H[u]+2\eta(E_i u),\qquad
 \mathcal B_i=\begin{pmatrix}H_i&E_i^{\,t}\\ E_i&0\end{pmatrix}.
$$

The transpose here uses dual bases, without any identification of $D$ with its dual.

**Theorem.** For every level $i$, the four numbers below equal $d_i$.

1. The least codimension in $K_i$ of a safe subspace.
2. The greatest dimension of $B\le K_i$ such that every nonzero $u\in B$ has $Eu\ne0$ or $H[u]<0$.
3. The negative index of $\mathcal B_i$.
4. The fewest unrestricted rational scalar tests needed on $K_i$.

Moreover $d_0\ge\cdots\ge d_s$. With the specified levels, success is possible exactly when $d_s=0$. In that case a single list of $d_0$ rows attains simultaneously

$$
 \#\{\text{rows bought above level }i\}=d_i\quad (0\le i\le s).
 \tag{2}
$$

Every successful list has at least these tail counts. Thus the minimum price is

$$
 \boxed{\ \sum_{i=1}^s c_i(d_{i-1}-d_i)
 =c_1d_0+\sum_{i=1}^{s-1}(c_{i+1}-c_i)d_i\ } .
 \tag{3}
$$

Take $s\ge1$, allowing equal successive spaces. In several grades add the indices at each level. All extremal spaces and rows can be found by rational elimination. In particular the result holds at equality in the quadratic constraint.

### 3.1. Two opposite certificates

A symmetric rational form splits by congruence into positive, negative and zero blocks. Split off a line of nonzero square and subtract its orthogonal projection. If all diagonal entries vanish but an off-diagonal entry is nonzero, the sum of the two corresponding basis vectors supplies a pivot. If neither occurs the form vanishes.

Projection to the negative block is injective on a negative definite subspace. This proves the claimed meaning of its dimension without square roots.

For the fixed $i$, split $K_i=C\oplus N_i$ and write $N_i=V_+\perp V_-\perp V_0$ by that procedure. Then

$$
 S=V_+\oplus V_0,\qquad B=C\oplus V_-
$$

are safe and entirely unsafe away from zero, respectively. A nonzero $C$ component has nonzero charge, regardless of its square. Every safe subspace meets every such $B$ trivially. These complementary examples therefore prove both extrema. The annihilator of $S$ supplies the required rows and fewer rows cannot be injective on $B$. In dual language the exact part is

$$
 K_i/N_i\simeq E(K_i),\qquad \{f\in K_i^\vee:f|_{N_i}=0\}=\operatorname{im} E_i^\vee .
$$

The second equality follows by extending a functional on $E(K_i)$ to $D$. The negative part concerns the restriction **after** this quotient has been accounted for.

### 3.2. The border

Choose coordinates on $D$ starting with a basis of $E(C)$ transported from $C$. Write $u=c+n$ and denote the first dual coordinates by $p$. The square is

$$
 H[n]+2p^t c+2c^t M n+c^t A c.
$$

Replace $p$ by $p+Mn+Ac/2$ in the hyperbolic term to absorb the last two terms. The unused dual coordinates are radical. Each pair with square $2p_j c_j$ contributes one negative and one positive line by taking the sum and difference of the coordinate vectors. This proves the border formula with dependent equations and degenerate forms included.

### 3.3. Attainment across the whole flag

We need a relative version of the first certificate. Every safe $F\le K_i$ lies in a safe subspace of codimension $d_i$. Indeed $F\le N_i$. Adjoin $V_0$ to $F$. Projection of this enlarged space to $V_+$ has kernel exactly $V_0$, since a lone nonzero negative component is impossible. Adjoin inside $V_+$ the positive orthogonal complement of that projection.

It is orthogonal to the enlarged space and brings its dimension to $\dim V_++\dim V_0$. This argument includes vectors of zero square that lie outside the radical.

Restriction or the unsafe certificate shows monotonicity of the indices. Every available row kills $K_s$, so $d_s>0$ makes success impossible. Suppose $d_s=0$. Start with $S_s=K_s$ and extend backwards by the relative construction to safe $S_i\le K_i$ of codimension $d_i$ containing $S_{i+1}$. Then

$$
 S_0\cap K_i=S_i .
$$

Indeed the left side is safe and contains a safe space of maximum dimension there. Put $L=S_0^\circ\le K_0^\vee$. Restriction of $L$ to $K_i$ has image the annihilator of $S_i$ there, since any functional vanishing on $S_i$ extends by zero on $S_0$ and then linearly to $K_0$. Hence

$$
 \dim(L\cap \operatorname{res}_{K_0}T_i)=d_0-d_i .
$$

Here the restriction of $T_i$ is precisely the annihilator of $K_i$ in $K_0^\vee$, by double annihilation. Choose a basis adapted to these nested intersections and lift each new basis element to $T_i$ at its first level. The common kernel in $K_0$ is $S_0$. This proves (2), including the case where $T_s$ is proper.

Conversely, on $K_i$ only rows bought later can act. They must distinguish every nonzero vector of a $d_i$ dimensional unsafe space from zero. This proves every tail bound, and summation by differences gives (3). Homogeneous tests separate grade by grade.

The direct sums of safe spaces remain safe and those of the unsafe spaces are entirely unsafe away from zero, since charges occupy separate grades and strictly negative squares add when all charges vanish. This completes the proof.

### 3.4. Reading the certificates

At one level, a lower certificate is a basis of $B$ with $H$ negative definite on $B\cap\ker E$. An upper certificate is a list of rows whose silent space passes the exact and sign tests. Matching sizes certify optimality without enumerating row choices. For prices, use a lower certificate in each $K_i$ and one list with the matching tails. The choices of complements are auxiliary.

It is the optimum and its profile that are invariant under isomorphism.

The zero-form case recovers $\dim E(\ker P)$, the unrestricted observation loss of [Operators]. With $E=0$ the answer is the negative index on the unseen space. Adding observations restricts the subspace on which a form is tested. It does not alter a negative square on the original domain.

In particular, measuring an invalid direction never turns an invalid flag into a flag or a polynomial into the numerator of a curve.

## 4. Labelled modifications and local lattices

### 4.1. From flags to integers

Let $P^0=Q^0=D_0$ be two decreasing filtrations of a finite dimensional vector space over any field, eventually zero. In this section superscripts on flags denote heights. With $D_{ij}=P^i\cap Q^j$ and $a_{ij}=\dim D_{ij}$ put

$$
 m_{ij}=a_{ij}-a_{i+1,j}-a_{i,j+1}+a_{i+1,j+1}.
$$

This is the dimension of $D_{ij}/(D_{i+1,j}+D_{i,j+1})$ by intersection of the successors. Lifting bases of these quotients gives simultaneous height vectors. Descending induction gives spanning and summing the differences over the northeast rectangle gives exactly $a_{ij}$ vectors there. The signed jumps $j-i$ with counts $m_{ij}$ sum to $h(Q)-h(P)$ for $h(P)=\sum_{i>0}\dim P^i$.

Consider a finite ordered chain with trivial flags at both ends, meaning all positive levels there are zero. Adjacent jump multisets are the prescribed types. Starting with labels at zero, distribute those at incoming height $i$ to outgoing heights $j$ in the numbers $m_{ij}$. The two marginals are exactly the incoming and outgoing inventories.

Conversely, given integral jumps $b_{rc}$ in labelled columns with

$$
 h_{rc}=\sum_{a\le r}b_{ac}\ge0,\qquad h_{mc}=0,
 \tag{4}
$$

take the level $i$ at step $r$ to be spanned by basis labels with $h_{rc}\ge i$. This realises those adjacent jumps. Thus for unlabelled data there must exist a permutation of **each** row giving (4). One may enumerate the distinct permutations. The construction need not split the original chain in one basis. This is the finite adjacent-type criterion of [Flags, §§1.1 to 1.3] and [Operators, Stage B, §5].

### 4.2. The first functor

For $m\ge1$ use one terminal slot per column and one slot per nonempty proper prefix and column. Take $P=0$ and define

$$
 E(t,u)=(h_{mc}t_c)_c,\qquad H[(t,u)]=\sum_{1\le r<m,c}h_{rc}u_{rc}^2 .
$$

The terminal coordinates lie in the radical. With no steps take the zero object. On labelled arrays the arrows are simultaneous bijections of the columns carrying the whole array. Permuting the slots and outputs gives the required maps, and composition is permutation composition. Ordered steps are fixed. Direct sums of column sets at fixed length give orthogonal sums.

Independent row permutations change the input before the functor is applied.

Equation (1) gives the exact defect

$$
 d_0=\#\{c:h_{mc}\ne0\}+\#\{(r,c):1\le r<m,\ h_{rc}<0\}.
$$

Each bad slot gives a coordinate vector of the lower certificate and its coordinate functional in the upper one. A labelled array works precisely at zero defect. For multisets the criterion is **minimum** defect zero over the finite assignment set. The minimum counts bad slots under the best assignment, without a claim about the fewest edits of jumps.

### 4.3. What the local square measures

For a pair of flags the lattice $\sum_i z^{-i}P^i[[z]]$ has basis $z^{-i}v$ in height $i$. Expressing that basis in the lattice of $Q$ gives $z^{j-i}$, fixing the sign [Flags, §2.1]. For a local edge taking a standard lattice to the lattice with elementary divisors $\pi^{s_i}$ the measured list is $s_i$. Thus the same list occurs by taking the diagonal edge with $s_i=j-i$ in matched coordinates.

On the square of [Square, §1], the sum is the valuation of its determinant. Each place of degree $f_v$ contributes $f_v$ copies in the rational measurement. This operation uses integer multiplicities over any residue field.

In the square the two path composites must agree and the determinants of **individual** edges must be units at the measured places. The two requirements are separate. A labelled closed chain instead has zero column totals across its steps. An arbitrary row of such a chain need not satisfy the square axioms. For an actual common example take the heights $(0,0),(1,0),(0,1),(0,0)$.

The middle leg has signed list $(-1,1)$. At the place $2$ take $L=\operatorname{diag}(1/2,2)$, the other edge out of the origin equal to $L$ and both final edges equal to $I$. Both transports agree and every determinant is one. For the measured diagonal $D=\operatorname{diag}(-1,1)$ the normalised pairing on matrices gives

$$
 \operatorname{tr}(g(D)^t g(D))=g(-1)^2+g(1)^2 .
$$

Indeed the two adjoint laws and unit normalisation of [Square, §1] make the matrix units orthonormal, by moving their left and right factors across the pairing. The first signed moment is zero, the second is two [Square, §4]. This positive trace on polynomial tests and the signed prefix form on slots have different domains.

**Minimal failure I.** Total balance does not imply (4). In rank one, the ordered rows $(-1),(1)$ give terminal zero and first square $-1$. Reversing them gives zero defect. Rank zero has no slots, and with at most one step a balanced rank-one chain cannot have a bad prefix. Two nonzero integral jumps of absolute value one have the smallest possible magnitudes.

More generally no single step with zero **column** totals can fail. The example concerns column balance and ordering.

## 5. Primitive positivity and complementary tests

### 5.1. The second functor

Use the connected even model of [Cycles, §2]. Let $C=\bigoplus_{r=0}^n C^r$ be a finite commutative graded rational algebra with $C^0=\mathbb Q1$, a top integral $C^n\simeq\mathbb Q$ extended by zero, and perfect $B(u,v)=\int uv$. Degrees are codimensions. Mark $h\in C^1$, $L=h\cdot$, and a graded unital subalgebra $A$ containing $h$.

For $2r\le n$ assume $L^{n-2r}:C^r\to C^{n-r}$ is an isomorphism. Put $m_r=n-2r$ and

$$
 P^r_{\rm prim}=\ker(L^{m_r+1}|_{C^r}),\qquad
 Q_r(u,v)=(-1)^r B(u,L^{m_r}v).
$$

On each primitive space require $Q_r$ positive definite. Define $G$ by orthogonal strings $L^jP^r_{\rm prim}$ with metric $w_{r,j} Q_r$, where $w_{r,0}=1$ and $w_{r,j}=j(m_r-j+1)w_{r,j-1}$ for $1\le j\le m_r$. The strings give a direct sum. In a lower grade $r>0$, $L^{m_r+1}$ maps $LC^{r-1}$ isomorphically onto $C^{n-r+1}$ by the preceding Lefschetz isomorphism.

Subtract the unique component there to obtain a primitive. Induct upwards and transfer to the upper grades by the assumed isomorphisms. Positivity of $G$ follows. Using the raw intersection form in its place would change the test.

For each grade $r$ take

$$
 U=C^r,\quad X=(A^{n-r})^\vee,\quad
 Pu=B(u,-)|_{A^{n-r}},\quad Eu=u\in C^r,\quad H=G|_{C^r}.
$$

One can restrict the domain to $A^r$ with $E$ the inclusion. Graded algebra isomorphisms preserving the integral, $h$ and $A$ carry the primitive spaces and weights to their counterparts. On $X$ use the dual of the inverse map on complementary images. This makes the observation square commute and respects composition. The restriction from the image problem to the ambient data is realised by the domain inclusion.

In the ambient problem $d_0=\dim C^r-\dim A^{n-r}$ by perfection and extension of functionals. In the restricted problem it is

$$
 \dim\big(A^r\cap(A^{n-r})^{\perp_B}\big).
$$

If $A$ is the image of a graded map, the latter space identifies with the kernel of complementary testing modulo the kernel of the map, by sending a class to its image. When the restricted pairings are perfect, $\dim A^r=\dim A^{n-r}$, so the ambient index is exactly the missing dimension in $C^r$. Missing a specified target still requires that the target and inclusion be supplied.

The strict primitive hypothesis can itself be tested before constructing $G$. In a separate grade set $U=P^r_{\rm prim}$, $P=E=0$ and $H=Q_r$ restricted to this space. Its defect counts negative directions, and the rank of the associated map $U\to U^\vee$ measures the remaining degeneracy. Strict positivity requires zero defect and full rank.

The same isomorphisms carry this test to the corresponding primitive space. This distinction matters because in the ambient problem $E$ is already injective and the value of its defect cannot depend on $G$.

### 5.2. Minimal failure II

Perfect tests on the image and positive primitive forms do not give all fixed classes. Set $n=2$ and take

$$
 (1\mid h,e\mid t),\qquad h^2=t,\quad he=0,\quad e^2=-t,\quad \int t=1,
$$

with unit and products above the top zero. Associativity follows since a positive triple product is above the top. The middle Gram matrix of $B$ is $\operatorname{diag}(1,-1)$ and the extremal grades pair by one. The primitive generators $1,e$ have signed norms one and $G=\operatorname{diag}(1,2,1,4)$. Let $F$ act by $3^r$ in grade $r$ and specify the target $\ker(F-3^r I)$, all of that grade.

For $A=\mathbb Q[h]$, the image tests in every grade are perfect. Yet the ambient grade-one row $(1,0)$ misses $e$, and the additional row $B(-,-e)$ detects it. The restricted defect is zero and the ambient defect one. Taking $A=C$ removes the gap while preserving perfect testing. Ranks are minimal in this class.

The powers through $h^n$ are nonzero in separate grades by the first Lefschetz isomorphism. For $n=0,1$ the endpoint dimensions leave no omission. For $n\ge2$ an omitted class needs at least $n+2\ge4$ dimensions. These are algebraic examples, with no asserted geometric source of the classes.

## 6. Reciprocal polynomials and finite Li tests

### 6.1. The third functor

Fix an integer $q>1$, $m=2g>0$, and $p(T)=\sum_{j=0}^m c_j T^j$ rational with $c_0=1$ and $p(T)=q^gT^m p(1/(qT))$. Let $\chi(X)=X^m p(1/X)$, with nonzero complex roots $\alpha$ counted with multiplicities. Put $S_k=\sum_\alpha\alpha^k$, $S_0=m$. Inversion $\alpha\mapsto q/\alpha$ and conjugation preserve the multiset. The identity $-Tp'(T)=p(T)\sum_{k\ge1}S_kT^k$ computes these numbers rationally.

Take $U=\mathbb Q[X]/(\chi)$, $P=E=0$, and

$$
 H(f,g)=\sum_\alpha f(q/\alpha)g(\alpha),\qquad
 W_{ij}=q^{\min(i,j)}S_{|i-j|},\quad 0\le i,j<m .
 \tag{5}
$$

Evaluation is well defined on the quotient. Inversion gives symmetry and the displayed rational matrix in the monomial basis. Intrinsically $H(f,g)$ is the trace of multiplication by $f^\ast g$, where $X^\ast=q/X$. Indeed over the complex numbers multiplication at a root of multiplicity $b$ is triangular on the corresponding truncated polynomial factor, with $b$ equal diagonal entries.

Inversion preserves the defining ideal by reciprocity. Allow isomorphisms of these finite rational algebras preserving the involution, with $q$ fixed and the element $X$ marked for the Li tests. Conjugation of multiplication operators preserves trace. The induced linear isometries compose. Equivalently arbitrary changes of presentation transport the marked multiplication matrix and vector $1$.

Forgetting the mark retains the form but can lose the specified probes.

For every integer $n\ge1$ the finite coordinate is $z=\alpha^2/q$, with $\rho=(1-z)^{-1}$ and $1/\infty=0$. In the same space take $v_n=1-q^{-n}X^{2n}$ reduced modulo $\chi$. Then

$$
 H[v_n]=2\lambda_n,\qquad
 \lambda_n=\sum_\alpha(1-z^n)=m-q^{-n} S_{2n}.
 \tag{6}
$$

Expand and use inversion. These are squares on selected vectors. Testing a list checks those directions individually. Cross terms matter when passing to a span.

### 6.2. The exact index and its scope

The index $d_0$ counts the two-element orbits on distinct nodes of $\alpha\mapsto q/\overline\alpha$. Indeed after Hermitian extension the square is $\sum_\alpha\overline{f(q/\overline\alpha)}f(\alpha)$. Evaluation onto the distinct nodes is surjective by interpolation in degrees below $m$. The evaluation kernel is radical.

A fixed node contributes a positive line, a two-element orbit of multiplicity $b$ contributes $\left(\begin{smallmatrix}0&b\\b&0\end{smallmatrix}\right)$. Rational congruence diagonalisation gives the same signs after Hermitian extension. In particular a rational unsafe certificate always exists.

Consequently $d_0=0$ precisely on the circle $|\alpha|=\sqrt q$. There each Li sum equals $\tfrac12\sum_\alpha|1-z^n|^2$. Conversely if a node lies off the circle, $R=\max |z|>1$ by inversion. Choose $k$ with $R^k>2m$. Among the $6^m+1$ vectors of fractional parts of $\ell k\arg(z)/(2\pi)$ over all nodes, $0\le\ell\le6^m$, two fall in the same box of side $1/6$ partitioning the unit cube.

For the positive difference $n$ of their multipliers $\ell k$, all cosines of $n\arg(z)$ exceed $1/2$. Hence the real sum $\sum z^n>R^n/2>m$. This proves the equivalence with **all** finite Li signs [Weil, §§1.1 to 1.4]. The matrix test uses no angular computation.

A related input in [Weil, §2.1] uses a positive rational coefficient window $a_0,\ldots,a_d$ with $d\ge1$ and $J(X)=\sum_{j=0}^d\binom dj a_jX^j$. For its roots $r$, the Hermite matrix $(\sum_r r^{i+j})_{0\le i,j<d}$ is another rational symmetric form with $P=E=0$. Its square on a real polynomial $f$ is $\sum_r f(r)^2$.

A nonreal conjugate pair admits interpolated values $i,-i$ and zero elsewhere, giving a negative square. The interpolant is real by uniqueness. Thus this test detects real-rootedness, including multiplicities. The finite multiplier statement in that source requires its own hypotheses. No window relating $J$ to $p$ is prescribed here.

### 6.3. Minimal failure III

One strictly positive finite Li sum does not imply positivity of (5). Take

$$
 q=2,\qquad p(T)=(1-3T+2T^2)(1+2T^2).
$$

The nodes are $1,2,\pm i\sqrt 2$. The first five traces are $4,3,1,9,25$, whence $\lambda_1=7/2$ and $\lambda_2=-9/4$. The matrix and an unsafe vector are

$$
 W=\begin{pmatrix}4&3&1&9\\3&8&6&2\\1&6&16&12\\9&2&12&32\end{pmatrix},
 \qquad f=(X^2+2)(2X-3).
$$

The values at $1,2$ are $-3,6$ and both others vanish. Therefore $H[f]=-36$. There is one exchanged pair and $d_0=1$. The leading minors through order three are $4,23,252$, so the coefficient of $X^3$ alone is an optimal additional observation. A matched circle control replaces $3$ by $2$ in the first factor.

Degree two gives $p=1-aT+qT^2$ and $\lambda_1=(4q-a^2)/q$, already decisive by the quadratic formula. Degree four is therefore the smallest in this reciprocal class, $q=2$ the least permitted integer, and index two the earliest possible failure after passing index one. This formal polynomial need not come from a curve.

## 7. Tensor evaluation, rank and flip invariants

### 7.1. The fourth functor

Let $A,B,C$ be rational spaces and $\mathcal A$ a finite set of labelled nonzero factor triples $(a,b,c)$ in them. An atom records its factors. For $U=\mathbb Q^{\mathcal A}$ define the linear extension

$$
 \tau[a,b,c]=a\otimes b\otimes c,\qquad
 \ell[a,b,c]=1,\qquad P=(\ell,\tau).
$$

Evaluation against a decomposable dual gives the product of three scalar evaluations. Such duals span the full tensor dual by choosing bases. In particular the matrix multiplication target in the trace convention is

$$
 M_{nmp}=\sum_{i,j,k} e_{ij}\otimes e_{jk}\otimes e_{ki}.
$$

Contraction against the three input matrices gives $\operatorname{tr}(ABC)$ with the indicated cyclic indexing. Equality to a target is entrywise equality. Nonnegative integral counts encode unordered decompositions from the library. Their length bounds the tensor rank from above.

Use the flip rule of [Tensors, “Mutation rules, admissions and distances”]. With a common first factor, in cyclic order, replace

$$
 (a,b,c),(a,d,e)\quad\longleftrightarrow\quad
 (a,b+w d,c),(a,d,e-w c),\qquad w\in\{1,-1\}.
 \tag{7}
$$

Require nonzero outputs in the library. The two new cross terms are $w a\otimes d\otimes c$ and its negative. Both length and every tensor coefficient are invariant. The reverse rule uses $-w$. A merge of terms with two common factors adds the remaining factors and, when nonzero, reduces length. It is excluded from the fixed-length graph.

Mark a set of retained flips and let $R$ be the rational span of their input counts minus output counts. Set

$$
 E:U\longrightarrow U/R,\qquad H=0 .
$$

A linear functional is invariant under the retained moves exactly when it belongs to $R^\circ=(U/R)^\vee$. Here $R\subseteq\ker P$. Therefore

$$
 d_0=\dim(\ker P/R)
     =\dim\big(R^\circ/\operatorname{im}P^\vee\big).
 \tag{8}
$$

Thus the theorem counts the extra independent linear invariants needed beyond length and tensor coefficients. In particular $d_0=0$ means those observations determine **all linear invariants**. In coordinates any matrix whose rows form a basis of $R^\circ$ represents the quotient up to isomorphism.

Arrows are factor isomorphisms carrying the labelled library bijectively and preserving the marked moves in both directions. They give permutations on $U$, the identity on length, the tensor product on coefficients and the induced map on the quotient. Multilinearity gives both commuting squares. Quotient maps and tensor products preserve composition.

The construction also carries the three contraction maps of the target when a target is marked.

### 7.2. Rank information in the same language

For a marked tensor $Z$ use, in a separate grade, $U=A^\vee$, $P=0$, $E(\phi)=(\phi\otimes1\otimes1)Z$ and $H=0$. A factor isomorphism acts by the inverse dual on the first dual space and by the tensor product on the other two. This gives a functorial rank lower bound. The defect is the rank of this flattening, since a sum of $r$ simple tensors has contraction image in the span of $r$ dyads.

A nonzero minor supplies independent rows and hence a dual certificate. The three grades give three lower bounds on the **same** rank, so use their maximum for that purpose. Adding their costs answers the separate question of testing all three domains.

For a calibration from [Tensors, “Small exact gaps and degeneration certificates”] let

$$
 Z=e_{100}+e_{010}+e_{001}.
$$

This is a restriction of $M_{222}$. Take the three matrices in order

$$
 \begin{pmatrix}x_1&x_0\\x_0&0\end{pmatrix},\quad
 \begin{pmatrix}y_0&0\\y_1&0\end{pmatrix},\quad
 \begin{pmatrix}z_0&z_1\\0&0\end{pmatrix}
$$

and expand the trace. All three contraction ranks are two. The first slices span the pencil

$$
 \begin{pmatrix}\beta&\alpha\\\alpha&0\end{pmatrix}
 \quad\text{with determinant }-\alpha^2 .
$$

Rank two would require two independent dyads spanning that plane, since contracting two products spans at most their two dyads. The nonzero singular matrices in the plane are precisely the nonzero multiples of the first matrix unit, giving just one projective point. Hence rank is three by the displayed decomposition. The obstruction uses the shape of the slice space as well as its dimension.

A valid flip of the first two terms with common third factor and $w=1$ keeps this tensor and length three. Neither the flip nor the three observation counts prove minimality on their own.

### 7.3. Minimal failure IV

Even agreement on **every** linear invariant need not give a path. Work in format $1\times1\times1$ with library

$$
 X=(1,1,1),\quad U_2=(1,1,2),\quad V=(1,1,3),\quad Y=(1,2,1).
$$

Here letters denote atoms, juxtaposition denotes a multiset, and sums denote count vectors. Allow all cyclic flips (7) staying inside the library, with no free rescaling. Two legal first-factor flips, in the given input order with $w=1$, are

$$
 XU_2\longrightarrow YX,\qquad XV\longrightarrow YU_2 .
$$

Their signed differences are $r_1=U_2-Y$ and $r_2=X+V-Y-U_2$. These are independent. The length row $(1,1,1,1)$ and evaluation row $(1,2,3,2)$ are also independent in the displayed library order. Hence $R=\ker P$ has dimension two, $d_0=0$, and

$$
 \delta=X+V-2U_2=r_2-r_1\in R .
$$

The endpoints $XV$ and $U_2U_2$ have length two and value four. Yet two identical factors in each position of a repeated triple force a zero output factor in (7), for either sign and every cyclic order. Thus $U_2U_2$ is isolated, even if additional output atoms were permitted. Reversibility excludes any path into it.

The obstruction disappears with one extra copy of $X$. The path $XXV\to XYU_2\to XU_2U_2$ uses the second flip and the reverse of the first. Formal subtraction cancels the extra copy. A legal execution needs it present. The format has the least positive dimensions.

For endpoints in canonical scalar form $(1,1,c)$ and a fixed nonzero target, length one has a unique multiset, and length zero cannot realise the target. Thus length two is minimal for this separation with canonical endpoints. Intermediate states can use $Y$. No assertion of length minimality is made for arbitrary differently labelled representatives of one scalar.

One can recover connectivity with a different domain. For a finite library at fixed length and target, take the vector space on whole states and quotient by the span of edge differences. A path telescopes to its endpoint difference. Conversely the indicator of a component annihilates every edge difference and separates endpoints in different components [Operators, Stage B, §4].

The linear map from states to their atom counts sends edge differences into $R$. In this example it kills a nonzero difference **after passage to the quotients**. This identifies exactly where the information was lost.

## 8. A simultaneous calculation

First place all four chosen source components in a common grade. Choose $V=\mathbb Q^3$ with coordinates $x,y,z$ in that grade. The following maps specify a restriction as in §2. We state the maps because the source objects alone contain no preferred identification of their coordinates.

| Input | Image of $(x,y,z)$ | Exact output | Square |
|---|---|---|---|
| One labelled column $(-2),(2)$ | Terminal zero, first prefix slot $x$ | $0$ | $-2x^2$ |
| Surface in §5, ambient grade one | $xe$ | $xe$ | $x^2$ |
| Reciprocal quartic in §6 | $(yf+zg)/6$, $g=(X-1)(X-2)$ | $0$ | $-y^2+z^2$ |
| Scalar library in §7 with only the first flip retained | $x\delta$ | $x[\delta]$ modulo $\mathbb Q r_1$ | $0$ |

All four observations vanish after substitution. In the third row $f$ vanishes at the two imaginary nodes and $g$ at the two real ones. At the imaginary nodes $g=-3X$, so $H[g]=36$ and $H(f,g)=0$. In the fourth row $P\delta=0$, and the coefficient of $X$ separates $\delta$ from $\mathbb Q r_1$. The distinction between the full graph of §7.3 and this subgraph is essential to that output.

The combined equation has rank **one**, since both nonzero outputs use $x$. The square is $-x^2-y^2+z^2$. The negative index on the exact kernel is one, giving $d_0=2$. Counting the unrestricted negative index plus the equation rank would give three. Computing on the separate images and adding their defects would charge for the same $x$ repeatedly.

For independent inputs the direct sum formula of §3 would instead apply.

Let $x^\vee,y^\vee,z^\vee$ denote coordinate rows. Take $T_1=\langle y^\vee-z^\vee\rangle$, $T_2=T_1+\langle x^\vee\rangle$, priced at one and three. The spaces after all rows of each level are available are $K_1=\{y=z\}$ and $K_2=\{x=0,\ y=z\}$. The profile is $(2,1,0)$. The plane spanned by the first two coordinate vectors is entirely unsafe away from zero.

Its first axis remains unsafe in $K_1$. These two lower certificates force price at least four. Buying the two displayed rows attains it, leaving an isotropic line.

Replacing the cheap row by $z^\vee$ gives $(2,2,1)$ and a surviving negative $y$ axis. Even unlimited repetitions of those two tests fail. Allowing all rows at a third level of cost five gives $(2,2,1,0)$ and optimum eight, attained by $x^\vee,y^\vee$. The original cheap row was useful because its kernel met the zero set in a line. Its price and its linear rank alone do not explain this.

## 9. Limits of transfer and verification

**NO_FORCED_LINK.** Each construction has specified input data, arrows and a precise target predicate. A common proof about these predicates supplies no functor from one source category to another. The pullback in §8 is a chosen experiment. Changing its arrows changes the result.

* The finite labels realise adjacent types. A global correspondence would require arithmetic objects, comparison maps and compatibility beyond these inventories. No global Langlands statement follows.

* The specified fixed space in §5 is an algebraic target. Supplying cycles and proving their image fills a geometric target is a separate problem. No global Hodge conjecture is decided. The globular expansion in [Cycles, §1] concerns a split map and bijections through degree $n+1$, with higher surjectivity left open there. It supplies no cycle map for §5.

* The coordinate in (6) belongs to a finite reciprocal polynomial. A comparison with a completed global function, its zeros and its analytic Li coefficients would require independent analytic identities [Weil, §3.3]. No global Riemann hypothesis is decided.

* A path verifies a decomposition at a specific length. The quotient in (8) concerns linear invariants on a specified library. No asymptotic family of multiplication algorithms or proof of $\omega=2$ is obtained.

The companion [exact verifier](verify_math_unification_monograph.py) constructs rational certificates, checks their equations and attacks them by mutation. Its finite loops test the proof on examples. The arguments in §§2 and 3 carry the quantifiers over arbitrary dimensions and test flags.

The [structural review](RECURSIVE_WHY_PEEL_MATH_MONOGRAPH.md) isolates the hypotheses and the [receipt](MATH_MONOGRAPH_RECEIPT.md) records reproducibility.

## Sources and precise dependencies

The following six supplied studies are cited by title and section. Their notation has been translated to the spaces of §2. The proofs above include the finite reductions used in the theorem.

* **[Flags]** *What finite flags determine*, §§1.1 to 1.3, 2.1 and 4. Rectangle counts, labelled chains, lattice orientation and restricted tests.

* **[Square]** *Integral spectral geometry on a finite square*, §§1 and 4. Place measurements, transport hypotheses and the normalised trace on polynomial tests.

* **[Cycles]** *What positivity detects, and what a realization can miss*, §§1 and 2. Scope of the globular comparison, primitive signs, weighted strings, complementary testing and the rank four algebra.

* **[Weil]** *Finite Weil positivity, rational Li sums and Jensen obstructions*, §§1.1 to 1.4, 2.1 and 3.3. Rational coordinate, involution form, finite circle criterion, Hermite test and global boundary.

* **[Tensors]** *Matrix multiplication, exact deformations and the height of a secant*, sections “Conventions and multiplication schemes”, “Mutation rules, admissions and distances” and “Small exact gaps and degeneration certificates”. Trace convention, allowed pair moves and the slice pencil.

* **[Operators]** *How many target directions escape a finite test?*, Stage A §§1 and 2, Stage B §§4 and 5. Observation quotient, relative nonnegative extension, graph separation and the integral assignment boundary.
