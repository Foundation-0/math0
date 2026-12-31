# Frobenius rank-test defects, moving-leg transport, and the integral Darboux cusp

A finite-row rank test can lose information even when the coefficient ring has a finite chain of ideals. The defect is measured by the largest cyclic factors of a twisted quotient. For lattice transport the relevant bound is the longest marked run, and for a stationary Darboux operator it is the fixed divisor of an integer polynomial.

## I. Optimal signed defect over finite chain rings

Let $R$ be a finite nonzero commutative local principal ideal ring, with maximal ideal $(\pi)$ and residue field of size $q$. Write $k$ for the smallest positive integer with $\pi^k=0$. For a field use $\pi=0$ and $k=1$. This includes $\mathbb Z/p^k\mathbb Z$, on which the only unital automorphism is the identity.

Every nonzero element is a unit times some $\pi^a$. Indeed, the descending chain of powers stabilizes. If $(\pi^a)=(\pi^{a+1})$, then $\pi^a=\pi^{a+1}u$ for some $u$, and $1-\pi u$ is a unit, so $\pi^a=0$. Dividing a nonunit successively by $\pi$ therefore terminates at a unit for any nonzero element. The ideals form a chain and $\operatorname{ann}(\pi^a)=(\pi^{k-a})$ for $0\le a\le k$.

For a finite $R$-module $M$, let $\ell(M)=\log_q|M|$. Each quotient $\pi^{j-1}M/\pi^j M$ is a residue vector space. Its dimension contributes one summand to $\ell(M)$. Counting fibres gives additivity in short exact sequences.

**Theorem I.** For any automorphism $\sigma$ of $R$, applied entrywise, and any $S\le R^n$, put $T=\sigma^{-1}S$ and $H=S\cap T$. Write $T/H\simeq\bigoplus_i R/(\pi^{b_i})$ with positive lengths $b_1\ge b_2\ge\cdots$, padded with zeroes. For each integer $r\ge0$,
$$
\max_{B\in R^{r\times n}}\{\ell((\sigma B)S)-\ell(BS)\}
=\sum_{i=1}^{r}b_i.
$$
Some maximizing $B$ satisfies $BS=0$.

**Proof.** In any presentation matrix a nonzero entry of least $\pi$-valuation divides every entry. Move it to the first corner, scale by a unit, and use row and column operations to clear its row and column. Repeating on the remaining block gives the cyclic decomposition. Applied to a generator matrix in $R^r$, the same procedure diagonalizes the submodule in an ambient basis and gives at most $r$ generators.

The bijection $\sigma$ identifies $BT$ with $(\sigma B)S$. The signed gap is at most $\ell((BT+BS)/BS)$ by additivity, since $\ell(BS)\ge\ell(BT\cap BS)$. Put $C=(BT+BS)/BS$. The map from $T$ onto $C$ kills $H$, so $C$ is a quotient of $T/H$. It is also a quotient of the submodule $BT\le R^r$, so $C$ has at most $r$ generators.

Multiplying a generating list by $\pi^{j-1}$ bounds the dimension of the $j$th layer of $C$ by $r$. Surjection from the corresponding layer of $T/H$ bounds it by the number of $b_i\ge j$. The latter dimension also recovers the cyclic lengths intrinsically. Summing the smaller bounds over $j=1,\ldots,k$ gives $\sum_{i\le r} b_i$.

Project $T/H$ onto the first $r$ factors available. Embed each chosen $R/(\pi^b)$ in a separate coordinate of $R^r$ by multiplication by $\pi^{k-b}$. Through $(T+S)/S\simeq T/H$, this is a map on $T+S$ killing $S$. To extend it, diagonalize $T+S$ in an ambient basis $e_i$, with nonzero generators $\pi^{a_i}e_i$. Each prescribed image is killed by $\pi^{k-a_i}$ and belongs to $\pi^{a_i}R^r$.

Choose a preimage under multiplication by $\pi^{a_i}$ for the value on $e_i$. Give the unused basis vectors value zero. The extended matrix $B$ kills $S$ and its image on $T$ has the desired length. This proves equality.

The empty matrix gives $r=0$. Increasing $r$ past the number of positive parts adds zero, including when $r>n$. If $H=T$, then $S=T$ by equal cardinalities, and every gap is zero. A zero intersection gives the lengths of $T$ itself. The formula covers $S=0$, $S=R^n$ and $n=0$. When $\sigma^2=1$, replacing $B$ by $\sigma B$ negates the gap, so the same maximum holds for the absolute gap.

**Mixed lengths and invisible reduction.** Set $R=(\mathbb Z/4)[w]/(w^2+w+1)$ and $\sigma(w)=-1-w$. The reduction modulo $2$ is the field of four elements. An element which is nonzero there lifts a unit, because $1+2v$ has inverse $1-2v$. Every nonzero element of $2R$ is twice a unit. Thus the uniformizer is $2$ and $\sigma$ lifts squaring.

Take $S=\{(x,y,wx,2wy):x,y\in R\}$ and $B$ with rows $(-w,0,1,0)$ and $(0,-2w,0,1)$. Its kernel is $S$. The image of $(\sigma B)S$ is $R\oplus 2R$ because $w-\sigma(w)=1+2w$ is a unit. Hence the parts are $(2,1)$ and the one-row and two-row optima are $2$ and $3$. The second graph alone reduces to the rational coordinate line and still has defect one upstairs.

Over $(\mathbb Z/8)[w]/(w^2+w+1)$ the same argument gives a length-three ring. Lifting a residue inverse leaves an error in the nilpotent ideal $2R$, removable by a finite geometric sum. The three graphs with slopes $w,2w,4w$ have signed optima $3,2,1$, because each slope differs from its conjugate by a unit times the corresponding power of $2$.

## II. Sharp iterate cutoff for a marked clock

Let $O$ be a discrete valuation ring with fraction field $K$, uniformizer $z$ and standard lattice $V=O^d$. A lattice here is the image of $V$ under an invertible matrix over $K$. Index the vertices by $\mathbb Z$, assign integer multiplicities $m_j\ge0$, and mark the vertices with $m_j>0$. Suppose consecutive runs of marked vertices have bounded length, and let $L$ be the longest, with $L=0$ for no marks.

For the arrow $j-1\to j$ use $g_j\in\operatorname{GL}_d(K)$. For $i<j$ put $G_{ji}=g_j\cdots g_{i+1}$. Endpoint regularity means $G_{ji}V=V$ when $m_i=m_j=0$. Height at most $h$ for a nonnegative integer $h$ means
$$
z^{h(m_i+m_j)}V\subseteq G_{ji}V\subseteq z^{-h(m_i+m_j)}V
\qquad(i<j).
$$

**Theorem II.** To test endpoint regularity or height at most $h$, it suffices to test $j-i\le L+1$. The cutoff is sharp for endpoint regularity and each positive integer $h$, even in rank one. At height zero the sharp cutoff is one for positive rank. The claim applies to a periodic lift of a cycle with at least one unmarked vertex.

**Proof.** Define $H_0=1$, extend by $H_j=g_jH_{j-1}$ in both directions, and put $X_j=H_j^{-1}V$. For lattices $X,Y$ write $d_\infty(X,Y)$ for the smallest integer $a\ge0$ such that $z^a X\subseteq Y\subseteq z^{-a}X$. The minimum exists by clearing the denominators in both transition matrices.

The two inclusions imply symmetry. Composing inclusions proves the triangle inequality. Distance zero is equality.

The identity $H_j=G_{ji}H_i$ converts the interval comparison to the comparison of $X_i,X_j$. Consecutive unmarked vertices are at most $L+1$ apart, so the short endpoint tests identify all unmarked lattices with a single $X_*$.

For height tests those endpoint comparisons are included with exponent zero. Every marked vertex has an unmarked neighbour within distance $L$ along the index line.

Thus the short height tests give $d_\infty(X_j,X_*)\le h m_j$ at each marked vertex. The triangle inequality then gives $d_\infty(X_i,X_j)\le h(m_i+m_j)$ for every pair. Conversely these bounds from $X_*$ follow by comparison with any unmarked vertex. Under endpoint regularity the minimum height is therefore
$$
\max_{j\,:\,m_j>0}\left\lceil\frac{d_\infty(X_j,X_*)}{m_j}\right\rceil .
$$

The maximum is zero if the mark set is empty. For infinitely many marks this expression is a supremum in the extended nonnegative integers and may be infinite.
If $h=0$, equality along single arrows chains along each interval.

**Sharpness.** For each $L\ge1$, mark $0,\ldots,L-1$ with multiplicity one and set $g_0=z$, all other arrows being $1$.
A short interval crossing $g_0$ has product of order exactly one and has a marked endpoint. It passes every positive-height test.

The interval from $-1$ to $L$ has both endpoints unmarked and fails at length $L+1$. For $L=0$, take the same arrow and no marks, so length one fails. These examples also give necessity at height zero.

For a cycle of period $M=L+2$, mark the $L$ consecutive residues starting at $-1$, and set $g_j=z$ for $j\equiv-1\pmod M$, with the other arrows $1$. The bad interval now goes from $-2$ to $L-1$. Each interval of length at most $L$ crosses at most one nontrivial arrow and, if it does, has a marked endpoint. This includes the wrap across zero for $L\ge2$ and gives the same sharpness on the periodic lift.

**Application to graph orders.** For a field $k_0$, let $k_0[\mathbb R_{\ge0}]$ have basis $Q^\lambda$ with $Q^\lambda Q^\mu=Q^{\lambda+\mu}$. Least exponents of finite sums show it is a domain. In its fraction field $F$, fix $b>1$ and $a>0$. Let $\theta_b$ multiply exponents by $b$ and fix $Y$, and set $D_j=(Y-Q^{ab^j})$ in $F[Y]$. The local rings at these distinct graphs are DVRs.

Identify the local ring at $D_j$ with the one at $D_0$ via $\theta_{b^{-j}}$. For a time-$b$ matrix $G$, the length-$n$ product $G\,\theta_b(G)\cdots\theta_b^{n-1}(G)$ at $D_j$ becomes $g_j\cdots g_{j-n+1}$ with $g_j=\theta_{b^{-j}}(G)$. The endpoint multiplicity is $m_j+m_{j-n}$.

If both $G$ and its inverse are regular off the one-step endpoint graphs, meaning the graphs of the single arrows $g_j$ with a marked endpoint, only intervals meeting an arrow adjacent to a mark need attention.

This bounds generic graph orders on a single discrete orbit. A comparison at a special-fibre collision requires its own integral analysis. Theorem II places no conditions on a real-time action or on a global space carrying it.

## III. The integral modular kernel of the Darboux cusp

Let $D$ be a formal differential operator over the Laurent ring in $x$, with $Df=fD+f'$. Its powers are a free left basis of the formal operator ring. They act by ordinary differentiation on Laurent polynomials. Write
$$
A=D-x^{-1},\quad B=D+x^{-1},\quad
L=AB=D^2-2x^{-2},\quad P=ADB=D^3-3x^{-2}D+3x^{-3}.
$$

**Theorem III.** Over $\mathbb Z$ and over $R_N=\mathbb Z/N\mathbb Z$ for each $N\ge1$, the formal spectral algebra is the cusp algebra with relation $P^2=L^3$. Here the formal spectral algebra means the subalgebra generated by $L$ and $P$.

Over a nonzero coefficient ring its basis is $Q_0=1$, $Q_{2j}=L^j$ for $j\ge1$, and $Q_{2j+3}=PL^j$ for $j\ge0$. The integral action is faithful. The kernel over $R_N$ is
$$
\bigoplus_{m\ge2} \frac{N}{\gcd(N,m(m-2)!)}\,R_N Q_m .
$$

**Proof.** The relation $Dx^{-1}=x^{-1}D-x^{-2}$ gives $BA=D^2$ and the displayed $L,P$. It follows that $Q_m=AD^{m-2}B$ for $m\ge2$ and $Q_mQ_n=Q_{m+n}$ for $m,n\ge2$. In particular $[P,L]=0$ and $P^2=L^3$. This is the stationary Darboux pair. In the cusp quotient, reduce to degree at most one in the variable for $P$, using the monic relation.

The reduced monomials have distinct orders and leading coefficient one in the formal operator ring. The highest-order coefficient of any nonzero combination remains nonzero, including over rings with zero divisors. Hence the formal algebra has the claimed presentation. For $N=1$ both sides are zero and the kernel formula holds.

On $x^n$ for any integer $n$, the action of $B$ gives $(n+1)x^{n-1}$. Taking $m-2$ derivatives and then applying $A$ gives
$$
Q_mx^n=c_m(n)x^{n-m},\qquad
c_m(n)=(n+1)(n-m)\prod_{j=1}^{m-2}(n-j).
$$

Among the $m+1$ consecutive inputs $-1,\ldots,m-1$ all values vanish except at $0$ and $m-1$. The two nonzero absolute values are $g_m=m(m-2)!$, with the empty product equal to one. The forward difference of order $m+1$ of this degree-$m$ polynomial vanishes.

Its two end coefficients are $\pm1$, so divisibility by $g_m$ propagates in both directions. Evaluation at $0$ proves that the gcd of all integer values is $g_m$.

In a finite sum $\sum_m a_mQ_m$ acting on $x^n$, the output shifts $n-m$ are distinct. The identity coefficient must be zero, and each remaining coefficient must satisfy $N\mid a_m c_m(n)$ for all $n$. By the fixed divisor this is equivalent to $N\mid a_m g_m$, which is the claimed coefficient ideal.

Over $\mathbb Z$, testing at $n=0$ already forces all coefficients to vanish. For example $c_4$ has monic polynomial content one and fixed divisor eight.

**Prime and prime-power consequences.** A prime $p$ divides $g_m$ exactly when $p\mid m$ or $m\ge p+2$. The image in characteristic $p$ therefore has dimension $p$ with orders $0,2,\ldots,p-1,p+1$, with the middle range empty at $p=2$. In particular the order-$p$ basis element vanishes and the order-$p+1$ basis element survives.

For $k\ge1$, let $s$ be the least integer with $p^k\mid s!$. The identity $m!=(m-1)g_m$ rules out all earlier monic losses. Minimality forces $p\mid s$, so $s-1$ is a unit modulo $p^k$, and $p^k\mid g_s$. This is the first positive order at which a monic basis element acts by zero. The coefficient formula also applies directly to mixed composite $N$.

## Exact obstructions in the dictionary

The rank-one Krichever construction uses a spectral curve, a smooth marked point with a local parameter, and framed sheaf data. The spectral relation alone leaves the sheaf and its framing unspecified. In Drinfeld's finite-field setting the semilinear map comes from Frobenius on the base, and a leg records where the associated lattice comparison can fail to be an isomorphism.

The algebra already shows a difference. In a differential operator ring, $Dx-xD=1$. In the additive-polynomial ring over a characteristic-$p$ field, $\tau x=x^p\tau$ when $x$ is a coefficient.
The lower-order term in the first rule persists integrally. For $\phi(x)=x^p$ on $\mathbb Z[x]$, monomial differentiation gives $D\phi=px^{p-1}\phi D$. Modulo $p$, $D\phi=0$, while $(\phi D)(x)=1$.

A second difference concerns the action on functions. In the formal differential operator ring modulo $p$, $D^p$ is nonzero and commutes with coefficients by the Leibniz rule. It acts by zero on Laurent polynomials, since $p$ consecutive integers have product divisible by $p$. Theorem III gives the exact lost coefficients for one spectral algebra. A Frobenius descent datum requires separate geometric input.

### A split prime need not give a norm element

In $\mathbb Z[\sqrt{-5}]$, reduction modulo $3$ gives $X^2+5=(X-1)(X+1)$ with distinct roots. The two prime ideals $(3,\sqrt{-5}-1)$ and $(3,\sqrt{-5}+1)$ are comaximal, and their product is $(3)$ by the Chinese remainder theorem. Both quotients have size three. An integral element of norm three would satisfy $a^2+5b^2=3$, which forces $b=0$ and gives no integer $a$.

The primes are nonprincipal. For an element $a+b\sqrt{-5}$, the determinant of multiplication on the basis $(1,\sqrt{-5})$ is $a^2+5b^2$, so a principal ideal of index three would give such an element. Even a rational norm of three would give a primitive integer solution of $a^2+5b^2=3c^2$ with $c\ne0$.
Modulo five, the nonsquare $3$ forces $5\mid a,c$. Modulo twenty-five it then forces $5\mid b$.

Thus a completely split prime can index an ideal of the desired norm without giving an element that implements multiplication by that norm. The example concerns the algebraic mechanism for changing scales.

### A preserved valuation can lose its centre

Glue two copies of $\mathbb A^1_k$ along $x\ne0$ and call the two origins $D,D'$. The scheme is integral and both local rings are the same DVR inside $k(x)$. Let $\rho_1$ be the identity and every $\rho_t$ for real $t>1$ be the collapse onto the second chart, by the common coordinate. The collapse is dominant, idempotent and induces the identity on $k(x)$. The maps form an action and preserve the valuation at $D$.

Use $E=\mathcal O(D)$, with local frames $x^{-1}$ on the first chart and $1$ on the second. The rational identity $\rho_t^*E\dashrightarrow E$ is an isomorphism off $D$ and satisfies the cocycle identity there. At $D$ for $t>1$, the source frame is $1$ because $\rho_t(D)=D'$. The target frame is $x^{-1}$, so the map in these frames has coefficient $x$ and determinant order one.

With a fixed DVR centre, local determinant orders add under a cocycle which preserves the valuation. If every time has an $n$th root for each $n\ge1$, each order is divisible by every $n$ and must vanish.

Separatedness over the common base gives uniqueness of the valuation centre when the two centre maps over that base exist. The doubled origin violates uniqueness. In higher rank, determinant order zero still allows exponents $1,-1$, as $\operatorname{diag}(z,z^{-1})$ shows.

### A unit splits when the weight gap gives $c=1$

Let $p$ be prime and $D\ge1$, put $R=\mathbb Z[1/p]$, $c=p^D-1$, and grade $\Gamma=R[x]/(cx)$ by $\deg x=D$. In the derived category of graded $\Gamma$-modules, let $T^D$ denote the free rank-one module on a generator of degree $D$. Define $A=\Gamma\otimes^{\mathbf L}_{R[z]}R$ by sending $z$ of degree $D$ to $x$ and to $0$, respectively.

The two-term free resolution of $R=R[z]/(z)$ makes the underlying $A$ the cofiber of $x:T^D\to\Gamma$. Its unit is the map from $\Gamma$ into that cofiber. For $(p,D)=(2,1)$, $c=1$ and $x=0$, so $A\simeq\Gamma\oplus T^D[1]$ as a module and its unit splits. The unit-fibre map has first tensor power zero. The tensor ideal generated by $A$ contains its unit summand.

For $c>1$, every positive homogeneous component in degree $nD$ has coefficients $R/c$. Since $c$ is prime to $p$, $R/c$ is nonzero, and the $n$th tensor power of the unit-fibre map is the nonzero class $x^n$ for each $n\ge1$. The annihilator of the map is $cR$, including the unit ideal at $c=1$. This nonvanishing argument requires $c>1$.

### Multiplicity, localization and reduction

- At a repeated phase, take two copies of a graph $Y-u=0$ and translate to the distinct graph $Y-v=0$. The scalar $f=((Y-u)/(Y-v))^2$ has pole order two at $v$. Write $q=(Y-u)^2(Y-v)^2$ for the generator of the endpoint ideal. Both $qf=(Y-u)^4$ and $q/f=(Y-v)^4$ are regular, so $qO\subseteq fO\subseteq q^{-1}O$ over the corresponding local rings and the height is at most one.

- For a product of rings $B=\prod_j k[Y]$ with $k$ a field, invert the tuple $P=((Y-1)^2)_j$. In $B[P^{-1}]$ an element has a uniform bound on pole order. In $\prod_j k[Y,P_j^{-1}]$ the tuple with entries $P_j^{-j}$ has unbounded poles. Any $B$-algebra map back would fix the coordinates by the coordinate idempotents and uniqueness of inverses. Such a map cannot exist.

- In the clock's ordinary cosimplicial algebras, meaning the cosimplicial diagram of module categories indexed by the action nerve of the vertex cover, inverting the vertex equations in the product ring gives this uniform localization in each degree. Each structure map selects or repeats finitely many vertices, which transports a uniform bound to another uniform bound.

  At degree one, augmenting every $Q^\lambda$ to $1$ gives the preceding counterexample for a single phase. The componentwise localization has its own universal property among indexed components.

- On a trait $\operatorname{Spec}O$, with generic inclusion $j$ and closed inclusion $i$, the generic line gives $i^*j_*K=K/\pi K=0$. Closing the generic line in a chosen lattice $O$ and reducing instead gives $O/\pi O$. This choice of integral lattice changes the construction.

- Primewise ranks can miss nonzero saturated objects. In the product category of finitely generated abelian groups and finite-dimensional rational vector spaces, $(0,\mathbb Q)$ is saturated in $(\mathbb Z,\mathbb Q)$ and has zero rank at every special fibre. The second factor is divisible by every prime.

- Primewise ranks can also miss limits. Take eventually constant sequences of copies of $\mathbb Z$ or $0$ inside the constant sequence $\mathbb Z$, with mass $\sum_{i\in S}2^{-i}$ for the support $S$. These are exactly the componentwise saturated subobjects with finite or cofinite support.

  Index the positions from $1$. The first $n$ even positions have mass approaching $1/3$. An available upper bound is cofinite and contains an odd position, whose positive mass never disappears from the deficit.

## Exact verification ranges

**Frobenius.** The primary program adjoins cyclic submodules and computes the layers of $T/H$ by fibre cardinalities. The oracle sweeps the distinct intersections of row kernels at each width through $n+1$ and recovers the parts from increments in the signed optima. It also checks attainment among matrices killing $S$.

A row list contributes only its kernel, since the image size is the index of the intersection with that kernel.

| Ambient module | Chain length | Automorphism order | All submodules | Fixed |
| --- | ---: | ---: | ---: | ---: |
| $\mathbb F_4^0$ | 1 | 2 | 1 | 1 |
| $\mathbb F_4^2$ | 1 | 2 | 7 | 5 |
| $\mathbb F_4^3$ | 1 | 2 | 44 | 16 |
| $\operatorname{GR}(4,2)^2$ | 2 | 2 | 33 | 15 |
| $\mathbb F_8^2$ | 1 | 3 | 11 | 5 |
| $(\mathbb F_2[t]/(t^3))^2$ | 3 | 2 | 37 | 31 |
| $(\mathbb Z/8)^2$ | 3 | 1 | 37 | 37 |

The field automorphisms are squaring, with $\mathbb F_8=\mathbb F_2[w]/(w^3+w+1)$. At length three the nontrivial automorphism in the census sends $t$ to $t+t^2$. Both engines sweep all $16^4$ single rows of the mixed graph over $\operatorname{GR}(4,2)$. The oracle also sweeps all $64^2$ rows for each of the three graphs over $\operatorname{GR}(8,2)$.

Both engines also certify an order-three module over $\operatorname{GR}(4,3)=(\mathbb Z/4)[w]/(w^3+2w^2+w-1)$ with $\sigma(w)=w^2$. Take $u=(1,w,w^2)$ and $S=\langle u,2\sigma(u)\rangle\le R^3$. The quotient of $T=\sigma^{-1}S$ by $S\cap T$ has cyclic parts $(2)$, while the quotient of $\sigma S$ by $S\cap\sigma S$ has parts $(1,1)$.

Both engines enumerate $S$, both twists and both intersections as explicit sets and sweep all $64^3$ single rows. The one-row optima $2$ and $1$ are checked against the largest-part rule, and the two-row optima against the enumerated quotient lengths. Attainment is checked against explicit matrices.

The two orientations differ, so the direction of $\sigma$ and the largest-$r$ rule are both tested. The mixed graph's two-row optimum is likewise computed from the enumerated $S$, $T$ and $S\cap T$.

**Clock.** The DVR is $\mathbb Z_{(2)}$ with fraction field $\mathbb Q$. Test all four-arrow words in the identity, $\operatorname{diag}(8,1/8)$, the upper shear of entry $1/2$, the lower shear of entry $1$, the rotation with rows $(0,1),(-1,0)$, and $\operatorname{diag}(2,1)$.

Test all interior multiplicities in $\{0,1,3\}$, with zero at both ends. This gives $34{,}992$ cases with ten intervals apiece. The determinant-two arrows make the inverse bound strictly larger than the denominator bound on the intervals crossing them, so both lattice inclusions are tested.

The primary program builds prefix frames and uses the short-distance criterion. The oracle multiplies every interval directly with scaled integer matrices and uses the adjugate for the inverse bound. They agree on first failures for regularity and heights zero, one and two, and on the least heights for regular cases.

Both generate linear and cyclic sharpness examples for $L=0,\ldots,24$ through explicit matrix products.

**KdV.** Formal Ore products give the primary action. The oracle differentiates monomials recursively, recovers the formal coefficients of $L,P,P^2$ by Newton differences, and computes coefficient ideals by gcd. Orders $2$ through $38$ are checked at $22$ moduli, including $1,6,12,15,18,30,45,60,72,105$. Finite sums through order six are tested modulo $2,3,4,6$.

The runs count characteristic-$p$ survivors for $p=2,3,5,7,11$ in the displayed order range and first losses modulo $p^k$ for $1\le k\le3$. The proofs establish the full infinite ranges. The exact checks for the obstructions include the norm congruence modulo $25$, the two-centre frame calculation, the unit-fibre boundary and repeated-phase telescoping.

## Sources and attribution

The stationary pair is the elementary Darboux transform of the free operator. The spectral and semilinear descriptions follow the classical Krichever and Drinfeld constructions. David Goss, [*What Is a Shtuka?*](https://www.ams.org/notices/200301/what-is.pdf), Notices of the American Mathematical Society 50 (2003), number 1, pages 36–37, describes the semilinear construction.

For the spectral curve and its sheaf, see §1 of the account by Igor Burban and Alexander Zheglov. [Fourier–Mukai transform on Weierstrass cubics and commuting differential operators](https://arxiv.org/abs/1602.08694).

The graph clock and graded cofiber example are from Przemysław Chojecki, [*Arithmetic Shtukas with Moving Legs and Arithmetic Descent*](https://www.ulam.ai/archive/arithmetic_shtukas.pdf). The unit-fibre example is its Theorem 8.7, including the nonvanishing of $x^n$ for $c>1$ proved in part (3).

The doubled-origin example addresses the hypotheses of its Proposition 2.7, and the repeated-phase example its Corollary 3.10. The proofs here use only the algebraic data specified above.
