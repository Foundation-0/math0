# Shift modifications, trace duality and lifting

## What can be transferred

Fix a finite free module, an operator $F$, a chain of submodules, a specified collection of tests and a bound on allowed displacement. Ask which changes of the chain meet the bound, which the tests can distinguish, and which survive reduction or lifting. A test pairing $B$ gives the concrete map
$$
   L_B:x\longmapsto (y\longmapsto B(x,y)).
$$
Its kernel measures invisible changes and its cokernel measures which functionals lack an integral representative. A change of bases transports these questions only with the operator, allowed chains, bound and tests transported too.

The common **exact** example below uses $F=M_X$ on a polynomial quotient. A change of the functional by a factor $X-c$, a shift of its moment sequence, its trace Gram matrix, and the obstruction to lifting a derivation all have explicit maps on this module. For inverse phases the least integer clearing the trace representative is
$$
 \boxed{\quad D(m,j)=\min\{D\ge1:m\mid24jD^2\}
       =\prod_{p\mid m}p^{\lceil(\nu_p(m)-\nu_p(24j))_+/2\rceil}.\quad}
$$
Take $D(m,0)=1$. Section 4 proves a stronger formula for the whole denominator ideal. The bound on a flag, an integer denominator and an analytic norm have different definitions. There is no asserted functor between all five source settings.

## 1. Chains and shortness

Over $k=\mathbb Q$ or $\mathbb F_p$, take $V=(k^d)^\vee$ and decreasing chains $P^0=V,\ldots,P^{H+1}=0$. Fix all ranks when comparing candidates. Write
$$
 d_{ij}=\dim(P^i\cap Q^j),\quad
 m_{ij}=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}.
$$
The quotient of the intersection by the sum of its two immediate successors has dimension $m_{ij}$. The relative position consists of $m_{ij}$ copies of $j-i$. Its sum is $\sum_{i>0}(\dim Q^i-\dim P^i)$, which can vanish for distinct lines.

For a perfect symmetric form set $(P^\#)^i=(P^{H+1-i})^\perp$. The identity
$\dim(U^\perp\cap W^\perp)=d-\dim U-\dim W+\dim(U\cap W)$
gives $m^\#_{ij}=m_{H-i,H-j}$ after taking differences. Thus dualizing both chains negates position. Common indexing and perfection matter.

For invertible $F$, impose $\max|\operatorname{pos}(P,FP)|\le s$ on the entries. At $s=0$ this is exactly stability, by the diagonal intersection ranks. For a single proper line at $H=1$, uniqueness holds iff there is exactly one eigenvalue in $k$ and its eigenspace has dimension one. Indeed stable lines are precisely the projective spaces of these eigenspaces, taken in disjoint union. A unique stable flag of symmetric profile is self-dual if adjoint stability preserves the family, for instance if $F^*$ is a polynomial in $F$. In that case $F^*P^i\subset P^i$ implies $F((P^i)^\perp)\subset(P^i)^\perp$ where $F$ acts on the orthogonal subspace. Uniqueness then identifies the two flags.

**Minimal tests.** Take $V=k[u]/u^2$, $F=1+u$ acting by multiplication. Only $(u)$ survives at zero. At one, all lines survive, including $[1]$ and $[1+u]$. Dimension two is minimal for two competing lines. The form $B(a,b)=[u](ab)$ makes $(u)$ self-dual. The identity Gram in $(1,u)$ is perfect but its orthogonal line is $\langle1\rangle$. The regular trace form in odd characteristic has radical $(u)$ and the *same* unique stable line. If the actual test is instead $B(FW,W^\perp)=0$, it says $FW\subset W+\operatorname{rad}B$ by double annihilation in the quotient. Now every line passes for the regular trace. Degeneracy can change this measured condition only when the pairing enters the test. Even perfect duality alone allows all stable lines for $F=I$ under the unmeasured condition.

For localization, let $P^1(\mu)$ be $0,\langle1\rangle,\langle1+u\rangle,0$ on intervals cut at $1,2,4$, including each right endpoint. For every $1<t<2$, $\mu/t$ and $\mu$ cross precisely one cut $a$ on $(a,ta]$ and none elsewhere. In the order $\operatorname{pos}(P(\mu/t),P(\mu))$ the three types are $(0,1),(-1,1),(-1,0)$. Moving the left endpoint into the crossing set fails at $\mu=a$.

The staged jet report (§§1.2 and 4) separates this dilation rule from the seven fields *low, scale, value, frobenius, short, unique, algebra*. The discrete $H,s$ test is a chosen finite model. Trace self-duality is extra. **NO_FORCED_LINK** to uniqueness of an arithmetic lattice, to shifted duality of complexes, or to a global height. The derived report §3 separately requires integral extensions, twisted pairing, real data and the product formula.

## 2. One multiplication operator, two pairings

Use $A_R=R[X]/(g)$ for a monic degree-$d$ polynomial, $d\ge1$, over any commutative base here, including $\mathbb Z/p^2$. Let $x$ be the class of $X$ and write
$$
 \lambda(a)=[X^{d-1}](a\bmod g)=[X^{-1}]\frac{a(X)}{g(X)},\qquad
 B_w(a,b)=\lambda(wab).
$$
The second coefficient uses expansion at infinity. It is the negative of the usual residue there with differential $dX$. The power Gram of $B_1$ has zeros below total degree $d-1$ and ones on the anti-diagonal, so it is unimodular. Multiplication is self-adjoint. The regular trace satisfies
$$
 \operatorname{Tr}(M_a)=\lambda(g'a),\qquad L_{\rm tr}=L_{B_1}M_{g'} .
$$
Indeed interpolation at distinct roots $\alpha$ gives $\lambda(a)=\sum a(\alpha)/g'(\alpha)$. Apply this over the fraction field of the universal monic polynomial, then specialize the polynomial identity over the integers. This proves it even for repeated roots. In particular over a field the radical has dimension $\deg\gcd(g,g')$, by division by the gcd. For $g=X^2$ the residue pairing is perfect while the regular trace kills $x$.

For a functional $\ell=\lambda(w\,\cdot)$ put $\mu_s=\ell(x^s)$ and $\tau_r^s=\det(\mu_{s+i+j})_{0\le i,j<r}$, with $\tau_0^s=1$. A modification $w\mapsto(x-c)w$ gives $\mu_{s+1}-c\mu_s$. The full determinant acquires the factor $\det(M_{x-c})=(-1)^dg(c)$. A unit factor preserves the lattice and a zero divisor can destroy rank. Deleting the outer rows and columns of the size $r+1$ matrix in the determinant identity of Desnanot and Jacobi gives
$$
 \tau_{r+1}^s\tau_{r-1}^{s+2}
 =\tau_r^s\tau_r^{s+2}-(\tau_r^{s+1})^2 .
$$
No division by minors is involved. Over $\mathbb Q$, the map
$\ell\mapsto f_\ell(t)=\sum_{s\ge0}\mu_s t^s/s!$
identifies $A^\vee$ with the formal solutions of $g(\partial_t)f=0$. Initial derivatives determine all terms by the monic recurrence. Precomposition by $M_x$ becomes $\partial_t$ and the determinant is the Wronskian of $f^{(s)},\ldots,f^{(s+r-1)}$ at zero. Over arbitrary bases the sequence shift still works. Ordinary differentiation of power series in characteristic $p$ has $p$-th power zero, so it cannot represent $M_x$ for $g=X-1$ there. **NO_FORCED_LINK** from these determinant identities to a curve, a Baker-Akhiezer function, a KdV reduction or an entire hierarchy. The symbol for a shift and the determinant $\tau_r^s$ have different types.

**An exact two-mode reduction.** Over $\mathbb Q$ take $g=X^2-a^2$, $a\ne0$, with the two evaluations weighted by $A,B$. The formal evolution by $x$ and $x^3$ gives $\tau=Ae^{at+a^3v}+Be^{-at-a^3v}$. Where $\tau$ is invertible, $w=\tau_t/\tau$ satisfies $w_t=a^2-w^2$ and $w_v=a^2w_t$. For $U=2w_t$ differentiation gives $U_{tt}=4a^2U-3U^2$, hence $4U_v=U_{ttt}+6UU_t$. Multiplication by $x-c$ replaces the weights by $(a-c)A,(-a-c)B$ and preserves the equation wherever defined. This uses the specific relation $x^2=a^2$. The arbitrary two-mode choice $e^{t+v}+2e^{2t+8v}$ has $4U_v-U_{ttt}-6UU_t=-4$ at zero, obtained by the same logarithmic derivative. Thus the commuting shift and cubic evolution alone do not enforce this reduction.

### Which reverse tests exist?

Work over a field. For a realization $\rho:C\to E$ of finite-dimensional algebras, take $B=\rho(C)$ and a trace functional $t$ on $E$. The two kernels are
$$
 H=\ker\rho,\qquad N=\{a:t(\rho(b)\rho(a))=0\ \text{for all } b\in C\}.
 \qquad N/H\simeq\operatorname{rad}(t|_B)
$$
where the radical refers to the product pairing. This follows by surjection onto $B$. For the graded matrix trace assume $B$ acts on a finite-dimensional space $V^+\oplus V^-$ and preserves each summand. Extend to a splitting field and use composition series on each parity. The diagonal blocks give $\sum_i(m_i^+-m_i^-)\operatorname{Tr}(b_i a_i)$ on the semisimple quotient. Matrix units detect every entry, so the radical is the inverse image of exactly the blocks whose coefficient vanishes in the field. This includes the Jacobson radical.

Parity preservation is essential here. On $\mathbb Q^{1|1}$ take $B=\mathbb Q I+\mathbb Q N_0$ with $N_0=\left(\begin{smallmatrix}1&1\\-1&-1\end{smallmatrix}\right)$. Then $N_0^2=0$ and the Jacobson radical is $\mathbb Q N_0$. The signed diagonal sum is cyclic on this commutative algebra, yet $t(I N_0)=2$. The action mixes parities, so neither parity supplies a composition series for the calculation above. Dimension two is minimal for a nonzero square-zero matrix over a field.

A single scalar repeated $p$ times over $\mathbb F_p$ already makes the entire image invisible. Over $\mathbb Q$, the scalar subalgebra of $M_2$ has perfect restricted trace and is proper. Over the reals, suppose $B$ is closed under adjoints and $t(a^*a)>0$ for every nonzero $a\in B$. Testing with $b=a^*$ proves that the radical is zero. Ordinary matrix trace with Euclidean adjoint satisfies this condition since $t(a^*a)$ is the sum of squares of the entries. For the same scalar matrices $B=\mathbb R I_2$, give one coordinate each parity and use the graded trace. Then $t((bI_2)(aI_2))=ba-ba=0$ for all scalars. The radical is all of $B$ despite adjoint closure. One coordinate of each parity is minimal for this cancellation in characteristic zero.

These are finite tests of the distinctions in the staged motives synthesis (§§4-5). The descent report §4 and twist report §3 separate global targets and agreement in low degrees. **NO_FORCED_LINK** to algebraicity of all invariant classes, to a chosen Weil cohomology, or from zero radical to equality with an ambient commutant. Paper XXIX, equation `arithmetic:full`, requires objects in the specified category of filtered models. Its two-site price (introductory comparison, lines 256-259) is $\|u-v\|\log\operatorname{rank}M$ for nonzero rational matrices. Equal ranks have equal price there even for different Smith data. Agreement on matrices does not determine prices on higher tensors.

## 3. The cyclotomic test functional

Let $m\ge1$, $z=\zeta_m$, $O_m=\mathbb Z[Z]/(\Phi_m(Z))=\mathbb Z[z]$, $K_m=\mathbb Q(z)$ and $A=O_m[X]/(\Phi_m(X))$. This uses two independent variables. The defining relation already holds for $z$. For units $a\bmod m$ let $a^{-1}$ denote the modular inverse. For $m=1$ use the one trivial term. Define
$$
 S(s,j;m)=\sum_a z^{sa+ja^{-1}},\quad
 w_j(X)=\sum_a z^{ja^{-1}}\frac{\Phi_m(X)}{X-z^a}.
$$
Then $\lambda(w_jx^s)=S(s,j;m)$ by evaluation, since each quotient polynomial vanishes on the other roots and equals $\Phi'_m(z^a)$ at its own root. The unique trace representative $b_j\in A\otimes_{O_m} K_m$ satisfies
$$
 \operatorname{Tr}(M_{b_jx^s})=S(s,j;m)\quad(0\le s<d=\varphi(m))
 \iff b_j(z^a)=z^{ja^{-1}}\quad\text{for every }a
 \iff \Phi_m' b_j=w_j\text{ in }A\otimes_{O_m} K_m.
$$
The first equivalence uses the invertible Vandermonde matrix. It implies equality at all powers. In particular $S$ is always an integral residue functional, even when its trace representative has denominators. The full Hankel determinant is
$\operatorname{disc}(\Phi_m)\operatorname{Norm}_{K_m/\mathbb Q}(z)^{s+j}$
by factoring the matrix into the Vandermonde, diagonal weights and transpose. Inversion permutes the units. For fixed $m$ this determinant cannot see the change in denominator with $j$.

Conjugation pairs $a$ with $-a$ and the triangle inequality gives $|S|\le\varphi(m)$, attained at $s=j=0$. At $j=0$, inclusion-exclusion on the units gives
$$
 c_m(s)=\sum_{d\mid(m,s)}d\,\mu(m/d)=\mu(t)\varphi(m)/\varphi(t),\quad
 t=m/\gcd(m,s).
$$
The second equality follows prime by prime. For $m>1$ and $m\nmid s$, the sharp bound is $\varphi(m)/(p_{\min}-1)$, attained at $s=m/p_{\min}$. Indeed squarefree $t>1$ has $\varphi(t)\ge p_{\min}-1$. The signed sum need not be positive, as $c_2(1)=-1$.

The staged modular synthesis §3, Propositions 2.1 and 3.1, uses separate analytic hypotheses including a positive lower band, a uniform derivative estimate and an abundance inequality. With $a=(c-1)/12$, the prescribed minima lie strictly between $0$ and $3a/8$. It reports existence for every sufficiently large threshold multiplicity and a unique vacuum. Varying that multiplicity already changes the completion. **NO_FORCED_LINK** from finite sums to positivity of the restored spectrum, uniqueness of a completion, or optimality of $3a/8$.

## 4. Exact denominator ideal

**Theorem.** Let $\mathfrak d_j=\{c\in O_m:cb_j\in A\}$. At each prime over $p$ normalize $v(p)=1$. Put $n=\nu_p(m/\gcd(m,j))$ and, for $n>0$, $e=\varphi(p^n)$. The condition on $c\in O_m$ at that prime is precisely $v(c)\ge\delta$ with
$$
\begin{array}{c|l}
 \text{case} & \delta\\ \hline
 n=0 &0\\
 p\text{ odd},\ n=1 &1-2/(p-1)\\
 p\text{ odd},\ n\ge2 &
 n/2-1/(p-1)-\mathbf1_{\{n\ {\rm even}\ \text{or}\ p\equiv1\bmod4\}}/e\\
 p=2,\ n\le3 &0\\
 p=2,\ n=4 &1/2\\
 p=2,\ n\ge5 &(n-3)/2-4/e .
\end{array}
$$
The exponent in uniformizer units is the displayed value multiplied by the ramification index of the **ambient** field at $p$. In particular $\mathfrak d_j\cap\mathbb Z=D(m,j)\mathbb Z$ with the integer formula in the introduction.

### Reduction to primitive conductor

For coprime $m_1,m_2$ the integral algebra with variable $X$ at $m=m_1m_2$ is the tensor product of the two algebras over $O_m$. Send $X_i$ to $X^{m/m_i}$. This respects the relations by evaluation in characteristic zero and freeness. Bézout gives surjectivity since the powers generate $X$ and $X^m=1$, and ranks agree. With $z_i=z^{m/m_i}$ and $c_i$ inverse to $m/m_i\bmod m_i$, the element $b_j$ becomes the tensor of the local representatives at phases $c_i j$. This follows by evaluation on all pairs of primitive roots. The minimum coefficient valuation in a tensor basis adds. At primes away from a given modulus, Fourier inversion divides only by that modulus, and the integral representative has some unit coefficient since every evaluation is a unit. Thus only the $p$-part contributes at $p$.

For modulus $p^a$ and local phase $p^{a-n}j_0$ with $p\nmid j_0$, substitute $X^{p^{a-n}}$ in the lower-level representative and use $z^{p^{a-n}}$ for its root. Evaluation proves the claim and the substituted degree stays below $\varphi(p^a)$, preserving the minimum valuation. The zero phase gives $1$. Henceforth write $q=p^n$, $h=q/p$, $z=\zeta_q$, $\omega=z^h$, and $j$ for the reduced unit. We use $v(1-z)=1/e$, since $\Phi_q(1+T)$ is Eisenstein by reduction modulo $p$ and its constant coefficient $p$. Likewise $v(1-z^a)=p^{\nu_p(a)}/e$ if $q\nmid a$.

### Fourier differences

Write $f_r(u)=j/u-ru$ modulo $q$ and $K_r=\sum_{u\in(\mathbb Z/q)^\times}z^{f_r(u)}$. Fourier orthogonality gives the representative
$$
 b_j=q^{-1}\sum_{r=0}^{q-1}K_rX^r\bmod\Phi_q .
$$
Indeed substitution at $z^a$ retains precisely $u=a$. Since $\Phi_q=\sum_{t=0}^{p-1} X^{th}$, in each class modulo $h$ we subtract its last coefficient from all earlier ones. The resulting numerators span the same ideal as all
$$
 \Delta_{r,c}=K_r-K_{r+ch}=\sum_u z^{f_r(u)}(1-\omega^{-cu}),\quad 1\le c<p .
$$
Consequently $\delta=\max(0,n-\min_{r,c}v(\Delta_{r,c}))$. We take $v(0)=+\infty$.

For $p=2$, $n\le3$, all units square to one, so $b_j=X^j$ in the quotient. For odd $p$ and $n=1$, choose least nonnegative residues in the exponent and expand in $T=z-1$. The constant difference vanishes. The linear coefficient is $c\sum u=0\bmod p$ and the quadratic one reduces to
$$
 \sum_{u\ne0}\big(cu f_r(u)-(c^2u^2+cu)/2\big)=-cj\bmod p
 \qquad(p\ge5).
$$
Here $\sum u^2=0\bmod p$. Thus the exact minimum is $2/e$ for $p\ge5$. At $p=3,n=1$ inversion again equals the identity.

### Stationary sums for odd primes

For $n=2s$ or $2s+1$, $s\ge1$, put $t=n-s$. Group $u=a+p^t l$, with $a$ a unit modulo $p^t$ and $l\bmod p^s$. In the exponent the linear term $p^tl f'_r(a)$ is exact modulo $q$, where $f'_r(a)=-j/a^2-r$. Summation over $l$ gives $p^s$ precisely for
$$
 ra^2\equiv-j\pmod {p^s},
$$
and zero otherwise. The weight $1-\omega^{-cu}$ is constant in each group.

At odd $p$, either there are no roots or they are $\pm a\bmod p^s$, each lifting uniquely to the next level since $2ra$ is a unit. Take such lifts. For even $n$ these are all terms. For odd $n$ group the remaining $p$ choices above each root by replacing $a$ by $a+p^s l$. The linear term vanishes modulo $q$ and the quadratic one supplies $G(A)=\sum_{l\bmod p}\omega^{Al^2}$ with $A=j/a^3\bmod p$. Higher terms vanish since $3s\ge 2s+1$. We have $G(-A)=\chi(-1)G(A)$ for the quadratic character $\chi$, by counting square roots, and $G(A)G(-A)=p$ by the invertible change $(x,y)\mapsto(x-y,x+y)$ in the double sum. Thus $v(G(A))=1/2$.

Let $f=f_r(a)$, a unit since $f\equiv2j/a\bmod p$. Up to a unit the sum of the two contributions is
$$
 p^s G_0(1-\omega^{-ca})z^{-f}\big(z^{2f}-\epsilon\omega^{ca}\big),
$$
where $(G_0,\epsilon)=(1,1)$ for even $n$ and $(G(A),\chi(-1))$ for odd $n$. The last factor has valuation $1/e$ for $\epsilon=1$ because $p\nmid 2f-hca$, and zero for $\epsilon=-1$ by reduction. The preceding difference has valuation $1/(p-1)$. These values are attained at $r=-j$, $c=1$, proving both the bound and sharpness.

### Stationary sums at two

Now $n\ge4$, $s\ge2$, and $\Delta_{r,1}=2K_r$. For even $n=2s$ every surviving $a$ has $f=f_r(a)\equiv2\bmod4$ by the stationary congruence. For $s=2$ the roots, if any, are $\pm a$, and $v(z^f+z^{-f})=4/e$ by writing a plus sign as a shift by $q/2$. Hence $\delta=4-(1+2+4/e)=1/2$.

For $s\ge3$ the roots, when present, are $\pm a,\pm(a+2^{s-1})$ modulo $2^s$. Indeed the roots of $y^2=1$ are the four classes from $\nu_2(y-1)+\nu_2(y+1)\ge s$, with one valuation exactly one. The phase change from $a$ to $a+2^{s-1}$ has valuation $2s-2$ as an integer modulo $2^{2s}$. The quadratic term has this valuation, the linear term has at least $2s-1$, and the higher terms vanish. Hence the phase ratio $\eta$ is a primitive fourth root. The sum after removal of $2^s$ is
$$
 (1+\eta)(z^f+\eta^{-1}z^{-f}).
$$
Its valuation equals $1/2+4/e$ since $2f$ has valuation two and both $q/4,q/2$ are divisible by eight. Taking $r=-j$ guarantees roots. Including the factor $2$ in $\Delta$ proves the even case.

For odd $n=2s+1$ pair $a$ and $a+2^s$ above each stationary class. The phase change is
$2^sf'_r(a)+2^{2s}j/a^3\bmod 2^{2s+1}$.
The pair doubles precisely if $ra^2\equiv-j+2^s\bmod 2^{s+1}$, and cancels otherwise. When solvable, this stronger condition has exactly two classes $\pm a\bmod 2^s$ by the four-root calculation one level higher. Their sum after removal of $2^{s+1}$ is $z^f+z^{-f}$ with $f\equiv2\bmod4$, of valuation $4/e$. Take $r=-j+2^s$ to attain it. Thus $\delta=n-(s+2+4/e)$, as stated.

### Integer and rational consequences

Rounding up gives $\lceil n/2\rceil$ for $p\ge5$, $\lceil(n-1)_+/2\rceil$ for $p=3$, and $\lceil(n-3)_+/2\rceil$ for $p=2$. These are precisely the exponents in $D(m,j)$. In particular the trace representative is integral iff $m\mid24j$. In that case every unit modulo $m/\gcd(m,j)$ squares to one and $b_j=X^j$. Conversely a representative with rational coefficients must satisfy $b_j(z^a)=z^{aj}$ by Galois conjugation at $z$. This demands $a^2=1\bmod m/\gcd(m,j)$ for all units. Reduction on units is surjective. A prime larger than three already fails at $2$, modulus $9$ fails at $2$, and modulus $16$ fails at $3$. This proves the same criterion for rationality. Multiplication by a nonzero rational integer cannot turn a nonrational representative into a rational one.

The first failure of integrality as $m$ increases is $(5,1)$ with $\delta=1/2$, $D=5$. At $(9,1)$ the depth is $1/3$ and $D=3$. At $(16,1)$ it is $1/2$ and $D=2$. At $(25,1)$ it is $7/10$ and $D=5$, so charging the entire prime power is already too much.

## 5. A common cokernel for lifting and visibility

Let $R$ be a discrete valuation ring with uniformizer $\pi$, $R_n=R/\pi^n$, and $L$ a square map invertible over its fraction field. Let $T=\operatorname{coker}L$ with Smith exponents $0\le e_1\le\cdots\le e_d$. For a right-hand side $y$ write $y_i$ in the Smith target basis. Then
$$
 \min\{a\ge0:\pi^a L^{-1}y\text{ is integral}\}
 =\max_i(e_i-\nu_\pi(y_i))_+
 =\min\{a\ge0:\pi^a[y]=0\text{ in }T\}.
$$
This is coordinatewise division. Applied to $L=L_{\rm tr}$ on the local cyclotomic algebra and $y=(S(s,j;m))_{0\le s<d}$, it identifies Section 4 with the annihilator of one **specific** class. The residue isomorphism identifies the same class with $w_j\bmod \Phi'_m A$. The exponent $e_d$ is the worst loss over **all** right-hand sides, attained by a last basis vector.

### Finite length and the lifting test

A companion study uses the truncated index. Directly from $\operatorname{Hom}_R(R/\pi^e,R_n)=R_n[\pi^e]$,
$$
 I(n)=\operatorname{length}_R\operatorname{Hom}_R(T,R_n)
     =\sum_i\min(e_i,n),\quad
 I(n+1)-I(n)=\#\{i:e_i>n\}.
$$
In particular $\operatorname{Hom}(T,R_n)=\ker(L^\vee\bmod\pi^n)$ under the dual free presentations. Length equality with $T/\pi^nT$ need not specify a basis-free identification with it. The first flat step occurs at $e_d$. The image modulo $\pi^w$ has length $\sum_i(w-e_i)_+=dw-I(w)$ as in Paper XI, `metric:image-size`, lines 9030-9040, before normalization by $w$. The **minimum** surviving depth is $(w-e_d)_+$. Indeed if $Lx=Lx'\bmod\pi^w$, then $x_i-x_i'$ in Smith coordinates is divisible by $\pi^{(w-e_i)_+}$ and this is sharp. At $w=k>0$, $(0,2k)$ and $(k,k)$ have equal determinant valuation but $I(k)=k$ and $2k$ respectively.

For a finitely generated module $B$ over a complete DVR with finite residue field and torsion $T$, splitting off its free part gives
$$
 0\to\operatorname{Hom}(B,R)/\pi^s
 \to\operatorname{Hom}(B,R_s)\to\operatorname{Hom}(T,R_s)\to0 .
$$
All maps here are continuous in the natural topologies. An order-$s$ functional lifts to order $s+r$ iff it kills $B[\pi^r]$. On a cyclic summand of exponent $e$ its value must lie in $\pi^{(s+r-e)_+}R_s$, exactly the condition of killing that subgroup. Free coordinates always lift. Thus $r=e_d$ suffices for detecting integral lifts when $T\ne0$. These are the finite-module instances of Paper XXV, lines 414-435 and `recovery:reduction`, also summarized in the guide at lines 2074-2083. The paper uses continuous maps for general profinite modules and the smallest closed saturated submodule containing the torsion at infinite order.

There is an explicit identification of the two profinite counterexamples. Put $x=(1\bmod p^k)_{k\ge1}$ and
$$
 B=(\mathbb Z_p e_0\oplus\prod_{k\ge1}\mathbb Z/p^k)/\mathbb Z_p(pe_0-x).
$$
Map $(c,v)$ to $(c\bmod p,\ (c+pv_k\bmod p^{k+1})_{k\ge1})$. Its image consists of all sequences with common residue, as one sees by choosing $c$ lifting that residue and dividing each difference by $p$. Its kernel is exactly the displayed relation, so compactness gives a topological isomorphism with the example in XXV, `recovery:incompatible`. Projection lifts the common residue to each separate finite order. Finitely supported sequences are torsion and dense in the residue kernel. Any continuous integral functional therefore factors through $\mathbb F_p$ and vanishes. **NO_FORCED_LINK** from arbitrarily long individual lifts to a compatible system. This is a failure of compatibility, independent of the finite calculation of $I(n)$.

### Differentiation and a sharp change of coefficient ring

On $A_R$, an $R$-derivation to itself is determined by $D(x)=b$ subject to $g'b=0$. Thus $\operatorname{Der}_R(A_R,A_R)=\ker M_{g'}$ in this coordinate. Also $\Omega_{A_R/R}=A_R\,dx/(g'dx)$, identified with $\operatorname{coker}L_{\rm tr}$ via $\lambda$ and $dx$. The lifting obstruction for a solution $\bar b\in\ker(\bar L)$, for any matrix $L$ between finite free $\mathbb Z_p$-modules, is
$$
 \beta_L(\bar b)=[L\widetilde b/p\bmod p]\in\operatorname{coker}\bar L .
$$
Changing the lift adds an image. Adjusting it by $p$ times a vector proves vanishing iff there is a solution modulo $p^2$. Smith coordinates give rank $\#\{i:e_i=1\}$ for $\beta_L$, counting only nonzero Smith entries. With $L=M_{g'}$ or $L_{\rm tr}$ these tests agree via the unimodular residue map. For $g=X^p$ the derivative sending $x$ to $1$ exists modulo $p$ but $px^{p-1}$ survives modulo $p^2$. Already $p=2$ suffices.

**One simultaneous test.** For an odd prime take $u=X-1$ and $g=\Phi_p(1+u)$. Reduction gives $u^{p-1}$ and the only stable line under $X$ is $(u^{p-2})$. No nonzero proper stable direct summand lifts modulo $p^2$. Indeed such a summand and its free quotient would factor the characteristic polynomial of multiplication by $u$ into positive-degree monics reducing to powers of $u$. Their constant terms multiply to zero modulo $p^2$, contradicting $g(0)=p$. This argument concerns a lift of a subspace, distinct from a derivation lift.

For $q=p^a$, $h=p^{a-1}$, test the power basis against inverse powers, also an integral basis by the automorphism $X\mapsto X^{-1}$. The trace entries $c_q(i-j)$ separate by residue modulo $h$. Each block is $h(pI-J)$ of size $p-1$, where $J$ has every entry one. The constant vector and its sum-zero complement split over $\mathbb Z_p$ because $p-1$ is a unit. The Smith exponents are therefore $a-1$ repeated $h$ times and $a$ repeated $h(p-2)$ times. At $a=1$ the trace radical modulo $p$ is $(u)$ for odd $p$ and $\beta$ is bijective from it to the cokernel. At $a=2$ the rank of $\beta$ is $p$. At $p=3,a=1$, the ordinary power Gram is $\left(\begin{smallmatrix}2&-1\\-1&-1\end{smallmatrix}\right)$, of determinant $-3$. At $p=5,a=2$ the worst Smith loss is two integer digits but $j=1$ needs only one. This explicitly separates the order of a class from the exponent of the whole module.

## 6. Falsification and verification

The following conjectures use the same finite inputs throughout each row. T1 gives a concrete instance, T2 changes its representation, T3 attacks the tempting stronger implication and T4 records the exact limit.

| Conjecture | T1 | T2 | T3 | T4 |
|---|---|---|---|---|
| Shortness forces self-duality | Dual numbers, one line | Orthogonal reversal | Identity Gram, or allow displacement one | False without preservation of the admissible family. Uniqueness plus preservation suffices. |
| Trace and residue tests coincide integrally | $X^2$ | Multiply by $g'$ | $x$ invisible to trace | Equivalent as perfect tests exactly when $g'$ is a unit in the algebra. |
| $m\mid24jD^2$ characterizes clearing | $m=5,9,16$ | Inverse-phase Fourier differences | Decrease any positive prime exponent by one | True for integer scalars. Section 4 gives the sharper local ideal. |
| Determinant fixes the lifting depth | Two rank-two diagonal matrices | Dualize modulo $\pi^k$ | $(0,2k)$ versus $(k,k)$ | False. The full sequence $I(n)$ recovers the positive exponents and, given rank, the zero ones. |
| Every finite lift forces an integral one | Common residue map | Quotient presentation above | Projections with no compatible choice | False for separate lifts. Bounded torsion supplies the finite test in XXV. |
| Finite arithmetic bounds imply a unique positive completion | $c_2(1)=-1$ | Signed sum versus analytic kernel | Distinct allowed threshold multiplicities | **NO_FORCED_LINK**. The analytic existence statement has extra hypotheses. |

Two standalone exact checks accompany the denominator proof. `trace_class_depth.py` solves the inverse-power Gram blocks, verifies the solution by multiplication and measures the valuation in the basis $(z-1)^i$. Distinct nonzero terms have different fractional parts of their normalized valuations, preventing cancellation. It tests 219 unit inputs. `verify_cyclotomic_depth.py` independently reduces both variables of the Fourier numerator, checks every primitive evaluation for all 1,830 pairs $1\le m\le60$, $0\le j<m$, and finds 244 integral cases. Its separate prime-power sweep checks 40 levels through $2^{12},3^7,5^5,7^4,11^3,13^3,17^2,19^2,23^2$ at $j=1$. The two programs share no implementation. They compare with the same integer criterion. The case proofs establish the unbounded result.
