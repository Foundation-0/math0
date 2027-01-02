# Siege B1 · What survives passage between places?

**LPI-523 / Option B · NOGO_PROVEN for intrinsic local comparison · WEIGHTS=0**

## Main result

A single symplectic flag already defeats recovery in either direction. Its long-root coefficient determines a quadratic torsor. At a dyadic place this gives a filtered representation, at a real place an ordering obstruction. Fix even the two exact scalar invariants of the flag. The two local square classes still vary independently. The explicit four global flags in C realize **both Swan conductors crossed with both a logarithmic drift and a neutral exponential law**. The finite-place identifications are exact isomorphisms, including the ramification action. The analytic law is a test family specified below.

Consequently no functor of either local isomorphism class can recover the other observable on all these flags. Even a common invariant evaluated separately at each place is constant on this family. C computes the maximal common quotient, gives the exact descent condition and proves a separate obstruction for maps preserving root products. These are statements about comparison with stated axioms. An unrestricted prohibition on global objects with multiple realizations would overreach the proof.

The inputs audited here are the Arena 1 synthesis, the two local scripts `verify_arena1_kill_mpab.py` and `verify_arena1_sp4_wild_mpab.py`, and the LPI-522A visual transcript. Three premises need repair. A valuation misses units. An arbitrary pair-closed transitive set need not itself be a cumulative rank. The proposed cyclic quartic example over $\mathbb Q_2$ cannot have Swan 100.

## A. Levi orbits, extension equations and wild inertia

### A1. Specify the gauge before counting

Let $k$ be a characteristic-zero field, usually a finite extension of $\mathbb Q_p$, with uniformizer $\varpi$ and $v(\varpi)=1$, $v(0)=+\infty$ in the local case. Use a split full flag of lines, or the full symplectic flag below. Its Borel has diagonal Levi $T$ and unipotent radical $U$. Matrices act on columns. The equivalence in this section is **simultaneous $T(k)$ conjugacy**, with the grading and order fixed. A paramodular point imposes a lattice condition, and by itself does not specify a different Levi.

For a group $\Gamma$, write a filtered representation with fixed diagonal characters as $\rho(g)=(1+x(g))\chi(g)$, with $\chi$ diagonal and $x$ strictly upper triangular. Use $g\cdot x_{ij}=(\chi_i/\chi_j)(g)x_{ij}$. Multiplication is equivalent entry by entry to
\[
 (\partial x_{ij})(g,h)=g\cdot x_{ij}(h)-x_{ij}(gh)+x_{ij}(g)
 =-\sum_{i<l<j}x_{il}(g)\,g\cdot x_{lj}(h).
\]
Denote each product on the right by a cup. For a pure unipotent representation all characters are 1. In three steps $x_{12},x_{23}$ are cocycles and $\partial x_{13}=-x_{12}\smile x_{23}$. In four steps add the cocycle $x_{34}$ and
\[
 \partial x_{24}=-x_{23}\smile x_{34},\qquad
 \partial x_{14}=-(x_{12}\smile x_{24}+x_{13}\smile x_{34}).
\]
The parenthesis is closed. Expanding the coboundary of a product gives $\partial(f\smile g)=\partial f\smile g-f\smile\partial g$ in degree one, so the two triple products cancel. For the chosen lower cochains a top entry exists exactly when that class vanishes, and the choices then differ by a cocycle. Changing the defining system can change the representative and class. This is the **triple** Massey obstruction for four graded pieces. Three pieces give a cup obstruction. The ledger's name $L_{\rm Massey}$ denotes a depth difference, not an intrinsic higher cohomology operation.

Conjugation by $\operatorname{diag}(t_i)$ multiplies every $x_{ij}$ by $t_i/t_j$. We classify the full solution set by restricting the following orbit test to solutions. For a collection of evaluations, on each nonzero root coordinate choose a common pivot evaluation with nonzero value $z_e$, and retain the whole function divided by $z_e$. First require identical zero pattern and normalized functions. Then compare pivots as below. This is necessary by scalar action and sufficient by multiplying the functions back. It works also for infinitely many evaluations. For a single matrix there is no function data.

A change of splitting is a different action. In $U_3$, conjugation by $h(u,v,w)$ with entries in positions $12,23,13$ sends $d$ to $d+uc-bv$ at fixed $b,c$. For $b=c=d=1,\ u=p-1,\ v=0$ the new $d=p$ changes the depth. Hence these orbit coordinates cannot be declared invariants of unframed nonabelian $H^1$. If one also quotients by a normal change-of-splitting group, the exact further relation is existence of such a splitting change before applying the pivot test. Dimensions of general representation varieties depend on $\Gamma$ and its relations.

### A2. General linear flags

**Forest theorem.** Take the undirected support graph $S$ on $n$ vertices, orient edges $i\to j$ for $i<j$, and let $h$ count components including isolated vertices. Choose a spanning forest. On its edges solve $(t_i/t_j)z_{ij}=1$ recursively, starting with one free value in each component. The only freedom left multiplies an entire component by a common constant and acts trivially on every chord. Thus the normalized chord entries are independent complete invariants on this stratum. Equivalently use signed products along the fundamental cycles, reversing exponents against an orientation. Their number is $|S|-n+h$. Arbitrary nonzero chord values occur by setting all tree entries to 1. Replacing products by sums gives the exact valuation quotient $\mathbb Z^{|S|-n+h}$, since each integral vertex shift lifts to $\varpi^{r_i}$.

On full support the following choices use the consecutive chain and invert the normalized chords.

| flag | complete field coordinates | dimension | depth coordinates |
|---|---|---:|---|
| $\mathrm{GL}_3$, $(b,c,d)=(x_{12},x_{23},x_{13})$ | $bc/d$ | 1 | $v_b+v_c-v_d$ |
| $\mathrm{GL}_4$, $(a,b,c,d,e,f)=(x_{12},x_{23},x_{34},x_{13},x_{24},x_{14})$ | $ab/d,\ bc/e,\ abc/f$ | 3 | $v_a+v_b-v_d,\ v_b+v_c-v_e,\ v_a+v_b+v_c-v_f$ |

Here $v_a=v(a)$. For example $dc/f=(abc/f)/(ab/d)$ supplies no fourth invariant. A chord multiplied by a nontrivial unit keeps every depth but changes the field orbit. Individual depths shift by $r_i-r_j$ and can cross zero. They cannot be shifted independently around a cycle. At $(v_b,v_c,v_d)=(3,4,2)$ the preserved number is 5. With $m\ge1$ free generators the dense quotient dimensions are $3m-2$ and $6m-3$ by the same normalization with repeated edges.

### A3. Symplectic flag and the discrete invariant

Let $\Omega_{14}=\Omega_{23}=1$, with skew counterparts and all other entries zero. Pairing the columns of an upper unitriangular matrix forces $x_{34}=-x_{12}$ and $x_{24}=x_{13}-x_{12}x_{23}$, and these suffice. Write
\[
 U(a,b,c,d)=\begin{pmatrix}1&a&b&d\\0&1&c&b-ac\\0&0&1&-a\\0&0&0&1\end{pmatrix},
 \qquad T(s,t)=\operatorname{diag}(s,t,t^{-1},s^{-1}).
\]
The preceding extension equations restrict to these entries with symplectic diagonal. The independent coordinates transform with weights
\[
 a:(1,-1),\quad b:(1,1),\quad c:(0,2),\quad d:(2,0).
\]
On full support the complete invariant is
\[
 X=b/(ac),\qquad Y=d/(a^2 c),\qquad [c]\in k^\times/k^{\times2}.
\]
Indeed, equal invariants allow $t^2=c'/c$ and $s=t a'/a$, which then transform all four entries correctly. Conversely each expression is invariant. Representatives are $U(1,Xc,c,Yc)$. There are two free scalar dimensions and one square class. The valuation quotient has free coordinates $v_b-v_a-v_c,\ v_d-2v_a-v_c$ and the parity of $v_c$. Lift a difference of even $c$-depth by shifting $t$ by half the difference, then solve for $s$. Unit square classes still matter over the field. For $m$ free generators the dense dimension is $4m-2$ with the same one residual square class.

Here is the full boundary rule. Retain the support and normalized functions of A1. For the integer matrix of active weight rows, use invertible integer row and column operations to diagonalize it. Row changes take invertible Laurent monomials of the data, column changes reparametrize the torus. Euclidean division on a pivot clears its row and column, lowering it by a remainder whenever it fails to divide an entry (add that entry's row into the pivot row first if needed). Repeat on the remaining block. For nonzero diagonal factors $d_i$ and rank $r$, the quotient consists of $|S|-r$ independent $k^\times$ coordinates and one $k^\times/(k^\times)^{d_i}$ for each factor. The valuation version uses $\mathbb Z$ and $\mathbb Z/d_i$. The empty support is a point. A lone short root $a$ or $b$ has factor 1, a lone long root $c$ or $d$ has factor 2. The pair $c,d$ has factors $2,2$. Every other support of at least two has factors $1,2$ since the entries have gcd 1 and the two-row determinants have gcd 2. Those gcds are preserved by the invertible operations and on a diagonal in divisibility order give the first factor and product. The dependent coordinate $b-ac$ supplies no extra parameter, even when zero.

### A4. What the building detects

For $G=U\rtimes L$ the action obtained from the reductive quotient on $\mathcal B(L)$ kills $U$ because every $u$ projects to 1. All procedures factoring through that action give the same value on all pure $U$-images with the same other inputs. This proves exactly the loss in that construction. It gives no universal identity between buildings for arbitrary nonreductive groups. In an ambient $\mathrm{GL}_2$ the shear with upper entry 1 fixes the standard lattice and the shear with entry $\varpi^{-1}$ moves its homothety class (determinant 1 forces the homothety factor to be a unit).

For the symplectic apartment put $w=(m_1,m_2,-m_2,-m_1)$ and use the norm function $\min_i(v(z_i)-w_i)$. A matrix is nondecreasing for this function iff $v(g_{ij})\ge w_i-w_j$ by testing each column and using the valuation inequality. For $1+N$ upper unitriangular the inverse is a finite polynomial $1-N+N^2-N^3$ satisfying the same bounds, so this is an isometry test. Integer points use lattice exponents $w$. For a whole representation intersect the tests for all elements. For the displayed $U$ the exact conditions are
\[
 m_1-m_2\le v_a,\quad 2m_2\le v_c,\quad
 m_1+m_2\le\min(v_b,v(b-ac)),\quad 2m_1\le v_d .
\]
Under $T$ the marked point translates by $(v(s),v(t))$. Thus a moving point can be classified by the normalization in A3 together with the correspondingly translated point modulo the stabilizer. On full support the stabilizer has zero translation. For a **fixed** point only units act. Keep every entry valuation, strip its uniformizer power, and apply A3 over the unit group to the unit parts. This works with zeros by the same row operations.

At $p=5$, with $(a,b,c,d)=(5^5,5^5,5^5,5^3)$, the maximal $m_1$ is $3/2$, attained at $(3/2,0)$, while integral $m_1$ stops at 1. Here $2m_1=3,\ 2m_2=0$ are independent affine root walls. The norm lattice at level 0 has exponents $(2,0,0,-1)$, its symplectic dual has $(1,0,0,-2)$ by negative reversal. Thus $L\subset L^\vee\subset 5^{-1}L$ with **index $[L^\vee:L]=25$**. This is the mixed paramodular type. The cyclic lattice from $e_4$ has basis $e_4,Ne_4,N^2e_4,N^3e_4$ by the unitriangular binomial change from powers of $U$. The last three columns are
\[
 (d,b-ac,-a,0),\quad(-a^2c,-ac,0,0),\quad(-a^2c,0,0,0).
\]
Its basis determinant has valuation $5+10+15=30$, Gram determinant valuation 60, and minimum Gram entry valuation 3 (pair the first two columns). Even scalar normalization of the Gram matrix to minimum zero leaves determinant valuation $60-4\cdot3=48$. An integral almost self-dual Gram matrix must have all elementary divisor valuations in $[0,1]$ by the dual inclusions, hence determinant valuation at most 4. This excludes every homothety at such a vertex. Divisibility of all Gram entries alone would not prove it.

For $(v_a,v_b,v_c,v_d)=(4,4,4,6)$ the third bound is 4. For $m_2\le2$ the upper envelope for $m_1$ is $\min(4+m_2,4-m_2,3)$. Its breakpoints at $-1,1$ and endpoint at 2 give exactly $(3,-1),(3,1),(2,2)$. Away from those points one can move slightly both ways along a line in the feasible region. Odd $v_d$ alone need not make its bound active.

### A5. The domain filtration, computed on a faithful quotient

For a finite Galois extension $F/K$ with normalized valuation $v_F$ and group $G$, take
\[
 G_i=\{g:v_F(gz-z)\ge i+1\ \text{for all }z\in\mathcal O_F\}\quad(i\ge0),
 \qquad G_{-1}=G .
\]
Here $G_0$ is inertia. Set $G_t=G_{\lceil t\rceil}$ for $t>0$, $\phi(t)=\int_0^t |G_s|/|G_0|\,ds$, and $G^u=G_{\phi^{-1}(u)}$ for $u\ge0$. For a finite-image characteristic-zero representation on $V$ use its faithful Galois quotient. The wild conductor is
\[
 \operatorname{Sw}(V)=\int_{0}^{\infty}\operatorname{codim}V^{G^u}\,du
 =\sum_{i\ge1}\frac{|G_i|}{|G_0|}\operatorname{codim}V^{G_i}.
\]
The second equality is change of variable interval by interval. Only positive intervals contribute. This is the finite-image Swan number, equivalently computed after scalar extension to characteristic zero since invariant dimensions are matrix ranks. No infinite-image $p$-adic conductor is assumed. See [Kedlaya, section 4.4](https://kskedlaya.org/cft/sec_filtration.html) for the numbering conventions. The input is a field extension and an action. Constructing an action from some other kind of input is a separate problem.

**A corrected pair.** Let $\varpi^{25}=2$, $K=\mathbb Q_2(\varpi)$ and take $\delta=\varpi$ or $0$. Set
\[
 \alpha^2+\delta\alpha-\varpi=0,\qquad
 C_\delta=\delta^2+4\varpi,\qquad L=K(\alpha)=K(\sqrt{C_\delta}).
\]
The first extension has absolute ramification index 25, the second is totally ramified quadratic, both by Eisenstein (a root has valuation $1/25$ or $1/2$ in the respective base normalization, forcing the degree and index). Both residue fields are $\mathbb F_2$. In $L$ the involution $\sigma$ gives
\[
 v_L(\sigma\alpha-\alpha)=v_L(-2\alpha-\delta)
 =\begin{cases}2&\delta=\varpi,\\51&\delta=0.\end{cases}
\]
Indeed $v_L(2\alpha)=51$ and $v_L(\varpi)=2$. Parity gives $\mathcal O_L=\mathcal O_K[\alpha]$ since the two terms of $x+y\alpha$ have distinct valuations modulo 2 when nonzero.

To keep the full image of the arena example, take $W=K(\zeta_5)$, unramified cyclic of degree 4. The primitive fifth roots over $\mathbb F_2$ have Frobenius orbit length 4 since 2 has order 4 modulo 5, so the monic cyclotomic polynomial reduces to a separable irreducible quartic. The residue degree forces the claim, with generator $\tau(\zeta_5)=\zeta_5^2$. Since $W$ and $L$ are unramified and totally ramified respectively, their intersection is $K$ and $M=WL$ has group $C_4\times C_2$. Map $\tau$ to $R=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ and $\sigma$ to $R^2=-I_2$. The kernel is $\langle\tau^2\sigma\rangle$. Its fixed field $F$ is cyclic quartic over $K$, with unramified quadratic subfield $E=W^{\tau^2}$. Inertia of $M/K$ is $\langle\sigma\rangle$ and has trivial intersection with the kernel, so $M/F$ is unramified.

Compute directly in $F$. Put $t=\zeta_5/(\zeta_5+\zeta_5^{-1})$ (unit denominator by reduction), $h=2t-1$ a unit, and $\theta=h(\alpha+\delta t)$. Since $\tau^2t=1-t$ and $\sigma\alpha=-\delta-\alpha$, $\theta$ is fixed by $\tau^2\sigma$. Its valuation in $M$ and $F$ is 1. Thus $F/E$ is totally ramified quadratic, $\mathcal O_F=\mathcal O_E[\theta]$ by parity, and $v_F(\sigma\theta-\theta)=v_M(h(-2\alpha-\delta))$ equals 2 or 51. The generator test follows by subtracting the two evaluations of each integral polynomial. Therefore
\[
 G_0=G_1=\dots=G_j=C_2,\quad G_{j+1}=1,\quad j=1\ \text{or}\ 50.
\]
The last upper break is also $j$. The involution acts as $-I_2$, giving codimension 2 until that break, hence **Swan 2 and 100**. Over $\mathbb Q_2$ the same construction with $\varpi=2$ gives 2 and 4.

**Why the original base matters.** For cyclic quartic image over $\mathbb Q_2$, let $e=|G_0|\in\{1,2,4\}$. If $e=1$ the conductor is zero. Otherwise over the maximal unramified subfield the uniformizer $\eta$ has degree $e$ and generates the integer ring by distinct valuations modulo $e$ of the terms in the power basis. For its minimal polynomial $f$,
\[
 \sum_{i\ge0}(|G_i|-1)
 =\sum_{g\in G_0\setminus\{1\}}v_F(\eta-g\eta)
 =v_F(f'(\eta))\le e\,v_2(e)+e-1 .
\]
The first identity counts the satisfied thresholds, the second uses factorization, and the nonzero derivative terms have distinct valuations modulo $e$, including the leading term. Since $|G_i|\le2(|G_i|-1)$ on nontrivial groups, $\operatorname{Sw}\le4v_2(e)\le8$ in dimension two. In particular 100 is impossible in that example. If the entire $C_4$ were inertia, then $G_1=G_0$ since the multiplier on $\eta$ modulo $\eta^2$ lies in $\mathbb F_2^\times$. Also $G_1/G_2$ injects additively into $\mathbb F_2$ by the coefficient of $\eta^2$ in $g\eta-\eta$ (compose the expansions modulo $\eta^3$). Thus $G_2\ne1$ and Swan exceeds 2 for this faithful rotation action.

**What the target forgets.** The minimum entry valuations of $R-I$ and $R^2-I$ are 0 and 1. With $R$ acting as multiplication by $i$ on $\mathbb Q_2(i)$, a fixed homothety class is represented by a stable lattice by determinant 1. Such lattices are fractional ideals of $\mathbb Z_2[i]$. Indeed $1+i$ has Eisenstein polynomial $X^2-2X+2$, the parity argument gives the full integer ring, and a generator of minimum valuation in an ideal generates it over that ring. Modulo $\mathbb Q_2^\times$ there are exactly two classes, represented by the ring and its index-two ideal $(1+i)$. They form one edge. The tree action preserves vertex types by the determinant valuation modulo 2, so it cannot invert an edge. This proves the entire fixed set is that edge. Throughout positive ramification the image is central or trivial and thus fixes the **whole tree in both cases**. Even remembering the upper index on fixed buildings fails here. Fixed **vectors** separate them.

## B. Exact audit of the two-operation assertion

**Theorem (existential reading, ambient ZFC).** There exists a nonempty transitive set $D$ closed under Kuratowski ordered pairs with an actor as below iff $I_1$ holds, meaning a nonidentity elementary self-embedding of some $V_{\lambda+1}$ for a limit $\lambda$. More precisely any such actor yields one at $\lambda=|D|$. The equality $D=V_\lambda$ is unnecessary and in general false. A universal claim for every $D$ is false. The countably infinite hereditarily finite sets already fail the cardinal conclusion.

### B1. Recover identity, transpose and points

Let $A=\mathcal P(D)$, $E(x,y)$ mean $x\in y$ on $A$, $P_x=\{(x,x)\}$, and $\mathcal R$ consist of the **values** of finite terms in $E,E^\top,P_x$ under NOR and left-to-right composition $R;S$. The actor is a function $J:\mathcal R\to\mathcal P(A^2)$ preserving these two operations, fixing $E$, and moving some relation. No closure of its range in $\mathcal R$ is required. Write $1=A^2$, $0=\varnothing$, $I$ the diagonal. NOR with itself gives complement, hence union by negating the NOR output, so $R\cup S=\neg(R\downarrow S)$, intersection by De Morgan, and both constants by $R\cup\neg R$ and its complement. Order and all these operations are preserved. A nonempty $R$ satisfies $1;R;1=1$, so nonemptiness is preserved and reflected.

Transitivity gives $D\subseteq A$ and every member of any $x\in A$ lies in $A$. Thus $x\subseteq y$ is $\neg(E^\top;\neg E)$, the reverse containment is $\neg((\neg E^\top);E)$, and their intersection is $I$ by extensionality. This generates $I$ but does not yet prove it fixed. For $H=J(I)$, both $E;H=E$ and $(\neg E);H=\neg E$ hold. If $yHz$, every $x$ has identical membership in $y,z$, so $H\subseteq I$. Then $1;H=1$ forces $H=I$.

For arbitrary relations $R,S$ on $A$ the two Schröder tests
\[
 I\cap(R;\neg S)=0,\qquad I\cap((\neg R);S)=0
\]
are equivalent to $R(x,y)\Leftrightarrow S(y,x)$ for all $x,y$, by reading the diagonal. Transpose of a finite term belongs to $\mathcal R$ by exchanging the two incidence generators, retaining points, commuting with NOR and reversing composition. Apply both tests to the images to get $J(R^\top)=J(R)^\top$. In particular $J(E^\top)=E^\top$. A maximality argument internal to the image alone would not establish this.

A relation $P\subseteq I$ is a singleton diagonal iff $P\ne0$ and $P;1;P=P$, since the left side is the square of its support. Hence $J(P_x)=P_{j(x)}$, with $j$ injective by disjointness. For every relation in the domain, $P_x;R;P_y\ne0$ iff $R(x,y)$, giving
\[
 R(x,y)\ \Longleftrightarrow\ J(R)(j(x),j(y)).
\]
If $j$ were identity, so would be $J$, even on a larger domain. This step never uses an infinite join of points.

### B2. Construct projections before using elementarity

Use $\langle u,v\rangle=\{\{u\},\{u,v\}\}$. Nonemptiness, Foundation and transitivity give $\varnothing\in D$. Pair closure and transitivity put $\{u\},\{u,v\}$ in $D$ for $u,v\in D$. Thus the tags $0_D=\varnothing,1_D=\{\varnothing\}$ and their singletons are available. Iterating singletons also shows $D$ is infinite. To avoid overloading $0,1$ below, let $t$ range over these two tags.

The diagonal of the empty set is $I\cap\neg(1;E)$. The relation $S=E\cap\neg((\neg I);E)$ means $y=\{x\}$. From $P_t$ obtain $P_{\{t\}}=I\cap(1;P_t;S)$. This fixes the tag points and their singleton points by terms alone. Define
\[
 D_t=E\cap(1;P_t;E)\cap
 \neg\bigl(((\neg I)\cap\neg(1;P_t));E\bigr).
\]
It says $y=\{x,t\}$ by requiring both elements and excluding any other. Then $L_t=D_t;D_{\{t\}};E$ says $\langle t,x\rangle\in c$ on arguments $(x,c)$. Each intermediate set is available when $x\in D$, and the first membership already forces this. Define
\[
 Q_t=\neg(L_t^\top;\neg E)\cap\neg((\neg L_t^\top);E).
\]
It means $Q_t(c,x)$ iff $x=\{z\in D:\langle t,z\rangle\in c\}$. Both graphs are fixed total functions on $A$. Each $(x,y)\in A^2$ occurs as their joint output by taking the union of the two tagged copies. They need no unique code. Write $Q_0,Q_1$ for the tag graphs. In general the Kuratowski pair **of two elements of $A$** need not be in $A$.

For a context of length one use projection $I$. For length $n+1$, if the previous projections are $p_i$, take $Q_0;p_i$ and $Q_1$ for the new variable. These fixed projections are jointly onto by induction. For a formula form a diagonal $D_\varphi$ of the codes satisfying it. Atoms $R(x_i,x_j)$ give $I\cap(p_i;R;p_j^\top)$ for $R=E,I$ or a supplied predicate. Other Boolean steps use intersection and relative complement in $I$. For a last bound variable use
\[
 D_{\exists y\,\varphi}=I\cap(Q_0^\top;D_\varphi;Q_0).
\]
Every extension of the old code occurs since the two tag projections are jointly onto. This induction shows the truth value is independent of code, and works for arbitrary bound-variable order by renaming variables and retaining unused slots. Keep a dummy free variable for a sentence. Parameters can be free variables evaluated at their prescribed values. If $c$ codes $\vec x$, then $j(c)$ codes $j(\vec x)$ by B1 applied to the projections. Applying B1 to each compiled diagonal proves $j:(A,\in)\prec(A,\in)$. In an expansion by an extra predicate $R$ the conclusion is elementarity **from** $(A,E,R)$ **to** $(A,E,J(R))$. Only $R$ in positive orientation as a relation symbol and transposes of fixed projections were needed.

Conversely an elementary $j$ on $A$ induces the actor by replacing the finitely many point parameters by their images. Every term has a first-order definition by the same Boolean and existential operations. Equality of two term values is a first-order universal statement with parameters, so the map on values is well defined. It preserves the operations, fixes $E$ and moves a point if $j$ is nontrivial. Taking $D=V_\lambda$ for an $I_1$ witness works since a finite increase of ranks below a limit stays below it.

One generator caveat follows already from rows. In a term without $E^\top$, any two elements of $A\setminus D$ avoiding the finitely many point parameters have identical rows at each generator and this persists through NOR and composition. There are at least two such elements by Cantor's theorem and Choice. Neither $I$ nor $E^\top$ has that property. With no points at all, once $E^\top$ is forced fixed every term is fixed. These statements concern the specified proof and operations.

### B3. From an arbitrary base to hereditary size

Write $\theta=|D|$, and let $H=H_{\theta^+}$ consist of all sets whose transitive closure, including the set itself, has size at most $\theta$. We give the interpretation in detail because assuming that $A$ is a rank would beg the question.

* A code consists of $B\subseteq D$, a relation $W\subseteq B^2$ coded by its Kuratowski pairs in $D$, and a root $r\in B$. The set $D$ itself is definable in $A$ as the unique element containing precisely the objects that belong to something in $A$. Indeed these are exactly $D$, by taking singletons. All code conditions are first order in $A$. Require distinct nodes to have distinct predecessor sets, every nonempty subset of $B$ to have a $W$-minimal member, and no proper predecessor-closed subset to contain the root. These quantifiers are correct because **all** subsets of $D$ lie in $A$.
* Collapse by recursion $c(u)=\{c(v):vWu\}$. Well-founded induction on the maximum of two node ranks shows equal collapses imply equal nodes, since their predecessors correspond by the induction hypothesis and extensionality applies. The image is transitive and generated downwards by $c(r)$. It has size at most $\theta$. Conversely relabel the transitive closure of any $x\in H$, with root $x$, into $D$ to obtain a code.
* Two roots represent the same set iff there is a rooted isomorphism, by their unique collapses. Membership means isomorphism with the restriction generated below an immediate predecessor of the other root. That restriction uses the least predecessor-closed subset containing that predecessor. All required isomorphism graphs and subsets can be quantified in $A$. Replace equality and membership by these tests, and quantifiers by code quantifiers. Induction on formulas now induces an elementary $k:H\prec H$ by applying $j$ to codes, independent of representatives.
* For $x\subseteq D$, let $B_x$ be the least transitive subset of $D$ containing $x$ as a subset, definable by minimality in $A$. Label each $z\in B_x$ by $\langle 0_D,z\rangle$ with the membership edges, and a new root by $\langle 1_D,0_D\rangle$ with predecessors the labels of $z\in x$. Foundation excludes $x\in B_x$ since $B_x$ consists of the finite nonempty descents from $x$. Thus there is no duplicate root. This code depends definably on $x$ and collapses to $x$. It shows $k(x)=j(x)$ for all $x\in A$, so $k$ is nonidentity.

### B4. The rank and its size

Cardinality tests on ordinals of $H$ are correct since graphs of bijections of size at most $\theta$ between those ordinals belong to $H$. The largest cardinal there is $\theta$, hence $k(\theta)=\theta$. If every ordinal were fixed, take an $\in$-minimal moved set and a bijection onto it from an ordinal $\le\theta$ in $H$. The image bijection has the same domain, with all values fixed, a contradiction. In fact if all ordinals $\le\theta$ are fixed this argument already suffices. Let $\kappa$ be the first moved ordinal. It is below $\theta$, $k(\kappa)>\kappa$, and it exceeds $\omega$ since finite ordinals and $\omega$ are fixed. There can be no cofinal map from a smaller ordinal into $\kappa$, as its image map would have unchanged values and be cofinal in $k(\kappa)$. This also makes $\kappa$ a cardinal.

For $\gamma<\kappa$ there is no injection $f$ from $\kappa$ into the subsets of $\gamma$. Such a graph would be in $H$. Then $x=k(f)(\kappa)\subseteq\gamma$ is fixed because $\gamma$ is fixed pointwise. From $k(x)\in\operatorname{ran} k(f)$ obtain $x=f(\alpha)$ by elementarity. Thus $k(f)(\alpha)=k(f)(\kappa)$, impossible. Choice gives the strong limit property. These assertions about cofinal maps and injections into subsets are first order and absolute at ordinals up to $\theta$ since every candidate graph belongs to $H$ even if a whole powerset does not. Hence all $\kappa_n=k^n(\kappa)$ are strongly inaccessible. The strictly increasing sequence lies in $H$ by size, so $\lambda=\sup_n\kappa_n\le\theta$ is fixed by $k$ (the image sequence is its tail).

Induction gives $|V_\alpha|<\kappa_n$ for $\alpha<\kappa_n$ by strong limit at successors and regularity at limits. Thus $|V_\lambda|=\lambda$ by taking the union and counting ordinals. The hierarchy through $V_\lambda$ has a graph in $H$, and powersets in that recursion are correct since every individual subset at these stages belongs to $H$. Consequently $k(V_\lambda)=V_\lambda$. The collection $x\subseteq V_\lambda$ in $H$ is exactly $V_{\lambda+1}$ externally. Relativize each formula to that definable collection. This gives $k\upharpoonright V_{\lambda+1}\prec V_{\lambda+1}$ moving $\kappa$. There is no need to put $V_{\lambda+1}$ itself in $H$.

For completeness $\lambda=\theta$. Suppose instead $\mu=\lambda^+\le\theta$. Then $k(\mu)=\mu$. Under Choice $\mu$ is regular, as a union of at most $\lambda$ ordinals below it has size at most $\lambda$. A club in $\mu$ is an unbounded subset closed under limits below $\mu$. A stationary set meets every club. The set $S$ of ordinals below $\mu$ of cofinality $\omega$ is stationary by taking a strictly increasing countable sequence in a club and its supremum. Intersections of fewer than $\mu$ clubs are club. For unboundedness repeatedly bound the next points of all the clubs above the current ordinal, increasing strictly, then take the supremum of the $\omega$ steps. Regularity keeps it below $\mu$ and each club contains it.

For each $\beta<\mu$ choose an injection $f_\beta:\beta\to\lambda$. For each $\alpha<\mu$ some $i<\lambda$ has $\{\beta\in S:\beta>\alpha,\ f_\beta(\alpha)=i\}$ stationary, by the intersection property and removal of a bounded initial segment. Some fixed $i$ works for $\mu$ many $\alpha$ by regularity. These stationary sets are disjoint by injectivity. Choose $\kappa$ of them and add the leftover to the first, giving a partition $(S_\xi)_{\xi<\kappa}$. Its image $(T_\xi)_{\xi<k(\kappa)}$ partitions $S$ into stationary sets. This is absolute as all clubs, the indicated partitions and cofinality witnesses belong to $H$. Write $k''B=\{k(b):b\in B\}$. The external set of limit $\beta<\mu$ with $k''\beta\subseteq\beta$ is club by closure and by iterating a strict upper bound on images of initial segments countably often. Take $\beta$ in this club and $T_\kappa$. A cofinal $\omega$-sequence in $\beta$ gives $k(\beta)=\beta$ since its images stay below $\beta$ and $k$ is increasing on ordinals with $k(\xi)\ge\xi$. But $\beta\in S_\xi$ implies $\beta\in T_{k(\xi)}$ for $\xi<\kappa$, a contradiction. This is the successor-cardinal stationary partition argument used in [Dimonte, section 3](https://arxiv.org/pdf/1707.02613#page=5).

**Why $D$ itself need not be $V_\lambda$.** Under $I_1$ use the embedding from B2–B4 (so a moved ordinal below $\lambda$ is available). Take the least set containing all ordinals below $\lambda$ as elements and closed under unordered pairs including repetitions. It is the union of finite stages, transitive by induction, closed under Kuratowski pairs, and a subset of $V_\lambda$. It omits the nonordinal three-element set $\{0,2,3\}$. This $D$ is fixed in $V_{\lambda+1}$ by the least-set definition from the largest ordinal $\lambda$. The embedding restricts by relativization to the full collection of subsets of $D$ and still moves the critical ordinal. The converse in B2 supplies an actor there.

### B5. One additional external predicate is enough for the Kunen obstruction

Suppose a nontrivial actor were defined on **all** relations. Its restriction still moves a point by B1. Work with the resulting $k,\lambda,\kappa$. The following is the countable-subset version of [Kunen's coloring argument in Dehornoy, section 1.1](https://dehornoy.lmno.cnrs.fr/Surveys/Dgs.pdf#page=6).

Since $\lambda$ is strong limit of countable cofinality, $2^\lambda=\lambda^\omega$. Indeed encode a subset by the sequence of codes below $\lambda$ of its intersections with $\kappa_n$, and in the other direction use graphs on $\omega\times\lambda$. For every $X\subseteq\lambda$ of size $\lambda$ there are $2^\lambda$ countably infinite subsets of $X$, by injecting those graphs into $X$ using a bijection $\omega\times\lambda\to X$. Enumerate the pairs $(X,\xi)$, $|X|=\lambda,\ \xi<\lambda$, in length $2^\lambda$ (there are already $2^\lambda$ choices of $X$ by reserving half the cardinal). At each step pick an unused countably infinite $Y\subseteq X$ and set $f(Y)=\xi$. Fewer than $2^\lambda$ have been used at any earlier stage, independent of regularity. Fill remaining values with 0. Thus $f''[X]^\omega=\lambda$ for every such $X$.

Use a single external binary predicate $R$ on $A$ as the graph $f(Y)=\xi$ on B3 codes. Bundle each code's finite list of components into one element of $A$ using the tagged projections, accepting all representatives. The predicate is false on invalid codes and respects code equivalence. These properties and the assertion that the induced predicate is a function with the coloring property are first-order sentences in the expanded structure with a code for $\lambda$. The individual sets, bijections and enumerations used by those sentences are in $H$. The whole coloring need not be. By B2, $J(R)$ induces another such function $g$ with
\[
 g(k(Y))=k(f(Y)).
\]
Take $X=k''\lambda$. It has size $\lambda$ and belongs to $H$. Every countably infinite $Y\subseteq X$ is $k(Z)$ for a countably infinite $Z\subseteq\lambda$, by taking the preimage and applying $k$ to its $\omega$-enumeration. Hence $g(Y)$ misses $\kappa$, which is outside $k''\lambda$. This contradicts the coloring property.

For the rank accounting, each input-output pair can be encoded as $\{\langle0,\beta\rangle:\beta\in Y\}\cup\{\langle1,f(Y)\rangle\}$ in $V_{\lambda+1}$, so the collection lies in $V_{\lambda+2}$. This is precisely the extra predicate size at the Kunen boundary. The proof never infers a full elementary embedding of $V_{\lambda+2}$ from preservation of two operations. It even rules out adding just this coloring to the finite generators while retaining an actor. It does **not** identify every intermediate enlargement with the full algebra.

**Premise ledger.** Ambient Power Set and Separation supply all subsets and code tests, Foundation supplies the empty tag and well-founded sets, and Replacement supports collapse, recursion, the critical sequence and images. Pair closure is used on $D$ only. Choice supplies cardinal comparisons, well-orderings, the partition choices and the fresh-color recursion. No Choice axiom inside $A$ or $V_{\lambda+1}$, no infinite-join preservation, no saturation and no initial rank or strong-limit hypothesis were used. This audit makes no choiceless inconsistency claim.

## C. A comparison obstruction on a single root coefficient

### C1. The admissible comparison and its exact criterion

An unqualified phrase such as “one object” depends on coding and presentation. Here is a checkable demand for **intrinsic local recovery**. Take global inputs $\mathcal X$ admitting two localizations $P$ and $A_\infty$. A local construction takes isomorphisms to isomorphisms. Its proposed observable is invariant under those isomorphisms and must agree with the specified opposite-place observable on every input. It may use all local data, infinite operations or any incidence algebra formed functorially from them. No global representative, extra ordering at the finite place or chosen lift is retained. A weaker demand is a **common comparison** evaluated independently on each side with the same value after localization. We test both, and separately test scalar maps of root groups.

Pass to isomorphism classes, restricting to realized classes. A function $r$ on $\mathcal X$ with values in any fixed set factors through $P$ iff
\[
 P(x)=P(y)\quad\Longrightarrow\quad r(x)=r(y). \tag{D}
\]
Necessity is substitution. Sufficiency defines the value at a realized class by any preimage, independent of choice. For common comparisons form the bipartite graph of the two local class sets with one edge per global input. Any common value is constant on each connected component by equality along edges, and every assignment to components works. Equivalently the maximal common set quotient is by the equivalence relation generated by both localization kernels. This is an exact criterion for observables. Satisfying it alone would not supply a tensor functor. Failure rules out even an isomorphism-invariant readout of any such functor.

### C2. A single flag produces all four collisions

Use the number field $F_0=\mathbb Q(\varpi)$ with $\varpi^{25}=2$, its real embedding with $\varpi>0$, and the completion $K$ of A5. For $X,Y,c\in F_0^\times$ take one symplectic unipotent generator
\[
 U_c=U(1,Xc,c,Yc).
\]
It gives a representation of $\mathbb Z$ by powers. Use $X=2,Y=1$ for the four tests, so the dependent coordinate is $c$ and every upper entry is nonzero. On forgetting the form, the three general linear ratios are $1/X,-1/(X-1),-1/Y$ for $X\ne1$, independent of $c$. The first three graded pieces have ratio $1/X$. On retaining the form A3 gives one additional arithmetic datum **intrinsic to this matrix**, the square class of $c$.

The equation $z^2=c$ is intrinsic up to transport $z\mapsto t z$ under the Levi, with successive transports multiplying. It gives the quadratic character $g\mapsto g(z)/z$ on the local absolute Galois group, independent of root. Multiply this scalar sign by the fixed unramified rotation character sending $\tau$ to $R$ as in A5. This is a representation since the sign is central. Its entire filtered action is determined by the local square class and the fixed base. The unramified twist keeps the arena's full image. Omitting it leaves the Swan calculation unchanged. At the real place the same torsor has a real point iff $c>0$. Put $\epsilon=c/\sqrt{c^2}$ with the positive square root. This sign is invariant under every real Levi change. Both readouts use one long-root coordinate of a nonsplit extension. No filtration or sign label has been appended to the input.

For an actual difference of asymptotic scales, prescribe the following test law with $s=-\log(T^*-t)$ and $b(0)=b_0>0$.
\[
 -\frac{ds}{db}=b^{-2}+\exp(\epsilon\pi/b),\qquad
 b_s=-\frac{1}{b^{-2}+\exp(\epsilon\pi/b)}. \tag{N}
\]
The sign is the normalized real quadratic form on the root line. This is a chosen comparison problem. It makes no claim to derive a PDE from an arithmetic flag. Already the real-point test obstructs descent independently of this law. C3 proves the two distinct leading terms. Take $C_1=\varpi^2+4\varpi$ and $C_2=4\varpi$ from A5 (subscripts here number the examples). Both are real positive. In $\mathbb Q_2$ the number $-7$ is a square. More generally any integer $u\equiv1\bmod8$ has odd root modulo 8, and given $r^2\equiv u\bmod 2^n$, $n\ge3$, one of $r,r+2^{n-1}$ squares to $u$ modulo $2^{n+1}$ because the difference is $2^nr\bmod 2^{n+1}$. The roots are Cauchy and converge to a square root. In particular this change is by a unit even at a marked apartment point.

| $c$ | dyadic class | last upper break | Swan | real torsor | leading $b(s)$ in (N) |
|---|---|---:|---:|---|---|
| $C_1$ | $[C_1]$ | 1 | 2 | split | $\pi/\log s$ |
| $-7C_1$ | $[C_1]$ | 1 | 2 | nonsplit | $1/s$ |
| $C_2$ | $[C_2]$ | 50 | 100 | split | $\pi/\log s$ |
| $-7C_2$ | $[C_2]$ | 50 | 100 | nonsplit | $1/s$ |

Across each dyadic pair $T(t,t)$ for $t^2=-7$ gives the isomorphism. The characters even agree on the same absolute Galois group. Across each real pair of like sign use $t^2=C_2/C_1>0$. The real flows then coincide identically. The graph is $K_{2,2}$. Thus (D) fails both ways, and every common comparison is constant on these four inputs. Adding higher unipotent entries already present here, the full filtered action and finite-term closure of intrinsic relations cannot repair the loss. For the last assertion an isomorphism transports generators and commutes with complement, union and existential composition by bijectivity, hence with every term by induction. An extra pointed generator distinguishing the two lifts would change the input.

**Sharp quotient.** For general $X,Y$ the maximal common quotient on these global flags is precisely the two global scalar ratios. An edge preserves their values by injectivity of each field embedding. At fixed $X,Y$, every realized dyadic class has representatives of both signs by multiplication by $-7$, hence a single component. For any prescribed finite list of finite places including the dyadic one the same sign flip works with $1-8\prod_{\ell}\ell$, product over the odd residue characteristics (empty product 1). It is negative and a local square everywhere on the list. At odd $\ell$ start with 1 modulo $\ell$ and correct by multiples of $\ell^n$ at step $n$ using the invertible derivative $2r$. This shows why collecting a larger finite sample cannot canonically select the real ordering.

If both comparison functions are continuous into a Hausdorff space on the full local charts (scalar coordinates with their local topologies, square classes discrete), even dependence on $X,Y$ disappears. For each fixed global representative $c$, pairs $(X,Y)$ from $F_0$ are dense simultaneously in the product of the two scalar charts. To approximate one coordinate, first approximate the dyadic target by $z\in F_0$ by completion. Add $2^N m/d$ with $N$ sufficiently large and $d$ positive odd arbitrarily large. This changes the finite value arbitrarily little while integer $m$ gives an arbitrarily fine real mesh. Avoid zero and repeat independently. Equality extends to every pair of local scalar values by the closed diagonal of the Hausdorff space, forcing constancy on those slices. Every local square class has a global representative by density and openness of squares. For the latter, if $v(u-1)>2v(2)$, Newton correction $r\mapsto r-(r^2-u)/(2r)$ starting at 1 keeps $r$ a unit and replaces the error valuation $h$ by $2h-2v(2)>h$, hence converges. The sign flip joins all slices. This continuous conclusion uses unmarked full Levi orbits.

### C3. Analytic verification and scope of the scale test

Use the real ordered log-exponential transseries field $\mathbb T^{\rm LE}$ with positive infinite variable $x$ and the usual $d/dx$. Only its ordered field operations, real constants, logs, exponentials and a formal power-series calculation are needed here. See [Aschenbrenner, van den Dries and van der Hoeven](https://www.texmacs.org/joris/modtrans/modtrans.pdf) for the transseries context. For the asymptotics below set $x=1/(T^*-t)$ and $s=\log x$. Statements about real solutions are proved by estimates. Formal leading scales do not require identifying a divergent formal series with a function.

Integrating (N) gives $s=1/b-1/b_0+\int_b^{b_0} e^{\epsilon\pi/u}\,du$. The right side is strictly decreasing in $b$, ranging from zero to infinity as $b$ decreases, so it uniquely defines the positive solution. With negative sign the integral is bounded by $b_0$, so $b\sim1/s$. With positive sign put $z=\pi/b$. The integral is $\pi\int_{\pi/b_0}^z e^w w^{-2}\,dw$. Its ratio to $\pi e^z/z^2$ tends to 1 by differentiating both divergent quantities. This dominates $1/b$. Dropping the algebraic term in the integral law gives exactly the supplied neutral model $b_s=-e^{-\pi/b}$, with the same asymptotics. In either positive case,
\[
 \log s=z-2\log z+\log\pi+o(1),\qquad
 z=\log s+2\log\log s-\log\pi+o(1).
\]
Indeed first divide by $z$ to get $\log s/z\to1$, then substitute $\log z=\log\log s+o(1)$. Thus $b\sim\pi/\log s$. The exponential speed in the neutral variable is flat since $e^z\ge z^{m+1}/(m+1)!$ for every fixed nonnegative integer $m$ and $z>0$.

A formal check beyond the leading term is
\[
 \pi e^z z^{-2}\sum_{n\ge0}(n+1)!\,z^{-n}.
\]
Differentiation cancels each successive coefficient, leaving $\pi e^z z^{-2}$. After $N$ terms the relative derivative error is $-(N+1)!\,z^{-N}$. Integrating the remainder at fixed $N$ gives relative order $O(z^{-N})$ by the same derivative comparison with $e^z z^{-N-2}$. This is an asymptotic expansion and entails no convergence claim.

For the tame model take the unfolding $y=\eta U-128U^3$ with normalized $\eta=\pm1$ off the critical slice. At $\eta=0$ the first two derivatives vanish at zero and the third is $-768$. The ramified inverse has $|U|=(|y|/128)^{1/3}$ there, whereas for $\eta=\pm1$ the derivative at zero is nonzero. At $|y|=1/x$ compare the inverse scale, the exact center solution $a=1/(s+C)$ of $a_s=-a^2$, and the direct tail $e^{-\kappa x}$ with $\kappa>0$:
\[
 e^{-\kappa x}\ll x^{-1/3}\ll (\log x)^{-1}\ll (\log\log x)^{-1}.
\]
Here $\ll$ means ratio tending to zero, by exponential domination of powers. A regular coordinate change with finite nonzero derivative at the base point scales a small displacement by a nonzero constant to first order, so cannot remove the cubic ramification. The comparison across examples uses a common test variable, not an identification of their physical clocks.

For precision, one coarse index on positive decaying scales is $u(f)=\lim_{x\to\infty}\log(-\log f(x))/\log x$ when defined. Direct substitution gives $1,0,0,0$ in the indicated order. This measures stretched-exponential decay. It is not the classical Gevrey order of Taylor coefficients. No impossibility for **all** real-valued encodings follows, and neither the numerical gCLM transition nor a modulation equation for the full NLS is assumed as a theorem.

### C4. A second obstruction before passing to orbits

Could one send the unipotent algebra directly into ordered transseries and recover the missing comparison there? Require the three indicated root groups to map into the corresponding root groups of the same matrix group over $\mathbb T^{\rm LE}$, with identical commutator constants and no extra components. Consider a map that on these lines acts by scalar functions $A,B,C:k\to\mathbb T^{\rm LE}$, preserving addition and the commutator $[g,h]=ghg^{-1}h^{-1}$. In $U_3$ and the first three indices of $U_4$,
\[
 [1+xE_{12},1+yE_{23}]=1+xyE_{13}.
\]
In the symplectic group the short roots with matrices $E_{12}-E_{34}$ and $E_{13}+E_{24}$ give $2xyE_{14}$ as the increment. Indeed the products in the two orders are $E_{14}$ and $-E_{14}$ before adding the identity terms, and higher products vanish. Additivity cancels the factor 2. In each case $C(xy)=A(x)B(y)$ in compatible root bases. If $C\ne0$ then setting each variable to 1 in turn shows $A(1)B(1)=C(1)\ne0$ and $C/C(1)$ is unital, additive and multiplicative. It embeds $k$ as its kernel is a proper ideal of a field.

This is impossible for any finite extension of $\mathbb Q_p$. At 2, $-1=(\sqrt{-7})^2+6\cdot1^2$. For odd $p$ the sets of squares and of $-1$ minus squares in $\mathbb F_p$ each have $(p+1)/2$ elements and intersect. In $u^2+v^2=-1$ at least one coordinate is nonzero modulo $p$, so the digit correction of C2 lifts while holding the other fixed. In an ordered field a sum of squares cannot equal $-1$. Thus the commutator line must die, even without continuity. A character to positive multiplicative scales that respects the additive root group can also be logged, but that alone supplies no product law on brackets.

Two useful limits of this reasoning are exact. A continuous additive map from $k$ into any order-topologized ordered field vanishes because $p^nx\to0$ whereas for a nonzero image $y$, $p^ny$ never enters $(-|y|,|y|)$. And a finite inertia image in a unitriangular group over characteristic zero is trivial. If $N\ne0$, the first nonzero superdiagonal in $(1+N)^m-1$ is $m$ times the corresponding one of $N$ for positive $m$. Hence a faithful finite wild action requires some other mechanism than such group elements. This statement concerns group elements, leaving filtered vector invariants like A5 available.

### C5. Verdict and the missing axiom

**NOGO_PROVEN.** For a functorial recovery on local isomorphism classes, the missing axiom is precisely descent (D) for the intended observable. On this family an enrichment of the dyadic source recovers the real scale exactly when it separates the two signs in every fiber. One bit suffices there. Conversely the real source must at least separate the two wild breaks. To give a common invariant without enrichment one must restrict allowed global inputs so the required distinctions survive in the component quotient. C2 proves they do not survive on the four inputs of this one-generator family. For continuous common scalar invariants the obstruction is stronger still. C4 rules out a faithful ordered scalar realization of the root products independently of (D).

A choice of global descent data, a smaller category of comparisons, a non-scalar realization or a global construction whose output is never determined by either completion alone would require its own compatibility theorem. The negative result does not classify all conceivable global objects. B explains why finite-term rigidity works **inside** a fixed incidence structure. It cannot invert a localization that already identifies the two inputs.

