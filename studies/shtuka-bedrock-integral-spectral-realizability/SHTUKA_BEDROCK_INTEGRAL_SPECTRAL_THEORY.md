# What finite flags determine

**Main result.** For ordered legs with trivial tails, realizability is an integer matching problem with an exact answer (§1). The same pairwise counts give a signed elementary-divisor spectrum (§2). Low height and shortness select a unique lattice precisely when two invariant bounds meet in the model of §3. With the selector unchanged, all four combinations of multiplication and perfect regular trace occur. Section 4 determines exactly which part of a finite operator a positive pairing and its marked moments recover. Section 5 checks the interpretation against the supplied sources.

## 1. From two filtrations to all the legs

### 1.1 A rectangle has a quotient

Let $D=(k^n)^\vee$, $P^0=D$, $P^{i+1}\subseteq P^i$, eventually zero, likewise $Q$. The zero flag $O$ has $O^1=0$. Write $D_{ij}=P^i\cap Q^j$, $d_{ij}=\dim D_{ij}$ and
$$
m_{ij}=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}.
$$
The two successors intersect in $D_{i+1,j+1}$. Thus $m_{ij}$ is the dimension of $D_{ij}/(D_{i+1,j}+D_{i,j+1})$. Choose lifts of a basis in each rectangle. Downward induction gives spanning sets in each $D_{ij}$ from the northeast rectangles, and the two telescoping sums give exactly $d_{ij}$ vectors there. Hence these sets are bases. In particular there are $n$ vectors with pairs of heights $(i,j)$ of multiplicities $m_{ij}$. Row and column sums are the graded dimensions. Nothing here needs characteristic zero.

Write $\lambda(P,Q)$ for the multiset of $j-i$, and $h(P)=\sum_{i>0}\dim P^i$. Then
$$
\sum\lambda(P,Q)=h(Q)-h(P),\qquad
\lambda(Q,P)=-\lambda(P,Q),\qquad
\lambda(P,Q)=0^n\ \Longleftrightarrow\ P=Q.
$$
Indeed the sum of the heights in a basis adapted to $P$ is $h(P)$, and diagonal support means identical tails. Distinct lines of height one in dimension two have type $(-1,1)$, of sum zero. The squared displacement $\sum_{\lambda}\lambda^2$ is $\sum m_{ij}(j-i)^2$ and need not telescope.

### 1.2 The dilation quantifiers

Use the condition transcribed in `refs/smk_cyclotomic/refs/DOOR1_SHTUKA_TOY_ENGINE_REPORT.md:118-127`. The domain is strictly positive. The support lies in $[x,y]$ with $x>0$. Values are constant on some $(\nu,\mu]$ at each $\mu$. A dense multiplicative subgroup supplies **every** sufficiently small allowed $t>1$. Off the union of $(a_s,t a_s]$ we have equality. On such a crossing the orientation is $\lambda(T(\mu/t),T(\mu))=\lambda_s$, and $\lambda_s\ne0^n$.

Shrink the common upper bound on $t$ below all adjacent leg ratios when these exist. Each $(a_s,a_{s+1}]$, with exterior cuts $0,\infty$, is constant. Indeed for $u<v$ in that interval, take $\nu<u$ there with $(\nu,u]$ constant. Choose an allowed $t$ with $u/t>\nu$. Divide $v$ repeatedly until first reaching a point $\le u$. Every step stays in the interval, so crosses no leg. The last point lies in $(\nu,u]$. Compact support gives $O$ on both exterior intervals. For $m=0$ the same argument gives $O$ everywhere. At $\mu=t a_s$, or anywhere in the crossing, the adjacent constant values $P_{s-1},P_s$ have type $\lambda_s$. Conversely any such chain
$$
O=P_0,\ P_1,\ldots,\ P_m=O
$$
defines a solution by putting $P_s$ on $(a_s,a_{s+1}]$ with the exterior convention above. Small dilations cross at most one cut and hit precisely the prescribed half-open sets. This proves the reduction in both directions. In particular
$$
\boxed{\ \sum_{s\le r}\sum\lambda_s=h(P_r)\ge0,\qquad
        \sum_{s=1}^m\sum\lambda_s=0.\ }
$$
The first row is nonnegative entrywise and the last nonpositive. A nonzero leg is impossible in rank zero or in a one-leg closed chain. Without the right tail even one upward jump works. A rule with exceptional **points** for one fixed $t>1$ instead imposes closure separately on each $t^{\mathbb Z}$ orbit, by iterating from the two tails. At $t=2$, isolated jumps $+1$ at $1$ and $-1$ at $3$ violate this despite zero total. The distinction between points and crossing intervals matters.

### 1.3 A complete criterion, including integrality

**Theorem.** For $m$ prescribed ordered nonzero types of cardinality $n$, a solution exists iff the entries of each row can be permuted into columns $b_{sc}$ with
$$
H_{rc}=\sum_{s\le r} b_{sc}\ \ge 0,\qquad H_{mc}=0\quad(1\le c\le n).
$$
An additional bound on flag heights is exactly the same bound on all $H_{rc}$.

**Proof.** Start with $n$ labels at height zero. At step $s$, for each incoming height $i$ distribute its labels to outgoing heights $j$ in numbers $m_{ij}(P_{s-1},P_s)$. This is possible by the row sums, and the column sums give the inventory for the next step. Give a label increment $j-i$. Every final label returns to zero. Conversely fix a basis $(v_c)$ and take $P_r^i$ spanned by the $v_c$ with $H_{rc}\ge i$. The rectangle formula reads off the increments, so §1.2 completes the construction. This even preserves prescribed adjacent tables when the labels were built from them. Three different lines in a plane cannot all belong to one basis. The proof replaces a chain by another with the same adjacent data.

An exact decision procedure starts with the single sorted tuple $0^n$. At each row add every permutation to every current tuple, reject negative coordinates and sort and deduplicate the survivors. Sorting forgets only a simultaneous renaming of labels. Accept iff $0^n$ survives the last row. Saving predecessors produces a witness. Equivalently form a polynomial in $x_1,\ldots,x_n$, starting at $1$. Multiply successively by the monomial symmetric Laurent polynomials $\sum_{b\in\mathrm{Orb}(\lambda_s)}x^b$, deleting monomials with a negative exponent **after each product**. The final constant coefficient counts successful arrays with labelled columns and indistinguishable repeated entries, by induction. These operations use nonnegative integer coefficients, independent of $k$.

In rank two let $S_r$ be the prefix total and $g_s$ the nonnegative gap of row $s$. Exactly one test remains after $S_m=0$ is imposed. There must be signs $\epsilon_s$ with $|\sum_{s\le r}\epsilon_sg_s|\le S_r$ for all $r$. The two heights are half the sum and difference of these quantities before absolute value, integral by parity. Thus $(0,2),(-1,1),(-2,0)$ passes the gap triangle and endpoint signs but every column has odd total. Replacing the last row by $(-1,-1)$ works. For $(0,1),(-2,2),(-1,1),(-1,0)$ zero column totals alone are possible, yet the second row forces a negative height. Already in rank one $(-1),(1)$ fails and the reverse order works.

### 1.4 Higher inequalities

Use descending order for positions. On $\bigwedge^kD$ take the filtration spanned at level $a$ by wedges of vectors of levels summing to at least $a$. A split basis in §1.1 shows that the positions are the $N=\binom nk$ sums of $k$ distinct indexed entries, including repetitions of equal values. Write these in decreasing order $w_{s,1},\ldots,w_{s,N}$ at edge $s$. This gives two useful families of Horn-type necessary bounds.

* For a prefix of length $r$, choose $q\ge1$ and indices $i_s\ge1$ with $\sum_{s\le r}(i_s-1)\le N-q$. Then
  $$
  0\le\sum_{s\le r}\sum_{j=0}^{q-1}w_{s,i_s+j}.
  $$
  Use the same $k$-subsets of labels in every row. After excluding the top $i_s-1$ subsets in each row at least $q$ common subsets remain. Their accumulated heights are nonnegative and their row sums are bounded above by the indicated blocks. For the full chain apply this also to negated rows sorted afresh, since each final sum is zero. In particular the top $k$ sum on any edge is bounded by the sum of the negatives of the bottom $k$ sums on all other edges. Pick the maximising subset on that edge. At $k=n$ this is conservation. The rows $(2,2,0,0)$ and $(0,-1,-1,-2)$ pass degree, endpoint signs and both $k=1$ extreme tests but violate $4\le3$ at $k=2$.
* Even for arbitrary endpoints of a subchain, let $w_{*,j}$ denote the **actual** exterior positions between its endpoints. If $d=\sum_s(i_s-1)<N$ over that subchain, then $w_{*,d+1}\le\sum_s w_{s,i_s}$. For a nonzero vector let its level be its largest filtration index. On the span of the bottom $N-i_s+1$ split vectors the level increase across this edge is at most $w_{s,i_s}$, since a vector's level is the minimum on its nonzero coordinates. The common intersection has codimension at most $d$. It meets the span of the top $d+1$ endpoint split vectors nontrivially, on which the total increase is at least $w_{*,d+1}$. Add along this one vector. Reversing the chain gives the lower bounds. In particular an endpoint top $k$ sum is at most the sum of edge top $k$ sums. This last assertion uses $i_s=1$ on the exterior power.

These are inequalities with elementary proofs. The iff test is the integer criterion in §1.3.

## 2. The entire elementary-divisor profile

### 2.1 A map from flags, including negative jumps

Set $\mathcal O=k[[z]]$, $K=k((z))$. Inside $D\otimes K$ use
$$
L(P)=\sum_{i\ge0} z^{-i}P^i[[z]] .
$$
It is free on $z^{-i}v$ for a basis adapted to $P$ with heights $i$. Maps preserving both filtrations carry both lattices into their counterparts and commute with compositions. The construction respects direct sums and tensor products with sum filtrations, as checked on adapted bases. For a pair, in the simultaneous basis the matrix expressing $L(P)$ in $L(Q)$ has entries $z^{j-i}$ on the diagonal. This fixes the sign. For integer $u\ge0$ with $u+\min\lambda\ge0$ the inclusion
$$
z^u L(P)\longrightarrow L(Q)
$$
has nonnegative Smith exponents $e_c=u+\lambda_c$. The shift is part of the data. In rank zero the condition is vacuous. Alternatively, with $I=L(P)\cap L(Q)$, the modules $L(Q)/I$ and $L(P)/I$ have exponents $(\lambda_c)_+$ and $(-\lambda_c)_+$ respectively. Taking their length difference recovers the edge degree. These quotients and fixed-shift cokernels are functorial for simultaneous filtered maps, and Hom into a fixed module reverses arrows. The individual splitting is optional. Exterior powers of lattices give sums of exponents by taking wedge bases. Permuting the incoming and outgoing bases independently does not make signed positions additive along a chain.

**Basis-independent check.** Write $G$ for the ordinary matrix expressing a $P$-adapted basis in a $Q$-adapted basis, using columns. A minor on rows $I$, columns $J$ of the lattice matrix is the field minor times $z^{\sum_{i\in I}q_i-\sum_{j\in J}p_j}$, where $q_i,p_j$ are the respective heights. This follows by extracting one factor per row and column. The least valuation of a nonzero minor of order $k$ is the sum of the smallest $k$ signed positions. Indeed invertible integral basis changes preserve the fractional ideal of such minors by multilinearity in rows and columns and the inverse change. On the split diagonal the minimum is immediate. This gives a check without choosing any common basis.

### 2.2 Truncation, depth and lifting

For any DVR with uniformizer $\pi$ write $O_b=\mathcal O/\pi^b$ and $T=\bigoplus_{c=1}^n O_{e_c}$ with $e_c\ge0$. In the finite-length normalization of `PlaceLattices`,
$$
I_b=\operatorname{truncatedIndex}(b)=\operatorname{len}(T/\pi^bT)
=\operatorname{len}\operatorname{Hom}_{\mathcal O}(T,O_b)
=\sum_c\min(b,e_c),\quad
I_{b+1}-I_b=\#\{c:e_c>b\}.
$$
An image of a cyclic generator belongs precisely to $\pi^{(b-e_c)_+}O_b$. The equality is of lengths. The Hom module is canonically the $O_b$-dual of the truncation, with no preferred self-identification. The increments are decreasing weakly to zero. Their successive drops recover each positive multiplicity, the rank recovers the zero multiplicity, and the first zero increment is $e_{\max}$ (empty maximum zero). Thus the shifted profile plus rank and shift recovers the full signed row. At fixed determinant valuation $2k$, $k>0$, the profiles $(0,2k)$ and $(k,k)$ give $I_k=k,2k$ and saturation $2k,k$.

For a full-rank square integral map $A$ the image length at $b$ is $nb-I_b$. Over a DVR diagonalization follows by moving an entry of least valuation to the first corner, clearing its row and column by divisibility, and repeating on the remainder. Unit basis changes preserve all congruences. Thus if $Ax\equiv Ay\bmod\pi^w$ for integral $x,y$, their guaranteed common precision is $(w-e_{\max})_+$. At positive rank take the corresponding power of $\pi$ on a largest-exponent coordinate for sharpness. This **derived** worst-case precision differs from the normalized loss $I_b/b$ printed in Part XI. For a map with a free kernel an invisible direction persists at every precision.

For $s,r\ge1$ a functional $T\to O_s$ lifts to $O_{s+r}$ iff it kills $T[\pi^r]$. Indeed on a cyclic summand its value $a$ must be divisible in $O_s$ by $\pi^{(s+r-e)_+}$, equivalently $\pi^{(e-r)_+}a=0$. This is exactly vanishing on the indicated torsion. For a finite free summand lifting is automatic. Once $r\ge e_{\max}$ the liftable maps vanish on all torsion and lift integrally by choosing values on a free basis. This proof concerns a finite direct sum.

### 2.3 What a denominator measures

For an integral map $G$ invertible over the fraction field and an integral functional $f$ in its target, the least power of $\pi$ clearing $G^{-1}f$ is the annihilating power of the **marked class** $[f]\in\operatorname{coker}G$. In Smith coordinates its exponent is $\max_i(e_i-v_\pi(f_i))_+$, taking zero entries to contribute zero. The whole module gives the worst case. For $G=\operatorname{diag}(1,5)$ the two basis targets need denominators $1,5$.

In the particular inverse-phase trace problem of `refs/smk_cyclotomic/RELATIONAL_SMK_SPEC.md:11-16` the identification of the trace representative's denominator with $\min\{d\ge1:m\mid24jd^2\}$ is supplied input. The elementary minimization follows prime by prime from $2v_p(d)\ge v_p(m)-v_p(24j)$ for $j\ne0$, with minimum $1$ at $j=0$. At fixed $m=25$, $j=1,25$ give $5,1$. This illustrates the role of a marked target. No identification of $m,j$ with jet data or of the trace problem with the example matrix is needed.

## 3. When two bounds select one lattice

### 3.1 Specify the finite analogue first

Let $R=\mathbb Z_{(p)}\subset\mathbb Q$ at a prime $p$, $V$ a finite-dimensional rational space and $B\subseteq C$ full $R$-lattices. An admissible lattice has **low height** $B\subseteq L\subseteq C$. Equivalently both containment costs vanish, where the cost of $X$ against $Y$ is $\min\{d\ge0:p^d X\subseteq Y\}$. For the **shortness** test take $F\in\mathrm{GL}(V)$ with $v_p(\det F)=0$, and require $FL\subseteq L$. The determinant condition then gives equality by diagonalization. More generally testing the two containment costs of $FL,L$ against a bound allows nonzero displacement. We use bound zero. These choices specify the analogue of the two predicates in the question. They do not define the original arithmetic height or Frobenius.

Form the smallest forward-stable enlargement and largest forward-stable restriction
$$
H=\sum_{j\ge0} F^j B,\qquad K=\{x\in C:F^j x\in C\text{ for all }j\ge0\}.
$$
**Selector theorem.** A solution exists iff $H\subseteq C$. Given existence it is unique iff $H=K$. Indeed every solution contains $H$ and lies in $K$. If $H\subseteq C$, both extremes lie between the bounds, are full lattices and are stable, so are solutions. Iterate $X\mapsto X+FX$ from $B$ until escape or equality. After feasibility is known iterate $Y\mapsto Y\cap F^{-1}Y$ from $C$. Strict steps inside the interval cost at least one unit of the finite length of $C/B$. There is no infinite decision step. For example $B=C=R^2$ and $F=\operatorname{diag}(p,p^{-1})$ give escape despite unit determinant.

If another invertible map $G$ carries both bounds to the new bounds and intertwines the operators, it transports the two extremes, hence the unique solutions. This proves transport whenever those compatibility hypotheses hold. For $G=p^d F$ on the selected lattice it gives $GL=p^d L$. A map moving one bound arbitrarily need not preserve the selected lattice.

### 3.2 Real indices and finite reductions

Put $\mathcal L(s)=p^{\lceil s\rceil}L$ for $s\in\mathbb R$. Its translates by one are multiplied by $p$. If a full ambient $M\supseteq C$ is preserved by $F$ with $FM=M$, choose $N$ with $p^N M\subseteq B$. At every $a\ge N$ define the decreasing chain
$$
Z_a(s)=\big((\mathcal L(s)\cap M)+p^a M\big)/p^a M\quad\subset M/p^a M.
$$
This is a flag of submodules over $\mathbb Z/p^a$, with no direct summand assumption. Reduction in $a$ is compatible. At zero the correspondence theorem identifies submodules between the images of $B,C$ bijectively with candidate lattices, preserving shortness. The entire flag is then determined by our translate rule, and $F$ transports each step onto itself. This proves uniqueness even at a single adequate finite level **within this class**. Arbitrary unrelated flags at other times are outside the class. If a perfect rational pairing is given, let $X^\#$ denote its integral dual. The annihilator of $Z_a(s)$ in $M^\#/p^aM^\#$ is the image of
$$
M^\#\cap p^{a-\lceil s\rceil}L^\#.
$$
Indeed $(X\cap M)^\#=X^\#+M^\#$ by simultaneous elementary divisors, and annihilation requires pairing into $p^aR$. Intersect the resulting sum with $M^\#$ and reduce. The ceiling specifies the endpoint, including at noninteger indices.

A direct-summand version shows a second phenomenon. In $U\oplus W$ with fixed free summands, take candidate subspaces or direct summands of rank $\dim U$ reducing to $U$ modulo $p$ (over $\mathbb Q$ use their saturated $R$-lattices). Projection to $U$ has unit determinant. Thus they are graphs of $X:U\to W$ divisible by $p$. For $F=A\oplus D$ with invertible integral blocks over $R$, shortness is $DX-XA=0$. Over $\mathbb Q$ uniqueness holds iff this linear map on matrices is nonsingular, since any kernel vector can be scaled into $pR$. Over $\mathbb Z/p^a$, $a\ge2$, uniqueness holds iff it is nonsingular modulo $p$. A nonzero residual kernel vector lifted and multiplied by $p^{a-1}$ is a competing graph, and a unit determinant gives the converse. At $a=1$ the residue already specifies the answer. In rank two at $p=3$, blocks $1,2$ select just zero, whereas $1,4$ select zero rationally and admit a competitor at each $a\ge2$. Those extra solutions need not lift compatibly.

### 3.3 Two exact closure tests

Now equip $V$ with a commutative unital rational algebra structure and a nondegenerate regular trace form $\beta(x,y)=\operatorname{Tr}(M_{xy})$. Assume the selector has unique solution $L$. Multiplicativity means $1\in L$ and $\mathcal L(s)\mathcal L(t)\subseteq\mathcal L(s+t)$ for all real $s,t$. Trace duality means $L=L^\#$, equivalently $(p^iL)^\#=p^{-i}L$ at every integer $i$.

1. Let $H_F(X)=\sum_{j\ge0}F^jX$. With $LL$ denoting the span of products, multiplicativity holds **iff**
   $$
   H_F(L+R1+LL)\subseteq C.
   $$
   Necessity follows by taking $s=t=0$ in multiplicativity and using shortness. Conversely that enlargement is a solution when bounded, hence equals $L$. Integer closure implies all real inclusions since $\lceil s\rceil+\lceil t\rceil\ge\lceil s+t\rceil$. Equivalently check $1\in K$ and $(F^iB)(F^jB)\subseteq K$ on the finitely many generating powers of $H$. For a sufficient condition using only the original bounds, take $1\in B$ and $C$ a subring stable under $F$. Then the enlargement stays inside $C$.
2. With $F^\dagger$ the adjoint for $\beta$, trace duality holds **iff**
   $$
   B\subseteq L^\#\subseteq C,\qquad F^\dagger L\subseteq L.
   $$
   The second condition is exactly $FL^\#\subseteq L^\#$ by double duality. Thus these conditions say the dual is another solution, which is necessary and sufficient. Dual bounds $B=C^\#$ and $F^\dagger$ a polynomial in $F$ over $R$ suffice. Equivalently the Gram on $L$ must be integral with determinant a unit, by the map $L\to L^*$. An integral Gram is perfect at all finite levels $L/p^aL$ iff it is perfect at level one. When $\beta$ is degenerate its rational radical lies in $L^\#$ with all denominators and perfection fails in positive radical dimension.

The tests separate closure of the candidate class from uniqueness in that class. Intrinsic reduction of the product requires integral structure constants. An integral trace Gram can reduce perfectly even when the product cannot be reduced on $L$.

### 3.4 Four outcomes with one selector

Take $p=2$, $V=\mathbb Q[w]/(w^2-aw+c)$ on the fixed vector basis $(1,w)$. Set
$$
B=R1+2Rw,\quad C=\tfrac12 R1+Rw,\quad F(1)=w,\quad F(w)=1.
$$
Since $B+FB=C\cap F^{-1}C=R1+Rw=L$, uniqueness holds. Both bounds have room, and $M=\frac12 L$, $N=2$ work in §3.2. With $F$ replaced by the identity every intermediate lattice works. In fact $C/B\simeq\mathbb F_2^2$ has five subspaces. For the swap, allowing displacement one also admits $B$ and $C$.

Products close exactly when $a,c\in R$. The multiplication matrix of $w$ has columns $(0,1),(-c,a)$. Taking ordinary traces gives the Gram
$$
\begin{pmatrix}2&a\\a&a^2-2c\end{pmatrix},\qquad \det=a^2-4c .
$$

| $a$ | $c$ | determinant | unital multiplication | perfect trace |
|---:|---:|---:|:---:|:---:|
| $1$ | $0$ | $1$ | yes | yes |
| $0$ | $-1$ | $4$ | yes | no |
| $1$ | $1/2$ | $-1$ | no | yes |
| $1$ | $1/8$ | $1/2$ | no | no |

All four are rationally nondegenerate. In the second row the Gram is $2I$, so the two missing digits are visible in §2. In the third row $w^2=w-1/2$ fails closure although the Gram is unimodular. Here $M$ is a common ambient lattice for **selection**. Products and pairings in the table are tested on $L$ over the rationals for integrality at $2$. Neither operation is presumed integral on $M$.

**Stronger controls with algebra involutions.** The swap need not preserve multiplication. Both failures persist separately with an algebra automorphism preserving the trace and with strict bounds.

* At $2$ take $w^2=w-c$, $F(w)=1-w$, $F(1)=1$, $B=2R1+Rw$, $C=R1+\frac12 Rw$. The sum of $w$ and $Fw$ gives $1$, and a vector of $C$ whose image is still in $C$ has integral $w$ coefficient. Thus $H=K=L$. For $c=1/2$ the Gram is $\left(\begin{smallmatrix}2&1\\1&0\end{smallmatrix}\right)$ and $C^\#=B$ by pairing with $1,w/2$. The selected lattice is self-dual with unit, yet fails multiplication. Changing only $c$ to zero gives both properties.
* At $3$ take $w^2=d$, $F(w)=-w$, $F(1)=1$, $B=R(1+w)+3L$, $C=L+R(1+w)/3$. The vectors $1+w,1-w$ form a basis of $L$ since $2$ is a unit. Hence $B+FB=L=C\cap FC$. Both $d=1$ and $d=3$ give closed unital products. The Gram $\operatorname{diag}(2,2d)$ is perfect only in the first case.

Both substitutions square to the identity and preserve the defining polynomial. Conjugation of multiplication maps therefore preserves ordinary trace.

**Minimality.** In rank one a unit-determinant operator preserves every lattice, so strict bounds cannot select uniquely. Already $R\subset p^{-1}R$ with identity gives two solutions, the smallest possible positive length for nonuniqueness. In the one-dimensional unital algebra $\mathbb Q$ every lattice is $p^d R$, with unital closure iff $d=0$, and trace dual iff $d=0$. Fixed equal bounds at $p^{-1}R$ give the minimal unique failure of both. Separating the two properties or obtaining uniqueness with slack requires rank at least two. A strictly interior selected lattice needs length at least two between bounds. The table attains both minima.

## 4. Stage A → B. What the measurements can force

### Stage A. Retain only the arrows and tests

**Finite data.** A space with decreasing subspaces, a bounded family of submodules and a linear action supply intersections, quotients and the two invariant bounds. A product and a functional supply a map into a dual. A positive symmetric pairing supplies lengths. Each extra operation must be specified. The following conclusions are invariant under isomorphisms carrying all the data.

**Testing an image.** Given a map $f:X\to E$, set $U=\operatorname{im}f$. For a second image $U'\subseteq E'$ and a pairing $E\times E'\to R$, let $D:U\to (U')^*$ be restriction of the tests. The elements invisible to all tests form $N=\ker(Df)$, so
$$
N/\ker f\simeq\ker D.
$$
This follows by mapping onto $U$. The missing outputs are measured separately by $E/U$. Even for free equal-rank lattices in perfect ambient duality there is a precise reason to retain the inclusion. If $U,U'$ have full rank over a DVR with fraction field $K$, then
$$
0\longrightarrow E/U\longrightarrow\operatorname{coker} D
\longrightarrow\operatorname{Hom}(E'/U',K/R)\longrightarrow0 .
$$
Indeed $U\subset E=(E')^*\subset(U')^*$. Extend a functional on $U'$ uniquely over $K$ and evaluate modulo $R$ on $E'$. This has kernel $E$ and is onto by lifting the images of a basis of $E'$ to $K$. Taking quotients proves the sequence. For the same restricted tests given by multiplication by $p^2$ on rank one, embeddings by $p^t,p^{2-t}$ into a perfectly paired pair of copies of $R$, $0\le t\le2$, have left missing length $t$. Even the entire restricted map loses this marking.

**Testing an action.** Let $g$ be positive definite over $\mathbb Q$, $v$ marked and $J$ skew-adjoint. Set $m_i=g(v,J^iv)$. Then
$$
g(J^iv,J^jv)=(-1)^i m_{i+j},\qquad m_{2i+1}=0.
$$
Move $J$ across the pairing repeatedly. Positivity identifies every linear relation on the iterates with a null vector of their Gram matrix. Thus all moments determine exactly the span of the iterates with its pairing, vector and action, up to a unique intertwining isometry there. Send each iterate to the matching iterate. The Gram identity gives well-definedness and isometry in both directions, and shifting the index intertwines. For dimension at most $d$, moments through $2d$ suffice. The first $d+1$ vectors include a dependence, after which the span is stable, and the Gram determines the first relation. An arbitrary orthogonal summand with its own skew action is invisible. Without positivity a nonzero vector of square zero and zero action can give the moments of the zero vector.

**Direction test.** In rational three-space with its usual pairing take $v=e_1$ and $Jx=u\times x$ for a unit vector $u$. Then $J^2x=u\,g(u,x)-x$ by expansion, so $I+J^2$ projects onto the stationary line. The other projection is $-J^2$, and the two squared lengths add to $g(v,v)$. Axes $(0,0,1)$ and $(3/5,0,4/5)$ give the same characteristic polynomial $z(z^2+1)$ and total length one, yet stationary masses $0$ and $9/25$. Equivalently $m_2$ changes from $-1$ to $-16/25$. A positive form and a characteristic polynomial alone cannot supply these directions.

**A pair of extensions of identical data.** Fix the first row of §3.4, a positive form with orthonormal basis $(1,w)$, all its flags, operator and tests. Retain scalar endomorphisms $U=\mathbb Q\,I$ with ordinary composition trace, perfect since $\operatorname{Tr}(I)=2$. Adjoint closure and strict positivity of $\operatorname{Tr}(x^\dagger x)$ on nonzero scalars hold for the positive form. One can require the target to be $U$, or allow all of $\mathbb Q I+\mathbb Q F$. Both commute with $F$, contain the same realized scalars and give identical tests on them. The missing dimension is respectively zero or one. If the target is fixed to the latter, one must still specify which outputs are realized. With only the flag, form and operator fixed, either the scalar inclusion or the identity onto this larger target is possible. The argument distinguishes variation of the target from variation of the realization.

### Stage B. Supply the interpretation and check the boundary

In §1 the data are the jet part of `ShtukaCondition`. In §2 the bridge is the actual Laurent lattice map. In §3 “low” and “short” are chosen lattice predicates in a finite analogue of the requested `Shtuka0f`. The locally supplied report spells the arithmetic statement `Statement.ShtukaOf` and separately lists `low`, `scale`, `value`, `frobenius`, `short`, `unique` and `algebra` (`refs/smk_cyclotomic/refs/DOOR1_SHTUKA_TOY_ENGINE_REPORT.md:113`). A proof about that full structure would have to verify its actual height, scales and operations. The counterexamples refute a formal implication from the two abstract predicates and uniqueness alone.

For the motives question take $f$ as a proposed realization and the reverse tests as trace against a specified image. Equality of the two kernels, integral perfection and surjectivity onto a specified space of allowed maps are different questions. The finite examples keep the tests fixed while changing what is missing. For the height question a polarized finite space and a chosen skew action give the moment calculation. They provide no map sending points into that space and no identification of a characteristic polynomial with zeros of a global function.

**NO_FORCED_LINK.** The paired extensions are a non-determination certificate in the stated finite language. They leave room for different allowed targets, different marked directions when only speeds are fixed, and arbitrary extra data outside the measured span. To conclude arithmetic fullness one needs a realization, specified comparison targets and an independent surjectivity argument. To deduce a global spectrum one needs local factors, a global object and a theorem comparing the action with it. To compare periods one needs rational structures, all place comparisons and compatibility. No counterexample to a global conjecture is claimed. Likewise there is no prescribed functor from this finite data to a cellular globular model or a proof of a weak equivalence. The name of a challenge supplies none of these arrows.

## 5. Source checks

The following are literal line ranges in the supplied files. The surrounding statements distinguish manuscript claims from the finite arguments above. Upstream provenance for the manuscripts is `openai/math`.

Part I gives the rectangle interpretation and explicitly limits the joint decomposition. Its local-factor warning delimits the passage from a trace to an analytic object.

`refs/curve389/I/paper.tex:2780-2785`

```text
least $s$. For two flags the common upper tails
$|f_s\cap g_t|$ give a positive measure of mass $|A|$ on the score
plane. Indeed each rectangular difference is the rank of a
subquotient, by modularity. Write $\langle f,g\rangle$ and
$d_2(f,g)^2$ for the integrals of $st$ and $(s-t)^2$ against this
measure. Write $\tr f$ for the first moment of the marginal.
```

`refs/curve389/I/paper.tex:2797-2799`

```text
squared distances to each other and to its vertex. Two flags have
a joint law as above. We do not assume that three flags admit a
common decomposition.
```

`refs/curve389/I/paper.tex:574-576`

```text
Identifying these
data with particular classical Euler and gamma factors requires
further local information.
```

Part XI measures surviving digits and normalized loss. The atlas records the finite-length convention used here. The cited atlas is the available secondary source for the place notation.

`refs/curve389/XI/paper.tex:9030-9040`

```text
Now let \(f\) be the reduction modulo \(\varpi^b\)
of a matrix over \(\mathcal O\) whose nonzero elementary divisors
have valuations \(e_i\), in units of \(\varpi\). Then
\begin{equation}\label{metric:image-size}
 \|[f]\|^2=n_{\im f}=\frac1b\sum_i(b-e_i)_+ .
\end{equation}
Each diagonal entry of the Smith form contributes precisely
that many surviving digits before division by \(b\).
For a fixed matrix this tends to its rank over \(E\). For a
varying matrix the loss from its rank over \(E\) is
\(b^{-1}\sum_i\min(e_i,b)\).
```

`refs/definition_convergence/DEFINITION_DEC31_CONVERGENCE_ATLAS.md:38-39`

```text
1. `PlaceLattices.truncatedIndex(n)` $= \sum_{i=1}^d \min(e_i, n) = \operatorname{len}_O \operatorname{Hom}_O(T, O_n)$,
2. `depthStep(n)` $= \Delta_n = \mathrm{truncatedIndex}(n+1) - \mathrm{truncatedIndex}(n) = \#\{i : e_i > n\}$ (universally antitone),
```

Part XVIII includes a calibrated comparison. The direction test in §4 addresses only the projection issue. In particular its zero mass shows why strict positivity for every branch needs more input.

`refs/curve389/XVIII/paper.tex:229-238`

```text
On one marked surface the degree-one classes for these
branches map isometrically onto the respective eigenlines
\(E_j\subset E\) by pullback at zero and the inverse of
the calibrated point map. The branch classes of \(P\in J(\Q)\)
add at \(u=0\) to its positive Kummer class. Their images
\(P_j\) are the orthogonal projections of \(P\), and
\[
                  \sum_{j=1}^r\|P_j\|^2=2\widehat h_{[0]}(P).
\]
For every nontorsion \(P\), each term is strictly positive.
```

`refs/curve389/XVIII/paper.tex:257-265`

```text
In rank three, \(D_1\) rotates a real plane and kills
its normal. The two moving lines are complex conjugates.
Each carries half the squared length of the projection
of the point onto the plane. Rotating the plane while
keeping the same speeds can change all three lengths
without changing any of the zeros in
Figure~\ref{fig:three}. The cohomological realization
includes a choice of directions. We can make that choice
once, with the point lattice already fixed.
```

Part XXV treats continuous lifting in a larger setting. Section 2 proves the finite module calculation and uses no profinite recovery theorem.

`refs/curve389/XXV/paper.tex:418-421`

```text
For finite \(s,r\ge1\), a continuous \(O\)-linear functional
\(B\to O_s\) lifts to \(O_{s+r}\) precisely when it kills
\(B[\varpi^r]\). If the torsion \(T\subset B\) is killed by
\(\varpi^r\), there is an exact sequence of left \(J\)-modules
```

`refs/curve389/XXV/paper.tex:432-435`

```text
Without bounded torsion, the existence of a lift to every finite
order separately can fail to give an integral lift. The obstruction
involves the smallest closed saturated submodule containing the
torsion. At an integral packet point the torsion is bounded.
```

Part XXIX separates matrix measurements, generation, and agreement at all places. The two equal-rank Smith splits of §2 agree on two-site rank price.

`refs/curve389/XXIX/paper.tex:255-259`

```text
The initial choice is a \emph{Euclidean price}. For
a nonzero matrix \(A\) with its two factors placed at
points \(u,v\) it gives \(\|u-v\|\log\operatorname{rank} A\).
All prices agree on matrices. The choice concerns how
to extend this measurement to tensors with more factors.
```

`refs/curve389/XXIX/paper.tex:292-295`

```text
\cite[\S\S6.6, 12.4]{hFontaineValeurs}. Generation
of our entire category by cohomology of pairs and
Tate twists remains a separate question
(Corollary~\ref{ending:origin}).
```

`refs/curve389/XXIX/paper.tex:789-793`

```text
nor the choices of \(\iota_p\) at different prices. What remains open in Theorem~\ref{intro:shared}
is whether every system admits simultaneous
\emph{rational} identifications preserving its
Galois actions and its original period matrices at
all places.
```

The comparator defines a test on components and homotopy groups. Its final challenge has a placeholder. There is no invocation of it in any proof above.

`refs/ComparatorChallenges/GrothendieckElementaryExpansion.lean:456-459`

```text
def Model.WeakEquivalence {C : GlobularTheory.{v}} (hC : C.IsCoherator) {X Y : C.Model}
    (f : X ⟶ Y) : Prop :=
  Function.Bijective (componentsMap f) ∧
    ∀ (x : X.underlying.Cell 0) (n : ℕ), Function.Bijective (homotopyMap f hC x n)
```

`refs/ComparatorChallenges/GrothendieckElementaryExpansion.lean:465-472`

```text
theorem elementary_expansion (C : GlobularTheory.{v}) (hC : C.IsCoherator)
    (X : C.Model) (hX : X.IsCellular) (n : ℕ)
    (a : GlobularTheory.Model.disk C n ⟶ X)
    (Y : C.Model) (i : X ⟶ Y)
    (b : GlobularTheory.Model.disk C (n + 1) ⟶ Y)
    (square : IsPushout a (GlobularTheory.Model.J C n) i b) :
    GlobularTheory.Model.WeakEquivalence hC i := by
  sorry
```
