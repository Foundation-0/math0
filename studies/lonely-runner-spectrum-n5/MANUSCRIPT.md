# Codimension three in the Lonely Runner spectrum below one quarter

## Abstract

We give a computer-assisted classification of connected, coordinate-free subtori of codimension three with maximum loneliness less than $1/4$. After splitting off free coordinates there are two possibilities. One is a circle with four speeds. The other is a plane with coordinates $X,Y,X+Y,X+2Y,4(pX+qY)$. We calculate the second family's values and realize every one on a four-speed circle. Consequently the five-runner derived-set conjecture holds for distances $D\ge 1/4$. More generally the derived set of order $n-4$ has the predicted values in this range. The remainder of the five-runner conjecture is open in this study.

The proof combines a finite search in the first two relations, exact segment bounds on the third relation, and a reduction modulo two in six coordinates. The search tests feasibility at a fixed threshold. The only unbounded case left by the segment bounds has an explicit description by triangles. A separate low-height census gives rational lower and upper certificates on both sides of the proposed equality.

## 1. Conventions, status and results

Write $\mathbb T=\mathbb R/\mathbb Z$, $\|x\|=\min_{a\in\mathbb Z}|x-a|$ and
\[
 G(x)=\min_i\|x_i\|,\qquad L(U)=\max_{x\in U}G(x),\qquad D(U)=1/2-L(U).
\]
All subtori here are closed and connected. A proper or coordinate-free subtorus has no identically zero coordinate. Equivalently it is not covered by the coordinate hyperplanes, since the kernel of a nonzero circle character has measure zero. For a speed vector $v$ with nonzero integer coordinates put $T_v=\{tv:t\in\mathbb T\}$ and $L(v)=L(T_v)$. Coordinate permutations, independent sign changes and common scaling of speeds by a nonzero integer preserve the value. Repetitions are allowed.

We use **dimension indexing** as in Giri–Kravitz [GK, §1.4, lines 136–149]. Thus $\mathcal S_d(n)$ consists of the distances of proper $d$-dimensional subtori in $\mathbb T^n$. In particular $\mathcal S(n)=\mathcal S_1(n)$ and the planes give $\mathcal S_2(n)$. Write $\mathcal V_d(n)=1/2-\mathcal S_d(n)$ and $\mathcal V(n)=\mathcal V_1(n)=\widetilde{\mathcal S}(n)$. We use unshifted dimension subscripts throughout. The Lean diff of `google-deepmind/formal-conjectures` PR #13236, cited with its SHA-256 in `sources/PROVENANCE.md`, uses `Fin n → ℤ`, requires every entry nonzero, takes a supremum over real time, permits repetitions and defines `lonelyRunnerSpectrum` by reflection. Its `derivedSet` is imported from `FormalConjecturesUtil`; the diff's reflection-equivalence lemma `derivedSet_lonelyRunnerSpectrum_iff` matches the standard derived set, but the util definition itself is not included here. Both conjectural and small-case theorem bodies in the diff are placeholders. No Lean verification is claimed.

**Provenance.** N0 denotes a result or method in the cited literature or an elementary background fact. N1 denotes an extension, calculation or auxiliary criterion. N2_provisional denotes a proposed new result relative to the cited survey and primary texts. The novelty assessment is local. No independent priority check or peer review is claimed.

**Background theorem (N0).** By [GK, Theorems 1.3–1.4, §§5–6],
\[
 \mathcal S(n-1)\subseteq\operatorname{acc}\mathcal S(n)
 \subseteq\mathcal S_2(n),\qquad
 \operatorname{acc}\mathcal S_d(n)\subseteq\mathcal S_{d+1}(n).
\]
Accumulation is from above in $D$ and from below in $L$. Sections 1 and 8 of [GK] give the cases $n=2,3$ of their Conjecture 1.5. Yi–Gill–Kim–Bu [YGKB, Theorems 1.7, 1.8 and §12] give the five-speed result for $L<2/9$ and the full four-speed derived-set result. Their Theorems 1.1–1.2 classify four-speed sets and values below $1/4$. We use Theorem 1.2 only to write the final spectrum as a numerical list. The geometric classification and equality with the four-speed spectrum can be checked independently of their large computations.

**Theorem A (N2_provisional, computer-assisted).** Let $n\ge4$ and let $U\subseteq\mathbb T^n$ be a proper subtorus of dimension $n-3$. Then $L(U)<1/4$ if and only if, up to signed permutation, it has one of the following forms.

1. $T_v\times\mathbb T^{n-4}$, with four nonzero speeds and $L(v)<1/4$.
2. For $n\ge5$, $F_{p,q}\times\mathbb T^{n-5}$, with integers $(p,q)\ne(0,0)$ and
   \[
   F_{p,q}=\{(X,Y,X+Y,X+2Y,4(pX+qY)):X,Y\in\mathbb T\}.
   \]

In the second case
\[
 M=\max\{|p+q|,|q-p|,|3p-q|,|p|,|2q-p|,|3p-2q|\},
 \qquad L(U)=\frac{M}{4M+1}=L(1,2,3,4M).
\]
The parameter $M$ ranges over exactly the integers at least two. In particular the least value on the second family is $2/9$. For an explicit list in case 1, [YGKB, Theorem 1.1, N0] gives, after normalization, $\{1,2,3,4k\}$ for $k\ge1$, $\{x,y,x+y,x+2y\}$ for distinct coprime positive $x,y$ with $y\not\equiv x,2x\bmod 4$, and $\{1,3,4,14\}$. Repeated absolute speeds cannot occur there by the three-speed bound proved below.

**Theorem B (N2_provisional, computer-assisted).** For $n\ge5$, the four sets
\[
 \mathcal V(4),\quad \operatorname{acc}^{\,n-4}\mathcal V(n),\quad
 \operatorname{acc}\mathcal V_{n-4}(n),\quad \mathcal V_{n-3}(n)
\]
have the same intersection with $(0,1/4]$. The common intersection is
\[
 \{1/4\}\ \cup\
 \left\{\frac{m}{4m+2}: m\ge2,\ m\ne3,\ m\in\mathbb Z\right\}.
\]
Here the explicit list invokes [YGKB, Theorem 1.2, N0]. In particular
\[
 \operatorname{acc}\mathcal S(5)\cap[1/4,1/2)
 =\mathcal S_2(5)\cap[1/4,1/2)
 =\mathcal S(4)\cap[1/4,1/2).
\]
The full conjecture for $n\ge5$ does not follow. In particular the higher derivative for $n>5$ is different from the first derivative asked for in Conjecture 1.5.

### Why a further argument is needed

**Contact calculation (N0).** In [YGKB, §12, Lemma 12.4, Proposition 12.5 and Lemma 12.6], a basis of the character lattice in codimension two has columns $c_i\in\mathbb Z^2$. With $Z=\sum_i[-c_i,c_i]$, $\omega=\sum_i c_i$, twice the distance is the least $\rho$ such that $\rho Z$ meets $\omega+2\mathbb Z^2$. This follows by centering the coordinate cube. The edge of first contact gives $\rho=k/N$ and a shear $Q$ for which, with $h=(N-k)/2$, one has
\[
 \|hQ/N\|\ge h/N,\qquad \|jQ/N\|<h/N\quad(h<j<N-h).
\]
The strict inequality comes from a parallelogram whose open longitudinal portion lies in the interior of $Z$. Taking $d=\gcd(Q,N)$ gives $kd\le N$ by periodicity. A unit $g\bmod N$ solving $gQ\equiv-d$ produces the triple $(g,N-g,d)$. The bound $kd\le N$ controls the interpolation error between adjacent grid times.

For planes in five coordinates the zonotope is three-dimensional. First contact can be on a two-dimensional face. As [YGKB, §13, final remark “Five runners”] explains, even the strict cyclic test with two auxiliary residues is insufficient. For $(1,2,3)/14$ on the discrete grid the maximum is $3/14$ only at indices $3,11$. Yet $3/14$ is excluded by their Theorem 1.2. The verifier checks all fourteen residues. The distinction between connected subtori and closed subgroups is essential here and already appears in [GK, §8, Proposition 8.1]. We retain both initial integral relations throughout the search.

## 2. Reductions in the tangent space

We write $E$ for the rational tangent space of $U$ and use its primitive lattice $E\cap\mathbb Z^n$. An integral basis written as columns gives a parametrization by $\mathbb T^{\dim U}$ whose coordinate rows generate the full integral dual. This follows by extending a basis of the saturated lattice to a unimodular basis. Equivalently the annihilator $\Lambda=E^\perp\cap\mathbb Z^n$ is saturated, and $U$ consists of the points pairing integrally with $\Lambda$. We use the elementary integer matrix criterion that independent integral columns generate a saturated lattice exactly when the maximal minors have gcd one. Integer row and column operations reduce this to a diagonal matrix, where the gcd is the product of the diagonal entries in absolute value.

**Lemma 2.1 (N0, coalescence).** When $\dim U\ge2$ one can impose equality up to sign of two independent coordinate forms, take the connected kernel and delete one of those coordinates, obtaining a proper subtorus of the same codimension in one fewer coordinate. Its loneliness is at most $L(U)$.

*Proof.* Choose a plane spanned by two rows. In it consider all rays of signed rows contained in the plane. Sum two representatives on consecutive rays. Their angle is strictly less than $\pi$ and the sum is parallel to no row. Its rational kernel loses one dimension and no coordinate vanishes there. Deleting the duplicate is an isomorphism onto its image. This is the argument of [GK, Lemma 3.3] and [YGKB, §11, “Coalescing two coordinates”]. $\square$

**Lemma 2.2 (N0 for the bounds, N1 for the application).** Every proper codimension-two subtorus has $L\ge1/4$. A proper codimension-three subtorus with $L<1/4$ and no free coordinate has no nonzero tangent vector supported on at most two coordinates.

*Proof.* Two closed good sets $\{t:\|at+b\|\ge1/4\}$ with nonzero integer slopes each have measure $1/2$. They meet, since otherwise they cover the circle by disjoint nonempty closed sets (the open complement would have measure zero).

For three speeds divide out the gcd. Three odd speeds work at $1/2$. For two even speeds satisfy them by the preceding argument, then choose between $t$ and $t+1/2$ for the odd speed. With two odd speeds $a,b$ and one even speed $c>0$, time $1/4$ suffices unless $4\mid c$. Write $c=4e$. If $a\nmid e$, the times $(2j+1)/(4a)$ put $a$ at distance $1/4$ and give all multiples of $1/(a/\gcd(a,e))$ on $c$, since $a$ is odd. This odd order is at least three, so one multiple has distance at least $1/4$. The half-shift handles $b$. The same applies with $a,b$ exchanged. If both divide $e$, take $t=1/(4c)+1/2$. The odd speeds are at distance at least $1/2-1/16$ and $c$ is at distance $1/4$. Speeds may always be taken positive. Iterating Lemma 2.1 now proves the codimension-two assertion.

A tangent vector on one coordinate gives an independent free factor. If two coordinates support a vector and neither is free, the space of vectors supported there has dimension exactly one. Choose an integral generator. Projecting those coordinates away gives a proper subtorus of codimension two. Lift a good point and vary along the integral generator. The two closed good sets meet as above. $\square$

Thus we remove free factors until none remain or four coordinates remain. In five coordinates, three parallel rows on a plane give a tangent vector supported on the other two. Two rows agreeing up to sign everywhere also force $L\ge1/4$, by deleting a duplicate and using codimension two.

## 3. The two initial relations for a plane in five coordinates

Suppose henceforth in §§3–5 that $U$ is such a plane with $L(U)<1/4$ and no free coordinate. Write $\Lambda$ for its rank-three annihilator.

**Lemma 3.1 (N0, reduced flags and rounding).** Choose a shortest nonzero vector $a$ of $\Lambda$, then lift a shortest nonzero vector in the projection of $\Lambda$ orthogonal to $a$ to $b$, and repeat for $c$ orthogonalized against $a,b$. Let $m_i$ be the three squared orthogonalized lengths. Then $m_{i+1}\ge3m_i/4$. From any point satisfying the first $j$ equations modulo one we can reach $U$ by a displacement in their common real kernel of squared length at most $\sum_{i>j}1/(4m_i)$.

*Proof.* At each step the shortest projected vector is primitive, hence the successive prefixes extend to bases. The projections are lattices since the projection spaces are rational. In the projection just before step $i$, subtract a nearest integral multiple of the $i$th vector from the next. The resulting nonzero vector has squared length at most $m_{i+1}+m_i/4$ and at least $m_i$. For rounding, move along each orthogonalized vector to make the next pairing integral. The pairing changes at rate $m_i$ per unit coefficient, and the required absolute change is at most $1/2$. The steps are mutually orthogonal and preserve earlier equations. This is [YGKB, §14, Lemmas 14.1–14.2], applied to a rank-three annihilator. $\square$

**Lemma 3.2 (N1, finite bounds).** Put $A=a\cdot a$, $s=\sum_i a_i$ after making $a$ nonnegative and nondecreasing. One has $A\le16$, $s\ge3$. Write $K=a\cdot b$, $B=b\cdot b$. We may take
\[
 0\le2K\le A,\qquad A\le B,\qquad
 3A/4\le m_2=B-K^2/A < H,\qquad B < H+A/4,
\]
where the following table gives $H$.

| Condition | Squared ball radius $R^2$ | $H$ |
|---|---:|---:|
| $s=3,\ A=5$ | $5/256$ | $30$ |
| $s=3,\ A=3$ | $1/96$ | $56$ |
| $s$ even | $1/16$ | $28/3$ |
| odd $s\ge5$ | $(1/4-1/(2s))^2$ | $7/(12R^2)$ |

*Proof.* Rounding from the center of the cube would give a point in $[1/4,3/4]^5$ if
\[
 \frac{1+4/3+16/9}{4A}=\frac{37}{36A}\le\frac1{16}.
\]
Hence $A<148/9$. Primitivity, properness and the duplicate observation exclude $s<3$. Reduce $b$ modulo $a$ and change its sign to arrange the condition on $K$.

Inside $a\cdot x\in\mathbb Z$ take the center $x_i=1/2$ on zero entries, and $1/2-(s\bmod 2)/(2s)$ elsewhere. In the first table row replace the two noncentral entries by $3/8,5/16$ in coefficient order $1,2$. In every case $a\cdot x$ is integral. A displacement of length $R$ in $a^\perp$ changes coordinate $i$ by at most $R\sqrt{1-a_i^2/A}$. Squaring verifies the table's balls lie in the good cube. By Lemma 3.1 the remaining squared displacement is at most $7/(12m_2)$, so it must exceed $R^2$. The first table bound rounds $7/(12R^2)$ upwards. The remaining inequalities follow from shortestness and the formula for $m_2$. $\square$

**Enumeration rule (N1).** For reproducibility, use all sorted primitive $a$ in $\{0,\ldots,4\}^5$ meeting Lemma 3.2. Enumerate $b$ within squared norm $\lfloor H+A/4\rfloor$, pruning by the unused squared norm, then apply the displayed bounds. Require $b_i\ge0$ where $a_i=0$, sort $b$ within equal blocks of $a$, and for $K=0$ retain the lexicographically smaller or equal list of column pairs under negating $b$, restoring signs on the zero block, and sorting. These are symmetries of the choices. Additional ties need no removal.

The minors $a_i b_j-a_j b_i$ must have gcd one by saturation. Deleting any one column must leave rank two, since a rank drop gives a relation on a single coordinate. At most one column can be zero, because two zeros give a coordinate two-plane in the real kernel of $a,b$ and the last equation leaves a nonzero vector there, contrary to Lemma 2.2. These necessary tests leave **3,276 ordered pairs**. Different flags may describe the same subtorus.

## 4. Bounding the last relation by segments

Let $W=\{x:a\cdot x,b\cdot x\in\mathbb Z\}$, a connected three-dimensional subtorus. Let $v_1,v_2,v_3$ be an integral basis of its tangent lattice, with matrix $V$ of these columns. In the parametrization $Vt$, $U$ is the kernel of a primitive character $h\in\mathbb Z^3$, unique up to sign.

**Lemma 4.1 (N1, segment certificate).** Put $C_j=(a_j,b_j)$, $D_{ij}=|\det(C_i,C_j)|$. For $v=v_\ell$ suppose integers $d>0,r,s$ satisfy
\[
 r\equiv\textstyle\sum a_j,\quad s\equiv\textstyle\sum b_j\pmod2,
 \quad d\ge2\max_j |v_j|,
\quad
 2d|a_i s-b_i r|\le\sum_j D_{ij}(d-2|v_j|)\quad(1\le i\le5).
\]
Here $v_j$ inside coordinate expressions denotes the $j$th entry of $v$. Then $|h_\ell|<d$.

*Proof.* In $x=\mathbf1/2+z/4$ coordinates we want the midpoint of a segment with endpoints $x\pm v/(2d)$. It suffices that
\[
 \sum_j z_j C_j=2(r,s),\qquad |z_j|\le1-2|v_j|/d.
\]
Indeed the first condition makes both pairings of $x$ integral and the second keeps the whole segment in the cube. This is membership in a planar sum of symmetric segments. Its supporting lines have normals perpendicular to generators, and the two support inequalities for each such normal are precisely the determinant tests. For completeness, on each sector of normals cut out by the perpendiculars, the support function is linear, so the checks on the two bounding rays imply all checks by nonnegative linear combination. The original columns span the plane, so these sectors are pointed even when a radius vanishes. Separation proves sufficiency. Along the segment the character varies over an interval of length $|h_\ell|/d$. Length at least one forces an integral value and hence a good point of $U$. $\square$

**Finite computation (N1).** The verifier uses Euclidean column operations for the kernel basis, then sorts by length and subtracts a nearest multiple of a shorter vector if this strictly shortens a longer one. The total squared length decreases on each such change. It checks both equations and the gcd of all ten maximal minors. No quality property of the resulting basis is needed.

For each pair $(r,s)$ of the indicated parities in $0\le r\le\sum a_j/2$, $|s|\le\sum |b_j|/2$, put
\[
 w_i=\sum_jD_{ij},\qquad u_i=w_i-2|a_i s-b_i r|.
\]
For every choice with $u_i>0$ whenever $w_i>0$, try
\[
 d=\max\left(2\max_j|v_j|,
       \max_{i:w_i>0}\left\lceil\frac{2\sum_jD_{ij}|v_j|}{u_i}\right\rceil\right).
\]
Use the lexicographically least $(d,r,s)$ for each basis vector, checking Lemma 4.1 again. Finding any such certificate suffices. The optimization over offsets need not be complete. The program fails if a pair without three certificates lies outside the following singleton list, or if this entry is missing.
\[
 a=(0,0,1,1,1),\qquad b=(0,1,-1,0,1).                         \tag{1}
\]

For all other pairs enumerate every primitive $h$ in the open integer box $|h_\ell|<d_\ell$ with first nonzero entry positive. The following is the entire decision procedure for each such character, in order.

1. Try $t\in\{0,1,2,3\}^3$ with $h\cdot t=0\bmod4$ and every coordinate of $Vt$ nonzero modulo 4. Recheck both conditions on a hit. Then $Vt/4$ is a lower certificate at $1/4$.
2. Otherwise compute a basis of $\ker_{\mathbb Z}h$ and the five two-dimensional rows of $U$. For $h=(i,j,k)$ and $g=\gcd(i,j)>0$, put $l=i/g,m=j/g$ and solve $ls+mt=-k$. The columns $(m,-l,0),(s,t,g)$ have cross product $-h$, proving saturation. With $g=0$ use the first two coordinate vectors. A zero row gives an improper torus. Three parallel rows are excluded by Lemma 2.2.
3. Test for four rows, up to sign, of the form $A,B,A+B,A+2B$ with $|\det(A,B)|=1$ and a remaining nonzero row divisible by four. This is exactly the coordinate change needed for case 2 of Theorem A. The signed set is checked explicitly.
4. Otherwise exhibit a rational point $(x/d,y/d)$ with
   \[
   d\le4((\alpha x+\beta y)\bmod d)\le3d
   \]
   for every row $(\alpha,\beta)$. Small grids and intersections of two boundary lines are used to find these points. Failure to produce a point is fatal. Completeness of this last point finder is unnecessary.

| Outcome in order of decision | Characters |
|---|---:|
| Quarter grid | 344,575 |
| Zero row | 15,678 |
| Three parallel rows | 53,494 |
| Graph $F_{p,q}$ | 136 |
| Other rational point | 78,910 |
| **Total** | **492,793** |

These are counts with multiplicity under the specified basis choices. The digest in `FLAG_SHA` binds every ordered pair, its basis and segment certificates, then each character, decision and witness in order. The counts and digest are checked independently of the exceptional-list check. The certificates in this section only need to establish a threshold or structural reduction. No exact optimum is inferred from the failure of a grid test.

## 5. The unbounded family and the four-speed witnesses

**Lemma 5.1 (N0, [YGKB, Lemma 8.3]).** Let $0<d\le1/4$, $\epsilon=1/4-d$. For $(X,Y,X+Y,X+2Y)$ the superlevel set $G\ge d$ is the union of
\[
 c_i+\epsilon Q_i\quad(i=1,3)
 \quad\text{and their negatives modulo one},
\]
where
\[
\begin{array}{ll}
 c_1=(1/4,1/4),&Q_1=\operatorname{conv}\{(-1,-1),(-1,1),(3,-1)\},\\
 c_3=(1/4,1/2),&Q_3=\operatorname{conv}\{(-1,0),(-1,2),(3,-2)\}.
\end{array}
\]
There are no points above $1/4$.

*Proof.* Take $X,Y$ in $[d,1-d]$ and impose $j+d\le X+Y\le j+1-d$, $k+d\le X+2Y\le k+1-d$. For $(j,k)=(0,2),(1,0)$ subtraction gives an impossible bound on $Y$. Reflection pairs the other four cases. For $(0,0)$ the constraints reduce to $X,Y\ge d$, $X+2Y\le1-d$. For $(0,1)$ they reduce to $X\ge d$, $X+Y\le1-d$, $X+2Y\ge1+d$. Intersecting the three bounding lines in each case gives the displayed triangles, nonempty only for $d\le1/4$. The verifier also intersects every triple of boundary planes in $(X,Y,d)$ with $d\ge0$ and checks the resulting bounded polytopes. $\square$

**Lemma 5.2 (N2_provisional, graph calculation).** The exceptional pair (1) gives only the second family of Theorem A when $U$ has no free coordinate and $L(U)<1/4$. The formula for $L(F_{p,q})$ in Theorem A holds.

*Proof.* The parent is
\[
 (f,X+2Y,Y,X,-X-Y).
\]
Write the last equation as $af+bX+cY=0$ on the circle, reusing letters locally. If $a=0$ then $f$ is free. If $|a|\ge2$, fix a maximizing center of Lemma 5.1. The $|a|$ equally spaced choices for $f$ meet $[1/4,3/4]$. Otherwise solve for $f=P X+QY$ with integral coefficients. To miss the good cube at both centers requires $P+Q\equiv P+2Q\equiv0\bmod4$. Thus $P=4p,Q=4q$, with the zero pair excluded by properness.

At the centers the added form is integral. On the four triangles its greatest absolute displacement from the corresponding center value is $4M\epsilon$, by evaluating the linear form on their vertices. In particular $G\ge d$ requires $4M\epsilon\ge d$. At equality take a maximizing vertex direction $w$ and the corresponding center $c$. The rational point $c+w/(4(4M+1))$ attains $d=M/(4M+1)$, since the displacement is then strictly less than half a turn. This gives both the finite upper cover and the attaining point.

If $M\le1$ then $|p|\le1$, $|p+q|\le1$ force $|q|\le2$. Direct substitution leaves only the zero pair. For $j\ge0$ the choices $(0,1+j)$ and $(1,2+j)$ give $M=2+2j$ and $3+2j$, respectively. Checking the constant and linear coefficients of every signed vertex value proves both envelopes. $\square$

**Lemma 5.3 (N0, four-speed attainments).** For $k\ge1$, $L(1,2,3,4k)=k/(4k+1)$. Every odd $m\ge5$ occurs as $m/(4m+2)$ on four speeds.

*Proof.* For the even index $m=2k$, take $t=k/(4k+1)$, so $4kt\equiv-t$. To improve strictly, a level $d>k/(4k+1)\ge1/5$ would be feasible. Reflect to $0\le t\le1/2$. The first two coordinates force $d\le t\le(1-d)/2$. Then $3t<1+d$, so $3t\le1-d$. Thus $d\le1/4$, and $4kt$ lies within $4k(1/4-d)$ of $k$, so $\|4kt\|\le4k(1/4-d)<d$. This is the interval obstruction of [YGKB, §8.1].

For $m=5$, the ledger certifies $(1,7,8,15)$ with value $5/22$, attained at time $7/22$. For $m=2s+7$, $s\ge0$, use $x=4s+3$, $y=8$ and speeds $(x,y,x+y,x+2y)$, the Fan–Sun family in [GK, §1.2] and [YGKB, §8.2]. In Lemma 5.1 the circle has equation $\phi=yX-xY\in\mathbb Z$ by coprimality. At the two centers the fractional parts are $1/4,2/4$. The intervals of $\phi$ on the two direction triangles have endpoints
\[
 [-11-4s,27+4s],\qquad [-14-8s,30+8s].
\]
Thus the earliest contact occurs for $\epsilon=1/(4(15+4s))$ on $c_3+\epsilon(3,-2)$. Indeed multiplying the four center distances in quarter units $(1,3,2,2)$ by $15+4s$ majorizes the four endpoint magnitudes, with equality at the last. Reflection covers the other two triangles. At this vertex $\phi=1-2s$. For integers $u,v$ with $ux+vy=1$, the rational time $uX+vY$ realizes the point. The value is $1/4-\epsilon=m/(4m+2)$. The exclusion of other four-speed values in the numerical list is precisely the external N0 classification, [YGKB, Theorem 1.2]. $\square$

Sections 2–5 prove Theorem A for $n=4,5$. In particular the equality of the spectra below $1/4$ is independent of the exclusion part of the four-speed classification.

## 6. Elimination of higher-dimensional cores

**Lemma 6.1 (N2_provisional).** A proper three-dimensional subtorus of $\mathbb T^6$ with $L<1/4$ has a free coordinate.

*Proof.* Suppose otherwise. Use a primitive parametrization with six rows $r_i\in\mathbb Z^3$. Any four rows span $\mathbb R^3$, since a failure would yield a vector supported on at most two coordinates. Let $a_i$ be their reductions in $\mathbb F_2^3$, which span by primitivity.

For any **independent** pair of original rows at least one of $r_i+r_j,r_i-r_j$ is parallel to no row. Otherwise two distinct other rows would lie in their plane. With this sign coalesce as in Lemma 2.1. The resulting five-coordinate plane has no free coordinate, since lifting such a direction gives support at most two. By Theorem A for five coordinates, its rows modulo two therefore have exactly one zero. Indeed the four ordinary rows of the graph are primitive and the fifth is divisible by four.

Suppose $a_i\ne a_j$. The coalescing equation then has odd content. Dividing by that content gives the primitive defining form of the connected kernel. Completing this form to a unimodular basis proves that restriction of rows modulo two is the quotient by $\langle a_i+a_j\rangle$. After deleting one merged row, the number of zeros is
\[
 \#\{k:a_k\in\{0,a_i+a_j\}\}-\mathbf1_{\{0\in\{a_i,a_j\}\}}.        \tag{2}
\]
Thus (2) must equal one for independent pairs with unequal reductions. Distinct **nonzero** reductions always give real independence, by a nonzero minor modulo two.

If no reduction is zero then each pair of distinct reductions has its sum among the reductions. Adjoining zero therefore gives a subspace. It spans, which requires seven nonzero reductions, impossible with six rows.

If $a_i=0$, at most one other row is parallel to $r_i$, since three parallel rows together with any fourth fail to span. Some nonzero reduction therefore comes from an independent partner. By (2) the zero occurs just once and that partner's reduction also occurs just once. Every nonzero reduction must be unique, because if one occurred twice at least one occurrence would be independent of $r_i$. The five nonzero reductions form a set $B$ in which no sum of two distinct elements belongs to $B$, by (2) applied to those two. For $b\in B$, the sets $B$ and $B+b$ are disjoint, impossible in a group of order eight. $\square$

The verifier checks (2) separately on all 1,218 spanning multisets of six elements of $\mathbb F_2^3$. It permits one exceptional unequal pair involving zero to allow for dependence. At most one proportional pair exists, since two disjoint pairs or three parallel rows contradict the four-row spanning property.


**Completion of Theorem A (N2_provisional).** For $n\ge7$ suppose there is no free coordinate. Coalesce by Lemma 2.1. The new proper subtorus has codimension three in $n-1$ coordinates and still has $L<1/4$. By induction from Lemma 6.1 it has a free coordinate. Lifting that direction, duplicating at most one row, gives support at most two in the original torus, contrary to Lemma 2.2. Each free factor removed preserves codimension and loneliness since the free coordinate can be set to $1/2$. The converse is immediate from Lemma 5.2 and the same free-coordinate observation. $\square$

## 7. From subtori to strict accumulation

**Lemma 7.1 (N0 inclusion, N1 explicit version).** Let $v$ be any positive tuple with $\mu=L(v)$, $B=\max_i v_i$. Take $Q$ the lcm of all $2v_i$, $v_i+v_j$ and nonzero $|v_i-v_j|$. On the partition of $[0,1]$ by multiples of $1/Q$, let $b$ be the least absolute slope of $f(t)=\min_i\|v_it\|$ among cells incident to a maximizing endpoint. For $M=Q(B+j)$, $j\ge0$ an integer,
\[
 L(v,M)=\frac{\mu M}{M+b}.
\]
In particular the corresponding distances decrease strictly to $D(T_v)$.

*Proof.* The breakpoints of each triangular wave and the crossings of different waves are on this grid. Equal speeds may be dropped. Thus $f$ is affine with nonzero integral slope on each open cell, and its endpoint values are multiples of $1/Q$. A cell without a maximizing endpoint contributes at most $\mu-1/Q$. On any other cell at distance $h$ from its maximizing endpoint, the two bounds are $\mu-b'h$ and $Mh$, since $M$ is a multiple of $Q$. Their minimum is at most $\mu M/(M+b')$ with $b'\ge b$. On a cell of slope magnitude $b$, take $h=\mu/(M+b)$ into the cell. This is at most $1/Q$ and $Mh\le1/2$, so the upper bound is attained. The deficit $\mu b/(M+b)$ is less than $1/Q$ since $M\ge QB$, and is strictly decreasing. This gives a finite interval cover for every member of the sequence and a rational maximizing time. The inclusion is [GK, Theorem 1.3, after Kravitz]. $\square$

**Lemma 7.2 (N0, [GK, Theorem 1.4]).** $\operatorname{acc}\mathcal V_d(n)\subseteq\mathcal V_{d+1}(n)$ for $1\le d<n$.

*Proof.* Here is a qualitative proof. Given a convergent sequence of distinct values, choose witnessing tori and pass to a diagonal subsequence so that membership of each integer character in the annihilator stabilizes. The eventually present characters form a saturated lattice of rank at most $n-d$ with no unit vector. Its torus $W$ is proper and contains every sufficiently late torus, since a basis is finite. Equality of dimensions would give eventual equality of tori, impossible. The Haar probabilities converge weakly to that of $W$ because the integral of each character is exactly its annihilator indicator and trigonometric polynomials are uniformly dense. Each relative open neighborhood of a maximizer in $W$ has positive Haar measure, so the limiting value is $L(W)$. In particular convergence of the distinct values is from below in $L$.

Take an integral parametrization of $W$. Splitting the parameter cube by integer and half-integer coordinate levels and comparing the resulting affine functions gives a finite rational polyhedral decomposition. A maximizing vertex is rational. A rational subspace of dimension $d+1$ in the parameter space containing a lift of that vertex yields the required subtorus. Positivity of the maximum makes it proper. $\square$

**Proof of Theorem B.** Apply Lemmas 7.1 and 7.2 repeatedly, using monotonicity of the derived set. This puts $\operatorname{acc}^{n-4}\mathcal V(n)$ between $\mathcal V(4)$ and $\mathcal V_{n-3}(n)$. The intervening $\operatorname{acc}\mathcal V_{n-4}(n)$ also lies between them because adding $n-5$ free factors embeds the values of $\mathcal V(5)$ into $\mathcal V_{n-4}(n)$. Theorem A and Lemma 5.3 identify the outside sets for $L<1/4$. The endpoint $1/4$ belongs to $\mathcal V(4)$ by $(1,2,3,5)$, certified in the ledger. Reflect by $x\mapsto1/2-x$. $\square$

## 8. A sufficient condition beyond the threshold

**Proposition 8.1 (N1, all $n$).** Parametrize a proper plane by integral rows in a primitive basis. At a rational maximizing parameter $t$ of order $N$ sign the active rows so that $r_i t=\mu\bmod1$ on each of them. If two distinct signed rows have difference of content coprime to $N$, then $\mu\in\mathcal V(n-1)$. This holds in particular if the active rows generate $\mathbb Z^2$ and the reduced denominator of $\mu$ has at most two distinct prime divisors.

*Proof.* Write the difference as $g w$ with $w$ primitive. Both $gwt$ and $Nwt$ are integral, so Bézout gives $wt=0\bmod1$. Its connected kernel circle passes through the maximizer and the two signed speeds agree there. All speeds on it are nonzero since $\mu>0$. Deleting one copy preserves the optimum. Identical signed rows everywhere can of course be handled by first deleting a copy and then taking a rational maximizing circle.

Under the generation hypothesis the order $N$ equals the denominator of $\mu$, by expressing the parameter coordinates as integral combinations of active values. For each prime divisor the row reductions cannot all coincide, since then their span over that field has dimension at most one. Any two nonconstant partitions of a set have two elements separated by both. Indeed take a pair separated by the first. If they agree in the second, a third element differing from them in the second must differ from at least one in the first. This yields the desired primitive-content test, with one partition alone sufficient for a prime power. $\square$

This criterion refines the repeated-speed slice observation in [YGKB, §9, remark on slicing]. It is only sufficient. Their §10 gives examples where taking the identity component of a slice loses the maximum. A counterexample in five coordinates would require $1/4<L<1/2$, failure of every applicable sufficient reduction and a genuine accumulation sequence. The upper endpoint is realized by all odd speeds. Equality of a plane value with the limit of a constant sequence would prove nothing about the derived set.

## 9. Independent exact census

**Proposition 9.1 (N1, finite).** For every rank-two matrix with five nonzero rows in $[-3,3]^2\cap\mathbb Z^2$, the plane value occurs on a four-speed circle. The least value in this box is $1/4$. There are 78 distinct values.

*Enumeration.* Include repeated rows. Quotient by individual row signs, permutations and signed swaps of the two parameters. Retain the lexicographically first sorted representative, oriented by positive first nonzero entry. There are 24 possible oriented rows and 25,038 rank-two representatives after these reductions. This enumerates maps, including finite covers, without claiming uniqueness as subtori. The separate circle census includes all 1,745 strictly increasing positive primitive quadruples with largest speed at most 16. They give 68 values. Exactly 24 additional certified quadruples, of largest speed at most 47, complete the matches. This last list carries no minimal-height claim. The plane minimum occurs 729 times in the stated normalization.

**Oracle argument (N0 piecewise linear method, N1 implementation).** In one dimension a maximum occurs at a peak or where opposite slopes meet. For positive speeds this gives $t=j/(a+b)$, allowing $a=b$. In two dimensions consider a maximizing point in a fixed choice of integer bands. If the active rows have rank one, move along their common kernel to the end of the maximizing segment, where an independent row becomes active. A single active row below $1/2$ cannot maximize, and two independent active rows below $1/2$ can be simultaneously improved by solving two linear equations for a direction. Thus below $1/2$ we may use three signed equal coordinates whose two row differences are independent. Indeed if all signed active rows lay on an affine line avoiding zero, a common strictly improving direction would exist. An affine line through zero would violate rank two. At $1/2$, arbitrary signs are allowed, and some triple has independent differences by expanding the signed determinant using any independent pair. With only two distinct rows repeat one. The enumeration solves the two congruences by integer elimination. For matrix rows $(x,y),(z,w)$, $n=|xw-yz|>0$, $g=\gcd(x,z)$, take $ux+vz=g$. A unimodular equation change gives rows $(g,uy+vw),(0,\pm n/g)$. Thus the second parameter is a multiple of $g/n$ and each has $g$ first parameters. The oracles return exact maximum loneliness and attaining times or points. Subtract from $1/2$ for distance.

**Independent certificates (N1).** The file `witnesses.txt` is the output of `search_lonely_runner_spectrum.py`. Lines beginning `L` or `E` give four speeds, $p,q$ and the numerator and denominator of the time. Lines beginning `P` give the five row pairs, $p,q$ and $x,y,d$ for the point $(x/d,y/d)$. The verifier imports no producer code. It regenerates the mandatory keys, checks the ledger end and hash, evaluates each attaining point, and proves an upper bound independently of how candidates were found.

* For a speed $a$ the bad intervals in time scaled by $q$ are $[(jq-p)/a,(jq+p)/a]$ for $0\le j\le a$. Their sorted union must cover $[0,q]$. The ledger uses 67,878 intervals.
* For a plane let $u_i$ be the rows. A strict improvement of $p/q$ at $z\in[0,1]^2$ would give integers $m_i$ with
  \[
    |2u_i z-(2m_i+1)|<1-2p/q.
  \]
  Take all $m_i$ from the sum of negative entries of $u_i$ up to one less than the sum of positive entries. The open inequality excludes the integral endpoints outside this range. For each prefix of this finite product the checker tries integer vectors $\lambda$ on pairs or triples, verifying $\sum_i\lambda_i u_i=0$. A prefix is excluded if
  \[
    q\left|\sum_i\lambda_i(2m_i+1)\right|
       \ge(q-2p)\sum_i|\lambda_i|.
  \]
  This contradicts the strict inequalities by summation. The remaining suffix size is credited exactly once and the total must be the full product. Duplicated rows need only one copy. At $p/q=1/2$ a single coordinate's two inequalities already give the universal bound. There are 797,767 covering pieces counting each such bound as one. No assumption of completeness of the proposed dual multipliers is necessary, since uncovered cells cause failure.

Finally every certified plane value is looked up in the certified circle set. This proves Proposition 9.1. The height cutoff by itself gives no exclusion for larger matrices. The two searches have different purposes. The proof in §§3–5 is independent of the height cutoff, and the census also covers values well above the threshold.

## 10. Verification boundary and reproducibility

The computer-assisted portion consists of the enumerations, arithmetic and certificates described above. The Python checker also verifies the finite triangle polytopes, the affine endpoint envelopes for both infinite families, polynomial identities for the grid sequence, the residue tests, the flag constants and the finite partition argument. In these affine tests a constant and slope suffice because the expressions displayed in the proof are affine in the nonnegative parameter. The program checks necessary algebra for the analytic steps. The proofs of compactness, lattice reduction, separation, connectedness and universal quantifiers remain mathematical arguments. This is not a kernel-checked formalization. The previous literature's four-speed exclusion theorem is an explicitly cited input to the numerical list.

Run from this directory.

```sh
python3 -I -B verify_lonely_runner_spectrum.py --check
python3 -I -B mutate_lonely_runner_spectrum.py --check
python3 -I -B run_r4.py --check
sha256sum -c SHA256SUMS.txt
```

The checker rejects altered coverage counts and altered transcripts. The mutation suite uses in-memory changes of data, check expressions, operands, recorded call counts and selected functions. It rejects a failure at the wrong named predicate. Its score concerns only those declared mutants. The harness checks all four project Python files with the AST linter, compares both programs' output bytes under the three indicated interpreter configurations and verifies the relative-path manifest. Default and `--check` operate read-only. Only `--write` refreshes the seals. The third-party sources are cited in `sources/PROVENANCE.md` rather than redistributed, and their ancillary programs are neither run nor included in the project script inventory.

## References

* **[GK]** Vikram Giri and Noah Kravitz, *The structure of Lonely Runner spectra*, arXiv:2304.01462, Math. Proc. Cambridge Philos. Soc. **180** (2026), 343–361. Analysed from the arXiv source, not redistributed here (SHA-256 in `sources/PROVENANCE.md`); line references 136–184, 449–514 and 530–595. Conjecture 1.5 is `conj:main-equality`.
* **[YGKB]** Hyunjun Yi, Karam Gill, Rayoon Kim and Bryan Bu, *Barely lonely runners: four to seven speeds and short odd relations*, arXiv:2610.40694. Analysed from the arXiv source, not redistributed here (SHA-256 in `sources/PROVENANCE.md`); line references 79–105, 154–167, 488–566, 865–874, 958–989, 991–1121, 1216–1231, 1269–1271 and 1273–1338. The relevant contact proof is in the main text. Their §13 also gives the already known order $n-3$ derivative. The present order $n-4$ result is restricted to $L\le1/4$.
* **Local context.** `sources/PRIOR_ART_SURVEY.md` and `sources/PROVENANCE.md`, which cites the Lean diff of `google-deepmind/formal-conjectures` PR #13236 with its SHA-256. Attribution of the Fan–Sun family follows the two primary texts. No additional literature was retrieved.

