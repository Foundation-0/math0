# Matrix multiplication, exact deformations and the height of a secant

The smallest examples separate three questions. How many simple terms are required over a field? Which changes of a particular decomposition are possible? What height is needed to approach a tensor with fewer terms? The answer to the third question already depends on the norm and the choice of affine chart.

| Tensor | Exact length over every field and over the integers | Further certificate |
|---|---|---|
| $\langle2,2,2\rangle$ | 7 | One binary orbit, 36 unordered decompositions. Two different shortest flip distances |
| $\langle2,2,3\rangle$ | 11 | Extension by one column |
| $\langle2,3,3\rangle$ | 15 | A scheme isolated under pair flips |
| $\langle3,3,3\rangle$ | Between 18 and 23 by the arguments here | 23 is necessary within the specified support boxes, even for Laurent degenerations |
| $W$ in format $2\times2\times2$ | 3 | Border rank 2. Exact minimum squared multiplicative height $3N^2+1$ at error $1/N$ in the chart below |

The interval for the last multiplication problem reports only what is proved here. No global optimality at 23 is inferred. The computer-assisted proofs use finite enumerations and integer row operations in `verify_fmm_oblique_tensor.py`. Each input array is given there or constructed here from matrix units. The arguments with unbounded parameters are proofs on paper.

## Conventions and multiplication schemes

Over a field $K$, a bilinear map $X\times Y\to Z$ corresponds to a tensor in $X^*\otimes Y^*\otimes Z$. Rank is the minimum length of a sum of simple tensors. Over $\mathbb Z$ require all three factors in the specified free lattices. A scheme of length $r$ supplies an upper bound. A step that preserves length need not certify minimality.

Write $M_{nmp}=\sum_{i,j,k}e_{ij}\otimes e_{jk}\otimes e_{ki}$ with ranges $n,m,p$. Equivalently evaluate $\operatorname{tr}(ABC)$. The three arrays are row-major in $ij,jk,ki$, so the last factor records the transpose of the output. Code uses zero-based indices. Displayed matrix units use one-based indices except for binary strings such as $e_{100}$. Cycling the three legs and transposing all matrices while reversing their order generate all permutations of dimensions. These are invertible changes and permutations of tensor legs.

For each stored triple $(a_r,b_r,c_r)$ the test evaluates every entry
$$
\sum_r a_r[u] b_r[v] c_r[w]
= [u\bmod m=\lfloor v/p\rfloor]\,[v\bmod p=\lfloor w/n\rfloor]\,[w\bmod n=\lfloor u/m\rfloor].
$$
This is coefficient comparison in a tensor-product basis. It proves the identities over the integers, hence under base change to every field. The verifier also evaluates separately over $\mathbb Q$ and $\mathbb F_2$. The four checks cover 64, 144, 324 and 729 coordinates per domain.

* `STRASSEN` stores the seven textbook products as three signed strings per product. `extend` embeds the second input into its first two columns, embeds the output accordingly and adds all four scalar products for the third column.
* `RECT` stores the 15 products of [Hopcroft and Kerr](https://doi.org/10.1137/0120004) from [Sedoglavic's catalogue](https://fmm.univ-lille.fr/2x3x3.html). No download is needed.
* `laderman` generates 23 products with a five-orbit prescription given below.

### Lower bounds by commuting operators and substitution

The dimension argument of Shitov and Yang, as developed by [Tsyganov, Parkina, Samsonov and Rakhuba, §§2-3](https://arxiv.org/abs/2609.22054), has a self-contained form here. We need only the weak inequality for three rows.

Consider $d\times2$ times $2\times m$ for $d=2,3$. Suppose $AB=\sum_{i=1}^r\alpha_i(A)\beta_i(B)C_i$ with zero terms discarded. We can work in a rational function extension of the field, since any shorter original identity would persist there. Take indeterminate columns $u,v$ of lengths $d,2$. Each $\alpha_i(uv^t)$ is a nonzero polynomial by independence of the monomials. Choose invertible $L,G$ with first column $u$ and first row $v^t$ respectively. Apply the algorithm to $(LAG,G^{-1}B)$ and multiply its output by $L^{-1}$. Rescale each pair of forms by inverse factors to normalize $\alpha_i(E_{11})=1$.

Let $D:K^r\to K^{d\times m}$ send coordinates to their linear combination of $C_i$ (now $K$ denotes the enlarged field). Products span the output by matrix units. Thus $H=\ker D$ has dimension $h=r-dm$. With $\beta$ the vector of second forms, put
$$
y(b)=\beta\binom{0}{b},\qquad J=\{y(b)\},\qquad Xy(b)=\beta\binom b0
$$
for row vectors $b$. The map $y$ is injective by multiplying with $E_{12}$, so $\dim J=m$ and $X$ is well defined. Let $S,Z$ be the diagonal matrices of values of the first forms on $E_{21},E_{12}$, and for $d=3$ let $T$ use $E_{31}$. Matrix unit multiplication gives
$$
J,\ SJ,\ TJ,\ (X-Z)J\ \subseteq H,\qquad
DZy(b)=DXy(b)=e_1 b,\quad DSXy(b)=e_2 b,\quad DTXy(b)=e_3 b .
$$
Omit all $T$ statements for two rows. Thus the displayed row images separate the arguments.

For two rows map $y\in J$ to $(Sy,(X-Z)y)$ modulo $J$ in $(H/J)^2$. In the kernel, applying $S$ to the second entry gives $SXy-ZSy\in H$ since $S,Z$ commute. As $Sy\in J$, row separation gives $y=0$. Hence $m\le2(h-m)$ and $r\ge7m/2$.

For three rows map $(u,v,c)\in J^3$ to
$$
(Su+Tv,\ (X-Z)u+Tc,\ (X-Z)v-Sc)\pmod J
$$
in $(H/J)^3$. On the kernel, apply $S,T$ to the last two entries and add. Commutativity gives $SXu+TXv-Z(Su+Tv)\in H$. Row separation forces $u=v=0$. The kernel therefore consists exactly of $(0,0,c)$ with $c\in F=\{c\in J:Sc,Tc\in J\}$. Write $f=\dim F$. The rank $3m-f$ is at most $3(h-m)$ and also at most $2(m-f)+2(h-m)$ because the first component kills $F^2$ in its first two inputs. Thus $6m-3h\le f\le2h-3m$, whence $5h\ge9m$ and $r\ge24m/5$.

Rounding at $(d,m)=(2,2),(2,3),(3,3)$ proves the claimed 7, 11 and 15. The integer lower bounds follow by extension to $\mathbb Q$.

For $M_{333}$ restrict the first forms to the three-dimensional space of matrices supported on the last row. They span its dual because $AB=0$ for every $B$ forces $A=0$. Select three whose restrictions are a basis. For arbitrary top two rows solve uniquely and linearly for a last row annihilating those three forms. Project the output onto its top two rows. The remaining terms compute $M_{233}$, giving $r-3\ge15$. This substitution argument concerns exact rank.

## Binary uniqueness and exact evolution

### All optimal binary decompositions of the two-by-two product

We pass to an unordered collection of products, with the three legs of each product still distinguished. The symmetry used here acts by
$$
(A,B,C)\longmapsto(PAQ^{-1},QBR^{-1},RCP^{-1})
$$
on coefficient matrices. Summing over shared indices cancels each inverse with its partner. This works over any commutative ring with invertible matrices.

**Theorem.** Over $\mathbb F_2$ there are exactly 36 unordered length-seven schemes, a single $\mathrm{GL}_2^3$ orbit with stabilizer of order six. Every one is isolated for length-preserving equal-factor flips.

**Exhaustion proof.** Flatten in the third leg. The four slices span a four-space $D$ in the 16-dimensional first-two-leg product. The seven dyads of any optimum must be independent, since eliminating a dependent dyad into the others by changing their third factors would contradict the lower bound. Their span $V$ contains $D$, and $V/D$ has dimension three. Conversely seven independent dyads in the preimage of such a three-space form its basis. Expanding the slices in it uniquely recovers all third factors. None can vanish by the lower bound.

Encode each nonzero length-four binary vector by bits 0 through 3. Encode a dyad at bit $4u+v$. Slice $(k,i)$ has two set bits at $8i+k$ and $8i+k+6$. Clearing the former by the latter pair yields quotient coordinates. Among the $15^2$ dyads there are 171 singleton and 27 double fibers, none over zero. Loop over every triple of distinct occupied residues $x,y,z$, skipping $x+y=z$. Form the sorted set of all seven nonempty subset sums. Every eligible three-space occurs because the leading dyads span it modulo $D$. Keep a set once if its seven fibers contain at least seven dyads. There are 8,334 such sets. Test all their seven-subsets of dyads by binary elimination. Exactly 36 bases survive. `uniqueness` compares the entire set with the bases of the transformed Strassen triples under all $6^3$ choices of $P,Q,R$, checking their full tensors as well. Orbit-stabilizer gives $216/36=6$. Each mode has seven different nonzero vectors, excluding any equal-factor flip. The exhaustion makes no characteristic-zero uniqueness claim.

### Mutation rules, admissions and distances

The state consists of a target array, domain, dimensions and ordered list of nonzero factor triples. Only a verified child can enter the next generation. The search score can use length, number of occupied slots or distance. Scores confer no validity. This is a deterministic mutation and selection kernel in the sense of evolutionary search. It has no dependency on an external search engine.

1. **Flip.** In cyclic order align a common first factor $a$, moving a minus sign into another factor if needed. Replace $(a,b,c),(a,d,e)$ by $(a,b+w d,c),(a,d,e-w c)$ for $w=\pm1$. The cross terms cancel. The inverse uses $-w$. Require both new triples nonzero. This preserves length.
2. **Merge.** When the first two factors agree, replace the last factors by their sum, reducing length by one if nonzero. The kernel rejects zero results. Both rules follow from distributivity and work in each cyclic order.
3. **Perturbation.** A candidate has polynomial factors and a leading order $s$. Multiply by coefficient convolution and require degree $0$ through $s-1$ to vanish and degree $s$ to equal the nonzero target. This is equality to $t^s T$ modulo $t^{s+1}$. Higher coefficients are unconstrained. The result has a distinct certificate type from an exact decomposition at a nonzero parameter.

`evolve` verifies the parent, the local rule and the entire output. `jet` verifies every coefficient array through the specified order. Negative controls include unequal common factors, a premature merge, a one-sided shear, a missing cancelling term, a wrong target, an incorrect order and a leading coefficient killed by reduction modulo two. Tests require the expected rejection reason.

**Integral path.** Start with lexicographic $(i,j,k)$ schoolbook order, using zero-based positions. In each row $(r,s,k,w)$ the common leg is $k$, followed by $k+1,k+2$ cyclically. If the common factors are opposite, negate legs $k,k+1$ of the second product first. After the move normalize leading signs of the first two factors positively, transferring both signs to the third.

```text
2 3 0  1
5 4 0  1
7 6 0  1
7 2 1  1
4 6 2  1
7 6 0  1
1 0 0  1
3 0 2 -1
0 7 1 -1
1 5 1  1
```

Merge positions 0 and 1 starting at leg 2, aligning the next leg by compensating in the last one. `path` checks the unordered normalized result equals `STRASSEN` both integrally and modulo two.

**Binary shortest paths.** Use unordered multisets of triples with fixed coordinates. No free basis changes are allowed. Until the terminal merge, edges are precisely the above flips at length eight. For each ordered pair and common leg, XOR the second leg of the second triple into that of the first, and the third leg of the first into that of the second, in cyclic order. Skip zero factors. `packed` checks the complete 64-bit pair sum before insertion, which suffices because the rest is unchanged. For reverse merge roots, split any one factor $z$ of a terminal term as $x+(x+z)$, with both nonzero and $x<x+z$ as masks. This enumerates all preimages.

Breadth-first expansion from schoolbook through depth five has layer sizes $1,24,240,1384,5136,13080$. From all splits of the fixed Strassen list the sizes are $147,126,216,720,2124,5418$. The two balls meet in 84 states with minimum sum of distances ten. From splits of all 36 endpoints, reverse depth two suffices and the minimum sum is seven. Any path no longer than the sum of the radii must meet both balls at a common vertex by cutting after at most the forward radius. Conversely any meeting gives a path by reversibility. Thus the minima are ten and seven flips respectively, **plus one merge**. A choice of endpoint changes the answer. These distances do not cover other reductions, extra products or an orbit graph with free moves.

## A cyclic 23-product scheme and its support constraints

### Five orbits and a residual correction

Use [Ballard, Ikenmeyer, Landsberg and Ryder, §2.3, equations (7)-(11)](https://arxiv.org/pdf/1801.00843v1#page=6) as the starting point. Let $J$ interchange coordinates 1 and 3 and $D=\operatorname{diag}(1,-1,1)$. Generate orbits on triples by
$$
(A,B,C)\mapsto (B,C,A),\quad (JAJ,JB,CJ),\quad (DB^tD,DA^tD,DC^tD).
$$
These transformations fix the multiplication tensor by cyclic symmetry, the sandwich identity and reversal with transposition. Identify signs within each product when their product is $+1$. With $X^3$ denoting the triple $(X,X,X)$, the seeds in order are

$$
E_{22}^3,\qquad E_{33}^3,\qquad(-E_{11}+E_{12}-E_{21})^3,\qquad
(-E_{12}, B,E_{21}),\qquad(E_{11}+E_{21})^3,
$$
$$
B=\begin{pmatrix}1&-1&0\\1&-1&1\\0&-1&1\end{pmatrix}.
$$

The v1 display (10) has $B_{23}=-1$ and $B_{32}=1$. With the stated generators this gives 12 distinct products in that orbit and fails contraction when substituted as a full orbit. To obtain the matrix above, subtract the other four orbit sums from $M_{333}$ and read the negative of the slice with first coordinate $12$ and third coordinate $21$. The proposed seed accounts for that slice. The decisive check is the whole array after generating the new orbit. The five disjoint orbit sizes are $1,4,4,6,8$. Five products are fixed by the cyclic generator and the remaining 18 form six cycles. This repairs the displayed prescription in these conventions without attributing a new multiplication algorithm to it.

The array has 153 occupied coefficient slots. Each mode has 23 distinct nonempty supports. Consequently over any field with those supports, proportional factors in a mode are impossible. The same isolation holds for any integer solution reducing to these binary factors, even when other even entries occur. Indeed two rationally proportional primitive directions with a nonzero binary reduction of both integer vectors would have identical reduction, by clearing a coprime numerator and denominator. In particular there is no first pair flip or merge. The same distinctness test applies to `RECT` and Strassen. The extension has nine different binary factors per mode, so this argument does not apply to it.

### Exact classification with the 153 slots allowed

Keep the product labels and allow **arbitrary subsets** of the 153 slots, with all remaining entries zero. A box is the product of the three allowed supports of a term. In a cell the contributions are monomials of degree three, one per incident box. The next result is for any nonzero commutative ring $R$ with identity.

**Theorem.** Every solution in these boxes uses a unit at each allowed slot. After dividing entrywise by the displayed signs, its coefficient array is uniquely parametrized by 58 freely chosen units. All other entries on the support are Laurent monomials in them.

**Proof and finite certificate.** The procedure `incidences` numbers the slots in product, leg, coordinate order. It enumerates the full box of each product. There are 23 singleton cells of signed value $+1$, 92 double cells of signs $+,-$ in either order, and four triple cells with sign sum $+1$. The other 610 cells are empty. In a commutative ring a product equal to a unit forces each factor to be a unit. Mark the slots in singleton cells. At each double cell with one fully marked monomial, mark all slots of the other because the two signed products cancel. Iterate until unchanged. The computed closure has size 153. This argument does not assume a field or that initially allowed slots stay nonzero.

Write the entry in slot $j$ as its base sign times $u_j$. Let $m$ denote the incidence vector of the three slots of a monomial. In the abelian group of units, the first two cell types now impose $u^m=1$ and $u^{m_1-m_2}=1$. Use **integer** exponent rows. In order of first encounter of a cell in the box enumeration, eliminate existing leading coordinates in increasing order by subtracting the required integer multiple of their rows. Discard zero rows. The first nonzero coefficient in each new row has absolute value one, so change its sign if necessary and keep the row with pivot $+1$. These reversible relation operations use no root extraction. There are 91 pivots.

For every triple cell all three exponents have exactly the same residual row after this elimination. Thus the signed sum equals one common monomial since the signs sum to one. Impose that monomial equal to one for each triple, obtaining four further unit pivots. Back substitution gives precisely $153-95=58$ free units. As an additional check `supported` reduces all coordinate vectors modulo these rows, substitutes the resulting characters and groups each cell by exponent. It checks the Laurent identity coefficient by coefficient. These steps prove both directions of the parametrization. In particular every integer solution inside the boxes has entries $\pm1$ there. There are $2^{58}$ labeled signings.

The elementary sign changes consist of two independent sign transfers in each product and a sign on each of nine wire coordinates acting by the diagonal sandwich. In binary sign exponents each slot sees its local sign mask $1,2,3$ respectively on the two bits of its product, plus the two incident wire bits. Elimination on this $153\times55$ matrix gives rank 52, so there are $2^{58-52}=64$ classes modulo exactly these sign changes. No quotient by product permutations or all sandwich transformations is intended.

### No Laurent deletion inside the boxes

**Theorem.** Over any field, even allowing factors in $K((t))$ and individual product poles, a sum approximating $M_{333}$ modulo $tK[[t]]$ in the given boxes cannot omit any of the 23 products. Thus the minimum number of occupied boxes is 23 for this constrained degeneration problem, with at most one simple tensor per box. This includes polynomial leading-term tests after division by the prescribed leading power. It imposes no bound of 23 for unrestricted border rank.

**Proof.** A box containing a singleton cannot be absent. The eight remaining boxes have size eight. For each such $B$, the following finite facts are checked by `deletion` using only sets of coordinate triples.

* There is one containing size-27 box $A$ and one other size-eight box $C$ that meets $B$. The latter is also inside $A$. Their common corner $o$ is a triple cell of target value one. Every other vertex of $B$ or $C$ is a double cell with $A$ and has target zero.
* In each of the three directions of $A$ there is a corner coordinate and one alternative each from $B$ and $C$. The three singleton cells in $A$ each use one $B$ alternative and one $C$ alternative in different directions, keeping the third coordinate at the corner. Each alternative occurs once. The singleton cells cover every factor coordinate of $A$.

Assume $B$ absent. All factor entries of $A$ are nonzero since each singleton value is $1+O(t)$. Write $a$ for the valuation of $A_o$, and $b_i,c_i$ for valuations of ratios changing the corner to the $B,C$ alternative in direction $i$. Here $O(t)$ means valuation at least one. By multiplicativity of a simple tensor, for every nonempty subset $S$ of directions,
$$
a+\sum_{i\in S} b_i>0 .
$$
Indeed these vertices of $B$ have only the $A$ contribution remaining. The singletons give $c_j=-a-b_{\pi(j)}$ for a permutation $\pi$, so each $c_j<0$. For a pair $i,j$ we have $a+c_i+c_j=-a-b_{\pi(i)}-b_{\pi(j)}<0$. This also holds for the sum with all three $c$'s.

On the three pair vertices and the far vertex of $C$, therefore, $A_S$ has strictly negative valuation and $C_S=-A_S(1+\eta_S)$ with
$$
v(\eta_S)\ge1-a-\sum_{i\in S}c_i>\max(0,-a).
$$
The four $C_S$ are nonzero. For either simple box restricted to these coordinates the corner equals the product of its three pair values divided by the square of its far value, by cancellation of factor entries. Products and inverses of $1+\eta_S$ retain the indicated precision. Consequently $C_o=-A_o(1+\eta)$ with $v(\eta)>-a$, and $A_o+C_o$ has positive valuation. The required value $1+O(t)$ contradicts this. Missing additional boxes cannot circumvent the proof. In particular it never uses the invalid inference that unit products of Laurent factors force the individual factors to have valuation zero.

### All lifts of the ordered binary point

Let $L$ denote the displayed signed list, with a fixed ordering and leading sign normalization only at the starting point. For lifts we count the raw 621 entries, with no further normalization. Write $R_k=\mathbb Z/2^k\mathbb Z$ for $k\ge1$.

**Theorem.** Exactly $2^{76(k-1)}$ ordered length-23 solutions modulo $2^k$ reduce entrywise to $L\bmod 2$. Each has unique coordinates given by the 58 supported units and three matrices $P,Q,R$ with diagonal entries one and 18 freely chosen even off-diagonal entries in total, acting by the sandwich above. These coordinates are compatible under reduction. This describes every compatible tower of lifts, without asserting that arbitrary towers come from integer or rational points.

**Proof.** First assign the 58 unit coordinates, all odd, by the Laurent construction. Then apply the sandwich. The three determinants are odd, so their inverses exist. The resulting map has the correct reduction and satisfies all contraction equations.

For the differential of contraction, vary one factor entry at a time, holding all others fixed. Its column has a one in precisely those binary cells using this coordinate and two supported entries of the other two factors in the same term. Binary elimination in `jacobian` gives rank 545 on the 621 columns and rank 95 on the 153 supported columns. Thus the full kernel has dimension 76. The supported coordinates already give 58 independent directions because the free entries are recovered by coordinate projection and a sign. For a matrix unit $E_{ij}$ with $i\ne j$, varying one sandwich matrix by $I+\epsilon E_{ij}$ adds $E_{ij}A$ to its outgoing factor and $-CE_{ij}$ to its incoming one at first order. Restrict those 18 columns to the 468 previously zero entries. Their binary rank is 18. Hence the 76 parameter directions form a basis of the full kernel.

At level one both sets are singletons. Given a solution at level $k+1$, its reduction has a unique parameter list at level $k$ by induction. Lift that list arbitrarily and compare the resulting solution with the given one. The difference is $2^k d$, where $d$ is in the binary kernel by subtracting the equations and discarding multiples of $2^{2k}$. A change of parameters by $2^k e$ acts by that same first-order parameter map, since all inverses are units and $(2^k)^2=0$ modulo $2^{k+1}$. There is a unique $e$ matching $d$. Thus the parametrization is bijective and all 76 bits at each step are free. This proof uses more than a tangent dimension count.

### A sharp support cost in this binary orbit

Each list of factor matrices has 51 nonzero entries per mode. For nonzero binary length-three row and column masks $u,v$ let $s(u,v)$ be the number of first-mode matrices $A$ with $uAv=1$. The three modes have the same distribution by cyclic symmetry. A left basis of rows $X$ and right basis of columns $Y$ give cost $\sum_{u\in X,v\in Y}s(u,v)$. Loop over ordered triples of different nonzero masks, retaining precisely triples with nonzero XOR, since these are exactly the bases. There are $7\cdot6\cdot4=168$. The resulting $168^2$ comparisons in `sandwich` have minimum 51 with equality exactly for the $6^2$ pairs of permuted coordinate bases. Each inverse matrix runs over the same group, and the three mode minima are simultaneously attained by exactly $6^3$ triples of permutation matrices.

Thus **153 is the sharp support minimum** for integral lifts of any point of this binary sandwich orbit, allowing also reordering. A nonzero binary entry costs at least one occupied slot in every lift. Equality forces the binary basis changes to be permutations and the extra even entries to vanish. After undoing permutations, the unit classification describes every equality case. For the direct evaluation of each form separately, with sign changes free and no reuse, the exhibited cost is $(51-23)+(51-23)+(51-9)=98$ binary additions or subtractions. This count measures that specific evaluation rule. Common subexpressions and other binary orbits are outside the minimization.

## Small exact gaps and degeneration certificates

Let $e_0,e_1$ be unit vectors, concatenate subscripts for tensor products, and put
$$
W=e_{100}+e_{010}+e_{001},\qquad T_{\lambda,\mu}=W+\lambda e_{110}+\mu e_{111}.
$$
This family is an actual restriction of $M_{222}$. In $\operatorname{tr}(ABC)$ take
$$
A=\begin{pmatrix}x_1&x_0+\lambda x_1\\x_0&\mu x_1\end{pmatrix},\qquad
B=\begin{pmatrix}y_0&0\\y_1&0\end{pmatrix},\qquad
C=\begin{pmatrix}z_0&z_1\\0&0\end{pmatrix}.
$$
Multiplying gives exactly the claimed coefficients. This restriction alone does not lower the number of products for the parent tensor.

**Pencil test.** A tensor with two independent $2\times2$ first-leg slices has rank two exactly when their span has a basis of rank-one matrices. Indeed two summands must have their dyads spanning it, and conversely expansion in such a basis gives two summands. If the determinant polynomial on this plane is nonzero, this means two distinct projective roots over the base field. Every nonzero singular matrix in this plane has rank one. For $T_{\lambda,\mu}$ the slices are $A_0=E_{12}+E_{21}$ and $A_1=E_{11}+\lambda E_{21}+\mu E_{22}$, with
$$
\det(\alpha A_0+\beta A_1)=\mu\beta^2-\lambda\alpha\beta-\alpha^2 .
$$

**Characteristic gap with no flattening loss.** For $\lambda=1,\mu=-2n$, $n\ge1$, the discriminant $1-8n$ is negative. There are no rational roots. Set $P=E_{11}+\lambda E_{21}$ and $Q=E_{11}-\lambda E_{12}$. For $\lambda\ne0$,
$$
A_0=(P-Q)/\lambda,\qquad A_1=P+\mu E_{22}.
$$
These three rank-one matrices give an integer algorithm at $\lambda=1$. Modulo two the last term disappears and the two independent slices give the matching lower bound. Hence the three ranks over $\mathbb F_2,\mathbb Q,\mathbb Z$ are $2,3,3$. Each mode already has an odd two-by-two flattening minor by the three weight-one positions and zero constant position. Explicitly take the columns indexed by $00$ and $01$ on the other legs. So all flattening ranks are two in both fields. This format is minimal for a three-leg gap with unchanged flattening ranks since a one-dimensional leg reduces the problem to matrix rank.

**Border gap.** For $W$ the determinant has only one projective root in any extension, so rank is three by the displayed sum. The support is an antichain in coordinatewise order, the oblique property here. Let $W'$ be the sum of the three weight-two units. The polynomial identities
$$
(e_0+t e_1)^{\otimes3}-e_0^{\otimes3}=tW+t^2W'+t^3 e_{111},
$$
$$
(e_0+t e_1)^{\otimes3}-(e_0-t e_1)^{\otimes3}=2tW+2t^3 e_{111}
$$
give two-term leading coefficients modulo $t^2$, the second requiring $2$ invertible. The first works in characteristic two as well. In particular the rational border rank is at most two. It is at least two because a nonzero two-by-two flattening minor excludes even a limit of simple tensors. Equivalently the leading coefficient of a simple Laurent family has all those minors zero by taking the coefficient of twice its leading order. This also proves the lower bound for polynomial jets with arbitrary leading order. Thus the gap holds for both the leading-term convention and the usual algebraic closure of the rank-at-most-two locus. In a format with a one-dimensional leg all matrix rank bounds are closed by minors, so the example is dimensionally minimal.

## What transfers to the arithmetic tensor curve

The definitions below come directly from the source manuscripts (upstream `openai/math`). They distinguish a price on placed tensors from the projective height of an array. They do not define the price by minimizing a height-weighted length of integral decompositions.

### Stage A. Restricting a diagonal

Let a bilinear map on finite-dimensional rational spaces $X\times Y\to Z$ have tensor $T\in X^*\otimes Y^*\otimes Z$. Its rank is the least $r$ for which $T$ is the image of the diagonal $\sum_{i=1}^r e_i^{\otimes 3}$ under a product of three linear maps. Indeed the three images of each label give a simple term, and conversely the factors of any sum prescribe the maps on a basis. This characterization needs no norm, site distances or integrality. It agrees with the source's common label under placement at three distinct sites.

```tex
Write \(T\in T_1\otimes\cdots\otimes T_n\) over a field \(k\),
with each \(T_i\) a finite-dimensional vector space with a basis.
A \emph{placement} assigns to each factor, or \emph{leg}, \(T_i\)
a site \(x_i\) in a metric space. At each site take the tensor
product of its legs. A \emph{restriction}
applies an arbitrary linear map to each of the resulting spaces. Products
of placed tensors put the legs of both factors at their indicated sites
and group again. For a common finite set of sites \(S\), insert a
one-dimensional leg with entry \(1\) wherever a site is absent.
The \emph{full direct sum} \(T\oplus_S U\) uses the direct sum of the
two spaces at every site in \(S\), with entries zero on mixed blocks.
Thus all sites can read which summand was chosen. Denote the full sum
of \(r\) copies of \(1\) by \(I_r(S)\). In standard bases it is
\[
                  I_r(S)=\sum_{j=1}^r\bigotimes_{x\in S}e_j .
\]
We call this diagonal tensor \(D_S(r)=I_r(S)\) a \emph{common label} with \(r\) values.
```

### Stage B. What the two measurements see

The Guide gives the matrix case and the extension principle.

```tex
When the indices of a nonzero rational matrix \(M\) are at distance \(d\), \(d\log\rank M\) adds under tensor products at fixed sites
and cannot increase under separate linear maps. A \emph{Euclidean tensor price}~\cite{EuclideanPrices}
extends these rules to tensors via Strassen's asymptotic spectrum~\cite{Strassen1988}.
```

```tex
We use the asymptotic spectrum of tensors introduced by
Strassen~\cite{hStrassen}. On \(|S|\ge2\) distinct sites a
\emph{spectral point} \(\phi_S\) is a nonnegative real function on the set of
tensors, taking \(0,1\) to \(0,1\), multiplying on products, adding
on full direct sums and nonincreasing under restriction. A nonzero
tensor \(T\) has \(1\le\phi_S(T)\le\rank T\), by extraction of a
nonzero entry and expansion in elementary tensors. Invertible
changes of basis and multiplication by a nonzero scalar preserve
the value. On two sites, row and column operations reduce any
matrix of rank \(r>0\) to \(I_r(S)\) padded with zeros, so its
value is exactly \(r\).

An \emph{ordinary price} \(H\) is \(0\) on a nonzero tensor at a
single site and \(-\infty\) on the zero tensor. On tensors placed at
\(|S|\ge2\) distinct sites it has the form
\[
                     H(T)=w(S)\log\phi_S(T),\qquad w(S)>0.
\]
Prices respect permutations, grouping and insertion of one-dimensional unit legs.
The \emph{width} \(w\) satisfies \(w(\{x\})=0\) and \(w(\{x,y\})=d(x,y)\).
```

```tex
Our initial sites are the points of \(B=\ell^2(\N,\R)\). A
\emph{Euclidean price} is an ordinary price on \(B\) homogeneous for
positive dilation of all the sites. By \cite[Theorem~5.3]{EZ},
```

For a fixed positive-width placement and $T\ne0$, restricting the common label gives $H(T)\le w(S)\log R_{\mathbb Q}(T)$. Conversely, a product of linear functionals nonzero on $T$ restricts it to a nonzero scalar, so $H(T)\ge0$. These deductions use only the given axioms.

**Exact price for the multiplication tensor.** Put the three factors $ij,jk,ki$ at distinct sites $u,v,z$. Then

$$
H(\langle n,m,p\rangle)=d(u,v)\log m+d(v,z)\log p+d(z,u)\log n.
$$

Indeed for each index take the canonical coevaluation in its underlying space tensored with its dual, putting the two ends at the sites sharing that index. Each coevaluation is an identity matrix tensor in dual bases. Their product, grouped at the three sites, is exactly the displayed index contraction defining matrix multiplication. This is also the basis-free description via the trace of a cyclic composition. Each two-site tensor costs its distance times the logarithm of its dimension by the matrix case. Inserting unit legs preserves prices and multiplying adds them. This proves the formula for every compatible ordinary price.

**Polynomial degeneration bound.** Suppose $P(t)$ is a sum of $r$ simple tensors with polynomial factors over $\mathbb Q$, of total array degree at most $D$, with leading term $t^sT$ at zero. The coefficient of $t^{sk}$ in $P(t)^{\otimes k}$ is $T^{\otimes k}$. Interpolation at $Dk+1$ distinct rational nodes expresses this coefficient as a linear combination of those evaluations, since a polynomial of degree at most $Dk$ vanishing at all nodes is zero. Each evaluation has rank at most $r^k$, by expansion. Hence

$$
\phi_S(T)^k\le R_{\mathbb Q}(T^{\otimes k})\le(Dk+1)r^k.
$$

Taking $k$-th roots gives $\phi_S(T)\le r$. This proof also covers a jet through order $s$ by choosing polynomial representatives for the factors. A degeneration giving fewer products than exact rank thus gives no automatic **strict** saving against the target's spectral price.

### The arithmetic hypothesis

```tex
Following Rodgers~\cite{Rodgers2026} we define \emph{admissibility}
by a test at \(2\). Admissible prices exist and extend to \(F\). Fix sites and an \(F\)-tensor \(T\ne0\).
Suppose that for arbitrarily large \(k\), at each place \(v\) in a finite set \(S\)
an \(F\)-tensor approximates \(T^{\otimes k}\) to relative error \(\le\ee^{-ka_v}\)
and saves at least \(k\delta\) in price, with \(\delta,a_v>0\) fixed.
Then \(\sum_{v\in S}[F_v:\Q_{v|\Q}]a_v/[F:\Q]\le h(T)\)
for the logarithmic projective height (Euclidean at infinity, sup elsewhere)
(\mbox{\jump{../I/paper.pdf}{theorem.2.2}{I, Theorem~2.2}{15}}).
```

```tex
\begin{definition}\label{price:admissible}
For an integer array \(D\) let \(R_aD\) be its array of centered
residues modulo \(2^a\). A rational Euclidean price \(\tau\) is
\emph{admissible} if on each placement of positive width \(w\), with
\(\phi=\exp(\tau/w)\),
\begin{equation}\label{price:dyadic}
 a\ge2,\quad 0<\|R_aD\|_2<2^{a-1}
       \quad\Longrightarrow\quad \phi(R_aD)\le4a\,\phi(D).
\end{equation}
The norm is that of the whole array. Either choice at a tie gives
the same test.
\end{definition}
```

```tex
For a number field \(F\) let \(n_v=[F_v:\Q_{v|_{\Q}}]/[F:\Q]\),
with the absolute value extending that on the base. Write \(\ell_v(T)\)
for the logarithm of the maximum absolute entry at a finite place
and of the Euclidean norm at an infinite place. Put \(\ell_v(0)=-\infty\).
The projective height \(h(T)=\sum_v n_v\ell_v(T)\) of a nonzero
tensor is unchanged by enlarging the field or multiplying by a
nonzero scalar. It is nonnegative by the product formula applied
to any nonzero entry. Write \(T^k\) for the \(k\)-fold product
at the same sites. Both \(H(T)\) and each \(\ell_v(T)\) are
multiplied by \(k\) under this operation.
```

```tex
For an extension of an admissible price the following holds over
every number field \(F\). Fix a placement, a nonzero \(F\)-tensor \(T\),
a finite set \(V\) of places of \(F\) and positive numbers \(\delta,a_v\)
for \(v\in V\). Suppose that for arbitrarily large positive integers
\(k\) there are, simultaneously for all \(v\in V\), \(F\)-tensors
\(D_{v,k}\) of the format of \(T^k\) with
\begin{equation}\label{price:tests}
 H(D_{v,k})\le k(H(T)-\delta),\qquad
 \ell_v(T^k-D_{v,k})\le k(\ell_v(T)-a_v).
\end{equation}
Then
\begin{equation}\label{price:height-sum}
                         \sum_{v\in V} n_v a_v\le h(T).
\end{equation}
```

The last excerpt is a hypothesis and conclusion from the source's prescribed-prices theorem. We do not use that theorem to prove any finite certificate here. Over $\mathbb Q$, fixing the standard integral lattice at finite places and the indicated Euclidean metric at infinity gives a direct formula. For the primitive integral representative $A$ of a rational line, every finite sup norm is one because no prime divides every coordinate. Multiplication by any nonzero rational scalar has product of absolute values one by prime factorization. Thus $e^{2h(A)}=\sum_i A_i^2$, independent of the representative up to sign. In particular the standard multiplication tensor has $e^{2h}=nmp$, from its distinct unit entries. A general change of basis need not preserve these fixed norms. The vectors $(1,0)$ and $(1,N)$ are even integrally equivalent by a shear, yet their squared multiplicative heights are $1$ and $1+N^2$. Tensor both with fixed unit vectors at the other sites for a price-zero example. Conversely scaling a fixed nonzero tensor by $1/N$ alone never raises its projective height.

**NO_FORCED_LINK.** A rational one-parameter specialization does not by itself supply simultaneous relative precision and a fixed positive price saving per copy for arbitrarily high powers at the required places. The source bounds precision using the height of the **target**. Heights of varying approximants, individual terms and lists of coefficients are separate measurements. Reduction of an integral array modulo two also changes the field, whereas a restriction acts over a fixed field. No place-lattice rank formula, spectral measure or consequence about zeros follows from the finite calculations.

## Height amplification in a fixed lattice

Fix the rational array space and the norms of Part I just quoted. Use $H_2(D)=\exp(2h(D))$ for squared multiplicative height, distinct from price $H$. All numerical certificates for heights use $H_2$ and squared Euclidean errors, so no transcendental calculation or rounding enters.

### A rate for every rational direction curve

**Height-Amplification Theorem.** Let a nonzero rational vector function represent a projective curve at $t=0$. Clear denominators and cancel all common polynomial factors over $\mathbb Q$, then clear constant denominators, obtaining $F\in\mathbb Z[t]^s$ with coprime components over $\mathbb Q[t]$. Write $d=\max_i\deg F_i$ and omit identically zero components from degree computations. Then $F(0)\ne0$. For coprime integers $a,b$ with $b>0$ and $|a/b|$ sufficiently small,
$$
c b^{2d}\le H_2(F(a/b))\le C b^{2d}
$$
for fixed positive constants. In particular $h=d\log b+O(1)$. Here $d=0$ exactly for a constant projective direction. When $d>0$, normalize by one component nonzero at zero. If the first nonconstant term of this normalized vector occurs at order $\nu$, then $1\le\nu\le d$. Along $t=1/b$ with Euclidean error $\rho$ from the normalized limit,
$$
h=\frac d\nu \log(1/\rho)+O(1).
$$

**Proof.** Set $G_i(a,b)=b^d F_i(a/b)$. The Euclidean algorithm over $\mathbb Q[t]$ gives an integral polynomial combination of the $F_i$ equal to a nonzero integer $M$ after clearing denominators. Evaluating and multiplying by $b^L$ for $L$ at least $d$ plus the largest multiplier degree shows that $g=\gcd_i G_i(a,b)$ divides $M b^L$. The reversed polynomials $t^d F_i(1/t)$ also have gcd one over $\mathbb Q[t]$. A common nonzero root would give a common reciprocal root, and a degree-$d$ component gives a nonzero value at zero. Repeating the argument on that chart gives $g\mid M' a^{L'}$ for $a\ne0$. Coprimality of $a,b$ yields $g\mid MM'$ prime by prime. At $a=0$ we have $b=1$ and the first bound suffices. Continuity and $F(0)\ne0$ bound $\|F(t)\|_2$ above and away from zero near zero. Thus
$$
H_2(F(a/b))=b^{2d}\|F(a/b)\|_2^2/g^2
$$
gives the result. For normalization by $F_j$, the component changes have numerators $F_i(t)F_j(0)-F_i(0)F_j(t)$ of degree at most $d$, and denominators nonzero at zero. For a varying direction the minimum vanishing order among nonzero numerators gives $\nu$. The Euclidean error is bounded above and below by positive constants times $|t|^\nu$, which proves the rate.

In a rational degeneration to a nonzero target of strictly higher rational rank than the number of generic terms, the sum must have nonconstant projective direction. Otherwise evaluation at any ordinary rational parameter avoiding the finite set of poles and zeros gives an exact short algorithm after rescaling. Therefore the theorem forces unbounded projective height of the **sum** in this setting. The proof does not count the height of an arbitrarily rescaled presentation. A pole of the form $t^{-m}T$ by itself contributes nothing to projective height.

### Exact secant formulas and a sharp minimum

At $t=1/q$, $q\ge1$, the forward and central formulas, divided by $t$ and $2t$ respectively, give rational arrays $D_f,D_c$. Their primitive representatives are $q^2W+qW'+e_{111}$ and $q^2W+e_{111}$ since the last coordinate is one. The disjoint unit supports give

| Array | $H_2$ | Squared error from $W$ |
|---|---|---|
| $D_f$ | $3q^4+3q^2+1$ | $3/q^2+1/q^4$ |
| $D_c$ | $3q^4+1$ | $1/q^4$ |
| $W$ | $3$ | $0$ |

The first moving cube has $H_2=(q^2+1)^3$ by primitivity of $(q,1)$ and multiplication of squared norms. The subtracted fixed cube in the forward formula has height zero in logarithmic units. These distinctions are independent of any chosen allocation of the outer scalars among the three factors.

**Sharp chart theorem.** Let $N\ge2$ be integral. Among rational tensors $D$ with $D_{100}=1$, $R_{\mathbb Q}(D)\le2$ and $\|D-W\|_2\le1/N$, the least $H_2(D)$ is $3N^2+1$. The complete set of minimizers consists of
$$
W\pm e_{110}/N,\quad W\pm e_{101}/N,\quad W\pm e_{011}/N
$$
and, exactly when $N$ is a square, $W+e_{111}/N$.

**Proof.** Write the primitive representative as $mD$ with $m>0$ integral, since its $100$ component is $m$. The integer vector $m(D-W)$ is nonzero by the rank gap, so $1\le\|m(D-W)\|_2\le m/N$. If $m\ge N+1$, the other two weight-one entries of $mD$ are integers at least $m(1-1/N)\ge N-1/N$, hence at least $N$. The squared norm is at least $(N+1)^2+2N^2>3N^2+1$.

At $m=N$ the difference is a single signed unit away from coordinate $100$. A change at a weight-one coordinate leaves three nonzero weights, giving a diagonal rescaling of $W$ of rank three. A change at $000$ leaves the slice determinant $-\alpha^2$, again giving rank three. Every remaining choice has $H_2=3N^2+1$ and is primitive. A weight-two change has rank two by the $P,Q$ formula with $\lambda=\pm1/N$ and $\mu=0$, followed if necessary by a permutation of legs. For the $111$ change the pencil requires two rational roots of $\alpha^2=\pm\beta^2/N$. This happens exactly for the plus sign and $N$ a square. This proves the full list. In particular the central secant attains the optimum at $N=q^2$ for $q\ge2$. The statement fixes the coordinate, norm and ground field. It does not assert an invariant optimum under general changes of basis.

## Provenance and limits of novelty

* **N0, established methods and overlaps.** Strassen's products, the rectangular schemes, the [Laderman family in cyclic coordinates](https://arxiv.org/abs/1801.00843), the elementary tangent degeneration of $W$, pencil arguments and the dimension method cited above are prior mathematics. Compare [Heule, Kauers and Seidl](https://arxiv.org/abs/1905.10192) for a large catalogue of 23-product schemes and [Kauers and Moosbauer, §§3-4](https://arxiv.org/abs/2212.01175) for flip graphs and orbit-based searches. The [public review of the Laderman analysis, round one](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ac-2026-09-14/verification/review-ac01-ac02.md) already reports a fixed-support torus and the $545$ Jacobian rank with dimension $76$. The review is evidence of overlap, not a lemma used here. The direct evaluation count above is not competitive evidence about optimized circuits. See, for example, [a 55-addition construction](https://arxiv.org/abs/2607.28676).
* **N1, reproducible deductions in the stated scope.** The residual sign repair, endpoint-sensitive walks, unit-pivot proof over rings, Laurent deletion test, coordinate description of all lifts at this ordered binary point, orbit support equality cases and sharp chart minimum are presented as explicit certificates and deductions. The independent audit contributed the corner recovery argument for the Laurent case. N1 makes no priority claim. The local manuscripts supply the price and height definitions, and the calculations here use only the displayed finite-dimensional inputs.
* **N2, no claim.** No new unrestricted rank, border-rank or addition record, no claim about all components of the flip graph, no classification of rational Strassen decompositions and no assertion of publication priority. The local lift theorem does not say every binary matrix multiplication scheme lifts. The height minimum does not estimate the spectral price from below.

The reproducibility boundary is the integer data, the stated finite enumerations and the proofs above. The independent verifier implements its own checks. The sieve in `RECURSIVE_WHY_PEEL_FMM_TENSOR.md` records the hypotheses most easily lost when interpreting the numbers.

