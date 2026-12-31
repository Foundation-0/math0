# Witt carry, minimal length and separation

A cancelling list of pure tensors can lift differently over the integers modulo $p^2$ and over the dual numbers. The difference is a tensor class. This paper bounds its first binary occurrence, constructs opposite witnesses for the two global unions, and proves a separation criterion over every prime field. A final section gives a finite seven-label extension of a projector test.

## Relation to preceding work

[Merged #538, All-Prime Witt Carry Obstruction](https://github.com/Foundation-0/math0/blob/e9d68fe8855f989f49c9b3bfa38a4bd2e040a4b6/studies/allprime_witt_carry_obstruction/MANUSCRIPT.md) establishes the fixed-tuple obstruction, the 28-term Fano witness (including its tangent rank and representative), the odd-prime family (including the ternary input used below), vanishing when a factor span has dimension at most two, and vanishing through length seven. Those results give $8\le L_2^*\le28$. This study reuses these inputs. Its additions relative to #538 are the lower bound 13, the dimension-three minimum 28, two-way fixed-length union separation, the prime-field equivalence and the finite seven-label test. The seven-label test does not establish feasibility of the full moment matrix and localizers of [#544](https://github.com/Foundation-0/math0/pull/544).

## Carry and tangent space

Let $U=((x_i,y_i,z_i))_{i=1}^L$ be a tuple in $A\times B\times C$ over $\mathbb F_p$ with $\sum_i x_i\otimes y_i\otimes z_i=0$. Let $X,Y,Z$ be the spans of its factors and $W_X=\langle y_i\otimes z_i\rangle$, with $W_Y,W_Z$ defined cyclically. In the usual order of tensor factors put

$$

J_U=A\otimes W_X+B\otimes W_Y+C\otimes W_Z,\qquad
K_U=\frac{1}{p}\sum_i\widetilde x_i\otimes\widetilde y_i\otimes\widetilde z_i\pmod p.

$$

The tildes are integer lifts. Varying these lifts by multiples of $p$ adds precisely $J_U$, since terms of order two vanish modulo $p^2$. Thus the carry class is $[K_U]$ in the quotient by $J_U$. A trilinear functional annihilates $J_U$ precisely when each of its three partial contractions vanishes at every term.

At fixed length define $\mathcal D_L=\bigcup_U J_U$ and $\mathcal W_L=\bigcup_U(K_U+J_U)$. Both unions range over all cancelling tuples, including terms with zero factors. These are the coefficients of the first-order term over the dual numbers and the divided sums of lifts modulo $p^2$, respectively.

Linear maps of the three factors send a representative to a representative modulo the receiving tangent space. This follows by lifting the maps to integer matrices and expanding the sum. Inclusion and projection therefore allow the carry to be computed in the factor spans.

A zero product can be dropped while preserving nonzero carry, since it contributes zero with a zero lift and can only enlarge the tangent space.

A shortest tuple of nonzero class has no partition into two nonempty cancelling tuples. If both shorter classes were zero their representatives would lie in the two tangent spaces, whose sum is the original tangent space. Every tensor given as a sum of at most $L$ pure tensors belongs to both unions. Set one factor to zero in each term and take its variation, and pad the tuple as needed.

## A binary mode of dimension three

**Theorem.** If $\dim X\le 3$ and the binary class is nonzero, then $\dim X=3$, $\dim Y,\dim Z\ge 7$, and $L\ge 28$.

Embed the first span in three coordinates and discard zero products. Choose a detecting functional $\Lambda$ and write $V=Z^*$. For each nonzero $x\in\mathbb F_2^3$, let $M(x):V\to Y$ be the sum of $y_i z_i^t$ for terms with first factor $x$. Write $D(x)=\sum_j x_jD_j:Y\to V$ for the matrix of $\Lambda$ in that slice. The pairing is the trace of the composite.

Each entry of $M$, as a function on the seven nonzero points, is orthogonal to the three coordinate functions by cancellation. The functions $1,x_1,x_2,x_3$ form an independent family in that four-dimensional kernel. Independence follows by evaluating on basis points and their pair sums. Orthogonality follows from the even counts of points on which one or two specified coordinates are one.

Write $M(x)=M_0+\sum_j x_jM_j$. Singularity at each summand gives $D(x)M(x)=M(x)D(x)=0$ and $\operatorname{tr}(D_jM(x))=0$ for each $j$ and each nonzero $x$. The product identities hold also at zero. Comparing the square-free coefficients on the Boolean cube gives

$$

D_iM_j=D_jM_i,\quad M_iD_j=M_jD_i,\quad
D_iM_i=D_iM_0,\quad M_iD_i=M_0D_i. \tag{1}

$$

### Splitting the arrows

On $Y\oplus V$ take $T_i=(M_0D_i,D_iM_0)$ on the two diagonal blocks. These operators commute with every arrow $M_j,D_j$ as operators on the direct sum. Adjacent positive indices in an alternating word can be exchanged by (1). In particular $D_iM_0D_j=D_iM_iD_j=D_jM_iD_i=D_jM_0D_i$. Also $M_jD_iM_0=M_iD_jM_j=M_jD_jM_i=M_0D_iM_j$. The intertwining for $M_0$ follows by association.

The $T_i$ therefore commute with each other.

Split successively into the stabilized kernel and image of each $T_i$. They are complementary because the ranks stabilize, and the arrows preserve both. On a piece where $T_t$ is invertible, $M_0$ and $D_t$ are isomorphisms. Identify $M_0$ with the identity. Then $M_t=I$, $D_i=D_tM_i=M_iD_t$, and (1) gives commuting idempotents $M_i$.

Their joint eigenspaces are indexed by $\ell\in\mathbb F_2^3$, with $\ell\ne 0$ since $M_t=I$ there. On the block indexed by $\ell$, possibly of size zero, the two arrows are

$$

M(x)=(1+\ell\cdot x)I,\qquad D(x)=(\ell\cdot x)D_\ell.

$$

On the piece where all $T_i$ are nilpotent, the loops $M_iD_j$ on $Y$ and $D_jM_i$ on $V$ commute on their respective spaces by (1). The loops with $M_0$ are components of the central $T_j$. For positive indices, the square of each mixed loop is the product of its two diagonal loops by the same exchanges. Hence all loops are nilpotent.

A long even path is a product from a finite commuting family of nilpotent loops, so all sufficiently long paths vanish. Filter the two spaces by the sums of images of paths of length at least $k$. Each arrow sends level $k$ into level $k+1$. A homogeneous basis adapted to the filtration, with deeper levels first, makes all arrows strictly upper triangular on $Y\oplus V$.

### Dividing the trace

For a fixed $x$, replace the original sum defining $M(x)$ by a rank factorization inside its column and row spaces. Both pairs of factor spaces are contained in the respective kernels of $D(x)$ and $D(x)^t$. To compare the divided trace, choose lifts of bases of the two kernels and lift both factorizations into their free spans.

Keep the integer lift of $x$ fixed. Changing either lifted kernel factor by an even vector preserves the divided pairing modulo two, since contraction against the other factor vanishes modulo two.

The lifted kernel bases extend to ambient bases over $\mathbb Z/4$, since lifting a binary basis gives a matrix with odd determinant. The two sums agree modulo two, so modulo four their difference is twice an element of the lifted kernel tensor product. After division this difference pairs to zero modulo two. Changing the integer lift of the full functional also has zero total effect by cancellation.

On the triangular piece, scan columns in increasing order and retain each independent column. The retained column first occurring at position $s$ has output in earlier coordinates. Its coefficient row in the factorization is supported at positions at least $s$. These zeros can be preserved in the integer lift.

The lifted $M(x)$ and the lifted $D_j$ are strictly upper triangular on the combined space, so their trace product vanishes over the integers.

On a block $\ell$ lift the incident identity as an identity and use $\ell_j\widetilde D_\ell$ as the lift of $D_j$. With $t_\ell=\operatorname{tr}D_\ell$ modulo two, the undivided and divided equations are

$$

\sum_{\ell\perp x}t_\ell\ell=0,\qquad
\langle\Lambda,K_U\rangle
=\sum_{x\ne0}\sum_{\ell\perp x}t_\ell
 \frac{\operatorname{dot}_{\mathbb Z}(x,\ell)}{2}\pmod2 .

$$

Both sums over $\ell$ use nonzero points. An incident line contains three points whose only nonempty dependence is their sum. The first equation makes the three traces equal on every line. Any two distinct nonzero points determine a line, so all seven traces agree. Detection forces them all to be one. The integer half-dot sum is nine.

Each incident pair with two common ones contributes one, and there are three choices of two positions and three assignments of the remaining two bits with at least one zero.

All seven blocks have positive size. This gives both dimension bounds, and every $M(x)$ has rank at least three from the three incident identities. In particular all seven first factors occur, which forces $\dim X=3$.

If a group had exactly three terms, its matrix would have rank three. All three incident blocks would have size one and the triangular part of $M(x)$ would vanish. The three summands would then give paired dual bases on those blocks, since three summands of rank three must span exactly the row and column spaces of their sum.

For any such paired $y,z$, contraction in the first mode gives $\sum_{\ell\perp x}y_\ell z_\ell\ell=0$. The three products are equal by line dependence, and their sum is one by duality. Each product is consequently one. Each $y$ would be the all-ones column, contrary to independence. Thus each group needs at least four terms.

### Equality and the Fano tuple

Encode a binary vector by its bits, with bit zero the first coordinate. For $x=1,\ldots,7$, take the line of indices $j\ne0$ with $x\cdot j=0$. Let $m$ be the sum of the seven-space units $e_j$ on the line. Output $(x,m,m)$, then $(x,e_j,m+e_j)$ for the three $j$ in increasing order. This gives 28 terms.

Each group leaves the diagonal on its line, and each diagonal position has first factors summing to zero. The form $\Lambda(x,y,z)=\sum_j(j\cdot x)y_jz_j$ is singular by incidence, the line sum, and the disjoint supports of the two last factors of each filler term. The bit lift pairs to the half-dot sum, which is odd.

This attains the bound in $3\times7\times7$ and, by inclusion, for any larger second and third modes.

The finite checks also enumerate the affine patterns, trace masks and 168 ordered dual bases for a line. The Fano core has tangent rank 146 in dimension 147 and bit-lift carry weight 90. Both global unions fill this core shape at length 28, because every tensor of the shape expands into at most 21 pure terms using the first two coordinate bases.

## The binary length floor

**Connected-span inequality.** For a shortest nonzero class over any prime field, write $a,b,c$ for the factor dimensions and $r=\dim W_X$. Then $b+c-1\le r\le L-a$. The $a$ independent rows of the first-factor matrix are relations on the opposite products, proving the upper bound.

The lower bound is the two-factor case of the splitting theorem proved by Benjamin Lovitz and Fedor Petrov. The proof below uses the rank inequality for a composition. [A generalization of Kruskal’s theorem on tensor decomposition, Theorem 4](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/generalization-of-kruskals-theorem-on-tensor-decomposition/515357D904DD4AD1042F37BBCBC95B35).

Choose a basis of $r$ opposite products. Each product in the tuple has a support in that basis, the positions of its nonzero coefficients. The supports connect all basis positions. Otherwise their connected components give direct summands of $W_X$, and projection to these summands splits the tuple into shorter cancellations.

Start with singleton components. Maintain that the sum of the dimensions of the left and right basis-factor spans of a component with $s$ positions is at most $s+1$. Suppose a support joins $k$ components. In each touched component the corresponding partial matrix has rank $q_i\ge1$, by independence of the basis products.

Factor each partial matrix minimally and concatenate the left and right factors. If the dimension losses in adding the component spans are $u,v$, the two concatenations have ranks at least $\sum q_i-u$ and $\sum q_i-v$. The kernels of addition on the subspaces used by the factorizations lie within the kernels on the full component spans.

The rank of the product is therefore at least $\sum q_i-u-v$, by the rank inequality for a composition through $\sum q_i$ coordinates. The product is the rank-one matrix associated with the support, so $u+v\ge k-1$. This preserves the component bound under merging. Finally every pure product in the basis span has both factors in the corresponding basis-factor spans, which gives $b+c\le r+1$.

Excluding modes below dimension three already gives the floor eight from connectedness. For $L\le12$, the thin-mode theorem forces all three dimensions to be at least four. Connectedness gives $a+b+c\le L+1$. The two smallest dimensions must both be four, since the next possible sorted shape is $(4,5,5)$ with sum 14. Use the two four-dimensional modes for $Y,Z$, giving $7\le r\le8$.

### What the finite step tests

Let $W$ be a connected rank-one generated space in $\mathbb F_2^{4\times4}$, with pure basis $P_i=y_i z_i^t$. It suffices to lift all its pure products simultaneously into the span modulo four of lifted basis products. In those coordinates the columns belonging to basis products are units.

Thus every binary relation on the products lifts to a relation modulo four by correcting its basis coefficients. Apply this to every row of the first-factor matrix.

Pure binary factors of a nonzero product are unique, so repeated products can use the same lifts. For a nontrivial support $S$ whose binary sum $P$ is pure, define

$$

k_S=\frac{\sum_{i\in S}\widetilde P_i-\widetilde P}{2}\pmod2,\qquad
T(yz^t)=y\otimes Z+Y\otimes z.

$$

With bit lifts, the simultaneous system in common basis changes $d_i\in T(P_i)$ is

$$

k_S+\sum_{i\in S}d_i\in W+T(P)\quad\text{for every such }S.

$$

The $W$ term accounts for changing the coefficients of $P$ in the basis modulo four, and $T(P)$ accounts for changing its two factors. First-order expansion proves both directions. A solution supplies a zero lift of the original cancellation and hence a zero class.

### Why the search is exhaustive

Connectivity in this search uses the supports of all pure matrices of $W$. It is invariant under replacing one pure basis by another. If a pure basis exhibits a partition into direct summands with every pure matrix in one summand, every other pure basis separates along the same summands. Such a partition is impossible for the connected family of a shortest tuple.

Among all pure bases and all left coordinate changes minimize the sorted left list lexicographically. Its first four successive independent factors are $1,2,4,8$. Otherwise a change fixing the preceding span pointwise can send the next new vector to the least number outside that span, fixing every smaller list entry.

Put one copy of these four units first and sort the extra multiset. The search retains the least list under permutations of coordinate units and exchanges of a unit $e$ with an extra vector $x$ having that bit set. In the latter operation, apply $v\mapsto v+v_e(x+e)$ and put the transformed old unit among the extras.

These operations preserve reachable normalized presentations, so retaining their minima cannot remove the global minimum.

If a nontrivial basis sum is pure, its left factor must be at least the largest left factor on the support. Replacing a maximizing term by a pure sum with smaller left factor would decrease the sorted list, and the replacement is a basis because its coefficient on that term is one.

Fix the minimizing left list and minimize the right list in position order. One may change right coordinates, reorder tied left positions, and replace basis terms while keeping the left list. The first new independent right vectors must again be the four units. Every preceding-span choice that is nonzero is allowed.

In tied positions $i<j$, the right entries $u,v$ satisfy $u<v<u+v$ in integer order, by swaps and binary replacements.

Both programs discard dependent bases and test connectivity by the supports of the nonzero rank-one sums. The first recognizes such sums by equality of the nonzero rows. The second evaluates the two-by-two minors on batches of right lists, then tests connectivity in the graph joining pairs of positions in each support.

For lifting, the first works in the quotients by $W+T(P)$ and uses the second bit of a bitwise sum for the carry. The second counts the terms occupying each coordinate and tests against the annihilator of $W+T(P)$. It solves for common changes and substitutes a solution. Both retain the entire system when fixed lifts fail, including constraints whose constant term is zero.

| Pair rank | Left lists | Right lists | Connected pairs | Fixed lifts | Common changes |
|---|---:|---:|---:|---:|---:|
| 7 | 27 | 7,870 | 1,090 | 1,073 | 17 |
| 8 | 63 | 122,861 | 37,723 | 35,752 | 1,971 |

Each surviving pair counts once in the table, so an isomorphism class can appear more than once. All 38,813 systems are consistent. This completes the binary lower bound $13\le L_2^*$. The Fano tuple gives $L_2^*\le28$. Lengths 13 through 27 remain open, with all factor spans at least four in that range. The finite census uses characteristic two.

## Global separation over a prime field

**Theorem.** For any prime $p$ and positive length $L$, the following are equivalent.

1. Some shape has a nonzero carry class at length $L$.
2. A tensor in the cube of side $L$ belongs to $\mathcal W_L\setminus\mathcal D_L$.
3. The unions differ in some shape.

The last condition implies the first because zero classes would give equal fibres tuple by tuple. The middle condition implies the last. The construction below gives the remaining implication.

### Saturating the factor spans

Delete all zero products. Restore the length one term at a time by replacing $(x,y,z)$ with $(x+e,y,z),(-e,y,z)$ for a fresh first direction $e$. Under projection the extra term contributes only first-mode variations already present at the old term. The projected tangent is the old tangent, so the new carry remains nonzero.

For any one mode, extend the rows of its factor matrix to a basis of the kernel of the matrix of opposite columns. Use the new rows as new coordinates. Cancellation persists, and projection to the previous tuple preserves detection. Each strict step increases a dimension bounded by $L$. At termination the dimensions satisfy the following identities.

$$

a+\dim W_X=b+\dim W_Y=c+\dim W_Z=L. \tag{2}

$$

A filled mode stays filled when another mode is enlarged, since projection shows that its opposite rank cannot decrease, and its dimension is fixed until that mode is addressed again.

### Identifying pair spaces from slices

Extend $X,Y,Z$ with complements $X',Y',Z'$ to dimension $L$ in each mode. Match a basis of each complement with a basis of the opposite pair space, possible by (2). Form $H$ by summing the three collections of matched pure-in-one-mode terms, for example $\sum_j e'_j\otimes w_j$ with $w_j$ a basis of $W_X$. It lies in $J_U$. For a core tensor $Q$, set $E(Q)=H+Q$.

The first slice map sends $(X')^*$ bijectively to $W_X$. A functional nonzero on $X$ gives nonzero blocks in both $Y'\otimes Z$ and $Y\otimes Z'$. Each of $W_Y,W_Z$ has full support in $X$ because every original factor occurs in a nonzero pure product in both pair spaces. The block $Y'\otimes Z'$ is zero.

The two nonzero blocks and the zero corner give a nonzero two-by-two minor, using one entry from each nonzero block. Thus the first flattening has rank $L$, and all its pure slices lie in $W_X$. The other slice maps give the same conclusions with the modes exchanged.

Suppose a length-$L$ tuple $V$ represents $E(Q)$ in either union. Its carry can be lifted inside its own core. The first slice space lies in the sum of $W_{X,V}$ and at most $a_V$ other directions because the remaining terms of a representative are supported on $X_V$ in that mode. Hence

$$

L\le\dim W_{X,V}+a_V\le L.

$$

The upper bound uses cancellation. Equality forces $W_{X,V}$ into the slice space, so all its pure generators belong to $W_X$. The same holds for the other spaces.

A term with two zero factors contributes neither carry nor tangent. Deleting it would contradict the flattening bound at length $L-1$. Consequently each nonzero factor occurs in a nonzero pair and lies in the corresponding core span of $U$. Now (2) and equality of the candidate rank sums force equality of all six spaces.

Let $J^0$ be the tangent in the core. Projection to the core gives $J^0=J_U\cap(X\otimes Y\otimes Z)$. Thus $E(Q)\in\mathcal D_L$ if and only if $Q\in J^0$. Also $E(Q)\in\mathcal W_L$ if and only if $[Q]=[K_V]$ for some cancelling length-$L$ tuple in the same core with the same three pair spaces. Sufficiency follows by adding $H$ in the shared tangent. Take $Q=K_U$ to obtain the required Witt-only tensor.

The proof works over every prime field. The programs replay it at $p=3$, including the length-restoring split, saturation, flattening ranks and explicit reconstruction with integer lifts. This is a finite exercise of the construction. The universal implication follows from the argument above.

### A ternary input for the replay

For $p=3$, take the normals $v_i=(1,0,-i)$, $d_i=(1,-1,-i)$ for $0\le i<p$ and $h_t=(0,1,-t)$ for $t=0,1$. Indices of $v_i,d_i$ are cyclic. The following table gives a first factor $x$ and the signed coefficients $a$ on its incident normals.

| $x$ | Coefficients |
|---|---|
| $(i,0,1)$ | $v_i-d_i-h_0$ |
| $(i,1,1)$ | $-v_i+d_{i-1}+h_1$ |
| $(0,1,0)$ | $\sum_i v_i$ |
| $(1,1,0)$ | $-\sum_i d_i$ |

For each row let $y$ indicate the support of $a$. Use $(x,y,a)$ and $(x,e_j,-a+a_je_j)$ on the support. These leave the diagonal with entries $a_j$. The column sums of $a_jx$ vanish modulo $p$, and the row sums of the signed normals vanish. This uses cyclic indexing and $\sum_{i=0}^{p-1}i=0\pmod p$.

Consequently the diagonal form $\sum_j(\ell_j\cdot x)y_jz_j$ kills every partial contraction. The lifted integer pairing vanishes on the fillers, whose last two supports are disjoint. In the main terms only the wrap at $d_{p-1}$ against $(0,1,1)$ contributes a nonzero integer dot product, namely $-p$ with coefficient one. After division the pairing is $-1\pmod p$.

There are 32 terms before the split and 33 after it.

### Binary witnesses in both set differences

Start with the Fano tuple in its displayed order. Extend the seven $Y$-rows inside the kernel of the $XZ$ columns. For deterministic coordinates, scan columns from first to last and reduce by the stored highest-entry pivots while tracking the input subsets. When the reduction is zero, append the resulting relation to the $Y$-rows if it is independent of those retained.

This gives shape $3\times14\times7$.

The pair ranks in order are $25,14,21$, so the tuple is saturated. Its core tangent rank is 293 in dimension 294, and the bit-lift carry has weight 145. The dual form ignores the added coordinates. For each pair space use the nonzero residual pivots in insertion order as its basis. Match them in order with the remaining coordinate units of the corresponding 28-space to construct $H$.

This prescription, or the sorted lists of occupied flat coordinates in the certificate, specifies both tensors. For zero-based coordinates the flat index is $(28i+j)28+k$. The two verifiers compute the supports and check the slice ranks, empty corners, cross-block injections and the explicit lift for $E(K_U)$.

To exclude $H$ from the Witt union, consider a competing tuple with the same pair spaces. The $X$-row space is the whole relation space of its $YZ$ columns by (2), and the same holds cyclically. The $X$-row space has minimum nonzero weight at least six. Contract $W_Y\subset X\otimes Z$ by any nonzero $X$-functional.

Its image in $Z$ is spanned by factors at the nonzero positions of the corresponding row word, and its dimension is at least six by the finite contraction test.

The $Z$-row space likewise has minimum weight at least two by contraction of $W_Y$ into $X$. These bounds rule out zero or repeated $YZ$ columns and zero $XY$ columns. All factors of the competing tuple are therefore nonzero.

For each nonzero $z$, intersect $W_X$ with $Y\otimes z$ by binary elimination. Over all $z$ these intersections give 29 nonzero pure products. Test each possible nonzero $x$ against $W_Y,W_Z$. The surviving triples are precisely the 28 displayed extended Fano terms. Distinct $YZ$ columns force all 28 to occur, up to permutation.

The attainable classes in the core fibre test therefore form a singleton with nonzero pairing. It excludes $Q=0$, proving that $H$, of weight 396, is degree-one-only. The weight-541 tensor $E(K_U)$ is Witt-only by the same fibre test.

## Seven labels and the projector test

The ordinary and marked laws through six labels admit positive, consistent seven-label extensions. The extensions satisfy a conditional cubic on five anchors and positive semidefiniteness of every four-anchor projector block with arbitrary coefficients on labels and attachment types. We use “Outcome II” for the persistence of the cubic trace obstruction in this finite test.

### The law and the cubic

Work with a formal symmetric $75\times75$ array $S$ with diagonal zero and off-diagonal signs. For an edge graph $G$ write $\chi_G$ for the product of its signs, with powers reduced by parity. Give moment zero to graphs with an odd vertex degree. For even degrees the ordinary input moments on at most six active vertices use the following degree string and triangle count.

The empty graph has moment one. Unlisted entries on at most six vertices are zero.

| Degrees | Triangles | Moment |
|---|---:|---:|
| 222 | 1 | 273/5402 |
| 2222 | 0 | -1061/97236 |
| 22222 | 0 | -5873/3068336 |
| 22224 | 2 | 80701/27615024 |
| 222222 | 0 | 41189/241631460 |
| 222222 | 2 | 817891/322175280 |
| 22244 | 3 | -19/10000 |
| 222224 | 1 | -100019053/201359550000 |
| 222244 | 0 | 11/25000 |
| 222244 | 2 | -11222387/604078650000 |
| 222444 | 4 | 27/100000 |
| 224444 | 6 | -1/8000 |

For the marked law add $10^{-6}$ to the moment of each 4-regular graph on precisely the six distinguished vertices. Its complement on those vertices is a perfect matching, so its triangle count is eight. Marking is tied to the active vertices even when a graph is viewed on a larger set. On seven active vertices use the same degree and triangle key for both laws.

Set $f(S)=S^3-14S^2-38S+763I$. For each of the 64 even graphs on five anchors and each anchor $j$, impose

$$

E[\chi_G\,s_{0j} f(S)_{0j}]=0 .

$$

Here the multiplier $s_{00}$ alone means one. Switching by vertex signs leaves these products invariant. Fix the signs incident to vertex zero to be positive. The 64 characters are then all monomials in the six remaining signs, spanning every function of the anchor event. Their equations give the conditional identities, and permutation of anchor roles gives every matrix entry.

Expand each matrix power as paths, toggling path edges and the multiplier in the graph. A loop gives zero. A fresh label can be chosen 70 ways or, for two distinct fresh labels, $70\cdot69$ ways. Any fresh vertex in a path has degree at most two after toggling, so it cannot create a marked correction.

Only the cubic path with two fresh labels can have seven active vertices. Its one key, when present, gets the coefficient $70\cdot69$. The equation fixes that coefficient's moment from the lower moments. The finite calculation checks consistency of repeated prescriptions and of the equations with no new key.

The independent calculation solves the whole rational system and substitutes its solution into every equation.

This determines 15 new moments, specified by the equations above and recorded in the certificate. Assign the complete seven-vertex graph moment $-1/1000$ and every other new key zero. The complete graph is beyond the cubic and projector equations because a seventh vertex in those equations enters through a path with degree at most two.

### Masses and consistency

After switching vertex zero positive, the edge subset on the other vertices determines a unique even completion. On $h$ labels this gives the $2^{(h-1)(h-2)/2}$ characters on the remaining signs. A switched sign assignment has mass equal to the sum of their moment values times their signs, divided by the number of characters.

Both programs clear denominators. The primary verifier uses a Walsh-Hadamard transform. The independent checker sums the characters directly at one sign assignment per orbit under permutations fixing vertex zero and, for the marked law, preserving the marked six. Every assignment in an orbit has the same mass because these permutations preserve the moment coefficients.

The ordinary and marked minima at seven labels are $16165909/867185393664000$ and $1656287497/86718539366400000$, respectively. Both tables sum to one. Uniform independent vertex switching restores the unswitched laws.

A deletion preserves the coefficients of characters supported on the remaining vertices, including the marking rule for their active support, which proves marginal consistency. The programs also check the last-label sums directly.

### Projector blocks

Fix a switched four-anchor pattern. The eight possible attachment types of an outside label are its signs to the anchors, with first sign positive. For a fixed switched pattern $D$ on $h$ labels let $w(D)$ be its mass. Write $D+u$ for adjoining an attachment vector $u$, with its first sign positive. The unnormalized conditional entries of $I,S,S^2$ are

$$

\left(w(D)\delta_{ij},\ w(D)D_{ij},\
w(D)(D^2)_{ij}+(75-h)\sum_u w(D+u)u_i u_j\right).

$$

The outside intermediate label in $S^2$ has degree at most two, so the last term uses the same multiplicity under marking. Two attached labels can require a seventh label in this entry.

Write $J$ for the anchor-anchor block, $K$ for the anchor-to-type block, $U$ for the same-label block diagonal in type, and $V$ for the different-label block summed over the two mutual signs. When all anchors are marked there is one distinguished outside pair. Its different-label block $C$ can differ from $V$.

With fewer than four marked anchors, even the two attached labels and the anchors cannot carry the marked support. An intermediate label of degree two cannot supply the missing marked vertex.

Decompose the type coefficients by taking their mean and zero-sum part in each exchangeable group of labels. In the ordinary case there are 71 outside labels. The zero-sum part uses $U-V$, and the mean part with the anchors uses

$$

\begin{pmatrix}J&71K\\71K^t&71(U+70V)\end{pmatrix}.

$$

For the distinguished pair add contrast $U-C$, retain $U-V$ among the other 69 labels, and use the mean block

$$

\begin{pmatrix}
J&2K&69K\\
2K^t&2(U+C)&138V\\
69K^t&138V&69(U+68V)
\end{pmatrix}.

$$

The formulas follow by counting diagonal pairs, distinct pairs in the same group, and pairs across groups. Cross terms between the mean and zero-sum parts vanish because each block is constant over the relevant label choices.

For each triple $(I_*,S_*,T_*)$ of compressed blocks set

$$

P=(T_*-21S_*+109I_*)/305,\qquad A=I_*-P,\qquad
B=2S_*-21I_*+35P .

$$

The roots of $f$ are $-7$ and $(21\pm\sqrt5)/2$. The polynomial for $P$ is one at $-7$ and zero at the other roots. The two conjugate projectors are $(A\pm B/\sqrt5)/2$. Both are positive semidefinite precisely when $R=\left(\begin{smallmatrix}A&B\\ B&5A\end{smallmatrix}\right)$ is. Rescale the second block by $1/\sqrt5$ and take sums and differences of the two block coordinates to see this.

The checks compute the following in each of the eight switched four-anchor patterns, with $C\ne V$ in every pattern.

| Sector | $P$ rank / size | $R$ rank / size |
|---|---:|---:|
| Ordinary contrast | 8 / 8 | 16 / 16 |
| Ordinary means and anchors | 8 / 12 | 16 / 24 |
| Pair contrast | 8 / 8 | 16 / 16 |
| Two group means and anchors | 16 / 20 | 32 / 40 |

The primary verifier clears denominators and eliminates with positive scalings of the Schur complement rows. A positive pivot splits off a positive square. A zero pivot is allowed only for a zero residual row.

The independent checker clears denominators and uses traces of matrix powers and Newton identities to compute the coefficients of $\det(tI+A)$ for each tested matrix $A$. The coefficients are elementary symmetric sums, so nonnegative eigenvalues give nonnegative coefficients.

A negative eigenvalue would give a positive root, which the nonnegative coefficients and leading term preclude. The multiplicity of zero gives the nullity.

### The trace obstruction

The triangle moment gives $E\operatorname{tr}(S^3)=75\cdot74\cdot73\cdot273/5402=20475$. For a single symmetric sign matrix with zero diagonal, each negative triangle changes the cubic trace by $-12$ from the all-positive value. Its trace is therefore $405150-12T^-$ for an integer $T^-$. The formal trace has residue 3 modulo four, while every single matrix has residue 2.

To test a genuine extension to 75 labels, write $T=\operatorname{tr}(S^3)=6\sum_\Delta\chi_\Delta$ over unordered triangles. In $T^2$, fix the first triangle and count the second by the number of shared vertices. Sharing three, two, one or zero gives the empty graph, a four-cycle, two triangles meeting at a vertex or two disjoint triangles, respectively.

Write $m_{d,t}$ for the moment with degree string $d$ and triangle count $t$. The six-label moments give

$$

E[T^2]=36\binom{75}{3}\left(1+216m_{2222,0}
 +3\binom{72}{2}m_{22224,2}+\binom{72}{3}m_{222222,2}\right)
 =419225625=20475^2.

$$

The marked and ordinary laws agree on these moments. Thus a genuine extension of either law would give $T$ variance zero, forcing $T=20475$ almost surely. This contradicts the residue of every individual matrix. The seven-label result establishes feasibility for the stated conditional cubic and projector tests. Feasibility of higher-order relaxations remains open here.
