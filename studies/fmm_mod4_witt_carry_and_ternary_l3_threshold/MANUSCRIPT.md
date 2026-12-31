# Mod-four lifts of multiplication schemes and Witt carry thresholds

Every binary decomposition of two-by-two matrix multiplication lifts to its fixed standard tensor modulo four. The supplied 47- and 96-product AlphaTensor decompositions of the four-by-four and five-by-five tensors fail to lift, even after allowing arbitrary signs on standard coefficients or arbitrary mode gauges.

For zero-target cancellations, write $L_p^*$ for the shortest length with a nonzero Witt carry class at the first lifting step. We obtain $13\le L_3^*\le32$ without a symmetry or format restriction. The minimum for free binary order-seven actions is 28.

The same minimum with fixed terms allowed and all three factor spans moving uses the earlier exclusion of binary lengths through 15, identified in §6.3.

## 1. The relative class

Let \(k=\mathbb F_p,\ R=\mathbb Z/p^2\), let \(V=A\otimes B\otimes C\) over \(k\), and use the corresponding free modules with chosen bases over \(R\). Write \(S=(u_i,v_i,w_i)_{i=1}^r\), \(F(S)=\sum u_i\otimes v_i\otimes w_i=\bar M\). With arbitrary factor lifts define

\[
 K_M(S)=(F(\hat S)-M)/p\in V,\qquad
 J_S=\sum_i(A v_i w_i+u_i B w_i+u_i v_i C).
\]

Juxtaposition denotes outer product. Division is the canonical identification \(pR\simeq k\). Changing the factors by \(p\) times arbitrary vectors adds exactly the image \(J_S\) to the residual, since products of two changes vanish. Thus the exact fixed-target obstruction is \([K_M]\in V/J_S\). It vanishes iff there is a lift with the given ordered reductions.

This works for redundant decompositions too. A dual certificate is a form annihilating all three partials at every term and pairing nontrivially with \(K_M\). A failure excludes any integral lift reducing to those factors.

**Target changes.** For allowed displacements \(M+pD\) with \(D\) a linear space, use \(V/(J_S+D)\). For a union of cosets, test each offset separately. In particular the infinitesimal action

\[
 {\cal G}(N)=\{(X\otimes I\otimes I+I\otimes Y\otimes I+
 I\otimes I\otimes Z)N\}
\]

with independent endomorphisms satisfies \({\cal G}(\bar M)\subset J_S\). Coordinate changes reducing to identity buy no freedom. This includes diagonal mode signs at two. General mode changes that keep the given reductions must reduce into the stabilizer of \(\bar M\). For each residue stabilizer element \(g\), pick a lift \(G\) and test the offset \((GM-M)/p\) modulo \(J_S\).

This is independent of the lift by the displayed inclusion. If each such element has a lift fixing \(M\), these tests all coincide. Simultaneously changing scheme and target by the same invertible maps always preserves liftability. Internal matrix basis changes lift exactly using inverses, as do the usual index permutations with transposes.

Independent signs on individual nonzero standard coefficients at two are a different allowance, with displacement the coordinate space on that support.

**Free target summands.** Suppose \(M=F(P)\) over \(R\) with \(s\) prescribed pure terms. Concatenating \(S,-\bar P\) gives a cancellation of length \(r+s\) with class the image of \([K_M]\) in \(V/(J_S+J_{\bar P})\). A nonzero image implies \(r+s\ge L_p^*\), hence \(r\ge L_p^*-s\).

Fixed success implies free success, and fixed failure implies the length inequality if \(J_{\bar P}\subset J_S\) or a detecting form also kills \(J_{\bar P}\). Below the threshold all fixed classes lie in \((J_S+J_{\bar P})/J_S\), of dimension \(\dim J_{\bar P}-\dim(J_{\bar P}\cap J_S)\). The implication from free success to fixed success fails in §7.

For matrix multiplication \(s=mnp\). These tests concern one lifting step only.

For binary bit factors the first and second planes of a sum update by \(k\gets k\oplus(m\mathbin{\&}t),\ m\gets m\oplus t\) on adding column \(t\). This computes the actual second plane even when the first plane is nonzero. With target first plane \(m\) subtract its second plane by XOR.

In any characteristic a fixed integral form lift gives a local value \(\hat\Phi(\hat u,\hat v,\hat w)/p\bmod p\) on its singular triples. It is independent of factor lifts by the partials. On a cancellation these values sum to the dual pairing, and a form lift change contributes zero in total.

## 2. Pair spaces and the new ternary bound

Minimize length, then dimension sum, within any stated downward-closed caps, passing to actual spans. Projecting out a detector radical preserves detection by factoring the form. Zero terms can be discarded. A proper zero subsum splits the pairing additively, so one piece would suffice.

Two proportional pair columns can be merged by absorbing scalars and adding their remaining vectors. Partial vanishing and the divided evaluation persist by linearity with those pair lifts held equal. Thus each pair list has distinct projective entries, and the detector flattenings are injective. A full fiber in a pair span would give a detector radical.

For pair dimensions \(a,b\), pair span \(W\) of dimension \(r\), remaining dimension \(c\), length \(l\), one has

\[
 a+b-1\le r\le l-c,\qquad c\le ab-r.
\]

The \(c\) remaining rows are independent relations, and the detector embeds into \(W^\perp\). For the first inequality use any pure basis and join the indices in the support of each other pure point. Disconnection separates the cancellation into direct summands. For a connected component of \(s\) basis indices the sum of the two factor dimensions is at most \(s+1\).

Indeed, when a pure sum joins \(q\) components, the nonzero partial matrices have ranks \(r_j\ge1\). If the two factor dimensions drop by \(u,v\) from their direct sums, concatenating minimal matrix factorizations gives factors of ranks at least \(\sum r_j-u,\sum r_j-v\). Their product has rank at least \(\sum r_j-u-v\), so purity forces \(u+v\ge q-1\). Induct from singletons.

This argument also applies to binary tensor circuits in §5, without any detector.

For a pure basis \(P_i\) and each other pure point \(P=\sum s_iP_i\), fix integer product lifts. Put \(T(yz)=yB+Az\). The common system tested is

\[
 \frac{\sum\hat s_i\hat P_i-\hat P}{3}+\sum s_i d_i\in
 W+T(P),\qquad d_i\in T(P_i).
\]

The variables change the basis products. The two spaces on the right allow coefficient changes and changes of the target product. A solution therefore puts every pure point into one lifted free rank-\(r\) span, free by a unit minor. Restore all projective scales. Every remaining row relation can now be corrected by a multiple of three because the used pair columns span modulo three.

Consistency excludes all detected tuples using this \(W\).

### The pencil lemma

A detector whose term vectors span a mode of dimension at most two cannot detect a cancellation. Pad that mode to two and write its matrix pencil as $M(a,b)=aM_1+bM_2$. Each term with nonzero $(a,b)$ has its third factor in the right kernel of $M(a,b)$. It suffices to lift the whole pencil and give each of these vectors a right-kernel lift at its own projective parameter.

Extend the residue field to $k=\mathbb F_3(t)$ and localize $(\mathbb Z/9)[t]$ at polynomials nonzero modulo three. This ring reduces onto $k$ and has square-zero ideal generated by three. Use $A=M(1,t)$ and $B=M(0,1)$. The original pencil at each nonzero $(a,b)$ is a nonzero scalar multiple of $B-\lambda A$, where $\lambda=-a/(b-at)$.

Distinct projective parameters give distinct scalars $\lambda$.

Over $k$ use invertible row and column changes to put $A=\operatorname{diag}(I_r,0)$, with $r=\operatorname{rank} A$. Write $B$ in blocks $\begin{pmatrix}C&D\\ E&F\end{pmatrix}$. Since $A$ has generic maximal rank, every $(r+1)$-minor of $A+sB$ vanishes identically in the formal variable $s$. Indeed $A+sB=M(1,t+s)$ and the minors of order $r+1$ of $M(1,T)$ vanish as polynomials in $T$.

The upper block $I_r+sC$ is invertible in formal series. Elimination puts the lower block in the form $sF-s^2 E(I_r+sC)^{-1}D$. Rank at most $r$ makes every entry of this Schur complement zero. Taking coefficients gives $F=0$ and $EC^jD=0$ for all $j\ge0$.

Let $W=\sum_{j\ge0}\operatorname{im}(C^jD)$ and $H=\bigcap_{j\ge0}\ker(EC^j)$. Both are $C$-invariant, and the preceding identities give $W\subseteq H$. A right-kernel vector $(u,v)$ satisfies $(C-\lambda)u=-Dv$ and $Eu=0$. Repeatedly applying $C$ shows $EC^j u=0$, so $u\in H$ and its image in $H/W$ is a $\lambda$-eigenvector.

Choose lifts of all parameter scalars and use bases adapted to $W\subseteq H$, including bases of the relevant eigenspaces in $H/W$. Distinct eigenspaces are independent. Lift $C$ with both submodules invariant and prescribe the action on each chosen quotient eigenspace to be its lifted scalar. Lift $D$ into $W$, lift $E$ killing $H$, and keep $F=0$.

Lift $u$ within $H$ in the prescribed quotient eigenspace, and lift $v$ arbitrarily. The residual $(\widehat C-\hat\lambda)\hat u+\widehat D\hat v$ then lies in $3\widehat W$.

Modulo $(C-\lambda)W$, every generator $C^jDv$ equals $\lambda^jDv$. Hence $(C-\lambda)W+\operatorname{im}D=W$. Correcting the lifted $u$ in $3\widehat W$ and $v$ in the corresponding three-multiple module kills the residual. The lower block already vanishes. Undo the row and column changes using invertible lifts.

For each projective parameter choose its lifted first vector in the lifted slice basis so that its pencil is the chosen multiple of $\widehat B-\hat\lambda\widehat A$. Restore the original projective scalars on individual terms.

The lifted form now evaluates to zero on each term. Its divided evaluation on the full cancellation agrees with the original relative pairing in the extension field. This follows because varying factor lifts adds partials killed by the form, and changing a form lift adds a functional evaluated on the zero residue sum.

The embedding $\mathbb F_3\hookrightarrow k$ is injective, so the original pairing is zero. The same argument works for any prime by replacing nine with $p^2$.

### Exhaustive cover

The six smaller rows in the order \((a,b,r)=(3,3,5),(3,3,6),(3,4,6),(3,4,7),(3,5,7),(4,4,7)\) use at least three additional pure points. They give respectively 82, 1,964, 808, 64,187, 5,391 and 8,936 consistent systems. The rank-eight rows use at least four additional points. These two rows total 55,050 systems.

| Pair | Rank | Systems | Zero corrections suffice | Adjusted | Inconsistent |
|---|---:|---:|---:|---:|---:|
| 3,4 | 8 | 27,179 | 23,920 | 3,259 | 0 |
| 4,4 | 8 | 27,871 | 22,756 | 5,115 | 0 |

The counts describe covers and can include equivalent spaces.

1. Among pure bases and coordinate choices minimize the sorted left projective list, with mathematical transposition allowed for the square-row argument. The `left3` marking itself acts only on the left directions. Normalize first nonzero coordinate to one, order by reversed tuples. Successive independent directions must be units since the preceding span can be fixed pointwise.

Remove one of each unit. In the code `left3` enumerates sorted extras, marking images under coordinate permutations, sign changes and unit exchanges \(v\mapsto v+x_i v_i(e_i-x)\) for \(x_i\ne0\). This sends \(x\) to \(e_i\) and the displaced unit's image becomes an extra. The first representative is attainable, even if marking uses only a subgroup.

Repeated multiplicity \(b\) is excluded by the full-fiber condition. `better3` rejects an exchange of a basis position in a pure sum's support if the new left list in first independent coordinates admits an earlier representative. Such a replacement is a genuine pure basis.

2. For the earlier rows and for all-distinct left directions, `right3` sends successive independent right points to units. Previous dependent columns require diagonal rescalings to agree on the connected components of their supports. A new dependent column may have its first nonzero in each touched component made one, after which those components merge.

This covers every ordered projective list.

3. For repeated left directions in rank eight, group equal directions in decreasing multiplicity. Only the right subspace in each group matters. `echelon` gives every subspace basis by omitting the last coordinate or adding a last pivot cleared at previous pivots. `spaces4` keys a space by all its projective points. Start with coordinate transvections.

At a group use one representative per orbit under the preceding generators, recording transporters \(h_s\) from the starting space. An edge \(s\to u\) by \(g\) supplies the stabilizer \(h_u^{-1}gh_s\). Keeping up to twelve such generators suffices for coverage, since smaller subgroups only add cases. A basis change within a group preserves both \(W\) and its left list.

Right lists of deficient span may be retained.

4. In the new square row the two largest fiber dimensions on either side cannot exceed the two largest left multiplicities lexicographically. Two distinct directions are independent. Bases of those two fibers extend to a pure basis and can be sent to the first two points, transposing if needed.

Thus for multiplicities all one, or just one double, the right basis may have at most zero, respectively one, excess occurrence. This is the only early right-repeat pruning.

5. For every projective coefficient vector \(s\) of length eight, use a bit per right list. `planes` tabulates which right combinations are zero for all \(3^8\) coefficient strings by two disjoint sign planes and ternary addition. Each row of the sum has coefficients \(s_i y_{ij}\). Remove zero sums.

At the first nonzero row test every later row against zero and both signs of that row. These disjoint tests give the precise left point of every pure sum. Apply exchange exclusions, count pure points by threshold masks, and propagate connectivity along their supports. Earlier rows take $r-1$ passes. Rank eight takes up to seven, stopping at a fixed point.

The earlier rows use the same tests with a relation table built by free coordinates. No assumption is made that the new pure basis occurs in the original tuple.

6. `solve3` checks independence and reconstructs each product and divided integer difference. It takes the annihilator of \(W+T(P)\) by descending-pivot elimination and back substitution. The resulting scalar equations share all basis correction variables. The constant occupies bit zero, so a pivot there detects inconsistency.

The two sign planes encode \(+1,-1\) and exchange under negation.

### Consequences

The pencil lemma excludes every first dimension at most two. For all lengths, order the dimensions $a\le b\le c$. If $a,b\le3$, the inequalities give $a=b=3$ and $5\le r\le6$. If $a\le3,b\le4$, the remaining case is $a=3,b=4$ and $6\le r\le8$. In every row the number of extra pure points is at least $c$, since the $c$ independent relations require $l-r\ge c$.

For $r=8$ this supplies at least four points. Thus two modes of dimensions at most 3 and 4 lift at every length.

If $l\le12$ then $a+b+c\le13$. The table gives the complete remaining shape cover. The pair is the two smallest actual modes and $r$ is its span rank. Each interval includes both endpoints.

| $a,b$ | $c$ | Possible $r$ |
|---|---:|---:|
| $3,3$ | 3 | 5, 6 |
| $3,3$ | 4 | 5 |
| $3,4$ | 4 | 6, 7, 8 |
| $3,4$ | 5 | 6, 7 |
| $3,4$ | 6 | 6 |
| $3,5$ | 5 | 7 |
| $4,4$ | 4 | 7, 8 |
| $4,4$ | 5 | 7 |

These are all integer possibilities from $a+b-1\le r\le\min(12-c,ab-c)$ and the order. Each is handled by a row above. Rank eight forces $l=12,c=4$ in this table. The proof of $L_3^*\ge13$ uses only the pencil argument and the eight pair-space rows reproduced here.

For a detected pair of dimensions at most 4 and 4 with rank at most eight, minimize length and then dimension sum under these caps. The two-span result forces both dimensions to be four. If the remaining dimension is at most three, its pairing with a four-dimensional mode is already excluded.

Otherwise the two square rows again apply since there are at least four extra points at rank eight. In particular any detected pair of dimensions 4 and 4 has rank at least nine.

## 3. Explicit endpoints

In binary index the seven coordinate positions by nonzero three-bit labels. For every nonzero \(x\in k^3\), let \(I_x\) be the three incident labels \(j\cdot x=0\) and \(m=\sum_{j\in I_x}e_j\). Take

\[
 (x,m,m),\qquad (x,e_j,m+e_j)\quad (j\in I_x).
\]

Their matrix sum is the incident diagonal, and each label sees a line summing to zero. The detector \(\sum_j(x\cdot j)y_jz_j\) has zero partials by incidence, the line relation and the disjoint fillers. The tangent rank is 146 of 147 and the half-dot evaluation is \(9\bmod 2\).

Multiplication by a primitive element of \(\mathbb F_8\) on \(x\), with the contragredient permutation on both label sets, gives four free orbits. The verifier checks transport of the whole list.

In characteristic three take eight labels \(v_i=(1,0,-i), d_i=(1,-1,-i)\) for \(0\le i<3\), and \(h_t=(0,1,-t)\) for \(t=0,1\). Use the same diagonal form on these labels. The following table encodes vectors \(a\) in the label coordinates, with subscripts on \(d\) modulo three.

| \(x\) | \(a\) |
|---|---|
| \((i,0,1)\) | \(v_i-d_i-h_0\) |
| \((i,1,1)\) | \(-v_i+d_{i-1}+h_1\) |
| \((0,1,0)\) | \(\sum_i v_i\) |
| \((1,1,0)\) | \(-\sum_i d_i\) |

For support indicator \(m\) include \((x,m,a)\) and \((x,e_j,-a+a_je_j)\) for each supported label. The diagonal sums and the row and column relations prove cancellation and singularity. The one wrapped incidence gives divided value \(-1\bmod3\). The direct tangent ranks are 191 and 192 before and after appending the carry. This rechecks the prior upper endpoints.

The non-diagonal ternary search here is the unrestricted small-pair search, without a symmetry assumption.

## 4. Repair of the diagonal order-seven exclusion

For the diagonal \(4\times15\times15\) form use all nonzero four-bit labels. The action fixes the fourth bit of \(x\) and acts as in §3 on the others. A singular term has both supports in \(x^\perp\). The two moving first-vector orbits are disjoint, one with fourth bit zero and one with fourth bit one. An invariant list below 28 has at most three terms at each moving \(x\).

Arbitrary additional terms at the fixed point 8 contribute zero to the divided evaluation.

If no first vector moves, every divided evaluation vanishes. Otherwise the action on the first span is nontrivial. If either label span is pointwise fixed, every vector in it is constant on the two seven-cycles of labels. For moving \(x\), neither whole cycle is incident, so such a vector is supported only at label 8, and then only for fourth bit zero.

Every term at that \(x\) has divided evaluation zero. Otherwise the three-span theorem in §6 applies. Thus no such list detects, and §3 embeds with zero fourth bit to attain 28.

No overlap-XOR test was used to retain or discard an orbit. In particular the nonfixed cancellation equations below impose sums across slots. They never require cancellation at an individual first vector. The scope in §4 concerns the length of an invariant list. It does not give an exclusion with an unlimited budget of non-invariant fillers.

For the subset issue, if the detecting form is invariant and the ambient singular support invariant, translate a detected subcancellation and add all seven translates modulo two. Each translate has identical pairing by functoriality, since changing the lift of the form adds a linear functional summing to zero. Seven copies of the pairing give one.

Taking parity on each support point leaves an invariant detected subset no larger than the ambient list. Conversely, for an invariant cancellation its tangent is invariant and its class is fixed, by lifting the action and permuting the terms. Summing translates of an arbitrary detector therefore works too.

Section 6 constructs lifts directly and needs no invariant-detector hypothesis. These arguments do not justify averaging at even order in characteristic two.

## 5. A marked binary cancellation lemma

This is the interface between the moving and fixed terms. Given up to three binary products, erase zeros, merge equal pairs, and if all products share a factor replace the opposite matrix by a rank decomposition. Repeat until no length reduction occurs. Call the result \(S\), keeping the actual basis choices of `reduce3`.

The matrix step expands one side in a basis chosen from its columns, choosing the side of smaller span. With at most three terms, if that span has full column count both sides are independent. Otherwise length decreases. Thus no pair repeats, and for any subset sharing a factor the other two lists are individually independent.

**Lemma.** Suppose \(S\) cancels with at most six further terms. Choose lifts of each of its three factor lists preserving projective coincidences and the rank of every sublist. Then the six or fewer further terms can be lifted to cancel these chosen products up to independent unit signs on the marked products.

First merge repeated pairs of unmarked terms. One can undo this after lifting, by using the same lifted pair and splitting the remaining vector, also for a zero sum. Split the cancellation into minimal nonempty zero subsums, called circuits. Each has length \(n\le9\) and at most six unmarked terms.

With no marks or one mark the previous binary length bound gives a lift, and near-identity mode changes can prescribe a single product. When a factor dimension is one, write the two opposite matrices of columns as \(Y,Z\), so \(YZ^t=0\). Lift a basis of the row space of \(Y\), and lift the rows of \(Z\) into the annihilator, which has surjective reduction by a unit pivot minor.

The marked columns in both modes are independent, so near-identity changes can prescribe them. The common one-dimensional factors can be matched up to signs.

For all other circuits order dimensions \(a\le b\le c\). The argument in §2 gives \(a+b+c\le n+1\), so \(a=2,3\) and \(a\le b\le\lfloor(n+1-a)/2\rfloor\). The following finite test handles them.

* Enumerate first lists up to full linear changes and reordering. Two directions alone in dimension two split the cancellation. For fixed first list choose the lexicographically first second list under linear changes and permutations within equal first points.

The next independent vector is the next unit, it is increasing relative to all previously used directions, and within each block the list is nondecreasing. The recursion allows every old nonzero point respecting this order. Rank of the pair list cannot exceed \(n-b\).

* Use as third rows the **whole kernel** of the pair columns. The original third factors are linear images of these. No column can vanish, and tensor rank of the list of flattened triple columns must be \(n-1\), since projecting sends any relation to a relation of the circuit. These tests explain `circuits`.

* A marked projective prescription survives this enlargement in the following sense. For at most three marked vectors a lifted linear map to prescribed projective images exists if the source and target lifts respect their own sublist ranks. With independent sources use basis extension. For repeats use the same image up to units. For a distinct dependent triple, use two basis vectors.

In a two-dimensional image the third line fixes the ratio of two unit scalings, since both coordinates are units. In a one-dimensional image three nonzero distinct-source images are impossible over the binary residue field because the third is the sum. Extend the map on a complementary basis with the prescribed reduction.

This argument also allows inclusion into the original ambient spaces after splitting. Thus signs are the only needed flexibility.

* Test all sets of two or three marks leaving at most six others. For each repeated pair in the enlarged list exactly one endpoint must be marked, since equality survives projection and neither list has an internal repeat. Consecutive occurrences suffice as necessary tests.

For each marked triple of distinct directions adding to zero in a mode, lift the last as the sum of the first two. Its correction to the high bit plane is their bitwise intersection. Bit lifts suffice elsewhere. Reduce this corrected carry against the product columns (sign changes) and the unmarked derivatives.

The projective map argument transfers success to any allowed marked lifts.

In order of increasing \((n,a,b)\), \(5\le n\le9\), the eleven rows give

\[
 56,\ 408,\ 1498,\ 2172,\ 3956,\ 32016,\ 5568,\ 6632,\
 245118,\ 130040,\ 154189.
\]

All **581,653** tests pass. This proves the lemma, including circuits with repeated pairs crossing the two lists.

## 6. The general order-seven calculation

An equivariant list means a multiset preserved by simultaneous linear actions with seventh powers identity. Restrict to the actual factor spans. Write \(h\) for the number of moving orbits counted with multiplicity and \(f\) for the number of fixed terms. Below 28, \(h\le3\).

### 6.1 Moving-block theorem

Project one representative of each moving orbit onto the fixed parts of the three modes, and let \(Q\) be the sum of their products. Suppose the orbit sum is supported on the fixed parts, as must happen in a cancellation. Use up to three slots, padding with zeros. Put the three projected lists in canonical binary row-space coordinates as below.

Then the moving terms can be lifted to **every independently signed sum of bit lifts of the reduced products** \(S\) of §5 representing \(Q\). Signs can include the overall minus. Bit lifts preserve the required projective ranks here. In the only nontrivial three-column case the distinct dependent columns in canonical coordinates are \(1,2,3\) in some order.

Any shortening leaves at most two products.

Write \(F=\mathbb F_2[t]/(t^3+t+1)\), whose powers of \(t\) in bit coordinates are \(1,2,4,3,6,7,5\). The seven roots of unity are distinct. The weight orbits are \(0,\{1,2,4\},\{-1,-2,-4\}\), so each mode splits as a fixed part and two \(F\)-spaces of signs \(+,-\), acted on by \(t,t^{-1}\).

This follows also by factoring the cyclic polynomial into one linear and two irreducible cubics. A sign block is specified up to row operations by its row space in \(F^3\) across the three slots.

On scalar extension each \(F\)-coordinate has linear functions \(x,x^2,x^4\) with the three conjugate weights. They are independent by the polynomial root bound. Summing an orbit kills exactly the nontrivial weights and acts as identity on weight zero modulo two.

Thus for a choice of one sign in each mode and exponents \(a,b,c\in\{1,2,4\}\) of signed sum zero modulo seven, the condition is

\[
                   \sum_{i=1}^3 u_i^a v_i^b w_i^c=0
\]

for every choice of rows. It suffices to take \(a=1\) by squaring. Every sign triple admits such a choice. With two moving blocks and a fixed one the signs must be opposite and the exponents equal. Consequently the allowed fixed rows in the other mode are all binary vectors orthogonal over \(F\) to both sets of opposite-sign row products. With one moving block there is no equation.

**Removal of singleton rows.** If a sign row space contains \(e_i\), split off this row and clear its slot in all other rows of the block. Any invariant component involving this row vanishes termwise at that slot. In particular the other two moving parts cannot both be nonzero there, and an opposite sign in one other mode with a nonzero fixed coordinate in the third is impossible.

In fact if the opposite sign occurs, the third mode must be entirely zero there, impossible for an original nonzero term. Remove all such rows. They can be restored provided the retained moving blocks that are zero at a slot remain zero there in the lift. This is why `ders` freezes zero blocks, including before fixed-part projection.

A projection of fixed coordinates can introduce new zeros without affecting this argument.

For rigor on restoration, the cyclic action itself lifts with order seven. For example lift a generator matrix to \(G\) modulo four and use \(G^8\), since \(G^7=I+2D\) has square identity. Use blockwise lifts, identical on equal summands.

An affine solution for the retained terms with fixed target can be made equivariant by averaging the seven translates, taking the affine average of the factor lifts modulo four. The corrections are linear at this order, the denominators are units, and the zero-block constraints are invariant.

On a triple of blocks with no invariant weights the sum operator is zero modulo four as well. Indeed the averaging idempotent reduces to zero and hence its square vanishes. Components containing restored rows therefore vanish by the same missing-block tests. Reinsert the singleton coordinates by taking their lifted orbits. This also covers slots that became zero upon removing rows.

**When one mode has only its fixed part left**, say \(X\), choose its canonical projected bit lifts. The 16 binary subspaces of the slot space give \(16^3=4096\) cases. `onefixed` verifies by elimination that the other two fixed parts can give all the required signed sums by changing their factors only at nonzero projected products.

The common multiplier seven on fixed products is absorbed in signs. The remaining opposite-sign equations for \(Y,Z\) are independent of these choices. For each sign pairing separately, one must lift a cancellation of at most three products \(x_i y_i z_i\) over \(F\) with these \(x_i\) prescribed. Remove zero products. Two terms are proportional in each mode.

For three, at most one mode has nonproportional columns, since a sum of two products equal to a product forces them to share projective factors in two modes. If the varying mode is \(X\), its rank-preserving lifts admit a unit-coefficient dependence lifting the given one by a unit minor. Absorb the coefficients into the other factors.

Otherwise the common \(X\) lifts are proportional and the relation can be solved for the final varying vector. For three proportional columns choose two coefficients and solve for the third. These operations work in the unramified lift of \(F\), for instance \((\mathbb Z/4)[t]/(t^3+t+1)\), with a seventh root lifting \(t\) obtained by taking the eighth power.

Use multiplication by this root on the positive space and its inverse on the negative. The other conjugate equations follow by the automorphism lifting squaring (the conjugate root is the square, by unique simple-root lifting). The three conjugate coordinate maps still form a basis by reduction. This constructs the required binary lifts with zero moving blocks retained.

### 6.2 Exhaustion when all three modes retain moving parts

A sign space after singleton removal is zero, a line with support mask \(3,5,6,7\), or a plane with all three columns pairwise independent. The latter has rows \((1,0,x),(0,1,y)\), \(x,y\in F^\times\). These are the six types in `configs`. Sort mode pairs and identify simultaneous sign reversal by choosing the inverse generator. For each sign triple intersect supports.

Size one is impossible. Size two admits no plane. Size three admits at most one plane, by the three-product observation above. This leaves 249 patterns.

For a line, divide by its first nonzero entry. Rotating slot $j$ by $s_j\in\mathbb Z/7$ multiplies column $j$ by $t^{s_j}$ in the positive block and by $t^{-s_j}$ in the negative block. After renormalizing a block, each parameter therefore transforms by the signed phase difference between two slots. The two parameters of a plane use the edges $(0,2)$ and $(1,2)$.

At each recursion step the residual phase group is exactly the rotations constant on every component of the forest of imposed parameter constraints. Initially all three slots are independent. The first nonempty support can therefore set all its displayed parameters to one. It joins its slots in a tree.

The code stores the joined vertex set in `forest`, with untouched slots treated as singleton components. Selected values of subsequent unconstrained parameters are carried along under this normalization.

If a new two-slot support connects the joined component to the unused slot, the unspent phase on that slot sets its single parameter to one. All earlier slots rotate together under the residual group, so no earlier parameter changes. If a three-slot block is considered after joining two slots, its parameters admit precisely one further independent condition.

The code equates the displayed values on the new slot $z$ and an old slot $r$. For a plane the displayed values are $(x,y,1)$, carrying the opposite of the line's exponent convention.

After that equality all three slots are joined. Only common rotation remains, which fixes all parameters. If the support was already contained in the forest, no phase was available to remove a parameter. These cases account for every use of `U[:1]` and the extra-vertex condition. The code prefers a full support at the first step when one exists.

Each rotation multiplies a weight-zero contribution by one. It leaves fixed projections and the opposite-sign equal-exponent products unchanged as well. Thus the phase choices respect both the completed triple tests and the later fixed-row constraints. The enumeration leaves 13,986 moving models. The equations impose cancellation across slots.

For each model use the maximal fixed row spaces \(W\) given by the opposite-sign equations. `orbrows` builds the 21 binary terms with rotations \(t^j,t^{-j}\). The verifier checks the low plane against \(Q\). Let \(k\) be the high plane and \(J\) the span of the allowed derivatives. Insert the fixed tensor coordinate units after \(J\), tracking their preimages.

Solving \(k+\iota(v)\in J\) and retaining the dependencies gives exactly the possible fixed high planes \(v+N\), where \(\iota\) embeds the fixed tensor space. Each solution makes all other coordinates zero modulo four.

Every actual fixed row space is a subspace \(U\subset W\) in each mode, up to embedding in an ambient fixed space. Test **every** such triple. The bit map \(g:W\to U\) here denotes the tensor product of the coordinate maps expressing the rows of \(U\) in the rows of \(W\). For bit columns \(g_j\) its chosen product lift maps the high plane to

\[
 h=g v+\sum_{j<l:\ Q_j=Q_l=1}g_j\mathbin{\&}g_l .
\]

This second term is essential. Low planes are checked directly. Let \(K\) be the high plane of the reduced product sum in \(U\). Test \(h+K\) and each reduced product for membership in \(gN+{\cal G}(\bar Q_U)\).

The gauge directions are available by applying near-identity transformations on the projected fixed modes. `pending` first tries just the gauge directions, and `hard` uses the full space on every pending case. All pass. This proves the moving-block theorem.


### 6.3 Sharp length conclusions

The binary input is exactly $L_2^*\ge16$, the result through length 15 in §5.3 of *Binary and ternary Witt carry thresholds*. That result uses the binary thin theorem, the two-four theorem and the three short pair-space exclusions. The companion manuscript has SHA-256 `a03157dda4e6890b5513ed5af33fa0c8e7338384471aa76b98555a317a81e454`.

Its executable `verify_witt_carry.py` has SHA-256 `1099a7f25840fbd49e903646e03b8eb1870ba6b59ca8549cab77b06c575904fe`.

The length-15 input is used for the unrestricted fixed terms in the two-orbit case and in the zero- or one-mark part of the marked lemma. The free-orbit minimum follows directly from the moving-block theorem. The diagonal corollary in §4 uses the same input when all three spans move.

Suppose all three factor spans move nontrivially. At \(h=3\) there are at most six fixed terms, so §5 and the moving-block theorem glue, using the signed products of \(S\) as an intermediate target. For \(h=1\) all three modes would have a moving coordinate in the same slot. A zero-weight sign triple then gives a single nonzero product, impossible. At \(h=2\), \(f\le13\).

* If \(Q\) reduces to zero or one product, the fixed terms with these zero or one marks lift by the input \(L_2^*\ge16\). For a single mark, use a near-identity change to prescribe its lifts. If the two projected products have independent columns in **every** mode, the same proof works with two marks since \(f+2\le15\).

* Otherwise the remaining case has projections \(x y_1 z_1,x y_2 z_2\) with \(x\ne0\) and both other pairs independent. The fixed terms plus these two products lift by the same length bound, possibly with different lifts of \(x\). There is no slot with opposite moving signs in \(Y,Z\). Indeed any such pair must also occur in the other slot by the equation against \(x\).

Any moving sign in \(X\) would then be opposite to one of them at its slot, contradicting independence of the two fixed columns in the third mode. Thus the lifted moving sum can be changed by arbitrary separate \(2a_i y_i z_i\) just by changing the fixed \(X\)-component throughout each orbit.

The derivative sums to \(a_i y_i z_i\) modulo two precisely because there is no opposite pair. Independent \(Y,Z\) basis changes match their two projected lifts first. This realizes the required negative of the fixed sum.

Hence the minimum is 28 for this convention. For free actions on the term occurrences below 28 there are no fixed terms, \(Q=0\), and §6.1–2 suffice even if entire modes are fixed. The same exclusion holds for any larger symmetry containing such a seven-cycle subgroup acting nontrivially on each span.

The Fano construction is equivariant under the entire \(\mathrm{GL}_3(2)\) acting contragrediently on labels, so also attains 28 for the normalizer generated by the seven-cycle and Frobenius.

**If some modes are allowed to be fixed**, there is a useful exact reduction. In the last two-slot case, failure would require the fixed terms to fail lifting to the negative of \(x(y_1z_1+y_2z_2)\) with the common \(x\) and the two independent pairs prescribed. Take a detecting form \(D\) for this relative failure.

Since the fixed terms have that sum modulo two, the form kills its gauge derivatives. Thus \(D(x,y_i,-)=D(x,-,z_i)=0\) and \(D(-,y_1,z_1)=D(-,y_2,z_2)=d\). Add fresh directions \(e,f'\) in the last two spaces, extending the form by \(d\,e^*{f'}^*\). Use four terms with first vector \(x\) and the pairs

\[
 (y_1+e,z_1+f'),\quad (y_2+e,z_2+f'),\quad
 (y_1+y_2,f'),\quad (e,z_1+z_2).
\]

The extended partials vanish, and the sum is the desired rank-two slice modulo two. In the lifted form one may lift \(d\) to kill the chosen lift of \(x\) exactly, since \(d(x)=0\). The divided evaluation on these four terms is therefore the evaluation on the two prescribed products. This gives an unrestricted detected cancellation of length \(f+4\).

The verifier checks the local pair identity and all trace-zero two-by-two restrictions with the added diagonal.

Consequently a detected two-orbit list below 28 costs at least \(L_2^*+10\). With one orbit, the fixed projection is zero or a single product. The same gluing argument forces \(f+1\ge L_2^*\) and costs at least \(L_2^*+6\).

Conversely add an independent moving three-space to one mode of a shortest witness and replace any one term by the seven copies with its first factor translated by the seven nonzero vectors of that space. Projection preserves detection and the new list cancels. The moving span really occurs, by differences.

This proves the stated \(\min(28,L_2^*+6)\) formula for actions nontrivial on at least one span. Allowing a trivial action on all actual spans simply recovers \(L_2^*\).

A structural consequence at the binary frontier is that an obstructed two-orbit example of length 26 would force \(L_2^*=16\) with the four-term configuration just displayed. A length-16 example cannot itself have nontrivial order-seven symmetry on its spans.

No general elimination of length 16, no shorter binary witness and no determination of the minima for arbitrary order-three, involution, Klein-four, dihedral, symmetric-group or alternating-slice searches without the stated hypotheses is claimed.

## 7. The smallest fixed-target examples

Use positive dimensions and positive numbers of nonzero mod-two products. Factor integers encode bit vectors least-significant coordinate first. In \(1\times2\times2\) take the single product \((1,1,1)\) and as target add twice the coordinate \((0,1,1)\) in zero-based indices. That coordinate misses the tangent and detects.

For a nonempty list, a format with two singleton modes already has full tangent from a single term. Thus this is componentwise smallest up to permutation for arbitrary targets, and padding gives \(2\times2\times2\) if all modes must have dimension at least two. If empty lists are admitted, the scalar target 2 with zero terms is the separate vacuous case.

For the **canonical bit target** take the bitwise XOR of the products below.

| Format | Factor triples | Tangent rank | Dual mask |
|---|---|---:|---|
| \(1,3,3\) | \((1,3,3),(1,6,6)\) | 8 | `0x1ff` |

The coordinate index is \((ib+j)c+k\) in format \(a,b,c\). The carry of two bit products is their intersection. In each row the mask kills every derivative and pairs to one. Both two-term examples have tensor rank two by flattening. One bit product always lifts. In \(1\times2\times n\), if the two-dimensional factors span, varying the last factors gives full tangent.

Otherwise all the two-dimensional factors coincide, and a canonical lift follows by lifting their common vector and choosing the remaining vectors with the required sum. In the binary two-cube, at each mode a nonempty intersection of two vector supports is one of those supports.

At least two of the three choices come from the same term, placing the product intersection in that tangent. The high plane of any length is the XOR of these intersections. This proves vanishing there, checked also for all pairs. Thus the first two rows give exactly the two minimal sorted formats for bit targets under componentwise order.

The embedding in the four-cube concerns a fixed bit target.

The failure can even be concise. Append \((4,4,4),(8,8,8)\) to the four-cube list and again use its XOR target. Each appended product is disjoint from the earlier support, so the residual is unchanged. The same detector has zero partials on both since their first two modes lie outside its support. All three lists are bases.

This gives exact rank four by flattening, the least possible for a concise four-cube. The default run verifies all three spanning tests, the tangent rank 40 and the nonzero pairing.

## 8. Matrix multiplication

Use the trace convention with standard terms

\[
                  e_{ij}\otimes e_{jk}\otimes e_{ki},
 \quad 0\le i<m,\quad 0\le j<n,\quad 0\le k<p.
\]

Here \(p\) in the format denotes a matrix size. The ambient dimensions are \(mn,np,pm\).

### 8.1 Two-by-two multiplication, all lengths

Regroup the six indices into three links \((i,i'),(j,j'),(k,k')\). The target is \(I\otimes I\otimes I\) on the three four-dimensional link spaces. Varying the first mode by an arbitrary endomorphism spans all tensors on its two adjacent links times \(I\) on the opposite link, since the other two indices specify the original basis element independently.

Similarly for the two other modes. Thus a detector must lie in \((I^\perp)^{\otimes3}\), a space of dimension 27. Use the basis of trace-zero matrices with masks \(2,4,15\), the three nonzero square-zero matrices. Each is the unique nonzero square-zero map with its given image line. Conjugation permutes them as the full symmetric group on three letters.

The three independent internal basis changes on the multiplication tensor act by these conjugations or their duals on the three links. They lift integrally by lifting the binary two-by-two basis matrices (their bit determinants are odd and equal to \(\pm1\)) and using inverse changes. Thus they preserve existence of an obstructed scheme.

This use of symmetry moves the detector and the scheme together.

Write a detector in these bases as three nine-bit slices \(a,b,c\). Sort the slices. Enumerate the 36 permutations \(g\) of the remaining two axes acting by independent permutations within each axis. In a lexicographically least sorted triple each slice has minimum image at least \(a\), and \(a\) itself is minimum in its orbit.

Every \(g\) fixing \(a\) sends both other slices to at least \(b\), and fixing both sends \(c\) to at least \(c\). The additional rejection in `reps222` requires a transformation sending \(c\) to \(a\) and \(a\) below \(b\), also a strict improvement after sorting. This is a cover, with no assertion of irredundancy.

For each nonzero form take its four ordinary first-mode slices \(H_i\). Tabulate the 225 nonzero pair products and their parity against all 65,536 matrices. For each slice sum \(H(x)\), `sing` requires both kernel equations by testing its rows and columns at every position. `live` requires orthogonality to every \(H_i\).

Their intersection gives precisely the singular triples, including zero slice sums with nonzero \(x\). The allowed \(x\)'s must span by conciseness of the target. For each resulting bit column \(u\) append

\[
                q(u)=\lfloor\operatorname{wt}(\Phi\mathbin{\&}u)/2\rfloor\bmod2 .
\]

The same definition applies to the target \(M\) since \(\Phi(M)=0\) modulo two. There is a detected scheme of any length for this form iff \((M,q(M)+1)\) is in the span of these augmented columns. This is the relative divided evaluation of §1 and allows arbitrary multiplicities by parity.

| Representatives including zero | Nonzero passing first-span test | Unobstructed target present among these | Obstructed target present |
|---:|---:|---:|---:|
| 671,469 | 112,767 | 2,521 | 0 |

It follows that **every** binary decomposition of this target lifts modulo four, including all ranks above seven.

### 8.2 Independent rank-seven enumeration

Let \(H\) be the four-space of target slices in the last two factors. The 225 pure matrices project to 198 nonzero cosets modulo \(H\). The span of the pair products in any scheme contains \(H\). For a scheme of length at most six its quotient is at most a plane, generated by pure images. Extend to a plane with such images if necessary.

For every pair \(x,y\) of distinct images count the pure points over \(x,y,x+y\) and check that their rank is below six when there are at least six. A lower-dimensional quotient capable of spanning \(H\) would likewise extend to rank six by adding independent pure images. Thus rank at most six is impossible.

For seven terms the quotient is three-dimensional. Try all independent triples of images, deduplicating by the seven nonzero members of their span. There are 8,334 such spaces with at least seven pure points above them. For each independent set of seven pure lifts whose span contains \(H\), the four slice expressions uniquely determine the first factors.

None can be zero by the lower bound. This yields 36 unordered schemes. The all-length argument makes it unnecessary to invoke a field-specific uniqueness theorem or to assume that higher ranks lie in the Strassen orbit. The verifier also directly tests the seven-term seed, the schoolbook eight and a split nine.


There is also a short uniqueness check. In the listed `A2` scheme the unique triple of invertible two-by-two matrices has masks \(14,14,14\) (each coordinate list contains 14 once and its other masks have rank one). Its stabilizer under internal basis changes has at most six elements.

Indeed, fixing those three invertible matrices determines the next basis matrix from the previous one all around the triangle. This follows from the action \(U,V,W\mapsto P U Q^{-1},Q V R^{-1},R W P^{-1}\) on the coefficient matrices, with inverse-transposes absorbed into the parameters if using dual coordinates. Thus the orbit has size at least \(6^3/6=36\).

This already exhausts the enumeration without mode permutations. In particular Strassen's reduction is in this orbit, and the integral inverse changes also give integer lifts of every seven-term scheme.

### 8.3 Full mode gauges for multiplication

For these multiplication targets even changing only the target by arbitrary invertible mode maps cannot rescue a fixed failure. To see why, any residue stabilizer acting on the three modes gives bijective linear maps \(f,g,h\) of rectangular matrices satisfying \(f(A)g(B)=h(AB)\), by dualizing the input modes and using the output identification.

The dimensions of the right and left annihilators determine ranks, so \(f,g\) preserve rank. Two rank-one \(A=a b^t\) have the same right annihilator precisely for the same projective \(b\). Thus \(f\) sends the full space with row direction \(b^t\) onto another such space. On the coordinate row directions write \(f(a e_j^t)=L_j a\,r_j^t\). The \(r_j\)'s form a basis by surjectivity.

Applying rank preservation to \(a(e_j+e_k)^t\) shows \(L_j a,L_k a\) proportional for every \(a\), hence the invertible \(L_j\)'s are proportional (test a basis and pair sums). Absorb the scalars into \(r_j\). Similarly for \(g\), using column directions. This gives \(f(A)=LAR,\ g(B)=UBV\).

Preservation of zero products forces \(RU\) scalar by testing coordinate vectors and their pair sums. Absorb that scalar into \(V\), obtaining \(g(B)=R^{-1}BV\) and \(h(C)=LCV\) since products span. The equations lift by arbitrary invertible lifts of the three basis matrices with their actual inverses. Section 1 now gives the claim.

This proof also covers dimension one by omitting empty comparisons.

### 8.4 Data, flips and larger certificates

The appendix gives the binary factor tables from the AlphaTensor archive `factorizations_f2.npz` for sizes two through five. Its SHA-256 is `70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da`. The signed table is the [Lille catalog's Laderman tensor](https://fmm.univ-lille.fr/3x3x3.html) at parameter $l=1$.

The verifier expands the 729 signed integer entries and checks each binary scheme against the indexed multiplication target. Both programs obtain the raw tables from the appendix.

The graph uses the ordinary rank-preserving binary flips of [Kauers and Moosbauer](https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers22i.pdf). Vertices are sorted multisets, without quotienting by basis changes. For a common first factor the other pairs change as

\[
                (b,c),(d,e)\ \longmapsto\ (b+d,c),(d,e+c).
\]

Expansion proves the identity. Try every common mode and both orders, dropping results with a zero factor. This gives both choices of direction and is reversible. Each visited vertex is checked against the target and its own tangent, even though the flip preserves the binary sum. A common binary factor need not have equal lifts at the two occurrences.

| Seed or format | Products | Vertices checked | Fixed failures | Scope |
|---|---:|---:|---:|---|
| Laderman | 23 | 1 | 0 | complete component |
| AlphaTensor \(3,3,3\) | 23 | 384 | 0 | complete component |

The Laderman reduction has no pair admitting a flip. Its tangent rank is 545. The second component has 3,216 directed neighbor incidences, and its counts by tangent rank 530 through 539 are \(8,28,41,55,68,69,57,41,15,2\). Both components are traversed without a size cap.

| Square size and products | Fixed \(J\) | With arbitrary support signs | With arbitrary standard terms |
|---|---:|---:|---:|
| 4 and 47 | 2,117 fail | 2,135 fail | 3,183 lift |
| 5 and 96 | 6,836 fail | 6,856 fail | 10,561 lift |

Entries give dimensions of the allowed correction spaces and membership results. These are genuine fixed obstructions to integral lifting of the given schemes. Even changing the individual signs on the standard tensor fails, while the enlarged cancellations of lengths 111 and 221 have zero class. These examples therefore do not lower a zero-sum upper bound.

For each tangent or enlarged sign space, reduce the carry against highest-bit pivots. Put a one on the leading free bit of the nonzero remainder and set other free bits to zero. Solve for pivot bits in increasing order to annihilate the rows. This produces an explicit detector pairing to one with the carry. The sign detectors also annihilate every standard coordinate.

They therefore pair to one with the carries for every independent sign assignment.

The certificate stores each mask as a decimal integer. Bit $i$ corresponds to tensor coordinate $i$, with the last mode varying fastest. Its sign-space detectors apply to the stated independent-sign allowance, and §8.3 applies separately to the full mode orbit. Free standard terms admit lifts because their derivatives enlarge the correction space further.

## Independent calculations

The oracle reads the raw factor tables from the appendix. It independently derives the two witness lengths, ranks and pairings by integer contraction. For the large square schemes and the minimal failures it computes its own separating forms using lowest-coordinate pivots. It checks all partials and every standard sign column for the sign detectors. The two masks for a given correction space can differ.

For two-by-two multiplication the oracle marks complete orbits of three slices in reverse colexicographic order. It obtains 638,536 orbits, of which 106,999 nonzero forms pass the first-span test. The target appears without obstruction in 2,263 of these. The primary counts come from the larger cover of §8.1.

The oracle also enumerates the seven-product schemes and generates the 36-element orbit by actual basis changes.

The oracle checks the two flip components by a depth-first traversal. It reconstructs the marked binary counts from relation rows of the pair matrix and checks all 581,653 prescribed targets.

For order seven it uses a spanning forest of parameter edges to enumerate the 249 patterns and 13,986 moving models. It checks the affine correction test at the maximal fixed spaces and enumerates all 4,096 fixed-mode cases.

The primary run checks every projected fixed-space target mentioned in §6.2. For the ternary lower bound the oracle derives the shape table and reproduces the 82-system rank-five row. It solves the common lift equations in primal coordinates with explicit slack variables. The oracle also uses this solver on constructed pair spaces of several ranks.

The primary run supplies the remaining seven exhaustive pair-space rows, including both rank-eight rows.

## Reproduction

Run these commands on Linux with Python 3.11 or newer. Both scripts use only the standard library and the appendix.

```sh
python3 -I -B verify_witt_fmm_bridge.py
python3 -I -B independent_oracle.py
TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check
```

## Factor tables

```json
{
  "A2": [[12,12,12],[4,15,2],[2,4,15],[14,14,14],[1,1,1],[15,2,4],[10,10,10]],
  "A3": [[65,73,65],[325,64,4],[195,8,4],[69,77,69],[6,8,7],[22,333,66],[54,448,2],[5,5,13],[30,133,10],[27,149,8],[40,128,50],[9,146,8],[32,256,386],[288,434,256],[416,178,280],[8,4,130],[128,146,288],[16,32,216],[360,2,32],[432,48,24],[64,4,325],[424,130,56],[18,365,64]],
  "A4": [[4,256,19],[100,2192,4098],[84,1029,258],[68,3477,2],[1,1,261],[257,923,4],[1281,770,20],[871,144,4096],[12290,69,264],[24578,800,24],[8194,885,8],[12375,5,256],[25863,768,16],[4096,12358,3080],[36872,12290,3288],[32776,29698,3240],[769,152,4100],[39432,12288,34000],[2568,12320,49364],[2056,47136,49252],[32,22720,40962],[168,20544,43778],[49160,21504,2984],[49240,1024,800],[18472,22560,32800],[1024,39426,100],[136,53320,42498],[152,36872,30210],[27144,32,32912],[49320,20480,35616],[8,4096,31711],[3080,38912,28772],[4368,14,1024],[12456,64,35072],[34944,57344,33824],[3176,2048,12320],[17472,3584,32],[8736,224,32768],[2,16,4105],[3224,36864,29728],[16384,22048,168],[16,37900,1538],[920,8,21504],[4744,12360,33792],[512,12456,49156],[33816,37890,1056],[38152,2,1104]],
  "A5": [[64,256,327682],[196672,12416,264192],[589888,10485824,262208],[98368,536,2359296],[32,8,2686976],[5242912,12292,526336],[65600,10499032,262144],[128,8192,100352],[133,16408,2129920],[132,10513720,32768],[148,10487808,32832],[17825824,10485762,524352],[134,1312,32770],[18416372,10485760,64],[1048608,10498351,524288],[3145760,289,524290],[512,8388608,196672],[16896,30421304,131072],[18944,1048864,131074],[20992,4206592,133120],[116453,24,2097152],[5460704,12288,2048],[17920,16777240,2228224],[4096,5002240,136192],[12544,802816,7476224],[9472,393220,21125120],[1,344083,17858560],[3164902,288,2],[265,327682,17859168],[264,17629186,17858720],[280,17563648,7372960],[12583177,327680,16778848],[12583168,329728,542304],[8388864,4655104,542336],[25166080,4587520,547456],[8397064,32768,1],[6150,128,135172],[8396808,720896,16778368],[25175296,393216,16799872],[1024,17170453,21102592],[3146753,513,21102596],[2,1632,32777],[4102,1152,136196],[3145728,1,21102614],[2048,1049248,131076],[98306,513,5406733],[3247107,512,15892493],[2162690,1049633,8],[2293760,1152,540696],[2686978,1048640,32809],[19464210,1048576,32801],[2097152,225,524312],[6488064,1024,540688],[16777216,7733250,524928],[16795648,1048640,557745],[16778504,17170434,16777344],[8448,966660,21107712],[16,20711424,32800],[32768,534,25427968],[1082369,344594,16777216],[18892800,64,525144],[5285120,344068,25436160],[524288,23068736,262528],[17317888,19662912,128],[25710848,4982784,270720],[541976,16777216,8651008],[12568,786432,7341184],[12583188,2048,1120],[256,262144,8116832],[8192,32768,21107717],[262144,884736,8],[6,1024,136199],[4194304,334852,540672],[8388608,32768,17],[17858825,2,16777792],[262144,851968,8651016],[19482624,64,33129],[3148803,512,11567113],[8392976,4786180,1024],[98307,1,5406725],[32768,2,25428800],[17688,16777216,14942592],[25841920,2048,270592],[196608,128,550936],[8400913,333956,1024],[25972992,786432,270592],[131072,22656,270336],[262144,720896,8192],[12549,16384,11804672],[5547264,327680,8658944],[5411845,16384,8658944],[18432,1048576,557751],[25186560,4194304,276864],[5252352,4,25454592],[8396821,6272,1024],[256,32768,21107715]],
  "LAD": "0000+-000 0000+-000 0000+-000 0000+00+0 0000+00+0 0000+00+0 00000000+ 00000000+ 00000000+ 00000-000 +0-0+-++- 0000000+0 -0+0-+--+ 0000000+0 00000+000 0000000+0 00000+000 -0+0-+--+ 0000-+0-0 0000+-0+0 0000+-0+0 +0-000000 0+-000000 000+0-000 +00000+00 0+00000+0 000+00+00 00+000000 0-+-0+--+ 000000+00 000000-00 00+000000 0+-+0-++- -0+000-00 0+-0000+0 000+0-+00 000+0-000 +0-000000 0+-000000 000+00+00 +00000+00 0+00000+0 0-+-0+--+ 000000+00 00+000000 000-0+-00 +0-000+00 0+-0000+0 0-+0000-0 000+0-+00 +0-000+00 0+-000000 000+0-000 +0-000000 0+00000+0 000+00+00 +00000+00 0000+0000 000+00000 0+0000000 000+00000 0+0000000 0000+0000 +00000000 +00000000 +00000000 0+0000000 0000+0000 000+00000"
}
```
