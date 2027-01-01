# Unrestricted zero-target Witt carries

## Verdict

N0 marks elementary background or an explicitly identified input. N1 marks a proof here, including finite computations. N2 marks an open question. These labels make no claim of bibliographic novelty.

| Status | Statement |
|---|---|
| N1 proved | **\(13\le L_3^*\le32\)**. In fact no ternary obstruction exists in \(3\times4\times k\) at any length. |
| N1 proved | With a binary mode of dimension at most three the sharp minimum is **28**. The other two dimensions must both be at least seven. |
| N0 input and N1 upper certificate | \(16\le L_2^*\le28\). The lower endpoint is supplied. The binary shape table also uses the supplied all-length \(4\times4\times k\) result. Neither input is claimed as independently verified here. |
| N1 proved | For both primes a shortest obstruction has \(L\ge a+b+c\). All connected pair spans of rank \(a+b\) in the boxes below lift coherently. |
| N1 proved | The ternary plane-diagonal class defined below has minimum 32. Explicit diagonal detectors certify both upper bounds. |
| N2 open | No improvement to either upper bound is established. Length 13 ternary and length 16 binary remain undecided. No proposed shorter witness is certified. |

All results concern **zero target**. For a prescribed lift of a nonzero tensor, subtract that target before dividing by the prime. The zero-target bounds do not carry over by that substitution.

## 1. Derivative and reduction (N0, N1)

Use column vectors and write \(xy^t\) for a pair. For any prime, expanding the factors modulo \(p^2\) gives the derivative in the question. The condition is \(-\kappa\in\operatorname{im}D\). Changing any integer lift of a factor changes the carry by a derivative. By finite-dimensional duality an obstruction is exactly a trilinear form \(P\) satisfying, term by term,
\[
 P(-,b_i,c_i)=P(a_i,-,c_i)=P(a_i,b_i,-)=0,
 \qquad \sum_i\widetilde P(\tilde a_i,\tilde b_i,\tilde c_i)/p\ne0\pmod p .
\]
The three equalities follow by varying one correction independently. Conversely they kill the sum of every such variation. The last sum is independent of the lift of the coefficients of \(P\) by cancellation. Thus every term is a singular point of the same trilinear equation, and the divided evaluations must detect a linear relation among those points. Singular points alone are insufficient. This explains the need for three simultaneous incidence conditions.

Restrict to the factor spans. Coordinates can be changed, projected, included, and rescaled with their linear maps lifted to the integers. For a detector factoring through a projection, pairing after projection agrees with pairing before projection, by choosing those lifted maps. In particular one can remove a detector radical by quotienting. Minimize length first, then the sum of span dimensions. No term is zero and the detector has zero radical in each mode. The same argument works in any downward closed collection of shapes.

Write \(W=\langle a_i b_i^t\rangle\), \(r=\dim W\), and \(a,b,c\) for the dimensions. The rows of the third factor matrix belong to the relation space of the pairs. The third slices of the detector lie in \(W^\perp\). Hence
\[
                  r+c\le L,\qquad r+c\le ab
\]
where the second inequality uses the secondary minimization. The first does not. For a shortest obstruction the pair configuration is connected, meaning there is no nontrivial direct sum partition of its vector span by its points. Otherwise each part separately cancels and at least one part has nonzero pairing. Taking **all** projective rank-one matrices in \(W\), denoted \(R(W)\), preserves connectedness since adding a nonzero point in the span attaches it by a minimal dependence (a circuit). Repeated pairs need no special restriction.

Call a lift coherent if a free rank-\(r\) summand lifting \(W\) contains lifted rank-one representatives of all of \(R(W)\), with one lifted vector per projective factor in each mode. Such a lift suffices for every third mode. Use unit scalings for the given pair representatives, lift each third-coordinate relation freely on the nonbasis pairs, and solve for its basis coefficients in the lifted basis. Independence modulo \(p\) guarantees a unit minor and the prescribed reductions. This argument avoids any replacement of terms that might lose a derivative condition.

## 2. Small modes

Normalize the first factors projectively as \(s\), moving scalars into another factor. Put \(M_s=\sum_{i:a_i=s} b_i c_i^t:C^*\to B\) and \(P_s:B\to C^*\) for the slice. Then
\[
 \sum_s s\otimes M_s=0,\quad P_s M_s=M_s P_s=0,\qquad
 \operatorname{tr}(P_i M_s)=0
\]
where \(P_i=P_{e_i}\). The last identity holds even on each summand. For the pairing one may use any **rank factorization** lift of \(M_s\). Indeed the original factors are killed on both sides by \(P_s\). Rank factorization uses subspaces of those same kernels. Lift bases of the two kernels and express both sets of factors there. Their product sums differ by \(p\) times a matrix inside the lifted kernel rectangle, which pairs to zero after division. Changing the individual vector lifts also costs zero. This is a pairing argument only.

For the ternary two-dimensional mode take \(s=e_1,e_2,(1,1),(1,-1)\). The two coordinate functions span the relation space since \(\sum ss^t=0\). Thus \(M_s=s_1M_1+s_2M_2\). Products \(P_iM_i,M_iP_i\) vanish, and interchanging distinct neighboring indices in alternating products negates the product, by using \(s=(1,1)\). All products of length three vanish. Order bases by the filtration by images of paths of increasing length, separately at the two spaces. All arrows strictly increase the filtration index. Each \(M_s\) can be rank-factorized with that same zero pattern and lifted, so every trace against lifted slices respecting the pattern is zero. In detail, choose image bases adapted to the nested images of the filtered domain, and take the coordinates of each column in that basis. This proves ternary collapse for a mode of dimension at most two, including padding by zeros.

### Binary dimension three

Use the seven nonzero binary triples. Their relation space consists of affine functions, since the four functions \(1,s_1,s_2,s_3\) are independent and orthogonal to the three coordinates. Write
\[
 M_s=N+\sum_i s_i M_i
\]
where now \(M_i\) are coefficients. Comparing square-free coefficients on the entire cube (the identities hold at zero) gives
\[
 P_iM_i=P_iN,\quad M_iP_i=NP_i,\quad
 P_iM_j=P_jM_i,\quad M_iP_j=M_jP_i .
\]
For \(X,Y\) among \(N,M_1,M_2,M_3\) one has \(XP_iY=YP_iX\) and \(P_iXP_j=P_jXP_i\). For three indexed factors this follows by adjacent transpositions. With \(N\), for example \(NP_iM_j=M_iP_iM_j=M_jP_iM_i=M_jP_iN\), and \(P_iNP_j=P_iM_iP_j=P_jM_iP_i=P_jNP_i\).

Take a composition series of this two-space system of arrows. This just means repeatedly choosing a minimal nonzero pair of invariant subspaces and passing to the quotient. The pair of operators \((XP_i,P_iX)\) commutes with all arrows, so on a simple quotient it is zero or invertible, by its invariant kernel and image. If all products vanish there, images of the arrows form a subrepresentation killed by every arrow, so all arrows vanish. Otherwise both spaces are nonzero and some \(P_j\) is invertible. Then \(M_j=N\) and \(M_i=P_j^{-1}P_iN\). Hence \(N\) is invertible because some \(X\) is. Identify spaces by \(P_j\). Each \(P_i\) is then a commuting endomorphism of the system, being the product of the central pairs for \(NP_i\) and the inverse for \(NP_j\). The relations give \(P_i^2=P_i\), so each is zero or identity. The block has type \(u\ne0\), with
\[
 P_s=(s\cdot u)I,\qquad M_s=(1+s\cdot u)N .
\]

Use block upper triangular bases from the series. Each \(M_s\) has a rank-factorization lift that stays block upper triangular and uses the same integer lift of each active invertible diagonal block \(N\) for every \(s\). To see this, isolate all invertible diagonal blocks by upper block unitriangular row and column operations. The residual strictly upper matrix has a flag-adapted factorization as above. Lift the operations and undo them. Diagonal blocks are unchanged. Choose upper triangular lifts of the coefficient slices as well. Only diagonal blocks contribute to traces.

Let \(w_u\) be the sum of traces of the blocks \(N\) of type \(u\) modulo two. The individual trace conditions summed by group imply
\(\sum_{u\perp s}w_u u=0\) for every point. The three points on each line have just the all-ones dependence, so all seven weights coincide. The divided pairing is
\[
 \sum_u w_u\left(\sum_{s\ne0,\ s\perp u}\tilde s\cdot\tilde u\right)/2\pmod2.
\]
For Hamming weight one the inner sum is zero. For weights two and three it is twice the weight. Thus precisely type 111 contributes, forcing all weights to be one.

Each \(M_s\) therefore has rank at least three. Suppose its group has only three terms. Its rank is three and its image has the three active one-dimensional diagonal constituents, each with \(N=1\). More explicitly, intersect the image with the flag in \(B\). Each active diagonal block supplies its full dimension to the corresponding graded part, so equality of total dimensions leaves no others. On this image the commuting \(M_sP_i\) have three distinct joint diagonal characters, the three vectors \(u\perp s\). They are simultaneously diagonalizable. Indeed split into generalized zero and one eigenspaces of each commuting operator in succession (coprime factors of its characteristic polynomial). The dimensions of the resulting pieces are the character multiplicities in the flag, all one.

The three \(b\)'s are an image basis. Their dual functionals on the image can be written \(f_j\) with \(f_j M_s=c_j^t\). Thus \(f_j M_sP_i b_j=0\) for every \(i\). In the joint eigenbasis the coordinatewise products of \(f_j,b_j\) give a dependence on the three characters. Their sum is \(f_j b_j=1\), so all three products equal one. Every basis vector would be the same all-ones vector, impossible. At least four terms are needed at each point. Moreover all seven types require nonzero blocks on both sides, so the other two spans each have dimension at least seven. Thus every binary 3 by 6 by k cancellation lifts, at every length. This gives **28**, and includes smaller first modes by padding.

## 3. Connected spans and the equality case

For the rest of the proof \(p=2,3\). Set \(e(W)=r-a-b+1\). A connected flat here means a subspace generated by a connected set of rank-one points, with every rank-one point in the subspace included. Single points count. Choose a proper connected flat \(V\) of maximum rank, when \(r>1\). Write \(x,y\) for the dimension increases of the two factor spans from \(V\) to \(W\).

There is a minimal dependence modulo \(V\) of outside points with nonzero sum in \(V\). Indeed the outside span meets \(V\) by connectedness, and every relation modulo \(V\) is a sum of circuit relations by successive support elimination. Absorb nonzero coefficients and write
\[
                 P_1+\cdots+P_k=M\in V,\qquad M\ne0.
\]
The points extend \(V\) to a connected flat. Express \(M\) in an independent subset of old points with all coefficients nonzero. Together these and the outside points make a circuit by minimality modulo \(V\). Hence the extension is all of \(W\) and \(r-\dim V=k-1\).

Write \(t=\operatorname{rank} M\). The two outside factor spans have dimensions \(x+i,y+j\) with intersections of dimensions \(i,j\) with the old spaces. Both intersections contain the corresponding spaces of \(M\), so \(i,j\ge t\). Factoring the sum through a space of dimension \(k\) gives \(t\ge x+i+y+j-k\) by rank-nullity. Consequently
\[
       k\ge x+y+t,\qquad e(W)-e(V)=k-1-x-y\ge t-1.
\]
Induction from one point gives \(e\ge0\).

**The outside points when \(k>2\).** No two have proportional images modulo \(V\), since this would give a connected extension by one rank. No outside point shares a factor with an old point, by the line they would generate. Write another outside point as \(Q=\sum d_iP_i+H\), \(H\in V\). If a value \(d\) occurs twice, subtract it from the coefficients. Then \(H+dM\) must vanish. Otherwise a proper connected extension results, using \(Q\) and at most \(k-2\) of the independent remaining points modulo \(V\). So at most one value repeats. With a repeated value the point is a combination of at most two actual \(P_i\)'s. A new rank-one point on their line would force a shared factor, and replacing the two by their sum would give a shorter circuit modulo \(V\) with nonzero old sum. This is impossible. Without repetition the only possibility is \(p=3,k=3\), with at most one more point since the quotient has four directions. In this case any three images are a circuit. If two outside points shared a factor, their entire four-point line would exhaust the outside points and span a complement disjoint from \(V\), impossible. Thus in every case all outside factors are distinct in each mode.

**When \(e(W)=e(V)\).** Here \(t=i=j=1\). The old rectangle and the rectangle of the outside circuit meet just at the line of \(M\). For \(k=2\) the extension adds a line of rank-one points through \(M\), growing one factor space by one. The entire fiber at the unchanged factor grows by this direction. There are no other new rank-one points, by projection to the new coordinate. For \(k>2\) the outside points together with \(M\) form a circuit with distinct factors. The exceptional fourth outside point for \(k=3\) cannot occur. The circuit rectangle would have dimensions \(2,2\) since both factors have at least two dimensions and their sum is four. Five points with distinct first factors are impossible over \(\mathbb F_3\).

The line extension lifts coherently by extending the old fiber by a lifted independent direction. In the circuit case the outside column and row spaces can be lifted with bases extending the two lifted directions of \(M\). In those spaces lift the \(k\) summands so their sum is exactly the chosen lift of \(M\) modulo \(p^2\). Indeed the derivative of matrix summation is onto the whole rectangle because the outside first factors span it in that mode. No new factor is used elsewhere. The lifted old span and the first \(k-1\) new pairs then give the required free summand. This also proves the following more general fact.

**Single attachment rule.** When \(k>2\) and there are just \(k\) outside points, it suffices that \(V\) lift coherently with one chosen matrix \(M\) lifting in it as a product of rank \(t\) factors. Extend those factor spaces to lifts of the outside spaces and use the same surjectivity. Rank one is automatic. For the computations only rank two requires a test.

It follows that all connected spans with \(e=0\) lift coherently, including the case when \(V\) is a point. Therefore in a shortest obstruction every pair satisfies \(r\ge a+b\), proving \(L\ge a+b+c\).

## 4. Reproducing the finite proofs

The verifier uses little-endian base-\(p\) vector indices and the smaller of \(v,-v\) for projective representatives. Binary matrices use one bit plane. Ternary matrices have disjoint bit planes for entries 1 and 2. Addition implements the four possibilities of a zero operand, cancellation, two ones, or two twos. Negation swaps planes. All elimination, including division of a genuine integer carry, is exact.

### Linear test

Given the points of a flat, keep every point with two repeated factors and every isolated point. In each nontrivial fiber retain enough of the points with private opposite factors to span the fiber together with the already retained points. This is `trim`. A private vector omitted in this procedure can be lifted as a combination of the retained lifted vectors with that common factor. It has no other constraint.

For the retained pairs \(X_j=u_jv_j^t\), take fundamental relations \(h\) against a greedy basis. Each gives the equation in the matrix quotient modulo the original span
\[
 \sum_j h_j(\delta u_j v_j^t+u_j\delta v_j^t)
       =-\left(\sum_j\tilde h_j\tilde u_j\tilde v_j^t\right)/p\pmod W .
\]
Use one variable vector per distinct projective factor. Variations at coordinate unit vectors may be set to zero by a common infinitesimal change of basis. The quotient is correct because the relation coefficients may be corrected by arbitrary multiples of \(p\). Solving the equations makes every retained point a combination of the lifted basis. Conversely membership supplies those corrected coefficients. `relations` keeps elimination coefficients, `solve` packs one block per relation, adds contributions to shared variables in the field, and tests membership of the stacked right side in the column span. A global minus sign is immaterial. In a rank-two test append two fresh pairs summing to \(M\), use just their additional relation modulo the old span, and give them private variables. The first lies outside the span and the second completes their single additional relation.

Here are the reductions used in the enumeration.

* A **leaf** occurs if outside a fiber \(A'\otimes y\) all first vectors lie in a proper subspace of the first space (or with roles reversed). Choose a hyperplane containing them and delete one independent fiber direction. The remaining flat is connected. Indeed the remaining nonzero fiber is connected, and the deleted points attach only to its component, because the extension is the direct sum as vector spaces of the old span and one new \(x\otimes y\). The fiber is nontrivial before deletion by connectedness. This reduces to the line extension already proved. This shortcut is only used for ordinary coherence, never for a distinguished rank-two matrix.
* To test every projective rank-two \(M\in V\), split it as two independent rank-one matrices. If both belong to \(V\), coherence is enough. Otherwise they lie in the same projective nonzero coset modulo \(V\), and their relative coefficient is forced. Enumerate all such pairs and discard duplicates up to sign. Any one decomposition of each \(M\) suffices. This is `ranktwo`.
* For a hyperplane extension in unchanged dimensions, group all projective rank-one points outside \(V\) by their projective residue modulo \(V\). A connected extension has at least two in its group. Add a whole group. The optional pruning in `unique` identifies groups by actual invertible transformations fixing every old fiber as a set. The maps fix a subspace pointwise and send the remaining basis direction to another vector outside that subspace. The code also checks the fiber images. `iso` discards a configuration only after constructing invertible linear maps on both factor spaces taking all its pairs into a set of equal size. It extends partial linear maps one independent direction at a time, trying both signs when needed. Color tests only restrict which matches are tried. Failing to recognize an equivalence would just cost extra work.

### Generating the zero-excess flats

The equality argument shows that these flats can be made by adjoining a projective line or a circuit through one old point with new directions independent modulo the old factor spaces. The latter circuit together with its common point has no further points in its rectangle, since that rectangle meets the old one in just the common pair and we have classified the outside points. `spaces` glues these pieces at all choices of points. For a projective line one can use any fixed point on the line by transitivity. The same holds for a full one-mode fiber. In a line extension take all sums in the enlarged fiber. In the distinct-factor circuit case take the union. The two ambient embeddings are unique up to linear changes preserving the old spaces since only one direction in each mode is identified.

For dimensions \(a,b\) a distinct-factor circuit of zero excess has length \(a+b\). Put its first columns in the form \([U\mid I_a]\), rescaling each projectively. Absorb dependence coefficients in the second columns. Their row space is exactly the kernel, so the second columns can be taken as \([I_b\mid -U^t]\). Thus the columns of \(U\) are distinct projective vectors of weight at least two, and each row has at least two nonzeros. `atoms` checks the span and the full set of points. The same restrictions apply to a distinct-factor spanning circuit of excess one with \(b+1\) nonbasis columns, since a row with just one nonzero would force proportional second factors.

For both constructions `reps` takes unordered sets modulo coordinate permutations and signs. Choose a basis minimizing the sum of weights of the remaining columns. On replacing unit \(i\) by \(x\) with \(x_i\ne0\), the departing unit has weight equal to the previous weight of \(x\). A different column \(y\) with \(y_i\ne0\) now has weight \(1+\mathrm{wt}(y-(y_i/x_i)x)\). Thus the one-exchange pruning cannot remove all representatives. The code tries the two possible ratios by comparing nonzero entries.

### Excess one

For every componentwise subshape of the following boxes, including transposes, **all connected pair spans of rank \(a+b\) lift coherently**.
\[
        p=2:\ (4,6),(5,5),\qquad p=3:\ (3,5),(4,4).
\]
Induct on rank. A growth step preserving excess uses the equality argument. Otherwise the maximum proper connected flat \(V\) has excess zero. If \(k=2\) the factors do not grow. Use the hyperplane test above, skipping leaves by induction. If \(k>2\) and the outside points are exactly the circuit modulo \(V\), use the single attachment rule with \(t\le2\). All smaller zero-excess flats needed for that rule undergo the rank-two check. A one-dimensional mode in \(V\) precludes rank two.

The only further case is four outside points in characteristic three with \(k=3\), \(x+y=1\). Assume the first mode grows. Project the quotient to the new first coordinate, yielding a map into the second factor space. It has rank two. Otherwise three or more outside points have the same second direction. Consequently the four second directions are a projective line, all absent from \(V\). By a shear and scaling of the new coordinate the first two points have form
\[
               e\otimes u,\qquad(e+w)\otimes v
\]
with \(w\) nonzero and projectively normalized in the old space. For the direction of \(u\pm v\) to occur, the residue of \(w\otimes v\) must be, up to sign, a residue of \(z\otimes(u\pm v)\) for some nonzero old \(z\), by subtracting the first two points with the appropriate signs. `extra3` checks these necessary conditions, then constructs the entire flat and tests it. When all four are required one need only choose the two smallest directions on the line. For just three outside points the same projection still has rank two. Rank one would make at least two second factors equal. Use any available pair and either sign. With a one-dimensional old first mode all second directions already occur. The search at \((3,5)\) also includes the orientations needed for the smaller \((3,4)\) cases of both boxes.

### Excess two in ternary dimensions 3 by 4

We prove coherence for connected spans of ranks seven and eight in \((3,3),(3,4)\) respectively. Smaller excess-two cases are \((2,3)\) with full span and \((2,4)\) with a hyperplane, tested by the two possible ranks of its nonzero normal. This suffices for growth steps preserving excess. The three other cases are handled below.

1. If \(k=2\), test all hyperplane extensions of connected excess-one flats in the same dimensions.
2. With exactly \(k>2\) outside points use the single attachment rule. For \(V\) of excess one, rank-two tests are run on the smaller catalogs. For \(V\) of excess zero, \(k=3+x+y\). If \(t=3\), the first dimension is full in \(V\) and in the column space of \(M\). Every lift of \(M\) in a lifted \(V\) already factors through dimension three, by taking the left factor to be the identity. Rank two uses the earlier tests. In particular the zero-excess \((3,4)\) case was included.
3. For four outside points with \(k=3\), an excess-one \(V\) gives one new direction, handled by `extra3`. With zero-excess \(V\) neither factor grows. The four nonzero projective quotient directions have unique rank-one representatives with unused, distinct factors. `four` takes each pair of singleton cosets and looks up the sum and difference directions. Taking the two smallest residues suffices.

Here is a completeness proof for the auxiliary excess-one catalogs used in this enumeration. Their rank \(r=a+b\) is at most seven. The \((2,2)\) flat is full, and \((2,3)\) is a hyperplane classified by its normal rank. For the other cases take a maximum proper connected flat as before.

* A connected hyperplane is obtained either in unchanged dimensions from a zero-excess flat or by a line extension of a smaller excess-one flat. Both are included. If there is a spanning circuit with a repeated factor, combining those two points in its dependence gives a circuit of rank \(r-1\), a connected hyperplane. The sum is nonzero and minimality follows by re-expanding any shorter relation.
* For a distinct-factor spanning circuit put the first columns in the form \([U\mid I_a]\) with \(b+1\) nonbasis columns. The second columns have form \([Z\mid -ZU^t]\) with \(Z\) of rank \(b\). Choose the last nonzero position in the unique relation of the columns of \(Z\). All other columns form a basis and the omitted column is a combination of just the preceding columns. `spanning` tries all these combinations.
* In the absence of both cases, the circuit constructed from the \(k\) outside terms and an independent expression of \(M\) in \(V\) has rank at least \(k\) and at most \(r-k+1\) by maximality. So \(k\le4\). For \(k=4\) necessarily \(r=7\) and the expression of \(M\) has just one term. The circuit would have five distinct factors in each mode. Both factor dimensions are then at least three over \(\mathbb F_3\), impossible for a cancelling five-term matrix sum since the two row spaces are orthogonal. Thus \(k=3\).
* If one factor grows by one, use the three-point version of `extra3`. If the excess stays one then \(x+y=2\), and the new piece is a \((2,2)\) four-point circuit as in the equality case. Its common point can be fixed in its own coordinates. Indeed its four first directions exhaust the projective line and the other four are their projective images, for the kernel construction in these dimensions, or equivalently by the invertible bilinear normal of the hyperplane. The projective group acts transitively. Both orientations of square catalog entries are included.

This exhausts the catalogs without presuming a connected hyperplane exists.

### Exact counts

Each row is a run count, not a claim about the number of inequivalent configurations. All test failures are zero. For E1 the columns after the dimensions count circuit pieces, zero-excess templates, hyperplane tests, extra rank-two tests on those templates, and exceptional four-point tests growing one dimension. The latter two columns count tests at the **old** shape and are recorded as zero at the maximal boxes, since no larger shape in the corresponding box needs them. The \(3,4\) ternary row includes growth in either mode.

| p | a | b | Pieces | Templates | Hyperplanes | Rank two | Four points |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 2 | 0 | 1 | 1 | 0 | 0 |
| 2 | 2 | 3 | 0 | 2 | 4 | 0 | 0 |
| 2 | 2 | 4 | 0 | 3 | 10 | 4 | 0 |
| 2 | 2 | 5 | 0 | 4 | 31 | 12 | 0 |
| 2 | 2 | 6 | 0 | 5 | 67 | 64 | 0 |
| 2 | 3 | 3 | 1 | 5 | 22 | 4 | 0 |
| 2 | 3 | 4 | 1 | 11 | 88 | 23 | 0 |
| 2 | 3 | 5 | 0 | 20 | 228 | 101 | 0 |
| 2 | 3 | 6 | 0 | 36 | 795 | 472 | 0 |
| 2 | 4 | 4 | 3 | 33 | 485 | 138 | 0 |
| 2 | 4 | 5 | 4 | 89 | 1855 | 675 | 0 |
| 2 | 4 | 6 | 4 | 217 | 7009 | 0 | 0 |
| 2 | 5 | 5 | 16 | 340 | 9509 | 0 | 0 |
| 3 | 2 | 2 | 1 | 2 | 2 | 0 | 0 |
| 3 | 2 | 3 | 0 | 3 | 6 | 6 | 0 |
| 3 | 2 | 4 | 0 | 5 | 31 | 108 | 0 |
| 3 | 2 | 5 | 0 | 8 | 133 | 846 | 0 |
| 3 | 3 | 3 | 2 | 11 | 146 | 113 | 1 |
| 3 | 3 | 4 | 3 | 29 | 830 | 744 | 5 |
| 3 | 3 | 5 | 3 | 70 | 4273 | 0 | 0 |
| 3 | 4 | 4 | 18 | 137 | 8575 | 0 | 0 |

For E2 the auxiliary catalogs and checks are as follows. A dash indicates a test not needed at that shape.

| Old shape | Excess-one catalog | Extra rank two | Four points growing a mode |
|---|---:|---:|---:|
| 2 by 2 | 1 | 0 | 0 |
| 2 by 3 | 2 | 0 | 0 |
| 2 by 4 | 5 | 438 | 180 |
| 3 by 3 | 29 | 1316 | 0 |
| 3 by 4 | 188 | — | — |

| Final shape | Rank | Hyperplanes | Four points without growth |
|---|---:|---:|---:|
| 3 by 3 | 7 | 311 | 0 |
| 3 by 4 | 8 | 10563 | 612 |

## 5. Bound and exact boundary of the sieve

Order dimensions \(a\le b\le c\). A shortest ternary obstruction subject to \(a\le3,b\le4\) would have \(a=3\). For \(b=3\), \(6\le r\le9-c\le6\), excluded by E1. For \(b=4\), \(7\le r\le12-c\le8\), excluded by E1 and E2. Thus this whole class lifts. This proof minimizes within the class, so even arbitrarily large third dimensions and lengths are covered.

For \(L\le13\), the remaining ternary shapes are \((3,5,5)\) and \((4,4,4)\). The first requires length 13 and rank eight, excluded. The second requires rank at least eight and at most \(L-4\). Rank eight is excluded. Hence **\(L_3^*\ge13\)**. At length 13 all three pair ranks would have to be nine. For the binary table we additionally take the supplied \(4\times4\times k\) theorem as an input. The verifier loops over all ordered triples with \(a+b+c\le L\) and \(a+b\le r\le\min(L-c,ab-c)\), removing the proved boxes and the stated input.

| Prime | Length | Unexcluded \((a,b,c;r_{ab})\) |
|---|---:|---|
| 3 | through 12 | none |
| 3 | 13 | \((4,4,4;9)\) |
| 2 | 16 | \((4,5,5;10),(4,5,5;11),(4,5,6;10),(5,5,5;11)\) |

The binary length-16 table describes candidates for a shortest obstruction. The four entries are not existence claims. This sieve by itself also leaves \((4,5,5;10)\) at length 15, where the separately supplied lower bound applies.

## 6. Explicit coordinates, upper certificates and a restricted minimum

Let \(P\) list all triples with entries in \(0,\ldots,p-1\) whose first nonzero entry is one, in lexicographic order starting at index zero. Use \(3\times |P|\times |P|\). The detector is
\[
         \Phi_{hjk}=P_{j,h}\,[j=k].
\]
For each listed row \(i\), let \(w=\sum t_j e_j\) and \(u=\sum e_j\) over the three indicated columns \(j\). The following are the four explicit integer triples in that row.
\[
          (P_i,w,u),\qquad (P_i,t_j e_j,e_j-u)\quad(j\text{ in the row}).
\]
For binary use all seven rows and the three \(j\) orthogonal to \(P_i\), with weights one. For ternary the complete list is

| i | \((j,t_j)\) |
|---:|---|
| 0 | (1,1), (4,2), (10,1) |
| 1 | (4,2), (5,2), (6,2) |
| 2 | (3,2), (4,1), (11,2) |
| 5 | (1,1), (6,2), (12,1) |
| 6 | (1,2), (5,1), (11,2) |
| 7 | (10,1), (11,1), (12,1) |
| 8 | (3,2), (6,1), (10,2) |
| 12 | (3,1), (5,2), (12,1) |

The four matrices sum over the integers to \(\operatorname{diag}(w)\). Each column's weighted sum of first vectors is zero modulo \(p\). All occupied positions satisfy \(P_i\cdot P_j=0\bmod p\), killing both final-mode derivatives. The first derivative vanishes since a row's weighted sum of column vectors is zero and the last three terms separately have zero diagonal. In each certificate
\[
      \sum_{ij} t_{ij}(P_i\cdot P_j)/p=1\pmod p .
\]
The verifier forms the actual triples and evaluates every tensor coordinate and every derivative contraction. Reducing the integer vectors to canonical lifts preserves the answer by Section 1.

For precision, the ternary plane-diagonal class here uses this detector and requires the grouped matrices \(M_s\) to be diagonal in the displayed coordinates. The kernel and trace conditions require weights on orthogonal incidences with both weighted vector sums zero. The divided pairing depends only on these weights by the pairing argument of Section 2. The verifier performs elimination on the 52 incidence variables, finds nullity eight, and enumerates all \(3^8\) assignments using back substitution. Among those with nonzero divided pairing the smallest number of occupied rows is eight. Each nonzero row has exactly three occupied positions. Indeed any two directions on the line are independent, and a relation using all four \((1,0),(0,1),(1,1),(1,-1)\) with nonzero coefficients would force a sum or difference of the last two coefficients to vanish. Each such rank-three matrix needs at least four singular terms. With three terms both sets of factors would be bases of the coordinate support. Scale out the diagonal weights to give a decomposition of the identity. Each resulting term has constant diagonal since the original diagonal entries form a relation on the same three columns and thus are proportional to the weights. Its trace is zero in characteristic three, whereas each member of a three-term basis decomposition of the identity has trace one. This proves the restricted minimum 32.

## Reproduction

The file `verify_witt_carry_bounds.py` is standalone. It runs five independent Python workers with deterministic output order. Timing depends on CPU availability. The proof arguments above establish coverage, and the program checks the finite cases. No external dataset, scheme audit, prior result file, or numerical approximation is used.

### Standalone source

```python
from itertools import product, permutations, combinations
from functools import lru_cache
cache=lru_cache(None)
def check(x):
    if not x: raise RuntimeError('verification failed')
@cache
def coords(x):
    return tuple(x//p**i%p for i in range(n))
def num(t):
    return sum(j%p*p**i for i,j in enumerate(t))

# One field and one ambient vector size per process.
def init(q,d):
    global p,n,pts,add,neg,norm,wt,outer,pack,op
    p,n=q,d

    N=p**n
    add=[[num(x+y for x,y in zip(coords(i),coords(j))) for j in range(N)] for i in range(N)]
    neg=[num(-x for x in coords(i)) for i in range(N)]
    norm=[min(i,neg[i]) for i in range(N)]
    pts=[[x for x in range(1,p**k) if x==norm[x]] for k in range(n+1)]
    wt=[sum(bool(i) for i in coords(x)) for x in range(N)]
    def pack(t):
        return sum(1<<(i+(v%p-1)*n*n) for i,v in enumerate(t) if v%p)
    outer=[[pack(x*y for x in coords(i) for y in coords(j)) for j in range(N)] for i in range(N)]
    if p==2:
        def op(x,y): return x^y
    else:
        m=(1<<(n*n))-1
        def op(x,y):
            a,b,c,d=x&m,x>>(n*n),y&m,y>>(n*n)
            return ((a&~(c|d))|(c&~(a|b))|(b&d))|(((b&~(c|d))|(d&~(a|b))|(a&c))<<(n*n))
def minus(z):
    if p==2:return z
    return z>>(n*n)|((z&((1<<(n*n))-1))<<(n*n))
def reducev(D,z):
    for i,w in D:
        if z>>i&1:z=op(z,minus(w))
        elif p==3 and z>>(i+n*n)&1:z=op(z,w)
    return z
def basis(R):
    D=[]
    for x,y in R:
        z=reducev(D,outer[x][y])
        if z:
            i=(z&-z).bit_length()-1
            D.append((i%(n*n),z if i<n*n else minus(z)))
    return D
def cosets(a,b,R):
    D=basis(R)
    C={}
    for x in pts[a]:
        for y in pts[b]:
            z=reducev(D,outer[x][y])
            C.setdefault(min(z,minus(z)),[]).append((x,y))
    return C
def full(a,b,R):
    D=basis(R)
    # Compute inverse images of zero using the b unit images
    S=[]
    for x in pts[a]:
        L=[reducev(D,outer[x][p**j]) for j in range(b)]
        V=[0]
        for z in L:
            h=len(V)
            g=[op(i,z) for i in V]
            S.extend((x,h+t) for t,v in enumerate(g) if not v)
            V+=g+([op(i,minus(z)) for i in V] if p==3 else [])
    return tuple(sorted((x,norm[y]) for x,y in S))
def tr(R):return tuple(sorted((y,x) for x,y in R))
def linear(images):
    f=[0]
    for x in images:
        g=[add[i][x] for i in f]
        f+=g+([add[i][x] for i in g] if p==3 else [])
    return f
def extend(f,x,y):
    return {add[i][u]:add[j][v] for i,j in f.items() for u,v in ([(0,0),(x,y)] if p==2 else [(0,0),(x,y),(neg[x],neg[y])])}

# Circuit normal forms.
def reps(a,b):
    # monomial orbits of unordered nonbasis sets
    G=[]
    for perm in permutations(range(a)):
        for signs in product((1,-1) if p==3 else (1,),repeat=a-1):
            G.append([norm[x] for x in linear([s*p**i if s==1 else neg[p**i] for i,s in zip(perm,(1,)+signs)])])
    allowed=[x for x in pts[a] if wt[x]>=2]
    seen=set()
    for U in combinations(allowed,b):
        if U in seen:continue
        if min(sum(coords(x)[i]!=0 for x in U) for i in range(a))<2:continue
        seen.update(tuple(sorted(g[x] for x in U)) for g in G)
        for x in U:
            if any(sum(wt[add[y][x] if coords(y)[i]!=u else add[y][neg[x]]]-wt[y]+1 for y in U if y!=x and coords(y)[i])<0 for i,u in enumerate(coords(x)[:a]) if u):break
        else:yield U
@cache
def atoms(a,b):
    if a>b:return [tr(R) for R in atoms(b,a)]
    if a==1:return [tuple((1,y) for y in pts[2])] if b==2 else []
    out=[]
    for U in reps(a,b):
        R=tuple([(x,p**i) for i,x in enumerate(U)]+[(p**i,norm[num(coords(x)[i] for x in U)]) for i in range(a)])
        if len(basis(R))!=a+b-1:continue
        S=full(a,b,R)
        if len(S)==a+b:insert(out,S)
    return out
@cache
def profile(X):
    D={}
    for x in X:D[x]=D.get(x,0)+1
    return {x:(D[x],tuple(sorted(D[y] for y in D if x!=y and norm[add[x][y]] in D))) if p==2 else (D[x],tuple(sorted(D[y] for y in D if x!=y and (norm[add[x][y]] in D or norm[add[x][neg[y]]] in D)))) for x in D}
def info(R):
    A,B=(profile(tuple(sorted(X))) for X in zip(*R))
    return (tuple(sorted((A[x],B[y]) for x,y in R)),A,B,set(R))
def iso(R,I,J):
    _,A,B,E=I
    _,C,F,H=J
    def rec(f,g):
        for x,y in R:
            if x in f and y in g and (norm[f[x]],norm[g[y]]) not in H:return False
        opts=[(sum(v==w for w in K.values()),i,x) for i,(D,K,h) in enumerate(((A,C,f),(B,F,g))) for x,v in D.items() if x not in h]
        if not opts:return True
        _,i,x=min(opts)
        D,K,h=(B,F,g) if i else (A,C,f)
        for y in K:
            if K[y]!=D[x] or y in h.values():continue
            for u in ([y,neg[y]] if p==3 and len(h)>1 else [y]):
                hh=extend(h,x,u)
                if all(D.get(t)==K.get(norm[z]) for t,z in hh.items() if norm[t]==t):
                    if rec(f,hh) if i else rec(hh,g):return True
        return False
    return rec({0:0},{0:0})
def insert(out,R):
    I=meta(R)
    for S in out:
        J=meta(S)
        if I[0]==J[0] and iso(R,I,J):return
    out.append(R)
meta=cache(info)
@cache
def glue(a,x,b,y):
    i=next(i for i,z in enumerate(coords(y)) if z)
    L=[p**j for j in range(a,a+b-1)]
    L.insert(i,0)
    u=add[x][neg[linear(L)[y]]]
    L[i]=u if coords(y)[i]==1 else neg[u]
    return [norm[z] for z in linear(L)]
@cache
def spaces(a,b):
    if a>b:return [tr(R) for R in spaces(b,a)]
    if a==1:return [tuple((1,y) for y in pts[b])]
    out=atoms(a,b).copy()
    for i in range(1,a+1):
        for j in range(1,b+1):
            if (i,j) in ((1,1),(a,b)):continue
            for S in atoms(a-i+1,b-j+1):
                for R in spaces(i,j):
                    for x,y in (R[:1] if min(i,j)==1 else R):
                        for u,v in (S[:1] if min(a-i,b-j)==0 else S):
                            f,g=glue(i,x,a-i+1,u),glue(j,y,b-j+1,v)
                            T=set(R)|{(f[s],g[t]) for s,t in S}
                            if i==a or j==b:
                                U={v for u,v in T if u==x} if i==a else {u for u,v in T if v==y}
                                for c in U:
                                    for d in U:
                                        for e in (norm[add[c][d]],norm[add[c][neg[d]]]):
                                            if e:T.add((x,e) if i==a else (e,y))
                            insert(out,tuple(sorted(T)))
    return out

# Fundamental relations, then the simultaneous tangent equations.
def relations(R):
    D=[]
    H=[]
    for j,(x,y) in enumerate(R):
        z=outer[x][y]
        c=[0]*len(D)
        for t,(i,w,v) in enumerate(D):
            k=((z>>i)&1)-((z>>(i+n*n))&1)
            if k:
                z=op(z,minus(w) if k==1 else w)
                for h,m in enumerate(v):c[h]=(c[h]-k*m)%p
        if z:
            i=(z&-z).bit_length()-1
            D.append((i%(n*n),z if i<n*n else minus(z),c+[1] if i<n*n else [(-k)%p for k in c]+[p-1]))
            H.append(j)
        else:yield [(j,1)]+[(i,t) for i,t in zip(H,c) if t]
def solve(a,b,R,extra=None):
    # An optional rank-two constraint uses two fresh summands.
    D=basis(R)
    cols={}
    target=0
    rel=list(relations(R))
    if extra:
        S=R+extra
        rel.append(list(relations(S))[-1])
    else:S=R
    for l,L in enumerate(rel):
        err=pack(sum(k*coords(S[i][0])[u]*coords(S[i][1])[v] for i,k in L)//p for u in range(n) for v in range(n))
        target|=reducev(D,err)<<(l*n*n*2)
    if not target:return True
    used=[{p**i for i in range(a)},{p**i for i in range(b)}]
    red={}
    for l,L in enumerate(rel):
        tmp={}
        for i,k in L:
            x,y=S[i]
            for t,(z,d) in enumerate(((x,a),(y,b))):
                if i<len(R) and z in used[t]:continue
                for h in range(d):
                    w=outer[p**h][y] if not t else outer[x][p**h]
                    if w not in red:red[w]=reducev(D,w)
                    w=red[w]
                    if not w:continue
                    w=w if k==1 else minus(w)
                    key=t,z if i<len(R) else -i,h
                    tmp[key]=op(tmp[key],w) if key in tmp else w
        for key,w in tmp.items():cols[key]=cols.get(key,0)|(w<<(l*n*n*2))
    if p==2:
        B={}
        for v in cols.values():
            while v:
                i=v.bit_length()
                if i not in B:
                    B[i]=v
                    break
                v^=B[i]
        while target:
            i=target.bit_length()
            if i not in B:return False
            target^=B[i]
        return True
    m=sum(((1<<(n*n))-1)<<(2*n*n*l) for l in range(len(rel)))
    def negv(x):return ((x&m)<<(n*n))|((x>>(n*n))&m)
    def plus(x,y):
        a,b,c,d=x&m,(x>>(n*n))&m,y&m,(y>>(n*n))&m
        return ((a&~(c|d))|(c&~(a|b))|(b&d))|(((b&~(c|d))|(d&~(a|b))|(a&c))<<(n*n))
    B={}
    for v in list(cols.values())+[target]:
        while v:
            u=(v|(v>>(n*n)))&m
            i=(u&-u).bit_length()-1
            if not (v>>i)&1:i+=n*n
            if i not in B:
                s=n*n if (i//(n*n))%2==0 else -n*n
                B[i],B[i+s]=negv(v),v
                break
            v=plus(v,B[i])
    return not v
@cache
def span(X):
    if not X:return frozenset([0])
    x=X[-1];U=span(X[:-1])
    if x in U:return U
    return U.union((add[i][x] for i in U), (add[i][neg[x]] for i in U) if p==3 else ())
def leaves(a,b,R):
    for i,d in enumerate((a,b)):
        F={}
        for t in R:F.setdefault(t[1-i],[]).append(t[i])
        for y,X in F.items():
            if len(X)<2:continue
            U=span(tuple(sorted({t[i] for t in R if t[1-i]!=y})))
            if len(U)<p**d:yield i,y,U
def skip(Q,L):
    return any(all(t[1-i]==y or t[i] in U for t in Q) for i,y,U in L)
@cache
def autos(d,X):
    # only test maps fixing each fiber as a set
    for_gen=[]
    for T in X:
        U=span(tuple(sorted(set().union(*[set(V) for V in X if V!=T]))))
        if len(U)==p**d:continue
        x=next(t for t in T if t not in U)
        for y in T:
            if y in U:continue
            for z in ([y,neg[y]] if p==3 else [y]):
                if z==x:continue
                G=extend({t:t for t in U},x,z)
                if len(G)==p**d:
                    for_gen.append([norm[G[i]] for i in range(p**d)])
    return for_gen
def unique(a,b,R,C):
    ids={}
    for z,Q in C.items():
        if z and len(Q)>1:
            for t in Q:ids[t]=z
    par={z:z for z in ids.values()}
    def find(z):
        while par[z]!=z:
            par[z]=par[par[z]]
            z=par[z]
        return z
    def union(t,u):
        i,j=find(ids[t]),find(ids[u])
        if i!=j:par[i]=j
    for i,(d,S) in enumerate(((a,R),(b,tr(R)))):
        D={}
        for x,y in S:D.setdefault(y,[]).append(x)
        X=tuple(sorted({tuple(sorted(T)) for T in D.values()}))
        gens=autos(d,X)
        for g in gens:
            check(all({g[x] for x in T}==set(T) for T in X))
            for z in par:
                x,y=C[z][0]
                union((x,y),(x,g[y]) if i else (g[x],y))
    return [C[z] for z in par if find(z)==z]
def extra3(a,b,R,all3):
    # one new first dimension. P1=(e,u), P2=(e+w,v)
    Y={y for x,y in R}
    D=basis(R)
    y0=[y for y in pts[b] if y not in Y]
    e=p**a
    F={y:{reducev(D,outer[t][y]) for t in pts[a]} for y in y0}
    G={y:{min(z,minus(z)) for z in F[y]} for y in y0}
    for u,v in combinations(y0,2):
        h,j=norm[add[u][v]],norm[add[u][neg[v]]]
        if all3 and (min(h,j)<v or h in Y or j in Y):continue
        Z=G[v] & ((G[h] & G[j]) if all3 else (G.get(h,set())|G.get(j,set())))
        if not Z:continue
        for w in pts[a]:
            z=reducev(D,outer[w][v])
            if min(z,minus(z)) not in Z:continue
            Q=((e,u),(e+w,v))
            S=full(a+1,b,R+Q)
            if len(S)==len(R)+3+int(all3) or not all3:yield S
def spanning(a,b):
    for U in reps(a,b+1):
        for j in range(b+1):
            for T in product(range(3),repeat=j):
                Z=[3**i for i in range(b)]
                Z.insert(j,num(T))
                R=tuple([(x,norm[y]) for x,y in zip(U,Z)]+[(3**i,norm[num(sum(coords(x)[i]*coords(y)[k] for x,y in zip(U,Z)) for k in range(b))]) for i in range(a)])
                if len({y for x,y in R if y})==a+b+1 and len(basis(R))==a+b:yield full(a,b,R)
def pool(a,b,stream):
    D={}
    for S in stream:
        I=info(S)
        T=D.setdefault(I[0],[])
        if not any(iso(S,I,J) for R,J in T):T.append((S,I))
    return [S for T in D.values() for S,I in T]
def plus1(a,b):
    for R in spaces(a,b):
        C=cosets(a,b,R)
        check(tuple(C[0])==R)
        for Q in unique(a,b,R,C):
            yield tuple(sorted(R+tuple(Q)))
def add3(a,b):
    for R in spaces(a-1,b):yield from extra3(a-1,b,R,False)
@cache
def catalog(a,b):
    def generate():
        for R in plus7(a,b):
            yield R
            if a==b:yield tr(R)
    return pool(a,b,generate())
def plus7(a,b):
    if a==2 and b==2:
        yield tuple(product(pts[2],repeat=2))
        return
    if a==2 and b==3:
        for t in (1,2):
            yield tuple((x,y) for x in pts[2] for y in pts[3] if sum(coords(x)[i]*coords(y)[i] for i in range(t))%3==0)
        return
    for i,j in [(a-1,b),(a,b-1)]:
        if min(i,j)<2 or i>j:continue
        for R in catalog(i,j):
            for x,y in R:
                yield full(a,b,R+(((p**i,y) if i<a else (x,p**j)),))
    yield from plus1(a,b)
    yield from add3(a,b)
    if a!=b:
        for S in add3(b,a):yield tr(S)
    if a==3:
        for R in plus7(a-1,b-1):
            for x,y in R:
                f,g=glue(a-1,x,2,1),glue(b-1,y,2,1)
                yield full(a,b,R+tuple((f[s],g[u]) for s,u in atoms(2,2)[0]))
    yield from spanning(a,b)
def trim(R):
    A,B={},{}
    for x,y in R:
        A.setdefault(x,[]).append(y)
        B.setdefault(y,[]).append(x)
    T=set()
    for i,(D,F) in enumerate(((A,B),(B,A))):
        for x,Y in D.items():
            if len(Y)==1:
                if not i and len(F[Y[0]])==1:T.add((x,Y[0]))
                continue
            U=tuple(y for y in Y if len(F[y])>1)
            for y in Y:
                if len(F[y])==1 and y not in span(U):U+=(y,)
            T.update((y,x) if i else (x,y) for y in U)
    return tuple(sorted(T))

# Additional rank-two and four-point conditions.
def ranktwo(a,b,R):
    D=cosets(a,b,R)
    seen=set()
    m=0
    for (x,y),(u,v) in combinations(D[0],2):
        if x==u or y==v:continue
        for w in ([v,neg[v]] if p==3 else [v]):
            z=op(outer[x][y],outer[u][w])
            seen.add(min(z,minus(z)))
    E=basis(R)
    T=trim(R)
    for z,Q in D.items():
        if not z or len(Q)<2:continue
        for (x,y),(u,v) in combinations(Q,2):
            if x==u or y==v:continue
            w=neg[v] if reducev(E,outer[x][y])==reducev(E,outer[u][v]) else v
            z=op(outer[x][y],outer[u][w])
            z=min(z,minus(z))
            if z in seen:continue
            seen.add(z)
            m+=1
            check(solve(a,b,T,((x,y),(u,w))))
    return m
def lower(a,b,S):
    m=k=0
    for R in S:
        m+=ranktwo(a,b,R)
        if p==3:
            for i,j,U in [(a,b,R)]+([(b,a,tr(R))] if a!=b and b<n and a>=2 else []):
                if i==n:continue
                for T in extra3(i,j,U,True):
                    check(solve(i+1,j,trim(T)))
                    k+=1
    return m,k

def four(a,b):
    m=0
    for R in spaces(a,b):
        A,B=map(set,zip(*R))
        D={z:Q[0] for z,Q in cosets(a,b,R).items() if z and len(Q)==1
           and Q[0][0] not in A and Q[0][1] not in B}
        for u,v in combinations(sorted(D),2):
            x=op(u,v)
            y=op(u,minus(v))
            x,y=min(x,minus(x)),min(y,minus(y))
            if min(x,y)<v or x not in D or y not in D:continue
            Q=tuple(D[z] for z in (u,v,x,y))
            if min(map(len,map(set,zip(*Q))))<4:continue
            check(solve(a,b,trim(R+Q)))
            m+=1
    return m

def hyper(a,b,S,skip_leaf):
    count=0
    for R in S:
        C=cosets(a,b,R)
        check(tuple(C[0])==R)
        L=list(leaves(a,b,R)) if skip_leaf else []
        for Q in unique(a,b,R,C):
            if skip(Q,L):continue
            check(solve(a,b,trim(R+tuple(Q))))
            count+=1
    return count

def work(q,A,B):
    init(q,B)
    if A==0:
        for t in (1,2):
            R=tuple((x,y) for x in pts[2] for y in pts[4]
                    if sum(coords(x)[i]*coords(y)[i] for i in range(t))%3==0)
            check(solve(2,4,trim(R)))
        for a,b in ((2,2),(2,3),(2,4),(3,3),(3,4)):
            S=catalog(a,b)
            if a==3:
                print('E2',a,b,len(S),hyper(a,b,S,False),four(a,b))
            if (a,b)!=(3,4):
                print('aux',a,b,len(S),*lower(a,b,S))
        return
    for a in range(2,A+1):
        for b in range(a,B+1):
            if (A,B)==(5,5) and a<5:continue
            if (A,B)==(4,4) and q==3 and a<4:continue
            S=spaces(a,b)
            H=hyper(a,b,S,True)
            m,k=lower(a,b,S) if (a,b)!=(A,B) else (0,0)
            print('E1',q,a,b,len(atoms(a,b)),len(S),H,m,k)

def witness(q):
    P=[x for x in product(range(q),repeat=3)
       if any(x) and x<=tuple(-i%q for i in x)]
    def dot(x,y):return sum(i*j for i,j in zip(x,y))
    if q==2:
        rows={i:[(j,1) for j,y in enumerate(P) if dot(x,y)%2==0]
              for i,x in enumerate(P)}
    else:
        rows={0:[(1,1),(4,2),(10,1)],1:[(4,2),(5,2),(6,2)],
              2:[(3,2),(4,1),(11,2)],5:[(1,1),(6,2),(12,1)],
              6:[(1,2),(5,1),(11,2)],7:[(10,1),(11,1),(12,1)],
              8:[(3,2),(6,1),(10,2)],12:[(3,1),(5,2),(12,1)]}
    r=range(len(P))
    T=[]
    for i,F in rows.items():
        u=[int(j in dict(F)) for j in r]
        w=[dict(F).get(j,0) for j in r]
        T.append((P[i],w,u))
        for j,t in F:
            T.append((P[i],[t*int(j==h) for h in r],
                      [int(j==h)-u[h] for h in r]))
    check(len(T)==(28 if q==2 else 32))
    for x,y,z in T:
        for j in r:
            check(dot(x,P[j])*y[j]%q==dot(x,P[j])*z[j]%q==0)
        for i in range(3):check(sum(P[j][i]*y[j]*z[j] for j in r)%q==0)
    v=0
    for i,j,h in product(range(3),r,r):
        z=sum(x[i]*y[j]*w[h] for x,y,w in T)
        check(z%q==0)
        if j==h:v+=P[j][i]*(z//q)
    check(v%q!=0)
    print('witness',q,len(T),'pairing',v%q)
    if q!=3:return
    p=q
    E=[(i,j) for i,x in enumerate(P) for j,y in enumerate(P) if dot(x,y)%p==0]
    D={}
    for k in range(len(P)):
        for h in range(3):
            for s in (0,1):
                z=[P[e[1-s]][h] if e[s]==k else 0 for e in E]
                for i,w in D.items():
                    if z[i]:z=[(a-z[i]*b)%p for a,b in zip(z,w)]
                if any(z):
                    i=next(i for i,u in enumerate(z) if u)
                    D[i]=[a*z[i]%p for a in z]
    check(len(E)-len(D)==8)
    best=100
    for X in product(range(p),repeat=len(E)-len(D)):
        it=iter(X)
        z=[0 if i in D else next(it) for i in range(len(E))]
        for i,w in reversed(list(D.items())):z[i]=-dot(w,z)%p
        if sum(w*dot(P[i],P[j]) for w,(i,j) in zip(z,E))%(p*p)==0:continue
        k=4*len({i for w,(i,j) in zip(z,E) if w})
        best=min(k,best)
    check(best==32)
    print("ternary plane minimum",best)

# Use only the boxes actually treated in work().
def shapes(q,L):
    out=[]
    for a in range(4 if q==2 else 3,L+1):
        for b in range(a,L+1):
            if q==2 and b==4:continue
            for c in range(b,L-a-b+1):
                for r in range(a+b,min(L-c,a*b-c)+1):
                    boxes=[(4,6),(5,5)] if q==2 else [(3,5),(4,4)]
                    if r==a+b and any(a<=u and b<=v for u,v in boxes):continue
                    if q==3 and (a,b,r)==(3,4,8):continue
                    out.append((a,b,c,r))
    return out

if __name__=='__main__':
    import sys,subprocess
    if len(sys.argv)>1:
        work(*map(int,sys.argv[1:]))
    else:
        flags=['-I','-B']+['-O']*sys.flags.optimize
        for w in sys.warnoptions:flags+=['-W',w]
        tasks=[(2,4,6),(2,5,5),(3,3,5),(3,4,4),(3,0,4)]
        children=[subprocess.Popen([sys.executable,*flags,__file__,*map(str,t)],
                  stdout=subprocess.PIPE) for t in tasks]
        for child in children:
            data=child.communicate()[0]
            check(child.returncode==0)
            print(data.decode('ascii'),end='')
        for q in (2,3):witness(q)
        check(all(not shapes(3,l) for l in range(1,13)))
        check(shapes(3,13)==[(4,4,4,9)])
        check(shapes(2,16)==[(4,5,5,10),(4,5,5,11),(4,5,6,10),(5,5,5,11)])
        print('ternary <=12 clear, 13',shapes(3,13))
        print('binary 16 using supplied 4x4',shapes(2,16))
        print('PASS')
```
