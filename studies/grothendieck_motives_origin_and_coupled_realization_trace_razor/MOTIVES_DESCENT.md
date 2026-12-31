# A surface class with the same local lifts and two fields of definition

Fix $K=\mathbb Q(i)$ and any nonempty finite set $S$ of finite places of odd residue characteristic. There are two principally polarised abelian fourfolds $A_C,A_S$ over $K$ admitting the same polarised integral model at each prescribed place, up to specified local isomorphisms. On the common product model a union of two coordinate surfaces extends over the entire local ring. Its class comes from a cycle over $K$ for $A_C$. For $A_S$ its least field of definition has degree three over $K$. Even a rational linear combination of $K$-cycles cannot give this class on $A_S$.

Here a field of definition refers to the marked geometric cohomology class, with a fixed labelling of the four factors. We prove that a representative is defined over exactly that field. The comparison at each place uses an embedding of algebraic closures compatible with the chosen labels. We use $H^j=H^j_{\mathrm{et}}(-_{\bar K},\mathbb Q_2)$, and count classes in $H^{2j}(j)$ fixed by the full absolute Galois group of the base. Allowing arbitrary finite extensions changes the answer.

| Test | $A_C$ | $A_S$ |
|---|---:|---:|
| Ranks fixed over $K$ in codimensions $0,1,2,3,4$ | $1,1,2,1,1$ | $1,1,1,1,1$ |
| Rank from products of $K$-divisors in codimension two | 1 | 1 |
| Rank fixed in $H^1\otimes H^1(1)$ | 2 | 2 |
| Orbit size of the marked class | 1 | 3 |
| Degree-four rank after splitting the forms and allowing finite extension | 36 | 36 |

**Status.** Inputs are Weil restriction, smooth proper base change, elementary local field theory, the elliptic Frobenius polynomial and the calculus of Chow correspondences. The construction, exact computation of the images and descent obstruction below are original to this work. There is no claim of priority. The letter $S$ as a subscript indicates the symmetric group.

## 1. A choice of quartic fields and twists

Choose a further odd place $u\notin S$. Find quartic fields $L/K$ split at $S\cup\{u\}$, with respective permutation groups $C_4$ and $S_4$ on their four embeddings. For $C_4$ take $X^4-a$, with $a\equiv1$ at those places and valuation one at a fresh place. This is Eisenstein there. As $i\in K$, adjoining one root gives all four, and the action on the root embeds the group of order four into the fourth roots of unity. For $S_4$ prescribe a monic quartic reducing to $X^4-1$ at the split places, Eisenstein at a fresh place, and with squarefree types $1+3$ and $1+1+2$ at two further large places. These types exist by taking distinct linear factors and an irreducible factor of the indicated degree over the residue field. The Chinese remainder theorem imposes the conditions coefficientwise, including the Eisenstein constant modulo the square of its prime. All four roots at the designated split places are distinct and lift by Hensel. At the two type tests the Frobenius on the distinct reduced roots lifts with the same permutation by unramified Hensel lifting. The transitive group has order divisible by four and three. An index-two subgroup of $S_4$ would be $A_4$, excluded by the transposition. Thus the group is $S_4$.

In each $L$ choose $\alpha$ congruent to one above $S$, of valuation one at just one place over $u$ and valuation zero at the other three over $u$, again by the Chinese remainder theorem. Put
$$
 E:y^2=x^3-x,\qquad E_\alpha:y^2=x^3-\alpha x,\qquad A=\operatorname{Res}_{L/K}E_\alpha .
$$
By Weil restriction along a finite separable extension, over a splitting field of $L$ this is the product of the four conjugate curves. The sum of their origin divisors pulled back to the product descends as a divisor by permutation invariance. Its polarization is principal since this can be checked after extension. At each $v\in S$ all four conjugates of $\alpha$ have fourth roots $r$ in $\mathcal O_{K_v}^\times$ by Hensel. The map $(x,y)\mapsto(r^2x,r^3y)$ identifies $E$ with the corresponding twist over that ring. Thus the model there is $E^4$ with its product polarization. The discriminant of $E$ is 64, a unit. This gives an isomorphism at all precisions, including every Witt level as $K$ is unramified at odd places.

## 2. Independent signs and the exact fixed ring

Write $\Omega$ for the embeddings of $L$, $G$ for their permutation group, and $d_j$ for the pullback of the origin divisor on factor $j\in\Omega$. For $I\subseteq\Omega$ put $d_I=\prod_{j\in I}d_j$. We claim
$$
 \boxed{\displaystyle
 \bigoplus_r H^{2r}(A)(r)^{G_K}=
 \left(\mathbb Q_2[d_j:j\in\Omega]/(d_j^2:j\in\Omega)\right)^G .}
$$

Over $K_u$ all four factors are individually defined. On the three unit twists, adjoining fourth roots requires at most an unramified extension since the residual polynomial is separable. On the remaining twist the fourth-root polynomial is Eisenstein and the extension is cyclic and totally ramified of degree four. See also the tame ramification calculation in the Stacks Project. Inertia is trivial on $H^1(E)$ and the Tate twist at $u$ by good reduction and $u\nmid2$ (smooth proper base change). In the chosen trivialization an inertia generator of this quotient acts only on the one plane by $(x,y)\mapsto(-x,\pm i y)$. Its square acts by $-1$ on that plane. Conjugating by the transitive global action supplies this independent sign on every factor. The quarter-turns themselves also occur. This argument describes part of the Galois image without identifying the entire image with a finite group.

By Kunneth and the cohomology of abelian varieties, the signs kill all invariant components with a local degree one. The remaining components are lines generated after twist by the independent $d_I$. Galois permutes these without signs. Thus an orbit sum is a basis element of the fixed space, and the corresponding union of coordinate subproducts descends as an actual cycle. This proves both inclusions and generation over $\mathbb Q_2$ by $K$-cycles. In tensor degree two, independent signs eliminate cross terms. On a single plane the commutant of the quarter-turn is the two-dimensional span of the identity and multiplication by $i$, since its square is $-1$ and its eigenvalues are distinct with determinant one. The alternating pairing identifies the twisted tensor square with endomorphisms. Both operators exist globally as uniform sums since $i\in K$. Transitivity gives precisely dimension two with these same marked generators.

Label the cyclic action $0,1,2,3$ in order. The six pairs comprise the adjacent orbit and the opposite orbit for $C_4$, and a single orbit for $S_4$. Both divisor spaces are the line of $D=\sum d_j$, whose square is twice the uniform pair sum. Write
$$
 Z=d_0d_2+d_1d_3 .
$$
Then $Z$ lies outside the divisor product line. In the symmetric example its stabilizer preserves the unordered partition $02\mid13$ and has order $2^2\cdot2=8$. Its fixed field inside the normal closure of $L$ therefore has degree three. Independence of the six monomials shows that every field of definition contains this field. Conversely the union of the two coordinate surfaces descends over it. This determines the least field, including for rational cycle representatives of the given class. In the cyclic example the same union is defined over $K$.

At any prescribed place the union is an integral family on the product model, in the sense of being defined over the valuation ring, with two components. Specialization on $H^4(2)$ is an isomorphism of geometric spaces by smooth proper base change. The coordinate classes correspond under it by functoriality for first Chern classes. Hence even the specialized marked class cannot equal the specialization of a $K$-cycle class in the symmetric example. Alternatively, intersecting with complementary coordinate pairs reads off all six coefficients, with pairing matrix the complement permutation. The obstruction persists for numerical comparisons on this span.

**Sharp local statement.** For rational linear combinations of the six coordinate classes, the largest common space certifiable as coming from $K$-cycles given only this shared labelled local input and the promise of either example is the uniform line. On that line $D^2/2$ works. Outside it the symmetric example rules out descent. The cyclic example supplies a mixed answer at $Z$. No decision procedure for the entire family can depend only on the finitely many local models with these markings, even if their entire towers and the common degree-two generators are retained. This quantifies over prescribed finite sets, with examples depending on the set.

## 3. The actual Chow summand

Use rational Chow motives and the Lefschetz motive, writing $\mathbb L$ for the object realizing in degree two as $\mathbb Q_2(-1)$. Over the normal closure of $L$ take the projector $e$ averaging the sixteen independent inversion automorphisms on the four curves. It is permutation invariant. For the finite etale $K$-scheme $U_r$ corresponding to the Galois set of $r$-subsets of $\Omega$ there is an isomorphism
$$
 \boxed{(A,e,0)\ \simeq\ \bigoplus_{r=0}^4 h(U_r)\otimes\mathbb L^{\otimes r}.}
$$

Indeed on a single curve $B$ with origin $O$ the principal divisor of $x(P)-x(Q)$ on $B\times B$ is
$$
 \Delta+\Gamma_{[-1]}-2(O\times B)-2(B\times O).
$$
The degree-two map $x$ has the indicated two sheets at the generic point and a double pole at $O$. Hence the sign average is the sum of the two orthogonal origin projectors, giving $\mathbf1\oplus\mathbb L$. Explicitly the maps are given by the point and the fundamental class with their transposes. Their degree pairing is one, and the two cross composites vanish by dimension. Tensoring gives one copy of $\mathbb L^{\otimes r}$ per $r$-subset. The inclusion and projection correspondences are permuted with these subsets since the origins are preserved. They descend along with $e$ by rational restriction and transfer. Indeed restriction followed by transfer is multiplication by the extension degree, while transfer followed by restriction is the sum over conjugates. Thus invariant correspondences descend and identities can be checked after restriction. This proves the formula in Chow motives without a standard conjecture.

In particular $U_2$ has component degrees $4,2$ versus $6$. It splits into the same six points at all places of $S$. The extra global line is an Artin descent phenomenon. The projector captures every base-fixed cohomology class of this fourfold by the previous section. It need not capture all classes after extension or on higher powers.

## 4. Why this is compatible with fullness on all powers

In fact for every finite product of the two examples, all base-fixed classes in even degree after the corresponding twist are spanned over $\mathbb Q_2$ by base cycles. The same conclusion holds after any finite extension of $K$. Thus the different fixed ranks persist in a setting where the cycle image exhausts each of the two specified targets.

**Proof.** Pass to a finite Galois extension $F$ of the base splitting all factors and twists, so the product becomes $E^N$. At 5 one counts eight points on $E/\mathbb F_5$. The elliptic Frobenius polynomial is $X^2+2X+5$, with roots $-1\pm2i$ whose quotient is not a root of unity since the two roots generate distinct primes above 5. At a place of $F$ above 5 a common positive power of these eigenvalues occurs on every plane. As these powers are distinct, diagonalize after scalar extension. The two eigenlines are the eigenspaces for the global automorphism $[i]$, which commutes with Frobenius. An exterior monomial in degree $2r$ is fixed after twist by that Frobenius precisely when it has $r$ letters from each of the two families of lines.

Every such balanced monomial is in the span of products of divisors over $F$ after scalar extension. Pair its letters across the two families. On one factor the pair is the origin class up to scalar. Between distinct factors use the diagonal minus its two fibre terms and its transform by $[i]$ on one factor. The first cross tensor is the inverse alternating pairing up to sign, hence has nonzero coefficients in both opposite orders. The transform multiplies these by distinct eigenvalues, so both pair monomials are spanned. Multiplying realises any matching with the exterior signs. This proves equality by the Frobenius upper bound, and equality descends to $\mathbb Q_2$ by scalar extension. The rank on $E^N$ is $\binom Nr^2$. The same bound holds over any further finite extension since the eigenvalue quotient has infinite order. Finally, average an expression for a base-fixed vector over the Galois group and push down the cycles divided by the extension degree. This proves the claim. The average of products need not be a product of averages, exactly as $Z$ illustrates.

The reverse intersection pairings also have zero radical on these image spaces. On $E^N$ exterior complements give perfect pairings of balanced monomials, and averaging a reverse witness preserves the pairing with a fixed vector. By duality and Kunneth this also supplies the reverse tests for degree-preserving equivariant correspondences on these products. No assertion of faithfulness on raw Chow groups follows. The example separates the targets of the two global realisation problems using local data. Neither target has an unexplained missing cycle class.

## 5. Small simultaneous example and replay

Take all places above $5,7$ for $S$ and one place above 13 for $u$. Use
$$
 f_b=X^4+bX-456,\quad b=0,1365,\quad L=K(\theta),\quad f_b(\theta)=0,\quad \alpha=1+350\theta .
$$
Both polynomials are Eisenstein at the inert prime 3. At 5, 7 and 13 the reduction is $X^4-1$, split over the residue fields of $K$ including $\mathbb F_{49}$ at 7. For $b=1365$ the roots at the split primes 29 and 53 are respectively $15$ and $16,32$, all simple. The remaining cubic and quadratic have no roots, giving the types in the first section. At 5 and 7 one has $\alpha\equiv1$. At 13 only the root reducing to 1 makes $\alpha$ vanish. The two norms
$$
 1-350^3 b-456\cdot350^4\equiv104,117\pmod{169}
$$
have valuation one, as required. At 5 the common special product has twisted degree-four fixed rank $\binom42^2=36$ by the previous section. At 7 one counts eight points over $\mathbb F_7$, giving polynomial $X^2+7$. Squaring Frobenius over $\mathbb F_{49}$ acts by $-7$ on the plane, so the rank becomes $\binom84=70$. In both cases there are only two versus one global directions. These local calculations concern the fixed spaces on the special fibres.

**Why the construction works.** All four factors split and the twisting units acquire integral fourth roots. Descent still differs because the six labelled surfaces retain a global permutation action. There are no hidden base-fixed components because sign changes arising at a separate place eliminate them.

* The first test checks the quartic reductions, simple roots, valuations, four lifting levels, sign averages and subset orbits.
* The second test relabels the factors. Stabilizers conjugate and the degree of the field stays unchanged. In the cyclic case the mark must be transported with its partition.
* The third test passes to complementary intersections, giving a perfect permutation matrix, and to the Chow projector before realisation.
* The fourth test checks the stronger interpretation that $Z$ fails geometric algebraicity. It is already a sum of two geometric products. The cubic stabilizer field gives an explicit descent, refuting that interpretation.

**Scope.** The result concerns descent of a marked class to a specified number field. All local observations here are restricted to a prescribed finite set. There is no inference about indistinguishability at all primes simultaneously, or a failure of the Hodge, Tate or Standard Conjectures. The independent inertia argument is absent for an arbitrary twist without the auxiliary valuation condition. Earlier Witt and Chern computations pose different lifting questions and use separate inputs. This proof uses no external comparison or sufficiency claim.

Exact arithmetic verifier: `verify_hg_descent.py`, 561 checks in each of `-I -B`, `-I -O -B`, `-I -B -W error`, exit zero, identical stdout, empty stderr. It checks the finite example, including Gaussian residue pairs at 7. It does not prove the descent, comparison or Chow arguments.
