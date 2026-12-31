# Rounding local counts in the Zarankiewicz problem

A ten-row matrix with 25 columns can have at most 100 ones if no three rows meet in two columns. The proof splits the rows around a column of size at least five. For large numbers of rows a different count gives the leading term of the gap in Sadhu's prediction.

## 1. The comparison

Write \(C(v,k)=\binom vk\), let \(\lambda=t-1\), and let \(E\) be the number of ones. Each column is a subset of the \(m\) rows. Any \(s\)-set may occur in at most \(\lambda\) columns. The maximum of \(E\) over lists of \(n\) columns is \(z(m,n;s,t)\).

In [Sadhu's manuscript](https://arxiv.org/pdf/2608.07607v2), Theorem A and Conjecture 9.1 give the comparison value
\[
 T=\lambda C(m,s)/(s+1),\quad n=T-c,\qquad
 P=(s+1)n+\lfloor 2c/s\rfloor-1,\quad \Delta=P-z.
\]

The question concerns odd \(s\), the hypotheses of Theorem B, \(1\le c\le sT/(s+2)\), \(c\equiv(s+1)/2\pmod s\), and an \(s\)-design of block size \(s+1\) and index \(\lambda\). For such a design the point count \(\lambda C(m-1,s-1)\) is divisible by \(s\). Thus \(d=s,\ \mu=0,\ \sigma=(s+1)/2\), so the first obstruction in Theorem B applies.

The formal object Exact consists of a witness and an upper bound for every admissible list. The parameter in its third slot is \(\lambda\). The predicate free recursively selects distinct rows and filters the list of columns. Bits beyond the last row never affect the score. The supplied masks all lie within the row range.

## 2. Local counts

Fix \(t=s-1\) for this paragraph and choose \(t\) rows. A column of size \(k\) containing them has \(k-t\) possible extensions by one row. Their total is at most \((m-t)\lambda\). Multiply by \(p\ge0\), divide by \(d>0\) and round each term down. The sum cannot exceed the floor of the total bound.

Summing over the chosen sets gives
\[
 \sum_B C(|B|,t)\left\lfloor p(|B|-t)/d\right\rfloor
 \le C(m,t)\left\lfloor p(m-t)\lambda/d\right\rfloor .
\]
Terms with fewer than \(t\) rows are zero. This type of local constraint also appears in [Davies, Gill and Horsley](https://arxiv.org/abs/2411.18842).

Lean counts ordered choices. Put \(F_t(k)=t!C(k,t)\) and \(G_t(k)=F_t(k)\lfloor p(k-t)/d\rfloor\). The identity behind incidence is \(f\mapsto(k\mapsto k f(k-1))\). Each step sums over the possible next row, deleting it from the rows and retaining its columns.

If \(C_0 k\le D+A F_s(k)+B G_{s-1}(k)\) holds for every column size, with nonnegative coefficients, weighted gives
\[
 C_0 E\le Dn+A F_s(m)\lambda+
 B F_{s-1}(m)\lfloor p(m-s+1)\lambda/d\rfloor .
\]
The proof uses ordinary \(s\)-set counting for the first term and rounding for the second.

## 3. The sharp quadratic term

Take \(s=3,\lambda=1,\ m=4^r,\ r\ge2\). Write \(M=C(m,2),\ N=C(m,3)=4T\). The largest eligible deficiency is
\[
 c=3\left\lfloor(3T-10)/15\right\rfloor+2.
\]
Then \(D=10n-N=6T-10c\) satisfies \(0\le D<30\), \(D\equiv4\pmod6\), and \(P=5n-(D+8)/6\).

The supporting inequality is
\[
 70k\le260+5 C(k,3)+4 C(k,2)\lfloor(k-2)/3\rfloor .
\]
It is tight at 4, 5 and 6. Sizes through 10 are checked directly. For larger sizes \(5C(k,3)\ge70k\). Since \(m-2\equiv2\pmod3\), the rounded inequality yields
\[
 70E\le260n+5N+4M(m-4)/3=260n+9N-8M/3.
\]
Consequently
\[
 210(P-E)\ge8M-8D-280>8M-520.
\]

The theorem quadratic proves the strict inequality and \(128(P-E)\ge m^2\) for every feasible list. It also verifies maximality of c. The upper bound uses no design assumption. In ordinary mathematics, the rows are binary vectors of length \(2r\). The fourth point completing a triple is its bitwise sum modulo two. It is distinct from all three, and each resulting block has sum zero.

This gives a simple Steiner quadruple system at every required order. Lean checks explicit systems on 8 and 16 points. Its design predicate tests distinct masks, sizes, and the number of increasing subsets with the required multiplicity. The general binary construction is used here to establish eligibility. It is separate from the formal upper bound.

| m | T | c | n | P | Upper bound | Gap at least |
|---|---|---|---|---|---|---|
| 16 | 140 | 83 | 57 | 282 | 279 | 3 |
| 64 | 10416 | 6248 | 4168 | 20836 | 20761 | 75 |

The same calculation works for any Steiner quadruple system of order \(m\equiv4\pmod6\) in range. For \(m\equiv2\pmod6\) this particular division by three loses no remainder.

### Matching construction for sufficiently large orders

This part uses [Keevash, The existence of designs, Theorem 1.4](https://arxiv.org/pdf/1401.3665). It gives a decomposition into complete \(q\)-vertex \(r\)-graphs when the host is sufficiently large, divisible and typical. Typicality controls common neighborhoods of any bounded number of \((r-1)\)-sets. Here only a bounded number of neighbors is missing at each pair. This argument is outside the Lean development.

View the points as the affine space over the four-element field of dimension \(r\). Initially take every affine line as a column. There are \(M/6\) lines because each pair determines one. Every covered triple occurs once. A point lies on \((m-1)/3\) lines.

A two-dimensional affine plane contains 16 points and 20 lines. Replace its 20 lines by the 16 six-sets in biplane.txt after identifying its points with four-bit vectors. These blocks are translates of the six solutions of \(x_1x_2+x_3x_4=1\) over the binary field. Each pair occurs twice, each point six times, and any two blocks intersect in two points.

One replacement changes the triple count from 80 to 320. At every point of that plane the number of covered triples goes from 15 to 60. A pair in the plane has eight covered extensions in place of two. We make replacements only in planes meeting pairwise in at most one point.

To control divisibility, group the replacements so each point is in an even number of changed planes. For \(r\ge4\), write the vector space as \(U\oplus K\), with \(U\) of dimension two and \(K\) the field of order \(4^{r-2}\). Choose a linear injection \(f:U\to K\). The graphs of \(u\mapsto a f(u)\), for \(a\in K\), give \(m/16\) two-dimensional subspaces meeting pairwise only at zero.

Pair these subspaces. For each pair, partition the space into cosets of their four-dimensional sum. Within a single coset take all 16 translates of each subspace. These 32 planes cover each point of the coset twice. Different cosets of the same sum for this pair are disjoint. Planes from different pairs meet in at most one point by the zero intersections of their directions.

There are \((m/32)(m/256)\) such groups, allowing \(m^2/256\) replacements in multiples of 32. Choose
\[
 b=32\lfloor(M-D)/8960\rfloor .
\]
This is nonnegative for the orders used here and at most \(M/280<m^2/256\). The remaining columns so far number \(x=M/6-20b\) of size four and \(y=16b\) of size six.

Consider the uncovered triples. Each pair has \(m-4\) or \(m-10\) extensions, both multiples of three. Each point initially has \((m-1)(m-4)/2\) uncovered triples, a multiple of six. Each replacement through that point subtracts 45. An even number preserves divisibility by six.

The total is \(m(m-1)(m-4)/6-240b\), a multiple of ten since \(4^r\equiv1\) or \(4\pmod5\) and \(16\mid m\). These are precisely the three divisibility requirements for decomposing triples into five-sets.

The host has density \(1-O(1/m)\). For any fixed \(h\), at most \(10h\) vertices are missing from the common neighborhood of any \(h\) pairs. Thus the typicality condition holds for the fixed parameters of the cited theorem once \(m\) is large enough. Use its decomposition to supply \((N-4x-20y)/10\) columns of size five.

The resulting number of columns is
\[
 n'=N/10+M/10-28b,\qquad 0\le n'-n<896.
\]
Every triple is covered once. A pair has either one four-set or two six-sets through it. In the first case the other columns contribute \((m-4)/3\) to its rounded sum. In the second case the two six-sets contribute two, and the five-sets contribute \((m-10)/3\). Thus the supporting upper bound is attained at \(n'\).

Removing \(n'-n\) columns costs at most \(6(n'-n)\) ones. The real upper bound changes by \(26(n'-n)/7\). The loss relative to that bound is therefore bounded independently of \(m\). Combining with the strict estimate gives
\[
 \Delta=\frac{8M}{210}+O(1)=\frac{2}{105}m(m-1)+O(1).
\]

## 4. Ten rows

Here \(T=30\lambda,\ c=3q+2,\ 0\le q<6\lambda\). Thus \(P=4n+2q\). The following arguments use the point and pair counts of the actual columns. All ten-row upper bounds used in the grid are formalized.

### The basic upper bound

The cost \(6C(k,3)+120-36k\) vanishes at 4 and 5 and is at least 18 elsewhere. If \(E>P\), the total cost is at most 12. All columns must then have size four or five and there are exactly two unused triple occurrences, counting multiplicities.

At a point the capacity is \(36\lambda\). The contributions of a four-set and a five-set there are three and six. Thus the unused count at each point is a multiple of three and at most two. This gives zero everywhere, contradicting the two unused occurrences. This proves tenUpper.

### The first failure

At \(\lambda=1\), distinct columns meet in at most two rows. Suppose some column has size at least five. Remove it and split the rows into its support and the rest. Below, \(i,j\) count how many rows of another column lie on each side. Always \(i\le2\).

If the removed column has size \(k\ge6\), then \(j\le4\) and
\[
 2(i+j-3)\le i C(j,2)+C(j,3).
\]
The right side counts triples with at least two rows outside. Over all remaining columns it is at most \(k C(10-k,2)+C(10-k,3)\). This gives \(E\le3n+23\).

Now take a column of size five. Suppose no disjoint column has size at least four. For \(i,j\) as above set
\[
 Z=i C(j,2)+C(i,2)\lfloor j/2\rfloor.
\]
The first term sums to at most 50. Each pair on the first side can use at most five rows on the other side across all its columns. Rounding after division by two gives at most 20 for the second sum.

On \(0\le i\le2,\ 0\le j\le5\), excluding \(i=0,j\ge4\), the finite inequalities are
\[
 3(i+j-3)\le Z,\qquad 13(i+j)\le43+3Z+C(j,3).
\]
Since the last term sums to at most ten, these give \(E\le3n+25\) and \(26E\le86n+484\).

Otherwise remove a disjoint column of size \(b=4\) or 5 as well. The three groups now have sizes \(5,b,5-b\). Let their intersections with a remaining column be \(i,j,k\), bounded by \(2,2,1\). Put
\[
 L=2C(j,2)\lfloor i/2\rfloor+ijk.
\]
The sum of L is at most \(4C(b,2)+5b(5-b)\). The first part uses the rounded capacity of a pair in the second group. The second counts triples meeting all three groups.

For \(w=i+j+k\), both \(2w-6\) and \(4w-14\) are at most L. Adding the two removed columns back gives \(E\le3n+25\) and \(2E\le7n+28\). If all columns have size at most four we simply have \(E\le4n\).

At \(n=25\) every branch gives \(E\le100\). The 25 masks in early.txt attain it. At \(c=2\), taking 28 quadruples attains 112. The sharpened branches exclude the prediction at \(c=8,11,14\). The endpoint argument covers \(c=17\).

### Equality by appending designs

The seed in seed.txt has eight four-sets and 44 five-sets. The maximum triple multiplicity is four. The quadruple design adds 30 columns, 120 ones and index one. The five-set design adds 36 columns, 180 ones and index three. Appending \(i,j\) copies respectively gives
\[
 z(10,52+30i+36j;3,5+i+3j)=252+120i+180j.
\]
Here \(q=22+18j\). Substitution into tenUpper gives the matching upper bound.

### The last eligible c

Now \(n=12\lambda+1,\ P=60\lambda+2\). At score P the total cost from the basic upper bound is at most 48. Each six-set costs 24, so there are at most two. For a column through a point write \(d=k-1\) and adjust its ordered point cost to
\[
 A(d)=\begin{cases}21&d=5,\\3\lfloor d(d-1)/3\rfloor&d\ne5.\end{cases}
\]

The adjusted sum at that point is divisible by three and at most \(72\lambda+2\), hence at most \(72\lambda\).

For \(j=1,2\), put \(H_j(k)=k(k-1)\lfloor j(k-2)/3\rfloor\). Checking sizes zero through ten gives
\[
 440k\le1640+5k A(k-1)+13H_1(k),\qquad
 268k\le940+2k A(k-1)+7H_2(k).
\]
At zero size take the products as zero. Sum using the adjusted cap \(720\lambda\) and the rounded pair caps \(90\lfloor8j\lambda/3\rfloor\).

For \(\lambda\equiv1\pmod3\) the first right side falls 20 short of \(440P\). For \(\lambda\equiv2\pmod3\) the second falls 16 short of \(268P\). For positive multiples of three, endpoint.txt splits one five-set of the index-three design into a four-set and a triple sharing two rows. The resulting 37 columns have 182 ones. Appending more five-set designs proves both directions of classification.

### The preceding eligible c and the 311-one family

Let \(\lambda=2+3l,\ n=12\lambda+4,\ c=18\lambda-4\). Suppose \(E\ge60\lambda+12=P\). The cost budget of 48 excludes columns larger than six. First suppose there are no six-sets.

Through a point let \(x,y\) count four-sets and five-sets. Triple capacity gives \(x+2y\le12\lambda\). Rounding at each of the nine incident pairs with multiplier two and divisor three gives \(3x+8y\le48\lambda-6\). Ignoring smaller columns is valid in both inequalities.

Put \(t=12\lambda-x-2y\). Then \(x+4t\ge6\), and \(x,t\) have the same parity. At \(t=1\) this forces \(x\ge3\), so in all cases \(x+3t\ge6\). Hence \(2x+6y\le36\lambda-6\). Summing over the ten points yields
\[
 22E\le80n+10(36\lambda-6)=22P-4.
\]
Indeed the point prices contribute eight per four-set and 30 per five-set, and smaller columns need no charge.

If there is a six-set, remove one such column B. Round the contribution of each remaining column at each of its points down to \(g(d)=3\lfloor C(d,2)/3\rfloor\), where \(d=k-1\). The sum at each point of B is at most \(36\lambda-12\) since the removed set used ten. At other points the cap is \(36\lambda\).

For every size \(k\), \(kg(k-1)\ge18k-60\), with strict inequality except at four and five. Summing the lower bound gives at least \(18(P-6)-60(n-1)=360\lambda-72\). This equals the sum of the point caps. Thus every remaining column has size four or five, all caps are tight and there are nine four-sets.

Every pair with a point outside B is saturated because every such point has full triple coverage. If a pair lies in \(a\) four-sets and \(b\) five-sets, then \(2a+3b=8\lambda\). This forces \(a\equiv2\pmod3\). The 30 pairs meeting the outside require at least 60 incidences, but nine four-sets supply only 54.

This proves secondUpper. The 64-column witness in secondSeed.txt attains 311. Adding the five-set design \(j\) times gives the exact family
\[
 z(10,64+36j;3,6+3j)=311+180j\qquad(j\ge0).
\]

## 5. Five-row constraints and higher strengths

The 132 six-sets in witt.txt cover each five-set on 12 points once. There are 792 such tests. For the rounded bound fix four rows. Eight extensions are available, giving a cap of two after division by three. As \(35(k-6)\le C(k,4)\lfloor(k-4)/3\rfloor\), we get \(E\le6n+\lfloor990/35\rfloor=6n+28\). This is the bound in wittCases.

A separate argument improves 28 to 19. If all columns have size at most seven, the complements of the seven-sets are five-sets meeting pairwise in at most two points. Each pair occurs at most \(\lfloor10/3\rfloor=3\) times in these complements. Each point therefore occurs at most \(\lfloor11\cdot3/4\rfloor=8\) times. There are at most \(\lfloor12\cdot8/5\rfloor=19\) complements.

Otherwise fix eight rows in one large column. Any other column of size at least seven uses at most four of these eight, so it uses three or four outside rows. For a fixed outside triple, a column using just that triple outside uses four inside. The inside four-sets intersect in at most one point. Three would need at least nine points. Thus there are at most eight such columns.

Columns using all four outside rows and of size at least seven have disjoint inside parts of size at least three. Hence there are at most two, each contributing at most two above six. The chosen large column contributes at most six. This branch gives an excess of at most \(8+4+6=18\). Therefore \(z\le6n+19\) in both branches, giving the larger minimum defects in the findings.

The derived system obtained by fixing one point and deleting it from the incident hexads is \(S(4,5,11)\). Its strength is even.

The 759 octads in octads.txt cover the 42,504 five-sets on 24 points once. They give \(S(5,8,24)\), with the wrong block size for this conjecture. Taking all six-subsets in each octad gives index three. Now \(3(24-4)\) is divisible by three, eliminating the loss in this particular rounding step.

### Arbitrarily high polynomial lower bounds

Fix odd \(s\ge5\), take \(\lambda=1\), and let \(m=s+1+3(s+1)!\,j\) for positive integers \(j\). For each \(0\le i<s\), the integer \(C(m-i,s-i)\) is divisible by \(s+1-i\). In the falling product, reducing \(m\) to \(s+1\) changes the numerator by a multiple of \((s+1)!\). Dividing by \((s-i)!\) leaves the required factor.

The complete hypergraph therefore satisfies the hypotheses of the same existence theorem for all sufficiently large j. In particular it has a simple \(S(s,s+1,m)\). Set \(H=C(s+2,3)\) and \(Q=C(m,s-1)\). For \(k\ge s+2\),
\[
 C(k,s-1)\ge H(k-s-1).
\]
There is equality at \(s+2\). The first increment is \(C(s+2,s-2)\ge H\) because \(s\ge5\), and successive increments are nondecreasing.

Each such column has at least three extensions from every incident \((s-1)\)-set. Since \(m-s+1\equiv2\pmod3\), rounding gives
\[
 E-(s+1)n\le Q(m-s-1)/(3H)=2T/(s+2)-2Q/(3H).
\]
At the largest eligible c the distance is less than s from \(sT/(s+2)\). Thus \(\Delta>2Q/(3H)-4\). In particular the five-row constraint gives a quartic lower bound.

This argument uses the existence theorem in ordinary mathematics. The general rounding step is formalized.

## 6. Computation and scope

The construction program searches over integer multiplicities of orbits under permutations. If \(u,z\) columns have sizes three and six, then at score P the numbers of four-sets and five-sets must be \(30\lambda-5q-2-2u+z\) and \(2q+u-2z\). The remaining triple capacity is \(8-3u-4z\). The search checks one constraint per triple orbit, then recounts all 120 triples on the expanded result.

The grid is rebuilt from the masks, without trusting the solver. The first audit expands every column into its subsets. The second stores each row as a bit vector and intersects rows. Both compare the finite Lean arrays with the data and test the numerical inequalities and invalid inputs. Finite loops over large parameters serve as arithmetic checks. The proofs for all parameters are given above.

For design eligibility on ten rows, three.txt gives three disjoint quadruple systems in consecutive groups of 30 masks. Taking prefixes or their complements among all 210 quadruples realizes indices one through seven. Repeating one system works at every index if designs with repeated blocks are allowed.

The ten-point layers, two of the disjoint quadruple systems and the earlier 61-column example use the supplied reference matrices. The proof of the second exclusion and its exact family does not require a search exhaustion claim. No claim of historical priority is made.
