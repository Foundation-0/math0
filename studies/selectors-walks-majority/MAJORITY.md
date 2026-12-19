# How much slack can the other six rows absorb?

These are three separate questions from [1337isnot1337/solved-conjectures, pull request 2490](https://github.com/1337isnot1337/solved-conjectures/pull/2490), using the [pinned regular digraph notes](https://github.com/Clear1nsight/solved-conjectures/tree/6bd2d3e4b0725217198f046975dbc5c631ce8cfb/research/majority-three-coloring). The first counts six-sets, the second gives a sufficient colouring criterion, and the last is conditional on suppression prices in the degree-77 argument.

## Six-sets at order 16

Let a loopless simple digraph have 16 vertices and both degrees five. Opposite arcs are allowed. For a six-set count members with at least three or exactly two successors inside by X,T respectively. Count nonmembers with five or zero successors outside by Y,Z respectively. Use the source score

    W = 9(X−1) − 3 binom(X,2) + 3 binom(Y,2) + TZ.

For two centres u,v let a,b record the arcs uv,vu and c the common successors. The closed outgoing sets Bᵤ and Bᵥ have size six and overlap l = a+b+c. Let H,P count six-sets with both centres counted in X,Y respectively and J those with one in T and the other in Z. Define G = 3(H−P)−J and δ = 4G−33(l−1).

|a+b|G for c from zero upward|δ in the same order|
|---|---|---|
|0|0, 0, 22, 48, 57, 33|33, 0, 55, 126, 129, 0|
|1|0, 47, 97, 129, 33|0, 155, 322, 417, 0|
|2|105, 243, 317, 357, 303|387, 906, 1169, 1296, 1047|

The verifier selects the two centre bits, then counts selections in classes of sizes c, 5−a−c, 5−b−c, 4+a+b+c by products of binomials. Each row of this calculation accounts for all 8008 sets. The price 33/4 in G ≥ (33/4)(l−1) is optimal for this table because l = 5 attains equality.

Every site lies in six closed sets. Each centre therefore sees sum l = 30 over its 15 partners, so its sum of l−1 is 15. Let D be the sum of all row slacks, counting each pair twice. Summing X gives 16(10·45+5·10+1) = 8016, and summing W gives

    ΣW = 9(8016−8008) − 33·120/4 − D/8 = −918 − D/8.

The cheap rows have a rigid shape. Below 165 the complete list is as follows.

|Row slack|Overlaps with multiplicities|
|---|---|
|33|one 0, ten 1, four 5|
|121|two 0, eight 1, one 2, four 5|
|129|eleven 1, one 4, three 5|

For a direct finite proof discard individual costs ≥165, enumerate multiplicities of the remaining (l−1,δ) columns up to 15 and retain sums (15 entries, 15 units, slack < 165). This scan is in the verifier.

Call a row good if it costs 33. Group its centre with its four partners of overlap five. Two such blocks meeting in one member coincide. Their centres overlap in at least four sites via that member, hence five if distinct. Every member of either block then overlaps the other centre in at least four and belongs to that block. Three disjoint blocks would leave one centre with overlap at most one to each good representative and at most two to each of the twelve others. Its sum of l−1 could be at most 12. Thus there are at most ten good centres. Already D ≥ 10·33+6·121 = 1056 gives ΣW ≤ −1050 and at least 117 negatives since W ≥ −9.

**The extra restriction.** Suppose there are a ≥ 6 good centres. There are exactly two blocks. Each of the remaining six centres overlaps the a good ones in at most one and the other 10−a block members in at most two. Its contribution from the ten block members to the sum of l−1 is at most 10−a ≤ 4.

If one outside row costs less than 165, its four largest overlaps, all at least four, must therefore be with four of the other five outside centres. Call the last centre z. Its overlap with this cheap row is at most 1, 2 or 1 respectively in the three cases. For sets of size six, two overlaps i,j with a common set bound the mutual overlap by 6−|i−j|, by counting inside and outside separately. Consequently the five outside contributions to the row of z sum in l−1 to at most

    0+4·1 = 4,     1+4·2 = 9,     0+3·1+2 = 5,

respectively. Even 9+4 < 15. Thus **all six** rows cost at least 165. If a ≤ 5 we already have D ≥ 5·33+11·121 = 1496. Otherwise D ≥ 10·33+6·165 = 1320. Hence

    ΣW ≤ −1083,    number of negative six-sets ≥ ceil(1083/9) = 121.

The lower estimate W ≥ −9 follows directly on 0 ≤ X ≤ 6. For X ≥ 1 the first two terms are nonnegative. This is a count of initial classes. It does not verify the separate split search or settle optimality of 121.

## Marked singles and reciprocal digons

Use a finite digraph with both degrees five. Label each vertex locally by one of three symbols. An arc xy is matched if the label at y is the image under a permutation pₓᵧ of the label at x. On each digon require inverse permutations. Let h count incident digons and let r,s count marked outgoing and incoming single arcs. If h+s ≥ 1+2r at each vertex, some labelling has at most two outgoing matches everywhere.

Minimise lexicographically the number of matched unordered pairs excluding marked singles, the number of matched digons and finally the number of matched marks. Call the starting labelling g. At any primary minimum each counted neighbour matches exactly one choice, including incoming arcs by inversion. The three counts sum to

    10−h−r−s ≤ 3(3−r).

A bad vertex with at least three outgoing matches requires primary count at least 3−r. Equality is forced throughout, all choices tie, all its outgoing marks match, and no incoming unmarked single matches. Any change there preserves primary minimality.

At a tight vertex h ≤ 3 by h+r ≤ 5 and h+s = 1+2r. At g it has at most one matched digon. Two would require r ≥ 1 and exhaust the primary minimum, tying all choices. Some other choice avoids all digons, improving the second objective. If a bad vertex at g has one matched digon, the secondary minimum requires one per choice, so h = 3. Then (r,s) is (1,0) or (2,2). Of the two alternatives one matches at most floor(s/2) incoming marks while losing all r outgoing marks. This improves the third objective. Hence a tight vertex with a matched digon is good at g.

While bad vertices exist change one to a different label avoiding its initial label. Suppose a nonempty segment repeats its starting labelling. Every moving vertex alternates between its two noninitial labels on the segment. At two departures from different labels it needs six matches among five successors. A successor matching both moves too, since a permutation separates the labels. The two noninitial labels map onto the two noninitial labels there, so the omitted labels match at g.

Keep all arcs among moving vertices matched at g. Each vertex has a kept successor. The kept singles have no directed cycle. The first vertex of a putative cycle to change in the entire run still has its matched incoming single, which must be marked. Its predecessor can never change for the first time thereafter, because this outgoing mark will never match again while the predecessor remains at its initial label.

Take a sink x among the kept singles. It has exactly one kept successor, a digon partner y, by tightness and the starting bound. Pairing any departure of x with one from the other label forces y to match at every departure of x. Between consecutive departures y must change. Immediately after x changes the digon mismatches in both directions. The first ensuing changes of y therefore give mismatching departures from both its noninitial labels, reading the repeated segment cyclically. Among four other successors at least two match at both of those departures, so they match at g by the omitted-label argument. That makes y bad at g with a matched digon, impossible. Finiteness forces termination.

For actual three-element lists extend each partial matching of common colours to a bijection and reverse it on the opposite arc. True colour matches are included. With unrelated reverse permutations a departure need not break both matches. The local sum alone cannot replace that step.

## The paired price at threshold 39

Use 76 positions, independent uniform three-list draws with two shared colours and a local third colour. A violation requires a centre of a specified colour and at least 39 active successors of that colour. Suppression ignores occurrences of a colour at a position, dropping its own centre constraint if applicable. Assume positive survival probability Z and, after prior suppressions at other positions, multiplicative costs at most R for one label and L = 21/20 for two. Write V for the mean of the two conditional survivals given exactly 38 hits of the respective shared colours, divided by Z.

For a failed draw let t be the number of positions whose individual suppression of the local third label rescues it. Fix any violated constraint. Only its centre and, at exactly 39 hits, its matching successors can work, so t ≤ 40. For a uniform triple the chance of touching this set divided by t/76 is

    H(t) = (76/t) [1−binom(76−t,3)/binom(76,3)].

It is strictly decreasing for 1 ≤ t ≤ 41 because the numerator before division by t telescopes into a sum of decreasing binomial coefficients. At 39,40,41 the values are 26/15, **1579/925**, 311/185. Let gᵢ be normalised survival after i uniform third-label suppressions. Monotonicity and averaging give g₃ ≥ 1+H(40)(g₁−1). This factor is sharp given only monotonicity and the rescuer cap. Use a failed configuration rescued exactly by touching a designated 40-set. Mixing it with an always-surviving outcome gives a positive denominator and equality. This does not optimise the full induction.

At a fresh position, two of the three pair suppressions erase the drawn colour and the third preserves it. Averaging gives a full suppression cost K = (3L−1)/2 = 43/40. Every normalised profile value is in [0,K^76] by comparison with full suppression everywhere.

### Replaying the dual

Randomise the order of the shared colours as labels 0,1. Label 2 is local. A profile p = (i,j,k) is a uniform arrangement of those counts and 76−i−j−k blank sites. Let u(p) be its mean survival divided by Z. Symmetry permits sorting i,j. With Δₐu(p) = u(p)−u(p+eₐ), mixed differences in distinct labels lie between zero and u(p). Couple the terms by choosing distinct blanks to fill. On a surviving base draw each constraint is affected by at most one of these different colours. The alternating sum is the product of the individual failure indicators. On a failed base draw all terms vanish.

The [original multipliers](regular-paired.txt) are in trillionths. Write G_A(d) for mean normalised survival suppressing labels A at d random positions. Its profile weights come from expanding

    (z₀+z₁+z₂)^(76−d) (|A| + sum over i outside A of zᵢ)^d / 3^76.

A base row adds one, a difference row subtracts its indicated mixed difference, and a mark row adds G_A(d+1)−P G_A(d)+(P−1), each times its multiplier. Here P = R₀ = 10268/10000 for singletons or L for pairs. Subtract the target with weights binom(38,j)/2^38 at (38,j,38−j). Eliminate profiles with at least three blanks in increasing order of total degree by extracting their Δ₀Δ₁Δ₂ term and distributing the other seven terms. All interior coefficients are nonnegative. The total negative mass ε on the last three layers is recorded exactly in the certificate and is below 1120/10⁹. This proves that the row sum plus ε K^76 dominates V. The verifier reconstructs all 2659 rows on the 37415 profiles before symmetry, using integer scale 10¹⁸·3^76·2^38.

The constant terms total α = 2303470247368676/10¹⁵. Put δ = R₀−R, H = H(40), and use the singleton multipliers (M₀,M₃,M₄,M₁₁) = (3244342683347,7323474333217,2771782061090,5049349753166)/10¹². Pair increments are nonpositive. The singleton terms beyond α are at most

    M₀(g₁−R₀) + M₃(g₄−R₀g₃) − δ M₄ g₄ − δ M₁₁.

Here g₅ ≤ Rg₄ and the label-zero term at 11 uses normalised survival at least one. Put B = M₃+R M₄. Since M₃ ≥ δ M₄ substitute g₄ ≤ Rg₃, leaving coefficient −δ B on g₃. Insert the rescue bound. Now M₀ ≥ δHB permits g₁ ≤ R. Thus

    V ≤ α − δ [M₀ + M₁₁ + B(1+H(R−1))] + ε K^76.

For R = (10263,10264,10268)/10000 the respective ceilings in trillionths are **2294283941812, 2296174966058, 2303743113843**. The calculation uses the pinned dual. The rest of the degree induction and the optimality of these prices are separate questions.
