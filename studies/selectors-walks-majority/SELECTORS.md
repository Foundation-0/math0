# When the signs become visible

I started with a discrepancy of one round. A cycle can already tell the two signings apart if I specify its supports. How much of that specification can the graph recover for itself?

Use the middle layers of [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/46e23f648c7490c3a3cc8195a608437a1a4421e0/research/kelly-ulam-colored-anchors). Take even h ≥ 4, t = 2h or 2h+1 and g = h+1. Each h-subset has two signs, each a four-clique. On an exchange match signs with factor (−1)^(i+j), where i,j are the deleted positions in the two sorted supports. On a disjoint pair the factor is the sign of the concatenated sorted lists followed by the remaining coordinate if present. Join matched cliques completely. Each coordinate has a six-clique joined to all states containing it. An eight-clique joins the entire rest of this core. Add distinct nonnegative leaf loads xᵢ at one vertex of each port clique and q ≥ 0 leaves at one marker vertex.

Compare two placements differing by an odd permutation. In coordinates aligned by load, reorder each wedge by the sign of its sorting permutation. Deleting the exchanged indices cancels this change on exchange edges. Concatenating disjoint lists picks up the ambient permutation sign. Thus the second host reverses precisely the disjoint matchings. Even h makes those matchings symmetric. If two loads coincide their transposition removes the parity difference.

## The exact cost of a change of sheet

An exchange preserves a bit p and a disjoint step toggles it. Write d = h − |U ∩ V|. From (V,p) to (U,1) the distances are d for p = 1 and g−d for p = 0.

There is a useful way to see exactly when this breaks. Allow t = 2h+s for **any** s ≥ 0 in this abstract cover. Write J for the exchange relation and K for disjointness. Two supports have a common disjoint neighbour precisely when their union has size at most h+s. Thus K² is the whole Johnson ball of radius s. J and K commute as relations. Every simultaneous-permutation orbit on ordered support pairs is symmetric, so the permutation-invariant product JK equals its transpose KJ.

Group disjoint moves in pairs. With j pairs we may cover any distance through js by cutting a shortest exchange path into j parts, including stays. With one unpaired K left, the nearest support disjoint from U is h−d exchanges from V. Keep its d elements outside U and complete the set. This proves, with a = d for p = 1 and a = h−d otherwise,

    cost = 1−p + min over j ≥ 0 of (2j + max(0,a−js)).

This is the unit-cost Bellman solution. Concatenation bounds the drop by one, a shortest path attains it, and only the target has zero cost. At s = 0,1 the minimising j is uniquely zero. A shortest negative return uses one disjoint move and h exchanges. Put the disjoint move first, choose its endpoint and independently order the h deletions and h insertions. Rotation counts each possible position equally over all roots, and permutations equalise the roots. The number per root is

    g binom(t−h,h) (h!)².

Splitting at a repeated interior support would give a shorter negative return. The threshold g for these cycles is already in the source. At s = 2 the distance survives but uniqueness fails. At h = 4 the pairs (length, count) for s = 0 through 4 are (5,2880), (5,14400), (5,65340), (4,2240), (3,70). The one-disjoint count at s = 2 would be only 43200. For s ≥ 2 the spare coordinates admit an odd transposition fixing both disjoint supports pointwise, so the wedge argument with a single leftover coordinate no longer transfers.

## Distinct loads suffice at depth two

Let b = 8 binom(t,h)+6t+8, D = 13+8 binom(t−1,h−1) and R = 11+6h+4[h(t−h)+binom(t−h,h)]. These are the core order, unloaded port degree and state degree. We have 1 < R < D < b−1. At h = 4 the two pairs (R,D) are (103,293) and (135,461). With fixed s = 0,1 the binomial in D grows by a factor exceeding three at each increment of h while R less than doubles.

The state on V has the following background in its neighbour degrees.

* Seven entries b−1 and one b−1+q.
* R−6h−8 entries R and 5h entries D.

Subtract them **with multiplicity**. The remaining entries are D+xᵢ for i in V. A zero load and either marker collision therefore cause no ambiguity.

To isolate U set P(z) equal to the product of z−D−xᵢ over i outside U. Let pⱼ sum P(degree) to power j over neighbours, subtracting the same background. Compute e₀ = 1 and

    j eⱼ = sum over i = 1,…,j of (−1)^(i−1) e_{j−i} pᵢ.

This is coefficient comparison after logarithmically differentiating the product of 1+P(D+xᵢ)z over V. Divide eₕ by its nonzero value on U. The result on states is the indicator of U. A degree monomial of exponent l summed over neighbours uses one child with l leaves. Multiplication shares the root. Weighted degree h in the pⱼ therefore needs at most h children and h(t−h) grandchildren.

Place these filters along the consecutive windows of h elements in a list of 2h distinct coordinates, closed by disjointness. On records with a nonstate on the cycle the state runs are paths. Align the signs down each path keeping support and clone index fixed. Equal-support transitions require equal signs and distinct clones, also preserved. Tree evaluations agree by induction on branches, because each support sees the same numbers in every support and nonstate cell in the two hosts. On all-state records only the specified supports remain. One product of signs closes and the other fails. The counts are 2·4^g and zero. In this rational expansion some actual unicyclic graph distinguishes at order at most

    g (1 + h(t−h+1)).

This is an existence bound. The expansion gives no minimum order theorem.

## Why exactly g positions need that depth

The homomorphism count is a cyclic trace of adjacency interleaved with diagonal evaluations of rooted trees. The global sign flip splits the space. The symmetric sector agrees in both hosts. Antisymmetric vectors with clone sum zero on each support see −I. On the remaining sector write X,C for the signed exchange and disjoint matrices. The two adjacency actions are

    T₊ = 3I + 4(X+C),     T₋ = 3I + 4(X−C).

For every power their entries agree at distances 0,1, are opposite at h and vanish elsewhere. Indeed odd coordinate permutations swap these matrices by signed conjugation, while even ones preserve them. For distance 0 or 1 swap two intersection elements, giving endpoint sign product +1. At h swap two elements of one difference, giving −1. At any intermediate distance both kinds are available if we allow the positive swap outside the union too. Composing them forces zero. The exception is t = 2h and d = h−1. Interchange the two differences by h−1 transpositions. This odd involution swaps the endpoints with sign product +1. Compose it with a transposition inside a difference. The resulting even interchange has product −1, so symmetry forces zero.

At shallow positions the diagonal entries on this sector are powers of R. Compress every intervening arc to an adjacency power. With no deep positions use its diagonal. With m deep positions each surviving term is a closed m-step support walk allowing stays, changing relative sign only on disjoint steps. Hence m < g cannot distinguish even on arbitrarily long cycles. This proves sharpness for one cycle and its attached trees.

## Joint colour refinement

Use ordered tuples, atomic equality and adjacency at round zero, retained colours, and a **joint** multiset over the replacement vertex. Distinguishing means different tuple histograms. Set G = h at t = 2h and G = g otherwise. The first ordinary pair round is exactly

    1 + ceil(log₂ G).

In the even case add negative edges at Johnson distance h−1 to the relative support graph. Call these shortcuts. Complement the current support whenever the accumulated bit is odd. A shortcut becomes an exchange, a disjoint edge becomes a stay. A negative return needs h exchanges to reach the complement. A geodesic with an odd subset of its moves interpreted as shortcuts attains this, in 2^(h−1)(h!)² ways. In the odd case keep the original graph. Its negative girth is g.

**Lower bound.** Round one remembers precisely the atomic data, degrees and number of common neighbours at fixed order. Pairs involving a nonstate align individually, since incidence ignores signs. State pair data are independent of attached leaves. For a state pair at round two an odd transposition stabilising both supports gives an isomorphism of the bare cores, sufficient to match all state intermediates. The product of its two wedge signs is positive inside the intersection or outside the union, negative inside either difference. A global flip supplies either first sign. Thus the only prescriptions on endpoint flips are positive for equal supports and exchanges, negative for disjoint pairs and the even shortcut. Other pairs allow both products. Nonstate intermediates agree without this permutation. For one fixed state and one nonstate choose the flip separately on each intermediate support, matching the round-one state pair by this same argument. For two nonstates no constraint arises.

After r further rounds require the product along any auxiliary path of length at most 2^r between the supports, leaving other pairs free. When 2·2^r < G this is consistent, since contradictory paths would close negatively. Induct by halving the radius. For each intermediate support either endpoint within the half radius can determine its flip. If both do, the concatenated path gives their required product. This supplies a bijection matching the joint multiset and preserves the old colour. Pair histograms agree by choosing one first flip and then the second per ordered support pair. In particular the round ceil(log₂ G) still agrees, including powers of two.

**Upper bound.** Round two recovers ordered state supports by the neighbour-degree subtraction. For the even shortcut, query an exchange followed by disjointness through a state. A disjoint state edge has 8 marker and 6 endpoint-clique common neighbours and no third support. An exchange has at least 6(h−1) more common port neighbours. The nonadjacent endpoint supports at distance h−1 exclude intermediates on either endpoint support. The intermediate support is uniquely the complement of the last one. Thus the shortcut is a readable matching with relative sign −1. This explains why the zero in the matrix powers does not prevent the shortcut in joint refinement.

Round 2+r reads entries of any prescribed product of at most 2^r such relation matrices by splitting and summing over the common intermediate. Cut a shortest negative cycle into two nearly equal arcs. Its two prescribed transports agree on 2·4² endpoint pairs in one host and on none in the other. This first becomes available when 2·2^r ≥ G, meeting the lower bound.

**Other alphabets and arities.** Joint k-tuples for k ≥ 2 project to every ordered pair colour at the same round by induction on the joint replacement. Cut the cycle at min(k,G) vertices, repeating coordinates if necessary. Simultaneous transports around the arcs close in just one host. This gives the upper round 2 + max(0,ceil(log₂(G/k))). Four coordinates suffice by ceil(log₂ G). No general k-tuple lower bound follows. One-dimensional vertex refinement stays equitable. For unequal sign fibre sizes the switch can fail at the atomic round. Enlarge just the positive clique on each of two disjoint supports from four to five, in aligned coordinates. Every other incident edge has a balanced end. The changed pair alone contributes an edge-count difference of 5²+4²−2·5·4 = 1.
