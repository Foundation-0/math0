# Where the two counts gain and lose information

## Which neighbours can use the excess?

A ball count treats every extra covering incidence as equally useful. At a word with a unique boundary centre, the neighbours covered by other centres arrive in groups of $R+1$. The resulting remainder depends on how many of the disagreements are ternary. Averaging over the boundary first would erase that dependence.

The same ternary positions constrain where excess can be used. At a word covered twice, the $R$ inward moves towards one centre already lead to inactive points. Each ternary disagreement with the other centre forces a further inactive neighbour. Reversing the neighbour pairs makes this loss pay for the charges at multiply covered points.

For $K(12,2,2)$, 264 of the 313 boundary points per centre have two ternary differences. Their required remainder is two. Those same points exclude at least four neighbours when covered twice. The type count is large enough to move the lower bound from the earlier formula’s 6,671 to 6,689.

The proof replaces $m$ by $2(m-1)$ for $m\ge2$. Equality holds only at two. A refinement could count triples of covering centres by the positions where their three symbols agree. For each position one can count the distinct moves giving an interior point or two surviving centres. The next inequality would need a lower bound on how often each triple occurs.

## Why delete symbols before taking an average?

Fixing a symbol lowers the demand on some rows. A row that needs just one match lets us remove one symbol from every remaining column. This reduces the alphabet for all the other rows at once. A separate inequality for each number of deletions preserves this dependence when we sum over the fixed symbols.

With three columns left, the product $uv$ counts triples in which both edges at a vertex are present. The correction for this overlap is what makes the local test stronger than adding the three pair counts. The gain survives several restrictions because a child inequality need only pay for its own remaining alphabet.

The vertex calculation gives the same lower estimate of six for every triple containing an edge. A triple with exactly two edges contributes eight. An improvement would follow from a positive lower bound on the number of these triples for the prescribed row counts. Such a bound must rule out unions of complete tripartite components, where two incident edges always force the third.

Neither argument resolves the small uniform cases on the live table. In a uniform binary or ternary space there is just one boundary type. The mixed count then loses the variation in its weights. The three-column calculation also allows the vertex degrees to vary independently, even though the three pair projections come from the same rows.
