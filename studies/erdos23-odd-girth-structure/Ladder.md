# The sharp cut on weighted Möbius ladders

For $k\ge2$ the Möbius ladder $M_{4k}$ has $2k$ columns of two cells each.
Join the two cells within each column and join cells in the same row across
successive columns, swapping rows on the last step. In a blow-up each cell
is independent, with all allowed joins complete. Missing edges are permitted
in a homomorphic preimage.

**Claim.** For cell weights of total $W>0$, minimum monochromatic edge cost
is at most $(W/(2k+1))^2$, using products of endpoint weights. For graphs
mapping into the ladder the same bound holds with $W$ the total vertex
weight. Equality holds exactly for a complete $C_{2k+1}$ blow-up with
equal class masses on positive support.

[Lean](Ladder.lean) gives a Boolean cut achieving this upper bound for
integer cell weights. For preimages, sum the weights in each cell and pull
the cut back along the map. This can only decrease the cost. Clearing
denominators and continuity extend the upper bound to real weights.
Here is a written proof that includes equality.

Rescale to $W=2k+1$. Assume all cuts cost at least one. Label each column
by a heavier row, breaking ties arbitrarily, and reverse the labels after
one circuit to match the twist. Any pair $A,B$ of consecutive columns can
be made the unique pair with monochromatic rail edges. Alternate along
the rails everywhere else and keep the two rows opposite. Thus
$A\cdot B\ge1$, and the two column totals sum to at least two. If their
labels differ then $2A\cdot B\le |A||B|$, where $|A|$ is the total. Their
sum is at least $2\sqrt2>8/3$. The surpluses above two, summed over
consecutive pairs, total two. There can therefore be fewer than three
changes of label. The twist forces an odd number, hence exactly one.

Unwrap around this change in the order
$P,A=(x,y),B=(a,b),C=(c,d),D$. Reverse direction and swap row names as
needed so $x\ge y$, $b\ge a$, $x\ge b$. Also $d\ge c$ since the change
was unique. For $k=2$ the columns $D,P$ are the same after the twist.

Pair the columns starting with $PA,BC$. Every remaining pair weighs at
least two, so these four columns weigh at most five. Since
$x|P|\ge1$ and $b|C|\ge1$, AM-GM gives $y+a\le1$. Pairing instead with
$AB,CD$ gives $b+c\le1$, using $x(y+a)\ge xa+yb\ge1$ and $d|D|\ge1$.

Now flip the first cell of $B$ in the cut charging $AB$.
Its new cost satisfies
$$
1\le b(y+a)+ac\le(y+a)(b+c)\le1.
$$
Both sums equal one. Equality throughout the two pairings forces
$x=b=d=1$, $c=0$, $|P|=|C|=|D|=1$. All columns other than $A,B$ have
unit mass by the first pairing. Along the chain from $C$ to the twisted
copy of $P$, consecutive unit columns must have dot product at least one,
so all are concentrated on the same row.

The two cells of masses $y,a$ are independent and have the same neighbours
on positive support, namely the cells of masses $x,b$. Merging them into
one unit class yields a complete balanced blow-up of $C_{2k+1}$. A missing
edge would give a cut costing less than one by alternating except at its
class pair. Conversely, sampling one representative from each class gives
the lower bound on the balanced blow-up, as in [the circular proof](Circular.md).
The cycle itself occurs in the ladder by following $2k$ successive rail
edges and closing along a rung.

This includes a restricted case of [Erdős Problem 23](https://www.erdosproblems.com/23)
at $k=2$. For the larger family of ordinary Andrásfai preimages at $k=2$,
see [Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/heinig-andrasfai-bipartification/proof/).
