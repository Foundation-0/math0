# What would make a smaller certificate useful?

## 1. One bank for several upper maps

A device might have to commit to its rows before learning which upper
map will be available. The useful output would be a single bank and a
witness that every smaller bank fails on at least one specified map.

There is already a small obstruction to taking the maximum of the
individual widths. On $\mathbb F_2^2$ let the three upper maps be
$x,y,x+y$ and require every binary character. Each map needs one extra
row. Any proposed nonzero row coincides with one of the three maps, so
the common minimum is two. With any two of the maps the third row works.

For full binary targets in dimension $a$, a common bank of width at most
$k$ exists exactly when some subspace of dimension $a-k$ meets each upper
kernel only in zero, for $0\le k\le a$. Take the kernel of the bank in
one direction and the quotient by that subspace in the other. Enumerate
families in dimensions three and four, comparing subspace avoidance
with direct row synthesis. Reject any proposed formula depending only on
the largest individual rank if it identifies the two-map and three-map
examples. A concise lower certificate for large families remains open here.

## 2. Rows from a prescribed list

A minimal abstract character may be expensive to realise if the available
tests are fixed. For binary characters restrict each available row to the
upper kernel and put the required target span in the same dual space.
The selected row span must contain the required span. On a plane with
only $x$ and $y$ available and sole target $x+y$, the unrestricted cost
is one and the list cost is two.

Compare exact subset search with quotienting by rows already provided.
Keep the original row identities and costs. Reject a method that credits
$x+y$ as one available row merely because it lies in the span. With
composite orders, test a mixed order-six row against separate binary and
ternary rows before assuming that primary solutions can still be packed.

## 3. A compact check for arithmetic input

Given actual presentations, a useful independent checker would verify the
relations, the map on generators, the obstruction or lifted rows, and only
the layers required by the minimum-order calculation. Record unimodular
multipliers and check their inverses, divisibility and matrix products.
For a negative example, pair the collision with a target value that differs
from zero. For a positive example, test strict minimality by deleting one
row and by lowering one primary order.

Start with the two order-two embeddings and the $C_8\times C_4$ example
in [the analysis](WHY_PEEL_ANALYSIS.md). Replace one integral kernel basis
by an index-two sublattice spanning the same rational space. Reject it
even if the displayed rows still work. On a ray-class example the
presentations and induced map would themselves need an independent
arithmetic justification. Finite character checks alone stop at that
boundary.
