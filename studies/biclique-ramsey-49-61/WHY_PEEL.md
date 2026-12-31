# Why changing four directions helped

On 49 vertices, the same degree in both colours can hide a decisive difference. Four vertices can have five common neighbours in the Paley graph. Changing which directions carry each colour reduces that maximum to four while keeping every degree at 24.

## A search over 70 choices

Write the vertices as points $(a,b)$ modulo seven. Two distinct points determine a slope, including a vertical direction. Assign four of the eight directions to red, and the other four to blue. Every point has six neighbours in each direction. Translating both endpoints preserves the slope, so every choice gives a colouring with the same degrees.

The [direction search](directions.cpp) checks all 70 choices, counting colour reversals separately. The maximum over triples in either colour is always seven. For four vertices, 42 choices give a maximum of five and 28 give four. A search limited to the usual square differences would miss the second group.

For example, identify $(a,b)$ with $a+bi$ where $i^2=-1$. In the usual Paley colouring the four vertices $0,1,3+i,3-i$ all see $2,3,4,1+i,1-i$ by square differences. This is the obstruction to using that colouring for $K_{4,5}$.

In the chosen colouring, a nonzero difference is red if its exponent in base $g=2+i$ is 0 or 1 modulo four. These are slopes $0,4,5$ and the vertical direction. This is the Peisert graph. In a grid ordering, its matrix has seven rows of seven blocks. Each block is circulant, since shifting the first coordinates together leaves the difference unchanged.

At order 61 the usual Paley rule works. Red differences are nonzero squares modulo 61 and the other nonzero differences are blue. Four vertices have at most six common neighbours of either colour.

## How the proof reduces the count

The matrix order is $0,1,g,g^2,\ldots$ with $g=2+i$ at order 49 and $g=2$ at order 61. The [reconstruction](rebuild.py) checks that the powers visit each nonzero point exactly once. Lean checks the action of each relabelling on every off-diagonal entry, allowing a uniform exchange of colours.

Multiplication by $g^{-2}$ lowers a positive exponent by two until it reaches zero or one. At order 49, $x\mapsto(x/g)^7$ fixes zero and sends $g$ to one. At order 61, division by $g$ does the same. Thus any nonzero vertex can move to one while zero stays fixed.

First move the first vertex to zero, using $x\mapsto1-x$ after reaching one if necessary. Then move the second vertex to one while fixing zero. Every forbidden copy would survive, possibly with its colour exchanged. The remaining choices are small enough to check directly by filtering the list of common neighbours in both colours.

## The 37-vertex question

The [screen](screen.txt) records 17 multicolour attempts. Each target string has one symbol per colour. A digit denotes a clique of that order, `s` a four-cycle and `d` a four-clique missing an edge. A score of zero would flag a candidate for verification. No run reached zero.

The [search](sweep.cpp) first changes single edges. It also tries shifting equal blocks together, changing a whole orbit of edges at once. The last column starts from the best block result and releases that restriction. Scores count forbidden copies with weight three for triangles, one for diamonds and two otherwise. The width column gives the best block size seen. Floating point rounding can affect the search.

For three four-cycles and a four-clique, imposing cyclic symmetry on the clique colour alone permits a sharper test. Call that colour black. Each of the 18 undirected distances modulo 37 is either black or available for the three other colours.

Take a set $U$ of vertices. For every centre $v$, let $k_v$ count its available neighbours in $U$. If $k_v=3q+r$ with $0\leq r<3$, at least $3\binom q2+rq$ pairs of these neighbours use the same colour at $v$. This minimum comes from splitting the neighbours as evenly as possible.

Each pair in $U$ can occur at most once per colour across all centres. A repeated pair in a colour gives a square. The sum of these minima must therefore be at most $3\binom{|U|}2$.

The [cyclic test](probe37.cpp) visits all 262,144 masks. Using the full vertex set excludes 106,762. A black four-clique excludes another 155,328. Taking the first 15 multiples of each step from 1 to 18 excludes 36 more.

The remaining 18 masks agree up to multiplication by units modulo 37. In one labelling, the available distances are 1 through 8 and 18. This leaves a specific three-colour problem. The calculation neither splits those edges successfully nor rules out a split. It gives no upper bound for unrestricted colourings.
