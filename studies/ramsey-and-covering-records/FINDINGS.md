# The lower bound increases by two

The 595 edges of the witness split into 86 red, 86 green, 86 blue and 337 black edges. No four vertices form a square in any one of the first three colours or a black clique. The resulting interval is

$$36 \le R(C_4,C_4,C_4,K_4) \le 48.$$

## Published comparison

| Source | Lower bound | Upper bound |
| --- | ---: | ---: |
| [Dybizbański and Dzido, Theorem 6 (2011)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p154/pdf/#page=5) | 34 | 50 |
| [Lidický and Pfender, Theorem 8 (2020 preprint revision)](https://arxiv.org/pdf/1704.03592#page=4) | 34 | 48 |
| [Radziszowski, DS1 revision 18, §6.3.3(a), p. 64 (24 April 2026)](https://www.cs.rit.edu/~spr/ElJC/sur.pdf#page=64) | 34 | 48 |
| This colouring, retaining the published upper bound | 36 | 48 |

Dybizbański and Dzido give a 33-vertex matrix in Figure 7. The present matrix has 35 vertices. The Ramsey number is the least order at which every colouring contains a forbidden copy, so each matrix gives a lower bound one greater than its order.

The comparison uses the [survey revision history](https://www.cs.rit.edu/~spr/ElJC/eline.html) and a literature search through 27 December 2026. The search for this four-colour tuple found no stronger published lower bound. Entries with a triangle in place of one of the three squares concern a different number. The exact value remains open.

## Can one more vertex be added?

Keeping the 595 edges fixed, no assignment of the 35 new edges works. Suppose a new vertex sends red edges to a set S. Two members of S with an old common red neighbour would complete a red square through the new vertex. The green and blue sets obey the same rule in their own colours.

For each colour there are 228 inclusion-maximal sets obeying this rule. Of these, 99 have size three, 119 have size four and 10 have size five. Any valid choice can be enlarged to one of these sets if the other colours are ignored.

The old graph has 876 black triangles. Every one needs a vertex in the union of the three chosen sets, since a triangle with three new black edges forms a black clique. Even allowing the enlarged sets to overlap, the minimum number of missed triangles over all 11,852,352 triples of sets is 48.

[structure.py](structure.py) computes this minimum. This separate finite check concerns extensions of the given matrix. A colouring on 36 vertices could change the old edges.
