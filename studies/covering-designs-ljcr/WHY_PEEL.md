# Reusing the triples on 38 points

The 44 point search produced 570 blocks on the first 38 points and 684 with exactly one of six special points. These 1,254 blocks already cover every triple on the first 38 points exactly once. Keeping them leaves a smaller problem that can be solved for several numbers of special points.

Pair i with i+19 for i from 0 to 18. For each original special point, its 114 blocks cover every pair of ordinary points except these 19 pairs. The count is exact. Each block supplies six pairs and 114 times six equals 684, which is 19 short of 703. The pair identities can be checked directly in the files.

## Adding up to three points

The code writes the 38 points as two rows of 19. It shifts both rows by the same amount. The array `families` gives three groups of starting sets. In each group two quadruples and four triples offer two ways to partition the same ordinary pairs after all 19 shifts. Both choices cover 228 pairs. The three groups together partition the 684 pairs outside the matching.

For one extra point, adjoin it to each quadruple. For two, adjoin both to each triple. For three, assign a different point to each group. Add that point to the quadruples and the other two to the triples. Every new point then occurs with every ordinary pair outside the matching. For three extra points each pair of new points also occurs with every ordinary point.

For 43 points, remove one special label from the blocks containing it and fill the vacant place with an unused ordinary point. The triples on ordinary points survive this change.

## Completing the matching

Each of the 19 matched pairs receives a family of triples on the special points. Joining the pair to a triple gives a block of five. The triples cover every special pair still required with an ordinary point, and each special point occurs with the matched pair. For eight or nine special points, earlier blocks already cover pairs of new points with ordinary points.

Permuting the templates from one matched pair to the next lets the program choose triples that have yet to occur. Two or three extra blocks confined to the special points handle the remaining triples in the last two cases.

| Points | Retained or filled | Extra points with ordinary pairs | Matching | Special only | Total |
|---:|---:|---:|---:|---:|---:|
| 43 | 1,254 | 0 | 76 | 0 | 1,330 |
| 44 | 1,254 | 0 | 114 | 0 | 1,368 |
| 45 | 1,254 | 114 | 133 | 0 | 1,501 |
| 46 | 1,254 | 228 | 190 | 2 | 1,674 |
| 47 | 1,254 | 342 | 209 | 3 | 1,808 |
