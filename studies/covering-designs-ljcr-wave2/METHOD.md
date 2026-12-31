# How the blocks were found and checked

## A direct search on 19 points

Write the first 16 labels as four binary coordinates. Translate by flipping any one coordinate. Add the permutation below, given by the images of 0 through 18 in order. It acts linearly on the first 16 points, exchanges 16 and 17 and fixes 18.

```text
0 10 12 6 15 5 3 9 11 1 7 13 4 14 8 2 17 16 18
```

Applying these permutations repeatedly partitions the nine point blocks into 1,586 orbits and the six point requirements into 498 orbits. If a block contains a particular six, its images cover the entire orbit of that six. Selecting one block orbit costs its number of distinct blocks.

The search favours moves that fill many uncovered requirements per block. It increases the weight of persistent gaps and temporarily discourages reversing a move. The solution uses 24 orbits. One has size 2, one has size 4, four have size 8, four have size 16 and fourteen have size 32. Together they give 550 blocks. Exactly 16,416 of the 27,132 sixes occur once.

## Repairing archived covers

For the other thirteen designs, the starting blocks come from Daniel Gordon and the contributors credited in `sources.json`. The [archive licence](https://creativecommons.org/licenses/by/4.0/) permits reuse with attribution. The files in `starts` subtract one from every point and sort each block. They preserve the original order of the blocks.

The program removes a block with few requirements that only it covers. It then chooses an uncovered subset and looks for a block missing one of its points. Exchanging a point can fill this gap and leave others. The program scores each exchange by subtracting the weight of the gaps it fills from the weight of those it creates.

For each subset the program tracks the count of blocks containing it and the exclusive OR of their indices. When the count falls to one, this identifies the sole remaining block. The program can then update the cost of removing each of its points without scanning the other blocks.

For C(35,6,4), the two lists differ by 447 archived blocks removed and 424 new blocks inserted. The net saving is 23. Each repair starts at the target parameters. No row counts a bound obtained solely by taking a link or an extension. The search also tried t equal to five and found no strict improvement there.

## Independent checks

The C++ replay uses the fixed seeds and step counts in `sources.json`. The standalone C++ verifier marks subset ranks in a Boolean array. The first Python verifier enumerates masks of fixed weight. The second removes tuples from the complete set of required tuples. All three check block count, size, order, uniqueness, point range and coverage.

Each of the four tests per file drops a block, changes one label, shortens a block or uses an out of range label. The single label change preserves block size, order and uniqueness. It removes a point from a subset that occurs just once. Every checker must detect the resulting gap before any file digest check.

## What Lean proves

A block is a natural number whose first v bits describe membership. The function `weight` adds those bits. A path `Pick v t [] xs` chooses t successively smaller labels below v. Prepending each label gives an increasing list. Every t-subset can be read this way, starting with its largest label.

For an increasing list, the generator sums binomial(x,i) over its labels x at positions i starting at one. This sum locates a suggested block index. The kernel checks the index against the bound and tests every chosen bit. The proof works for arbitrary hints, so an incorrect rank cannot excuse a missing subset. The offset width grows when a binomial coefficient exceeds 65,535.

Each `explicitCover` theorem checks the embedded blocks. Each `upper` theorem proves `C_le v k t b`, the existence of a family indexed by `Fin b` with the stated sizes and coverage. Even a repetition would give an upper bound. The three external verifiers require distinct blocks. The comparisons with published numbers are separate from the proofs.
