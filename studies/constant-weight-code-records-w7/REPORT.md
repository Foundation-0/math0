# How a change at length 41 reached six other lengths

Two words with seven ones differ in twice the number of positions that belong to the first word alone. If they share four positions, their distance is at most six. This makes a four-element set a useful unit of search. A code of distance eight can use it in at most one word.

## Search

The initial survey included the [unrestricted binary table](https://aeb.win.tue.nl/codes/binary-1.html) and the [ternary table](https://aeb.win.tue.nl/codes/ternary-1.html). They list 260 to 340 for A₂(17,6) and 123 to 237 for A₃(14,8). The computational search focused on constant weight, where small intersections allow early rejection of a partial word.

The file `data/survey.csv` counts candidates outside 86 public codes at distances 6, 8 and 10. Each row includes the seed path relative to Brouwer’s codes directory and the seed digest. None of these codes allowed a direct addition. For the length 41 seed, 1,583 candidates conflicted with just one existing word and 1,879 conflicted with two.

The starting code had 1,851 words. The construction at length 41 keeps 1,655, removes 196 and adds 206. That gain of ten matters twice. The larger code has more words to keep when shortening, and the changed pattern of unused four-element sets affects which words can be added after a cut.

The search indexes the 35 four-element sets in each word. It builds candidate words one position at a time and abandons a partial word when it conflicts with too many different rows. The replay uses limits of two and three. Several collisions with the same row count as one conflict.

Each vertex of the search graph represents an old word or a candidate. A population count on the intersection of two integer masks tests whether their vertices conflict. The search keeps a set of vertices with no conflicts. It adds free words, trades a row for a candidate with one conflict and occasionally removes two rows to insert one candidate. The last move can make several more additions possible.

The code records recently displaced rows to discourage reversing a trade. It restarts from the input if the loss exceeds one word or the search stalls. After a gain the next stage can rebuild the graph. The stage list in `scripts/search.cpp` gives the random seed and stopping point of each retained run.

## Construction by length

Shortening keeps rows with a zero in a chosen coordinate and deletes that coordinate. Positions below count from zero at the right, within the input to each step.

| Output length | Starting point | Size before exchanges | Final size |
|---:|---|---:|---:|
| 41 | Public seed | 1851 | 1861 |
| 40 | Remove 18 from length 41 | 1549 | 1561 |
| 39 | Remove 32 then 18 from length 41 | 1286 | 1308 |
| 38 | Remove 10 from length 39 | 1077 | 1099 |
| 37 | Remove 2 from the 1098-word intermediate at length 38 | 901 | 924 |
| 42 | Extend length 41 | 2146 | 2181 |
| 43 | Extend length 42 | 2253 | 2297 |

At length 40, the cut that kept the most words initially gave 1,550. A cut that kept one fewer produced the larger code after repair. At length 37 the construction branches before the last exchange at length 38.

To extend a code, put zero in the new coordinate of each old word. For the additional words, put one there and choose six old positions. A choice can meet each old word in at most three places. Two choices can share at most two old positions since they already share the new one. At length 41 there were 1,101 eligible choices. The best of 64 greedy orders added 285.

A separate search took all cyclic rotations of a candidate together, then tried individual words. It stayed below the table at every tested length. Deleting any single position without filtering the rows reduced the minimum distance to seven. The file `data/neighbours.csv` records both tests and the direct extensions. A further search at length 44 reached 2,462 against 2,497 listed.

## What the proof checks

In `lean/Records.lean`, a word is a function from the n positions to Boolean values. Its support lists the positions containing a one in decreasing order. Hamming distance counts ones in the coordinatewise exclusive-or. For two words x and y with c common positions, `Packing.count` proves the identity

$$
|x|+|y|=d(x,y)+2c.
$$

Each row has a distinct integer index. A table assigns indices to four-element subsets. The address for positions a > b > c > d is

$$
\binom{a}{4}+\binom{b}{3}+\binom{c}{2}+d.
$$

The checker tries every way to take or skip positions until it has selected four. For each selection it demands that the table return the current row index. If two rows shared four ones, the same address would have to return both indices. Even a collision in the address formula could only cause an extra constraint.

`Packing.selection` proves this lookup property for a sublist. The common positions form a sublist of each support. For distinct indices there can therefore be at most three common positions. With both weights equal to seven, the identity gives distance at least eight.

`Packing.sound` also proves injectivity and checks a specific pair attaining eight. The declarations pack numbers into hexadecimal blocks for storage. The kernel checks batches of at most 96 rows and joins the batches with `Packing.runJoin`. The generator supplies data and proof terms. No correctness assumption about the generator is needed.

The integer verifier counts bits after exclusive-or. The coordinate verifier independently reads the lines as ordered lists and merges each pair, counting unmatched positions. Each run covers 9,847,111 pairs across seven separate codes. The full counts appear in `data/distances.txt`. Both checks rejected a lost row, a short line, a bad symbol, the wrong weight, a duplicate and a pair at distance two.

## Quantization

A larger minimum distance separates codewords. Quantization asks how close a random input is to its nearest reconstruction. To measure that distinction, each binary word x gives a unit direction

$$
u = \frac{x-(7/n)\mathbf{1}}{\sqrt{7(1-7/n)}}.
$$

All directions lie in the plane perpendicular to the vector of ones. The encoder selects the largest inner product with the input. The decoder multiplies that direction by one fixed radius, fitted to the mean winning inner product on 8,192 calibration vectors. No gain or mean is transmitted. The error counts all n coordinates, including the component perpendicular to the plane.

Each source has independent coordinates of mean zero and variance one. The Laplace scale is 1/√2. The generator uses seed 20261227 with the length and source indicator. For each case, 32,768 fresh vectors go through every method. The reported error is mean squared error per coordinate.

### What a bit buys

With M words a fixed index takes B = ⌈log₂ M⌉ bits. The scalar encoder sends the signs of B fixed coordinates. It reconstructs those values at ±E|X| and the rest at zero. A second test takes a randomly permuted subset of 2^(B−1) words and uses B−1 signs, so both methods use every possible index. The vectors had lower mean error in all 28 fixed budget comparisons.

The second scalar encoder can spend different numbers of bits on different samples. It sends zero inside a symmetric interval and a sign outside. Its nonzero reconstruction magnitude is the conditional mean of |X| outside that interval. For tail probability p, the three symbols have probabilities 1−p, p/2 and p/2. We set their total entropy over n coordinates to B bits.

This last comparison assumes ideal entropy coding over many vectors. The CSV reports the observed mean information cost, which varies slightly around B. No finite stream overhead is charged. The vector index still costs B bits on every sample.

### Mean squared error for the full codes

| n | Bits | Gaussian vector | Signs | Entropy scalar | Laplace vector | Signs | Entropy scalar |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 37 | 10 | 0.75232 | 0.82843 | 0.77293 | 0.76278 | 0.86687 | 0.65556 |
| 38 | 11 | 0.75154 | 0.81464 | 0.76034 | 0.76080 | 0.85556 | 0.63731 |
| 39 | 11 | 0.75357 | 0.82268 | 0.76519 | 0.75796 | 0.85780 | 0.64423 |
| 40 | 11 | 0.75153 | 0.82477 | 0.77179 | 0.75780 | 0.86209 | 0.65111 |
| 41 | 11 | 0.75100 | 0.82845 | 0.77503 | 0.75860 | 0.86718 | 0.65603 |
| 42 | 12 | 0.75130 | 0.81752 | 0.76345 | 0.75574 | 0.85686 | 0.63950 |
| 43 | 12 | 0.75644 | 0.82284 | 0.76880 | 0.75886 | 0.86010 | 0.64826 |

The entropy scalar encoder lost by 0.00880 to 0.02403 on Gaussian inputs and won by 0.10258 to 0.12349 on Laplace inputs. The largest paired standard error was 0.00142. The mixed result matters because large Laplace coordinates carry enough energy to reward a method that spends bits selectively.

### How much did the ten extra words matter?

At 11 bits the original length 41 seed already gave Gaussian error 0.75127. The repaired code gave 0.75100 on the same vectors. The paired decrease was 0.000267 with standard error 0.000105. For Laplace the decrease was 0.000141 with standard error 0.000100. The latter result leaves the direction of the population effect uncertain.

The comparison in `data/control.csv` includes the effect of replacing rows and fitting a new radius. The small changes show why the gap to scalar signs cannot be credited to those ten extra words alone. All standard errors here measure variation across test vectors with the fitted codebooks held fixed.
