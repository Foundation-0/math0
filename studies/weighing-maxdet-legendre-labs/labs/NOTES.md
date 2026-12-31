# LABS at lengths 67–130

**N0 for all 64 lengths.** Each energy in `benchmark.csv:2–65` is an upper bound on the minimum energy at that length. All were recomputed from bits with 0 mapping to −1 and 1 to +1. No strict improvement was found. [Packebusch and Mertens](https://arxiv.org/abs/1512.02475) report unrestricted optimality through 66 and skew optimality through 119. No unrestricted optimality claim is made here.

## Public comparisons checked on 2026-12-29

The [Maribor laboratory](https://labraj.feri.um.si/en/research/mf) links to the Bošković, Brglez and Brest archive. The table takes minima from the following sources. A lower public construction counts even if independent novelty review is pending. This is a snapshot of the sources located.

| Key | Selected rows | Source and decoding |
|---|---:|---|
| K04 | 30 | [Archived Knauer table](https://github.com/borkob/git_labs/blob/1aa123407636e48630174e0bf122037e369c1d68/results-2016/2004-Knauer-original.html#L438-L635), first run-length word for a length, alternating from zero |
| BBB18 | 18 | [2018 skew file](https://github.com/borkob/git_labs/blob/1aa123407636e48630174e0bf122037e369c1d68/results-2018/2018-labs-skew.txt), binary coordinate, preferred on ties |
| Z25 | 12 | [Zhang, Shen, Kumar and Pistoia, Table II](https://arxiv.org/pdf/2504.00987v2#page=8), expand each hex digit MSB first and keep the first N bits. All 16 improved lengths were checked. Use the first word at 92. |
| DH26 | 3 | [Discovery@Home, Oct 20](https://github.com/discoveryathome/labs/blob/1e65ddd66191355ba5fd86b9788d6c02e9329a82/research/donor-60m-20261020/README.md). Delete the first bit from Z25 at 109 and 119 to get (108,666) and (118,799). Delete the last bit of Z25 at 120 to get (119,771). |
| PR7 | 1 | [Discovery@Home PR 7, Oct 22](https://github.com/discoveryathome/labs/pull/7). Prepend 01 to Z25 at 112 to get (114,761). |

The four public updates lower the Z25 energies 670, 777, 807, 787 at lengths 108, 114, 118, 119 respectively. [Stapleton](https://doi.org/10.5281/zenodo.24765364) also reports 666 and 799 at 108 and 118. Other deposits cover [235–442](https://doi.org/10.5281/zenodo.24748121), [228–268](https://doi.org/10.5281/zenodo.24745709) and [314–588](https://doi.org/10.5281/zenodo.24766362). [Pšeničnik et al.](https://arxiv.org/abs/2607.09688) report improvements at 450–527 and 573.

| First N | Eight energies in ascending length order |
|---:|---|
| 67 | 241 250 274 295 275 300 308 341 |
| 75 | 329 334 358 347 339 352 372 377 |
| 83 | 377 430 414 439 431 448 432 453 |
| 91 | 477 490 486 499 479 520 536 529 |
| 99 | 553 578 578 567 555 600 620 645 |
| 107 | 645 666 658 707 687 728 736 761 |
| 115 | 745 802 786 799 771 824 844 885 |
| 123 | 893 922 846 875 887 932 920 945 |

## CPU search

`search.cpp:48–87` updates each lag by $-2x_i(x_{i-k}+x_{i+k})$, taking missing terms as zero. A skew move flips reflected bits together. Odd lags vanish and the even-lag update doubles, adding back 4 xᵢ xⱼ for the mutual distance j−i. Global negation permits fixing the middle sign. Scores use signed integers. At n ≤ 130 every correlation fits in 16 bits and the sum of squared lags is at most 129 × 130 × 259 / 6.

`search.cpp:89–164` combines crossover, restarts, mutation and tabu search. Each run has 2,048 rounds of 512 moves. The first half is independent of reference bits. The second also mutates the reference, projected onto skew when appropriate. `trials.csv:2–97` records both scores and bitstrings, with “blind” denoting the first half. The 64 unrestricted and 32 skew runs evaluated 8,237,613,056 neighboring moves, counting repeats, including 5,855,248,384 at lengths 67–115. Only the skew runs at 67 and 71 tied the unrestricted benchmark before seeding. With seeding, 64 unrestricted and 18 skew runs tied it.

## OBSTRUCTION restricted to Hamming distance 1–5

For each of the 64 **specific** strings in `benchmark.csv`, every sequence differing in 1 to 5 positions has strictly higher energy. `shells.csv:2–321` records the 320 minima and zero-based flips attaining them from full enumeration of 6,449,079,792 neighbors. The smallest increases across centers at distances 1 through 5 are 28, 108, 144, 144 and 128. This gives no exclusion at larger distances.

Expanding each lag square gives $n(n-1)/2$, plus $2x_a x_c$ for $a<c$ of equal parity (a shared endpoint), plus $4x_a x_b x_c x_d$ for $a<b<c<d$ with $a+d=b+c$ (two equal-gap pairings). Substitute xᵢ(1−2fᵢ) with binary flip flags and drop the constant. `neighborhood.cpp:36–59` forms the linear, quadratic and cubic coefficients L, P, T. The quartic coefficient Q is zero or ±64. Full enumeration at lines 127–181 checks every shell size against the binomial coefficient and scores each reported minimizer directly.

For a fast strictness check at lines 68–125, evaluate sizes 1–3 directly. On each triple let s, p and t be the sums of its L, P and T coefficients. Define F₄ = 2s+3p+6t and F₅ = s+2p+6t. Summing Fᵣ over triples of an r-set gives six times its energy change excluding quartics by incidence counting. For four positions the omitted amount has magnitude ≤384. For five positions a<b<c<d<e at most three quartics can be nonzero. The subsets abcd and abce are mutually exclusive, as are abde and acde, leaving bcde. Thus the omitted amount has magnitude ≤1,152.

Any nonpositive change has a minimum triple score f satisfying 4f ≤ 384 or 10f ≤ 1,152 respectively. Extend each such triple. At five positions the three extra triples through each new point have sum g. The six remaining triples each cost at least f, requiring 7f+g ≤ 1,152. With both extensions the last three triples each cost at least f, requiring 4f+g₁+g₂ ≤ 1,152. All survivors are scored with the exact quartic terms. The self-test compares both methods with direct popcount scoring on all 2,016 centers of lengths 5 through 10.

## Replay from the workspace root

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1
g++ -std=c++17 -O3 -march=native labs/neighborhood.cpp -o ./labs/neighborhood
./labs/neighborhood --strict < labs/benchmark.csv
./labs/neighborhood --self-test
./labs/neighborhood < labs/benchmark.csv | cmp - labs/shells.csv
g++ -std=c++17 -O3 -march=native labs/search.cpp -o ./labs/labs-search
./labs/labs-search 2048 512 < labs/benchmark.csv | cmp - labs/trials.csv
```
