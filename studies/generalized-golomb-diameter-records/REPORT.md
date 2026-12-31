# How the twelve bounds were checked

For a set of integer marks $A$, let $r(d)$ count the ordered pairs $(x,y)$ in $A$ with $y=x+d$. A ruler of multiplicity $g$ satisfies $r(d)\le g$ for every $d>0$. Reversing a pair gives the same count for the negative difference. Zero is excluded. The constraint concerns differences. No bound on representations as sums is claimed.

## Prior art through 27 December 2026

The [comparison table](FINDINGS.md) gives the best published diameter I located for each of the twelve cells. All twelve use the same definitions of multiplicity and diameter. The following checks distinguish the printed bounds from values calculated here using an existing method.

* C. A. Martos Ojeda, D. F. Daza Urbano and C. A. Trujillo Solarte, [Near-Optimal g-Golomb Rulers](https://doi.org/10.1109/ACCESS.2021.3075877), IEEE Access 9 (2021), 65482–65489. On [page 65488](https://www.researchgate.net/publication/351367533_Near-Optimal_g_-Golomb_Rulers/fulltext/60a142c8299bf14769a28bdd/Near-Optimal-g-Golomb-Rulers.pdf#page=7), Table 6 gives the $g=2$ entries and Table 7 gives $g=3$.

* In Table 6 the columns headed $m,a_m$ give 162 and 174 for 20 and 21 marks. Table 7 gives 87, 116, 122, 129, 144, 150, 161, 189, 197 and 216 for 19 through 28 marks. The authors normalise the first mark to zero. Their $a_m$ is the diameter, so no shift is needed for this comparison.

* A. Gupta and K. O’Bryant, [Optimal Diameters of High Multiplicity g-Golomb Rulers](https://arxiv.org/pdf/2605.14229v2#page=3), version 2, 9 November 2026. Table 1 indexes columns by $b=n-g$. The two rows end at $b=17$ for $g=2$ and $b=15$ for $g=3$. The twelve cells fall in the gaps discussed in Section 7, problem 3.

* The exact values in [A392461](https://oeis.org/A392461) end at 19 marks with diameter 126. Those in [A392462](https://oeis.org/A392462) end at 18 marks with diameter 73. The [combined array](https://oeis.org/A393905) uses the same offset convention as Table 1.

* A. Gupta, [Modular Constructions of g-Golomb Rulers](https://math.colgate.edu/~integers/aa151/aa151.pdf#page=18), Integers 26 (2026), A151, 22 December. Table 4 on page 18 prints results for 5, 10, 18, 50 and 124 marks at these multiplicities. Its four large examples provide checks on the computation below.

* The review also covered references to the 2021 paper, the [2022 thesis by L. M. Delgado Ordoñez](https://repositorio.unicauca.edu.co/xmlui/handle/123456789/6872), Section 3.1, and searches for the parameter values under generalised Golomb rulers, thin Sidon sets and bounded difference multiplicity. I found no tighter published entries. Unindexed or unpublished examples could change that comparison.


## Recomputing the modular comparison

The C++ program `parents.cpp` applies the finite search in Section 7 of Gupta's paper to the target sizes. For each relevant prime power $q\le127$, it constructs the quadratic trace-one set and the cubic trace-zero set. For primes it also constructs the Ruzsa set. The allowed higher extension degrees and the eligible Paley sets have fewer than 19 marks.

For each original period $v$, the code tests divisors $h$ of $v$ up to 3. It reduces marks modulo $v/h$, removes duplicates and measures all nonzero cyclic difference counts. It then multiplies by every invertible residue up to sign and measures every consecutive block of $n$ marks around the circle. Reflecting the circle preserves these spans.

The shortest spans for 50 and 124 marks are 1081 and 7036 at multiplicity two, and 742 and 4717 at multiplicity three. These match the minima in Gupta's Table 4. Applying the same computation to the target cells gives two values below the 2021 table. A Ruzsa set at $q=23$ gives 156 for $(2,20)$. A quadratic set at $q=23$ gives 119 for $(3,21)$. Both values are computed here.

Each line of `data/parents.txt` gives $g$, $n$, the span, family, $q$, quotient factor, multiplier and normalised marks. The family codes B, R and S denote the quadratic, Ruzsa and Singer constructions. The script `comparisons.py` checks the resulting ordinary rulers. The comparison is limited to the stated families and cutoff.

## Finding a shorter ruler

Each line of `data/rulers.txt` gives $g$, $n$, diameter, seed and the $n$ marks in increasing order. The search fixes both endpoints. A trial starts with a compressed modular example, a set formed by moving the two halves of that example closer, or a random set biased towards the ends.

The cost is the total excess above $g$ over all positive distances. The search moves a mark involved in a repeated distance. It updates the counts after removal and scores all vacancies against the distances already at capacity. A midpoint can add two copies of the same distance. The score accounts for that extra copy. A short tabu list discourages an immediate return to a recent position.

When the cost is small, the program tries an exact repair. It removes up to five marks, then uses a bitmap to enumerate feasible insertions in increasing order. A branch stops when it has fewer available positions than missing marks. This search exhausts the possible completions of a fixed feasible remainder if none succeeds. The outer search is heuristic.

To replay the twenty-mark example from the package root, run

```sh
work=$(mktemp -d)
g++ -std=c++17 -O3 scripts/search.cpp -o "$work/search"
"$work/search" 3 20 94 123 1 < data/parents.txt
```

The final argument controls how many consecutive seeds to try. The search uses a single CPU thread. The proofs use only the marks and the stated numerical parameters.

## Independent checks

`enumerate_pairs.py` subtracts marks for each pair of indices and counts the results. For each vacancy it adds the new distances to the existing counts. It also compares each list and theorem statement with the Lean source.

`correlate.py` reads bytes, translates the marks by one and encodes them as bits of an integer. For each shift $d$, the number of set bits in $B\mathbin{\&}(B\gg d)$ is $r(d)$. It repeats this test after adjoining each possible mark. The two scripts share no verification code.

The test driver runs each verifier in the following modes. It checks a valid file first, then ten damaged files per mode.

```text
-I -B
-I -O -B
-I -B -W error
```

## Formal statement

`Rulers.lean` imports only `Init`. For example, `Thin.bound3_20` proves that the explicit list satisfies `Ruler 3 20 94` and compares 94 to both benchmarks. The definition counts all targets equal to $x+d$ for every starting mark $x$. Strict order implies distinctness. The proof of `Thin.Ruler.interval` translates the list by one and preserves each count.

The kernel compares a bit table with the list at every position from 1 to twice the diameter. This covers every lookup for a positive shift through the diameter. Larger shifts have count zero by the endpoint bound. For each vacant position, one byte of a separate integer proposes an offending distance. Lean checks that distance and counts the pairs again after insertion.

The formal result concerns the listed integers, their inequalities and the failure of every single insertion. The attribution of earlier numbers and the coverage of the literature search remain separate from the proof.
