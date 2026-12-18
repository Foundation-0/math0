# A 15-state walk for three-sunflower-free families

Let $f(n)$ be the largest size of a family of subsets of $[n]$ containing no three distinct sets with equal pairwise intersections. Then

$$
C_{49}=\limsup_{n\to\infty} f(n)^{1/n}>1.571689079515775735.
$$

The largest gain came from changing the returns to the two terminal states. Restrict Manan Gupta's [ten-state construction](https://github.com/mnn31/sunflower-49a/tree/009f46e28e9283743d950bc90e2525ec1cf9759f/ship/49a-v3) to states $0,1,2,3,4,6,7,8$ in that order. Of the 2,758 remaining edge entries, keep 2,430, remove 328 and add 382. The two lists from state 3 back to states 0 and 1 grow from 150 and 71 to 174 and 93. The reachable relation on these eight states is exactly the restriction of Gupta's relation. This already gives a rate above 1.571688714676892824. Seven further states give the bound above.

## Replay

Run from this directory with Python 3 and the standard library.

```sh
sh replay.sh -I -B
```

[automaton.txt](automaton.txt) contains the state count, the number and list of ordered triples, then the number and list of nonempty edges. Each edge row gives its source, target, length and distinct 15-bit words as integers. A word on two edges counts as two entries. [certificate.json](certificate.json) gives the matrix, vector and rational bounds. The replay needs no solver or network access.

- [count.py](count.py) reconstructs every ordered edge count, including repetitions. For a pair $x,y$, the third word consists of their intersection together with any subset of the coordinates omitted by both. It also checks the eight-state comparison and reachability on each successive set of states.
- [certify.py](certify.py) regenerates the certificate, bounds both spectral radii by integer comparisons, and checks the two endpoint covers and a finite count.
- [verify.py](verify.py) is a separately written check sharing no code with either program or the search. It intersects bitsets for the low eight and high seven bits, traverses unordered state triples, and checks the integer inequalities directly. Run `python3 -I -B verify.py automaton.txt certificate.json --compare gupta.txt --test` to run it alone, including 28 negative controls.

The final graph has 102 nonempty edges and 5,260 entries. Of the $102^3=1{,}061{,}208$ ordered edge triples, 251,934 have reachable sources. Of these, 22,521 admit a compatible choice of words, with 2,750,668 compatible ordered choices in total. There are 1,179 reachable ordered state triples and zero violations.

## Why the walks count distinct sets

Start and finish in $\{0,1\}$. Write the initial state as one bit, a word on each edge of the walk in low-bit-first order, and the complement of the final state. A walk of length $k$ gives a subset of $[15k+2]$.

A triple of bit strings is compatible if no coordinate has exactly two ones. This is equivalent to equality of all three pairwise intersections. Allowing repetitions in the test is essential. The two checks establish the following facts for the relation $R$ listed in the data.

1. $R$ is symmetric and contains all diagonals. The compatible start triples are $000,111$ and the permutations of $001$.
2. Follow three edges from a triple in $R$ with compatible words. The target triple is in $R$. If the three targets coincide, the sources and the words also coincide.
3. The least relation reached from the start triples by these transitions is $R$. It contains no permutation of $011$.

For three compatible walk outputs the states therefore remain in $R$ throughout. On the final states the complemented bit excludes every permutation of $001$. Since $R$ excludes the permutations of $011$, the final states agree. Apply the second fact backwards, layer by layer. All three labelled walks agree. This rules out three distinct sets forming a sunflower. It also proves injectivity, since two walks with the same output and a repeat of either one give a compatible triple.

## Growth and strict comparison

Let $M_{ij}$ count the words from $i$ to $j$, and let $u=(1,1,0,\ldots,0)^T$. The number of sets is $u^T M^k u$. The smallest components of $(M^T)^2u$ and $M^2u$ are 7 and 15 respectively. Thus $u^T M^{k+4}u$ is at least the sum of all entries of $M^k$, while $u^T M^k u$ is at most that sum. The spectral radius formula gives the limiting rate $\rho(M)^{1/15}$.

For a direct lower bound take

$$
P=882062855455616907980108,\qquad Q=10^{21},\qquad
D=2828057245680532115,\qquad b=\frac{1571689079515775735}{10^{18}}.
$$

The positive integer vector $v$ in the certificate satisfies $QMv\ge Pv$, $v\le D M^2u$ and $Qb^{15}<P$. Hence for every integer $t\ge 0$,

$$
f(15(t+2)+2)\ \ge\ u^TM^{t+2}u\ \ge\ \frac{v_0+v_1}{D}\left(\frac PQ\right)^t.
$$

Taking roots gives $C_{49}\ge(P/Q)^{1/15}>b$. For a finite check put $r=P/(Qb^{15})$. At $t=2^{100}$ the verifier checks $(v_0+v_1)(1+t(r-1))>D b^{32}$. Bernoulli's inequality then gives more than $b^n$ sets at $n=15\cdot 2^{100}+32$ and the same conclusion for every larger $t$. Padding with unused points and using the strict exponential gap gives $f(n)>b^n$ for all sufficiently large $n$.

For each matrix, bounding every ratio $(Mv)_i/v_i$ above and below bounds its spectral radius by the same endpoints. The upper bound follows by conjugating with the diagonal matrix of $v$ and taking the maximum row sum. Iterating the lower inequality gives the lower bound. The verifier uses integer cross-products with fifteenth powers to obtain the open intervals

| Matrix | Lower endpoint for the rate | Upper endpoint for the rate |
|---|---:|---:|
| [Gupta](gupta.txt) | 1.571642688886500504 | 1.571642688886500505 |
| [This construction](automaton.txt) | 1.571689079515775735 | 1.571689079515775736 |

The gain in limiting rates is strictly between 0.000046390629275230 and 0.000046390629275232.

[Search and attribution](SEARCH.md) describes the exchanges and the extensions. AI assisted with the search, verification programs and exposition. The replays here are automated author-side checks.
