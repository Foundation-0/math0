# Direct searches at six finite cutoffs

Entries are **signed errors** $\sum_{j\in A}1/j-1$. The magnitude of the last column equals $\delta(N)$. Both exact checkers reproduce the magnitudes. [runs.json](runs.json) includes the actual denominator sets, the signed reduced fractions, and the slack index ($-1$ where unused).

| $N$ | Strict greedy | Adaptive slack | Restricted CRT | Global CRT |
|---:|---:|---:|---:|---:|
| 20 | $-1/42$ | $1789/21162960$ | $-1/5040$ | $-5/298452$ |
| 24 | $-1/42$ | $1/108680$ | $1/55440$ | $1/1105104$ |
| 28 | $-1/42$ | $1/12209400$ | $-1/386100$ | $1/12209400$ |
| 32 | $-1/42$ | $37/2762760$ | $1/393120$ | $-7/125215200$ |
| 36 | $-1/42$ | $1/177480$ | $-1/13613600$ | $-1/33599412$ |
| 40 | $-1/42$ | $1/177480$ | $-29/410810400$ | $-1891/1188638811360$ |

* Strict greedy scans denominators in increasing order and accepts a term exactly when the total stays below one. The three terms $1/2,1/3,1/7$ leave $1/42$, too little for a further strict addition here.
* Adaptive slack reserves the largest 12 denominators. With $T$ their total reciprocal mass, greedily fill the prefix strictly below $1-kT/16$ for each $0\le k\le16$. For each prefix optimize the nonzero absolute error at one over every subset of the reserved tail. The best slack indices are $7,9,9,7,5,8$. Only at 28 does this match the global optimum among the six trials. The moving tail makes the family non-nested.
* The restricted search permits all denominators except primes greater than $N/2$. The global search restores those primes. A solution containing denominator one and any additional term has error at least $1/N>1/42$ here, so the first checker omits one. The second includes it in both exact optimization domains.

## How the CRT construction chooses denominators

[blocks.py](blocks.py) sets $D$ to the LCM of permitted denominators. For each permitted prime $p>\sqrt N$, reserve the whole block $pj$ for $1\le j\le\lfloor N/p\rfloor$. These blocks are disjoint. Group their exact weights $\sum D/(pj)$ by residue modulo $p$. The rest of the denominators form a separate subset-sum table. For each candidate nonzero signed numerator $m$, the only admissible cofactor subsets $I_p$ satisfy
\[
 \sum_{j\in I_p}j^{-1}\equiv m(D/p)^{-1}\pmod p.
\]
The search combines several such conditions by CRT to enumerate only surviving classes in a symmetric interval. It tests the remaining blocks and checks whether the residual to $D+m$ occurs in the separate table. Keeping one mask per exact weight is sufficient because blocks are disjoint. The restricted search expands the interval by factors of 16, trying both signs in order of magnitude. Its attainable gap bounds the global search.

For the restricted run at 40, $D=6983776800$ and $m=-493$. For $p=7,11,13,17,19$ the block lengths are $5,3,3,2,2$. The selected cofactor sets $\{2\},\{1,3\},\{1\},\varnothing,\{2\}$ have residues $4,5,1,0,10$, respectively. The other denominators are $5,10,16,18,20,24,25,27,30,32,36,40$. Their exact contribution completes the requested numerator.

## Independent checks and scope

[split.py](split.py) verifies the submitted sets by reduced fractions and computes each optimum independently by splitting the permitted list in half, enumerating on the $N!$ lattice and checking the nearest complements on either side, skipping zero distance. It verifies the adaptive prefix and checks every slack choice. [verify.py](verify.py) tests each checker on the original evidence and 32 distinct corruptions, in each of three interpreter modes. The seven faults per method are sign reversal, changed denominator of the error, invalid slack index, duplicate term, missing term, reversed order, and denominator zero. Four more affect the height or JSON syntax. See [verification.log](verification.log).

~~~sh
timeout -k 5 60 python3 -I -B blocks.py --emit
timeout -k 5 270 python3 -I -B -W error verify.py
~~~

These finite calculations illustrate the difference between local congruences and exact completion. They cannot show a change of asymptotic rate. A construction producing smaller gaps gives a lower bound on $-\log\delta(N)$, while lowering the upper bound on its normalized lower limit requires excluding all sufficiently small nonzero errors along a subsequence.
