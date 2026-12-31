# Three free coordinates improve 116 covering code bounds

Every code over 21 symbols that covers all words of length eight within four changes needs at least **4,212 codewords**. The previous lower bound was 3,288. The same counting argument gives 115 other strict improvements, including all 58 lower bounds in [Marosi, Table 2](https://arxiv.org/pdf/2608.19872v3#page=4).

Write $K_q(n,R)$ for the least size of a set of words in $\{0,\ldots,q-1\}^n$ such that every word differs from a member of the set in at most $R$ coordinates. The proof allows arbitrary codes. It uses no field structure.

| Quantity | Previous lower bound | Proved here | Increase |
| --- | ---: | ---: | ---: |
| $K_5(9,3)$ | 354 | 355 | 1 |
| $K_{17}(8,4)$ | 1,464 | 1,866 | 402 |
| $K_{21}(8,2)$ | 3,343,629 | 3,635,595 | 291,966 |
| $K_{21}(8,3)$ | 82,595 | 97,874 | 15,279 |
| $K_{21}(8,4)$ | 3,288 | 4,212 | 924 |

The [full table](data/bounds.tsv) gives the previous bound, the proved bound and three integer weights for each choice of $q,n,R$. There are 61 improvements at radius two, 40 at radius three, 14 at radius four and one at radius five. At length eight and radius two they include every alphabet size from 6 through 21.

## Why three coordinates suffice

Fix a prefix of length $m=n-3$. If a codeword differs from that prefix in $i$ places, its remaining radius is $j=R-i$. For the last three coordinates it can cover nothing when $j<0$, one point when $j=0$, every triple agreeing in at least two places when $j=1$, and every triple agreeing in at least one place when $j=2$. At $j\ge3$ it covers the entire cube.

Give these five cases weights $0,1,L,H,D$, respectively. The key inequality says that the codewords have total weight at least $D$ for **every** prefix. A single codeword with $j\ge3$ suffices. Otherwise let $P,A,B$ count the codewords with remaining radii zero, one and two.

For the chosen weights, define $E_s=\lfloor\max(3s-L,0)^2/8\rfloor$. Each certificate checks two inequalities over integers $0\le s\le q$ and $0\le a,b\le s$.

$$
3s(a+b) \le 2E_s+2L\max(a,b)+4ab,
\qquad D+sE_s \le s^3+H(q-s).
$$

If $B\ge q$, the second test at $s=0$ gives $D\le Hq\le HB$. Otherwise delete $B$ symbols in each coordinate, including all symbols used there by the $B$ codewords. Repeated symbols leave room for arbitrary extra deletions. The surviving cube has side $s=q-B$, and none of its triples can use those codewords.

Make one vertex class for each coordinate, with a vertex for each surviving symbol. Mark a pair in different classes if one of the $A$ codewords uses both symbols in those positions. Its third symbol may have been deleted. Every surviving triple either has a marked pair or coincides with one of the $P$ points.

At each vertex of a triple let $u,v$ indicate whether its two incident pairs are marked. Assign that vertex the score $3(u+v)-4uv$. A triple with $k$ marked pairs scores $6k-4\binom{k}{2}$ in total. The scores for $k=1,2,3$ are $6,8,6$. The unmarked triples number at most $P$.

A vertex with marked degrees $a,b$ contributes $3s(a+b)-4ab$ over all triples containing it. A codeword through the vertex supplies at most one neighbour in each other class. Thus $\max(a,b)$ is at most the number of the $A$ codewords through the vertex. Those counts sum to at most $A$ in each class.

Summing the first test over the $3s$ vertices gives $6s^3\le6P+6sE_s+6LA$. Substituting this into the second test proves $D\le P+LA+HB$.

## Summing over prefixes

For any one codeword there are $\binom mi(q-1)^i$ prefixes at distance $i$. With $w_0=1$, $w_1=L$, $w_2=H$ and $w_j=D$ for $j\ge3$, its total weight over all prefixes is $W$. Summing the inequality for each prefix gives

$$
W=\sum_{i=0}^{\min(m,R)}\binom mi(q-1)^i w_{R-i},
\qquad K_q(n,R)\ge\left\lceil\frac{q^mD}{W}\right\rceil.
$$

For $K_5(9,3)$ choose $(L,H,D)=(9,45,105)$. As $s$ runs from zero to five, the values of $s^3-sE_s+H(5-s)$ are $225,181,143,117,105,105$. Here $W=105+24\cdot45+240\cdot9+1280=4625$. Since $5^6\cdot105=354W+3375$, a code of size 354 cannot cover.

For $K_{21}(8,4)$ choose $(26,451,5391)$. The expression $s^3-sE_s+H(21-s)$ attains its minimum at $s=16,17$. Here $W=5{,}228{,}491$ and $21^5\cdot5391=4211W+212{,}890$. This excludes every size through 4,211.

## Comparison with published bounds

The comparison uses the largest lower bound found for each triple on 27 December 2026. Of the 116 entries, 58 use Marosi's updates, four use [Gijswijt and Polak, Table 3](https://arxiv.org/pdf/2504.01932v2), and 54 retain the value in [Kéri's tables](https://old.sztaki.hu/~keri/codes/6-21_tables.pdf). Kéri last updated the original tables in 2011.

Only $K_5(9,3)$ falls within the range of the [Leaps in Bounds table](https://leapsinbounds.org/constants/covering-code-5-9-3/), which listed 354. The [source snapshot](evidence/sources.json) identifies the papers and dated table revisions used for all entries. The [row comparisons](evidence/baselines.json) include two further tables maintained by Florath.

The proofs establish lower bounds. The comparisons are specific to the cited sources and date. They do not establish optimality or publication priority. No updates have been submitted to table maintainers.

## Reproduction

From this directory, use a C++20 compiler with 128-bit integers, Python 3.10 or newer and Lean 4.37.1 with its matching checker.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
sha256sum -c SHA256SUMS
bash scripts/check.sh
cd lean
lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh Cubes
```

The [C++ checker](scripts/oracle.cpp) enumerates edge patterns, degree pairs and prefix error positions. The [Python checker](scripts/oracle.py) uses the corners of a bilinear function on rectangles, binomial coefficients and exact fractions.

The script also tests corrupted inputs, repeats the integer weight search and compares all formal statements with the table. See the [run log](evidence/oracles.txt).

[The proof](lean/Cubes.lean) imports only `Init`. A word is a function `Fin n → Fin q`. The predicate `Lower` quantifies over every list of codewords satisfying `Covers`, so listing a finite code once gives the set version. `sectionBound` proves the score estimate. `bound` sums over coordinates by splitting each step into one match and $q-1$ mismatches.

`certify` checks the integer threshold from these inequalities. The [build and checker log](evidence/lean.txt) reports no axiom dependencies for `bound`, `certify` or any of the 116 instances.

To repeat the [source check](evidence/source-check.txt), run `python3 -I -B -W error scripts/sources.py` from the package root with internet access, `curl` and `pdftotext`. It checks the document digests, reads the original tables, compares the recorded rows and checks the live lower bound. Changes to source files or the live bound can cause this optional check to fail.
