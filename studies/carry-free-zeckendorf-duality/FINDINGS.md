# Carry-free rectangles and sharp transfer failures

Let $F_0=0,F_1=1,F_{i+2}=F_{i+1}+F_i$ and $[N]=\{0,\ldots,N-1\}$.
A rectangle consists of $A,B\subseteq[N]$ with every cross sum carry-free. Peak area requires both sizes at least two.

## N2 candidate, Zeckendorf rectangles

* In the full window $[F_{n+2}]$, sizes $r,t$ are feasible iff $\exists a,b\ge0$ integral with $a+b=n+1$, $r\le F_{a+1}$ and $t\le F_{b+1}$. See `lean/AntiPriorChartObstruction.lean:266`.
* For $a,b\ge2$, the exact corner deficit is $2F_n-F_{a+1}F_{b+1}=F_{a-2}F_{b-2}$. Every peak has a side of size two. In the full window the best square has side $F_{\lfloor(n+1)/2\rfloor+1}$. See `lean/AntiPriorChartObstruction.lean:294` and `lean/AntiPriorChartObstruction.lean:347`.
* For **every** $N\ge4$ with $F_{n+1}<N\le F_{n+2}$ the peak is $2F_n$, attained by $\{0,F_{n+1}\}\times[F_n]$. See `lean/AntiPriorChartObstruction.lean:463`.
* Exactly $2F_n$ ordered inclusion-maximal rectangles exist, including the two one-sided cases. A cell of the displayed peak encodes an initial colour and the interior blanks. See `lean/AntiPriorChartObstruction.lean:610` and `lean/AntiPriorChartObstruction.lean:790`.
* For $n\ge4$ there are $2+2\mathbf1\{N\ge F_{n+2}-(2-(n\bmod2))\}$ ordered peaks. At $n=3$ there are two. The colour-rule identification, sumset decoding and tie classification are written proofs. See `PROOFS_AND_THEOREMS.md:73` and `PROOFS_AND_THEOREMS.md:87`.

## N1 comparisons and obstructions

* Matched order is Zeckendorf, Lucas, binary, ternary, decimal, Pell, Tribonacci, plastic. Count equals peak on **125, 0, 125, 0, 0, 0, 1, 5** of the 125 cutoffs from 4 through 128.
* At $N=32$ peak areas are **26, 36, 32, 144, 340, 77, 40, 20**. Binary has 30 peaks and Zeckendorf two. See `PROOFS_AND_THEOREMS.md:91`.
* The first positive legal sum $1+3=4$ fails two transfers. Beatty floors give $1+4\ne6$ and reflected $A_3$ row-period exponents give $1+2\ne1$. See `lean/AntiPriorChartObstruction.lean:651` and `lean/AntiPriorChartObstruction.lean:663`.
* At modulus 19 the unrestricted progression-free maximum is 6. Pairwise carry-free restrictions give **4, 4, 5, 5, 6, 5, 4, 3**. See `verify_exact_oracle.py:151`.

## N0 baselines and verification

* Identity, negative-identity and scalar contents at step 12 are $(8,18,144)$ for gold and $(140,198,13860)$ for Pell. The root 3 of $x^2-x-1$ modulo 5 cannot lift to 25. See `src/blind_chart_search.cpp:259` and `lean/AntiPriorChartObstruction.lean:683`.
* Both enumerators check 19,173,960 triples per law across $A_1$ through $A_8$. Only $m+1$ low-prefix masks preserve every product at width $m$. See `src/blind_chart_search.cpp:189` and `verify_exact_oracle.py:183`.
* **56 named Lean theorems** passed a clean build, fresh replay and axiom audit. Both entry points give byte-identical JSON in all three modes. See `run_all.py:47` and `verify_exact_oracle.py:316`.
* Law 4 found no matching statement or formalization of the combined N2 result in the sources checked. Global priority is unverified. See `PROOFS_AND_THEOREMS.md:166`.
