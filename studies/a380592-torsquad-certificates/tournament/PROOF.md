# Proof and implementation notes for A380592

Let \(F_n=\prod_{i<j}(x_i^3+x_ix_j+x_j^3)^2\). Each of the two copies represents a separate fixture. Coefficients therefore count labelled results, and
\[
 h_{n,s}=[x_1^s\cdots x_n^s]F_n,\qquad
 a(n)=\sum_{s=2(n-1)}^{3(n-1)}h_{n,s}.
\]
A draw removes one point from the all-decisive total. In the summand indexed by \(s\) the number of draws must be \(n(3(n-1)-s)\). The bounds follow, including \(n=1\).

## Integer recurrence

For demands \(a_1\le\cdots\le a_k\) let \(C(a)=[x^a]F_k\). Fix team \(k\). For each of its \(m=k-1\) opponents choose a column from

| Opponent increment \(b\) | 0 | 1 | 2 | 3 | 4 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Pivot increment \(c\) | 6 | 4 | 2 | 3 | 1 | 0 |
| Multiplicity \(w\) | 1 | 2 | 1 | 2 | 2 | 1 |

Keep \(\sum_i c_i=a_k\) and \(0\le a_i-b_i\le6(m-1)\). For each equal-demand opponent block \(B\), sort the chosen column indices and let \(m_{B,j}\) be their frequencies. Then

\[
 C(a)=\sum
 \left(\prod_i w_i\right)
 \left(\prod_B\frac{|B|!}{\prod_j m_{B,j}!}\right)
 C(\operatorname{sort}(a_1-b_1,\ldots,a_m-b_m)).
\]

The base case is \(C(0)=1\) for one team and zero for impossible demands. Factoring off all pivot edges proves the ungrouped recurrence. Each block has the displayed orbit size under its symmetric group, and the child coefficient is invariant under those permutations. Fixing the pivot makes even a tie for maximum unambiguous. Appending column \(j\) at block position \(i\) multiplies the orbit weight by \(i/m_{B,j}\) with the new frequency. This explains the exact divisions in [orbit.c](orbit.c).

Each team with demand \(t\) needs \(3W+D=t\) in \(2m\) games. Hence
\[
 t\bmod 3\le D\le t-3\max(0,\lceil(t-2m)/2\rceil).
\]
The required sum of individual draws is \(6km-2\sum_i a_i\). Rejecting sums outside the combined intervals is safe. Within each star the code also rejects impossible pivot subsums by adding the min and max over each remaining column range.

With zero-based indices, \(a_i+i\) is strictly increasing. The combinatorial number system key \(\sum_i\binom{a_i+i}{i+1}\) is injective at fixed length. The dense arrays store counts plus one. The larger tables check the entire key on collision. For each star the count of labelled choices is at most the largest coefficient of \((1+x+x^3)^{2m}\). Multiplying those bounds recursively gives bit lengths at most 49, 114 and 142 through 7, 10 and 11 teams respectively. The storage widths are 64, 128 and 192. All contributions are nonnegative. A partial orbit weighs at most \(9^{10}\), so temporary multiplication by a block size also fits. [verify.py](verify.py) recomputes the bounds.

[backtrack.c](backtrack.c) branches on each match, visiting all three outcomes with their actual home/away labels. It reuses equivalent complete remaining leagues at row boundaries. Its additions check for overflow. A separate Python recursion exhausts every outcome without reuse through four teams.

## Independent finite-field computation

Fix a prime \(p\) from [totals.json](totals.json). The verifier tests \(p\equiv1\pmod{2^{32}}\), \(2^{63}<p<2^{64}\) and a witness \(a^{(p-1)/2}=-1\pmod p\). Every prime divisor \(r\) of \(p\) then has \(2^{32}\mid r-1\) by the order of \(a\), forcing primality. It checks the exact order 31 of \(\omega=2^{(p-1)/31}\) and the distinctness of the four \(c^{31}\) for \(1\le c\le4\).

For these scales evaluate
\[
 H_s(c)=\frac{1}{31^n c^{ns}}
 \sum_{r\in\{0,\ldots,30\}^n}
 \omega^{-s\sum_i r_i} F_n(c\omega^{r_1},\ldots,c\omega^{r_n}).
\]
Orthogonality retains exactly the exponents \(s+31j_i\). Because \(0\le s<31\), every \(j_i\ge0\). Total degree gives
\[
 31\sum_i j_i\le 3n(n-1)-ns\le110.
\]
Thus \(H_s(c)\) is a polynomial of degree at most three in \(c^{31}\). Its constant coefficient is exactly \(h_{n,s}\bmod p\). Four samples suffice. The verifier also checks all coefficients above the sharper score-dependent degree bound vanish.

[grid.c](grid.c) enumerates nondecreasing root indices, using symmetry of the evaluation and phase. A multiset with frequencies \(f_i\) contributes \(n!/\prod f_i!\) copies. The code divides by the new run length at each append and accumulates one bin per index sum. [grids.txt](grids.txt) folds the sums modulo 31. Python restores \(n!\) and applies the Fourier factors. At depth 11 there are \(\binom{41}{11}=3159461968\) multisets per scale and prime. Prefix arrays store the product of incident pair factors for each possible next index. Each extension needs a constant number of field multiplications amortized over the tree. Bin accumulators fit in 128 bits since fewer than \(2^{32}\) terms of fewer than \(2^{64}\) each are summed per depth.

The six primes split into two triples in file order. Each product exceeds \(3^{110}\), the entire outcome space. Both CRT reconstructions are unique as ordinary counts. The grid runs share code across primes. They share no state or recurrence with the integer solver.

## Congruences

For prime \(n\), cyclic relabelling has orbits of size 1 or \(n\). A fixed outcome is constant on each of the \(n-1\) directed fixture offsets. A decisive offset gives everyone 3 points and has two choices. A drawn offset gives 2. Consequently \(h_{n,2(n-1)+k}\equiv\binom{n-1}k2^k\pmod n\). In particular \(a(11)\equiv3^{10}\equiv1\pmod{11}\).

For parity use the 2-group generated by independent swaps of the two fixtures per pair, comparing outcomes from each team's perspective, and translations within blocks of sizes given by the binary expansion of \(n\). Label a block of size \(2^j\) by \(\mathbf F_2^j\). Translations normalize the swaps. A fixed assignment has identical results in both legs. Inside a block any two teams can be exchanged by translation, forcing draws. Between two different blocks the result is uniform by transitivity. Enumerating those at most three block pairs counts fixed assignments, giving the required parity by orbit size. The verifier also checks the all-draw endpoint and the decisive endpoint against [OEIS A007080](https://oeis.org/A007080/b007080.txt).
