# Binary Legendre pairs

## Literature checked 2026-12-29

[The mod-3 paper, §§4.1–4.4](https://arxiv.org/pdf/2101.03116) supplies 117, 129, 133 and 147. [The mod-5 report, §§4–6](https://www.ricam.oeaw.ac.at/files/reports/22/rep22-05.pdf) gives 85 and 87 and lists the ten remaining cases under 200. [Kotsireas, Liu and Winterhof, November 2026, p. 2](https://arxiv.org/pdf/2611.31067) still identify 115 as the smallest undecided binary case. The [pq² article](https://www.sciencedirect.com/science/article/pii/S0747717126000544) describes constructions at 27, 45, 63, 75. I found no later binary resolution of the ten lengths below. The six decoded pairs are N0. See published.py:31 for the negative supports, orbit representatives and rank decoding.

## OBSTRUCTION under fixed common multipliers

Each (n,g,d) in obstructions.py:8 excludes only pairs with both sequences fixed by index multiplication by g modulo n. There are 30 such tests. No unrestricted nonexistence claim or N1 follows.

Write k=(n−1)/2 and λ=k−1. Each negative support has size k. Expanding the PAFs gives total support intersection λ at each nonzero shift. Sum indicators over residues modulo d, with m=n/d, obtaining X,Y in [0,m]. Summing intersection equations by shift residue gives XX*+YY*=(k+1)I+mλJ in the cyclic group ring, where I is the identity, J the all-ones vector and * reverses indices.

For the 24 JOBS an invariant support is a union of multiplier orbits. For one representative of each projected orbit enumerate all subset sums of the sizes of intersections of its fiber with the original orbits. Copy each value to the whole projected orbit. Enumerate these possibilities with sum k and norm at most the required total diagonal minus the least possible partner norm, determined by integer dynamic programming. For remaining coordinates the least squared norm at prescribed sum occurs at entries differing by at most one, by exchange. The exact PAF dictionary includes self-matches and finds no complementary profiles.

For PARITY, X,Y are symmetric since g equals −1 mod d. Modulo two, squaring doubles indices. Since λ is even, X and Y agree mod 2. Hence their squares agree mod 4 and off zero X and Y both have parity λ/2 mod 2. At zero both are odd by symmetry and k odd.

* At 159, d=53, write X=J+2U and Y=J+2V. Their new sums are 13, and U²+V²=20I+6J. Repeating the parity argument makes U,V odd off zero, impossible for nonnegative vectors of sum 13.
* At 115 and 187 write X=I+2U and Y=I+2V. Then U+U²+V+V²=aI+maJ with a=(n−3)/8. Mod 2 the bits of U+V off zero alternate along doubling if ma is odd and are constant otherwise. Doubling is transitive modulo sign. At 187 the orbit length 5 forbids alternation. At 115, m=5, so each entry of U,V is 0,1 or 2. Count ones and twos among the 11 nonzero classes modulo sign. The two counts of ones must agree or sum to 11. Checking all such counts, origin entries, sums and diagonal gives none (obstructions.py:77).

For AXIS identify indices with Z/5 × Z/m. Multiplication by g cycles the four nonzero first coordinates and negates the second. Each support's five row counts are (z,t,t,t,t). For any nonzero shift along the second axis the four noncentral rows contribute an even intersection total since g² pairs them preserving the shift. The central row is symmetric, so its intersection at shift 2s has parity equal to its indicator at s. Thus central rows agree off zero if λ is even and are complementary there otherwise. Their counts must differ by at most one or sum to at least m−1 respectively. Neither is compatible with the diagonal and weight equations (obstructions.py:156).

For FROBENIUS at 161, d=23, symmetry gives X²+Y²=81I+553J. In the group ring mod 3 subtract the mean times J from each vector. The resulting f,h satisfy f²+h²=0 since both sums vanish and 23 is invertible. Every u obeys u^Q=u for Q=3^11 since Q=1 mod 23. As (Q−1)/2 is odd, f=−fh^(Q−1). Multiplying by h gives fh=−fh, hence fh=0 and f=h=0. Both original vectors are constant mod 3. Writing X=J+3U, Y=J+3V gives sums 19, entries in [0,2] and U²+V²=9I+31J. The same argument forces both constant mod 3, impossible at sum 19 (obstructions.py:176).

## Search

compress.cpp:93 enumerates compressed sign vectors of length d with sum 1. The PAF target (2n+2)I−2mJ enforces the paired spectral condition on this quotient. The sorted unsigned linear hash is only an index. All matches get full integer checks at line 150. When g fixes the quotient pointwise and gcd(d,m)=1, independent shifts lift via multiples of m, so only least rotations are stored. jobs.txt columns are n, d, g and a per-side lift cap. Zero skips exhaustive lifting. compression.txt gives counts of projected rows, unordered joins, lifted joins, total individual lifts across joins and solutions. At 195 with g=4, d=65, both joins were lifted, checking 78,732 individual sequences without a match.

tabu.cpp:51 swaps opposite signs in one fiber and updates integer PAF residuals. It uses up to two seeds per matching open job and drops multiplier restrictions while preserving compression. Each seed received 32 restarts of 9,000 steps. The log columns are n, d, steps, restarts, best half-range sum of squared residuals ((PAF_A+PAF_B+2)/4)² and the two concatenated sign strings. Unsuccessful candidates are excluded from witness files.

| n | Seeds | Least residual score |
|---:|---:|---:|
| 115 | 5 | 54 |
| 145 | 3 | 104 |
| 159 | 3 | 134 |
| 161 | 2 | 140 |
| 169 | 2 | 154 |
| 175 | 2 | 164 |
| 177 | 3 | 182 |
| 185 | 2 | 194 |
| 187 | 2 | 182 |
| 195 | 12 | 138 |

Run in this directory, each program single threaded.

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B published.py
python3 -I -B obstructions.py
g++ -std=c++17 -O3 -march=native compress.cpp -o compress.bin
g++ -std=c++17 -O3 -march=native tabu.cpp -o tabu.bin
./compress.bin < jobs.txt > compression.txt
./tabu.bin 9000 32 < compression.txt > tabu.txt
```
