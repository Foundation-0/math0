# Ramsey comparators and witness provenance

Checked on 2026-12-29 against Stanisław P. Radziszowski, [*Small Ramsey Numbers*, DS1, revision 18, April 24, 2026](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf), [DOI 10.37236/21](https://doi.org/10.37236/21). The two-color column uses Table Ia with the stronger upper bounds of Table Ib. The multicolor rows use §§6.1.1 and 6.1.2, including comment (b) on page 57. I also checked the [Ramsey Graph Repository table](https://www.ramseygraphs.org/numbers). All ten lower endpoints agreed.

| Parameters | DS1.18 | Matrix order | Baseline source and actual origin of this matrix |
|---|---:|---:|---|
| 3,10 | 40–41 | 39 | Exoo, DS1 Ex5, [3-10-39-1](https://www.ramseygraphs.org/graph/3-10-39-1) |
| 3,11 | 47–50 | 46 | Exoo, DS1 Ex20, [3-11-46-1](https://www.ramseygraphs.org/graph/3-11-46-1) |
| 3,12 | 53–59 | 52 | Kolodyazhny, DS1 Kol1, [3-12-52-1](https://www.ramseygraphs.org/graph/3-12-52-1) |
| 4,6 | 36–40 | 35 | Exoo, DS1 Ex19, [4-6-35-1](https://www.ramseygraphs.org/graph/4-6-35-1) |
| 4,7 | 49–58 | 48 | Exoo, DS1 Ex3, [4-7-48-1](https://www.ramseygraphs.org/graph/4-7-48-1) |
| 4,8 | 59–79 | 58 | Exoo and Tatarevic, DS1 ExT, [4-8-58-1](https://www.ramseygraphs.org/graph/4-8-58-1) |
| 5,5 | 43–46 | 42 | Exoo, DS1 Ex4, matrix by McKay and Radziszowski, [5-5-42-1](https://www.ramseygraphs.org/graph/5-5-42-1) |
| 5,6 | 59–85 | 58 | [Exoo](https://arxiv.org/abs/2310.17099), DS1 Ex25, [5-6-58-1](https://www.ramseygraphs.org/graph/5-6-58-1) |
| 3,3,4 | 30 | 29 | Kalbfleisch, DS1 Ka2. Generated here by complete cyclic enumeration. [Codish, Frank, Itzhakov and Miller](https://arxiv.org/abs/1510.08266) proved the upper bound. |
| 3,3,3,3 | 51–62 | 50 | [Chung](https://doi.org/10.1016/0012-365x(73)90125-8), DS1 Chu1, [3-3-3-3-50-1](https://www.ramseygraphs.org/coloring/3-3-3-3-50-1) reconstructed by craigbeisel, avoiding the known printed typo |

## Later upper bounds

The repository lists 60 in place of 62 for four triangles, citing [Tatarevic, arXiv:2610.36648v2, November 6, 2026](https://arxiv.org/abs/2610.36648v2). Two additional online claims are [Ergodex Labs, 81 for (5,6)](https://github.com/Ergodex-Labs/Ramsey-6-6-result) and [brian-egra, 78 for (4,8), via the aiXiv index](https://aixiv.online/abs/2612.00516). These upper claims have not been checked in this run. None affect the lower-bound classification.

## Computational context

The counts of finite groups by order are taken from [Tim Dokchitser, GroupNames](https://people.maths.bris.ac.uk/~matyd/GroupNames/). Orders 18 and 20 each have five types, 21 and 49 have two each, 36 and 40 have fourteen each, and 51 has one. Prime orders are cyclic. The finite symmetry searches carry N0 even when exhausting all the listed groups. Prior work includes [Furini and collaborators' circulant table](https://fabiofurini.github.io/ramsey-number-lower-bounds/known-numbers.html) and [Toledo's account of earlier Cayley exclusions for (3,10) on 40 vertices](https://carlostoledo.co/r310/), which also credits Zhiyang Chen. No priority claim is made here.

## Source fingerprints

The SHA-256 values below refer to fetched bytes. The dynamic sites can change. [ramsey_matrices.txt](ramsey_matrices.txt) separately pins the actual nine numerical matrices by the hash of their original text rows with a single LF after every row. These data are preserved after reversible color recoding in the archived JSON.

| Document | SHA-256 |
|---|---|
| DS1.18 PDF | `9519a676ee381f02f03269c22e3f101162b2fdcc9d432e4103cb1192fdff91bc` |
| Ramsey Graph Repository numbers HTML | `e058355027cc6a0f93d23a099a60be95f8923b01316a1ab882e8fbb66151c581` |
| Tatarevic v2 abstract HTML | `d0dd0b0853dd203014a8be90fc8d53d53cd1d9c8779a083ab3eb2ca1237bef72` |
| GroupNames order ≤ 60 HTML | `56509cce455d41f78da420168ee66da379404f0fc75186a2197e166df79510ce` |
