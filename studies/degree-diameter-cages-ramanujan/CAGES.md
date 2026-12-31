# Cage records, restricted searches and QC witnesses

## Verified orders · N0

On 2026-12-29 the [House of Graphs cage table](https://houseofgraphs.org/meta-directory/cages) supplied the following upper bounds and graph6 files. The page served its table via [this JavaScript bundle](https://houseofgraphs.org/assets/index-C6OSk8-R.js). In each row, degrees, orders and diameters correspond position by position. Every verified order matches its table entry. Bold orders are known minima according to the table. The remaining entries only certify existence.

| Girth | Degrees | Published and verified orders | Verified diameters |
|---|---|---|---|
| 5 | 8, 9, 10, 11, 12, 13, 14, 15, 16 | 80, 96, 124, 154, 203, 226, 280, 308, 336 | 3, 3, 3, 4, 3, 3, 4, 3, 3 |
| 6 | 7, 11, 13, 15, 16 | **90**, 240, 336, 456, 496 | 4, 4, 4, 5, 4 |
| 7 | 4, 5, 6, 7, 8, 9 | **67**, 152, 288, 546, 755, 1104 | 5, 6, 6, 6, 6, 6 |
| 8 | 4 | **80** | 4 |
| 9 | 4, 5 | 270, 1056 | 6, 6 |
| 10 | 4 | 320 | 7 |
| 11 | 4 | 712 | 9 |
| 12 | 4 | **728** | 6 |
| 13 | 3 | 272 | 8 |

The [Exoo–Jajcay survey, §3](https://www.combinatorics.org/files/Surveys/ds16/ds16v3-2013.pdf) gives **202 as a lower bound** for the cubic girth-13 case. The [current 272-vertex witness](https://houseofgraphs.org/data/cages/k3_g13_n272.g6) realizes its known upper bound. I found no support for 432 at (7,7). The [listed graph](https://houseofgraphs.org/data/cages/k7_g7_n546.g6) has 546 vertices. [Exoo et al. (2026)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i3p48) give 270 and 320 at (4,9) and (4,10). Their 713 and 1116 for (4,11) and (5,9) have since been superseded in the live table by [712](https://houseofgraphs.org/data/cages/k4_g11_n712.g6) and [1056](https://houseofgraphs.org/data/cages/k5_g9_n1056.g6). The December 19 update credits Stubbe for [456](https://houseofgraphs.org/data/cages/k15_g6_n456.g6) and [496](https://houseofgraphs.org/data/cages/k16_g6_n496.g6).

Each JSON in `results/cages/` for a table entry has a source URL, raw download SHA-256 and normalized edges. `cages.py:17` pins the orders and `cages.py:33` decodes the first graph in each archived file. There are two graphs in the (4,9) download. `cages.py:70` checks regularity and reconstructs the witness. Only the (4,8) and (4,12) minima here follow directly from matching the Moore lower bound. The exact status at (7,6) and (4,7) relies on the literature.

Two Cayley identifications are also replayed. With multiplication
`(x,i)(y,j) = (x + r^i y mod m, i+j mod e)`, the affine case (3,13) uses `(m,e,r)=(17,16,3)`, generators `(0,1),(1,8)` and inverses. [Exoo's 203-vertex construction, p. 113](https://bibliotekanauki.pl/articles/744429.pdf) at (12,5) uses `(29,7,7)` in the corresponding opposite multiplication convention. `cages_src/cayley.json` stores both permutations indexed by `x + m*i`. `cages.py:117` reproduces the edges from the generators and checks every left translation as an edge-preserving bijection. This certifies a regular subgroup of the automorphism group.

## QC Tanner tests · N0

The two (3,4)-regular instances are equivalent to [Bocharova et al., Tables III and IV](https://arxiv.org/pdf/1108.0840#page=10). `cages.py:80` checks row and column permutations, a modular unit and changes of coordinate origins. For the stored exponent matrix A and modulus q, variable `jq+z` connects to check `(4+i)q + ((z+A[i,j]) mod q)` for each row i.

| Girth | q | Variables + checks | Diameter | Stopping distance | Minimum (a,b) | Minimum (a,b) for b ≤ 3 |
|---|---|---|---|---|---|---|
| 8 | 9 | 36 + 27 | 5 | 6 | (4,4) | (5,3) |
| 10 | 37 | 148 + 111 | 8 | 14 | (5,5) | (13,3) |

A stopping set is a nonempty variable set with no adjacent check of induced degree one. Each exhibited minimum stopping set meets every incident check twice. Its indicator is therefore a binary codeword. Conversely, every nonzero binary codeword support is a stopping set, proving the same values **6 and 14** for minimum distance. For trapping sets the table uses the elementary absorbing convention. An (a,b) set has a variables, b positive odd checks, only induced degrees 1 and 2 at incident checks, and at most one odd neighbor per selected variable. We minimize a. This convention specifies a graph property independent of a decoding algorithm. These results do not claim minimum order among all biregular graphs.

`cages_src/qc_min.c:21` exhausts successive weight limits. A cyclic shift moves a selected variable in the least occupied column to coordinate zero. The search picks one current singleton check and branches on the first extra neighbor included, blocking earlier alternatives. For absorbing sets it can instead freeze the check as odd and forbid future neighbors, or reject a third incident variable at a closed check. If there are more pending singletons than three per remaining slot plus the unused odd budget, no completion fits. A minimum set can be chosen connected in its induced incidence graph, since one component alone suffices, choosing a component with an odd check in the absorbing case. A branch that has closed all its checks cannot require another component. The JSON lists the excluded search sizes and explicit attaining sets. `cages.py:47` verifies the witnesses from their incidences.

## Two restricted nonexistence results · OBSTRUCTION

1. **No degree-8 Cayley graph of girth at least 5 on a split cyclic-by-cyclic group of order below 80.** The Moore count gives at least 65. An abelian group gives a 4-cycle using distinct noninverse generators. For a nontrivial action the product above requires `r^e ≡ 1 mod m`. Changing the generator of the acting factor replaces r by a power with exponent coprime to e. `cages_src/semidirect.c:49` iterates all 35 retained presentations in the interval 65–79. It extends inverse-closed subsets one inverse pair or involution at a time. Girth at least 5 forces the empty word, letters and all length-two words without immediate reversal to have distinct values. `cages_src/semidirect.c:14` prunes exactly such collisions. All 753,513 search nodes finished without any cap hit or solution.
2. **Smoothing pairwise opposite vertices of the supplied (4,12) graph cannot improve 712 at girth 11.** Remove centers at mutual distance 6, replace each center by a perfect matching of its four neighbors and keep every other edge. For two centers, the four geodesics identify their neighbor sets by a permutation p, verified by distance 4 in `cages_src/hexagon.c:47`. Distinct such geodesics are internally disjoint by girth 12. No third center lies on one. Matching a pair at one end and its p-image at the other makes a 10-cycle from two length-four paths and two new edges. Exclude these conflicts. The three perfect matchings of four numbered neighbors are XOR by 1, 2 or 3. A valid improvement would require a clique of size 17 among the 2,184 center/matching choices. `cages_src/hexagon.c:66` branches over every possible least choice, greedily colors each candidate subset into independent sets and prunes only when the clique plus the remaining color count falls below 17. All 7,509,135 search nodes finish with no such clique.

`cages.py:141` recompiles and replays both restrictions. Neither result rules out a smaller general graph. More flexible excisions can change other edges or delete centers that are closer together.

## Additional search coverage

No search produced a strict improvement. The following counts describe bounded searches and supply no general lower bound.

| Search | Scope | Completed work |
|---|---|---|
| `cages_src/semidirect.c:14` | k=8–16, girth 5, orders strictly below table | 2,366 presentations, 871,482,937 recursive calls including cap checks, 841 truncated at 800,000 expansions |
| `cages_src/sidon.c:10` | Bipartite degree 7, 11, 13, 15, 16, girth 6, distinct ordered quotients of a normalized voltage set | 458 presentations, 22,688,876 recursive calls including cap checks, 450 truncated at 50,000 expansions |
| `cages_src/lifts.c:35` | Two-vertex nonabelian voltage lifts for (3,13), (4,9), (4,10), (4,11), (5,9) | 31,716,007 sampled assignments passing initial simplicity filters, all rejected by short-path collisions |
| `cages_src/ovoid.c:77` | Matching tabu search for girth 7 by smoothing opposite lines in W(5) and W(7) | 500 and 3,000 restarts of 5,000 steps. Best remaining pair conflicts were 71 and 220 at targets 287 and 754 vertices |

For the last row, write a spread line as `(x,a x)` over the quadratic extension, or `(0,x)` at infinity. The symplectic form is the field trace of the determinant. Two neighboring point labels x and y on distinct spread lines join on a common line when `(a-b)xy` has trace zero. Modulo nonzero base-field scalars this is a reflection on the cyclic labels. The code tabulates each reflection and the matching overlaps that would create 6-cycles. See [de Ruiter and Biggs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i4p35/pdf/) for the related forbidden-pair method.

Rebuild the stored graphs with `python -I -B cages.py`. Run `python -I -B cages.py --check` for structural checks, restricted searches and 29 mutations. Both this check and the main verifier run the independent C and Python all-pairs checks. The optional longer searches can be reproduced from the task directory with the following commands. Each program's stdout corresponds to its sibling `.txt` log.

```bash
export CUDA_VISIBLE_DEVICES=""
work=$(mktemp -d ./cages-replay.XXXXXX)
for src in semidirect sidon lifts ovoid hexagon
do
    gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror "cages_src/$src.c" -o "$work/$src"
done
"$work/semidirect" 8 16
"$work/sidon"
"$work/lifts"
"$work/ovoid" 5 25 500
"$work/ovoid" 7 46 3000
"$work/hexagon" < cages_src/k4_g12_n728.g6
```
