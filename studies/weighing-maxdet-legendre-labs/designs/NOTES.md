# Weighing and Butson designs

Access date 2026-12-29. All full matrices have one row per JSON list element. Ternary signs use `+-0`. Butson entries are nonnegative exponents below the phase order.

## W(184,w) and the published comparison

[Perreault, Table 3](https://library.arithmoi.org/library/explorations/weighing-matrices-160/read/9/) counts 39 open weights at order 184. I used the [accompanying code and data](https://github.com/mik-tf/weighing-matrices-160/tree/bf611c29a57fb34a79fbf40717e1a2ff5754daf3) and [deposit](https://doi.org/10.5281/zenodo.25106032). The pinned revision provides `code/frontier_table.py` and the two inventories `data/gs-witnesses-148-176.txt` and `data/gs-witnesses-frontier-164-196.txt`. The order and weight projection is in `published_gs.txt:1–7`. The independent reimplementation `frontier.py:18` recomputes the complement of the table's classical coverage and those 307 entries. It reproduces 280 gaps out of 1,830 cells, including zero weights. The 184 row has 140 classical weights and six additional ones (101,103,105,121,123,125). See `frontier.txt:6` for the complement. This is a historical snapshot.

The [C1 coverage report](https://github.com/cgaravitoq/weighing-matrices-swarm/blob/d7cc25df7b7867a0bfd763926e13b434b6616fa8/reports/c1-run.md) also lacks all five selected weights. [Mind37](https://mind37.com/combinatorics/weighing) gives a smaller count of 15 uncovered by its library without listing them at 184. Absence from a library or the [Atlas](https://cargo.wlu.ca/AWM/LengthByWeight.html) alone cannot establish priority. I found no earlier witness for 95, 127, 143 or 159. Their N1 status is relative to the published frontier and the additional checks below. The mathematical existence proofs stand independently of the literature search.

* Direct sums cannot have weight above 92 in both summands. All four weights are 3 mod 4, so two circulants are excluded by summing the PAF equations to obtain two integer squares. Ordinary factor-two doubling gives even weights.
* For a nontrivial tensor, enumerate every factorization of order and weight with each weight at most its order. At odd orders the weight is a square since the squared determinant is the weight to that odd power. No factorization survives (`../verify_orthogonal_designs_exact.py:175–199`).
* Skew doubling of OD(92, type 1,k) to weight 2k+1 would need k = 47,63,71,79. Each is 7 mod 8, impossible for three squares. See [Koukouvinos and Seberry, Lemma 20 and Remark 1](https://documents.uow.edu.au/~jennie/WEBPDF/1997_05.pdf#page=8).
* Weight **111 is N0** despite its presence in the table complement. W(4,3) tensor W(46,37) already works. See [Koukouvinos and Seberry on two circulants, n=23](https://documents.uow.edu.au/~jennie/WEB/WEB99/2circ-Wn.pdf#page=19). For the other weights in the exploration logs, no claim of priority is made.

## Eight symmetric circulants

For each of eight ternary words f on Z/23 require f(i)=f(−i). Write P(h) for the sum over words and positions of f(x)f(x+h). We require P(0)=w and P(h)=0 at the other 22 positions. The first row of each matrix is precisely the concatenation of the eight words. Their supports and signed sums give two short checks, since both the total support and the sum of squared signed sums must equal w.

| w | Eight support sizes | Eight signed sums | Seed |
|---:|---|---|---|
| 95 | 13 15 9 11 9 13 13 12 | −3 3 1 −1 −3 1 1 −8 | oct.txt:1 |
| 111 | 19 15 15 12 14 8 16 12 | −1 −5 7 0 −2 4 4 0 | oct2.txt:1 |
| 127 | 17 21 15 21 11 13 17 12 | 1 −7 3 1 7 1 1 −4 | oct.txt:2 |
| 143 | 15 21 19 21 19 19 17 12 | 3 5 −1 −3 −5 3 1 −8 | oct2.txt:2 |
| 159 | 19 23 19 20 22 18 20 18 | 3 −9 −5 0 2 6 0 −2 | oct2.txt:3 |

At shift h≠0 the involution x ↦ −h−x pairs all summands except the fixed one at −h/2, which is a square. Thus each nonzero radius ±i must be occupied in an even number of words. The number of occupied centers is congruent to w mod 4. The search first meets these support constraints. It swaps supports within each radius until every P(h) is zero mod 4. Changing the signs at a pair ±i then preserves these residues. For a simultaneous increment δ at ±i the change at nonzero shift h is
`2δ(f(i−h)+f(i+h)) + δ² [h=±2i]` using the old word. The fixed term is unchanged under sign reversal. Integer threshold moves on the sum of squares of P(1) through P(11) complete the search (`oct.cpp:14–83`).

Substitute the symmetric circulants with entries f(j−i) in the signed eight-square identity at `build_w.py:40–56`. All blocks commute. In distinct block rows each unordered product of two blocks occurs with zero net coefficient, checked symbolically in the generator. Each diagonal block is the sum of the eight squares with first row P. Hence the full row Gram is wI. The verifier recomputes all 23 correlations, and also checks the full 184 by 184 Gram independently by support intersections and sign disagreements.

**OBSTRUCTION for this construction.** For odd w≥169 let d=184−w, an odd number at most 15. Replacing all nonzeros by +1 preserves each P(h) mod 4 by the involution above. If Z(h) counts overlaps of the zero sets with their shifts within each word, summed over the words, then for h≠0,
`0 ≡ 184−2d+Z(h) (mod 4)`. Thus Z(h) is 2 mod 4 and strictly positive. The union of zero sets must realize every difference. Each occupied noncentral zero radius costs at least four zeros by the parity argument, so there are at most three radii. Even after adjoining 0 and extending to three radii, the 165 choices of {0,±a,±b,±c} yield at most 21 distinct differences mod 23. See `../verify_orthogonal_designs_exact.py:397–407`. This excludes only the stated eight-block family.

## Other weighing searches

The signed orbit search `orbit.cpp:10–87` works over (Z/p)² × Z/r for (p,r) = (3,5),(7,1),(5,2). A ternary function is invariant or changes sign under the selected automorphism. Deduplicate by its full correlation vector and sample bounded subsets. Meet pairs of these vectors against negative pairs using unsigned linear fingerprints for indexing and checking all shifts before acceptance. The group Goethals–Seidel expansion is in `build_w.py:12–28`. We retained 36 order-180, ten order-196 and five order-200 designs. The [order-180 constructions](https://github.com/waydelyle/weighing-matrices-order-180), [orders 196 and 180](https://github.com/nakanoh/weighing-matrix-196) and [order 200](https://github.com/nakanoh/weighing-matrix-200) supersede the corresponding historical comparisons. All retained tuples at these orders are N0. The last repository also motivated trying the eight-square array.

The single and double circulant search at `two.cpp:6` used signed multiplier orbits on odd cycles of lengths 13 through 99. The N0 odd-order examples (13,9), (21,16), (31,16), (33,25), (73,64), (87,49) can be compared with the [circulant weighing matrix catalog](https://dmgordon.org/circulant-weighing-matrices/). The N0 examples (58,37), (70,45), (74,65) are covered in [Kotsireas et al., Theorem 2 and Remark 3](https://documents.uow.edu.au/~jennie/WEB/WEB12/2012_02.pdf#page=3). The remaining five even orders 26,30,38,50,82 have Paley conference weight n−1. The files from `prime.cpp` and `pairs.cpp` are exploratory logs. In particular, orders beyond 200 lack a matching baseline here. The full verifier checks all recorded generating words, including unselected cases. The verdicts in the catalog apply only to the stored full matrices.

## Butson screen

`bh_status.csv:1–37` covers the requested nine phase orders at each n from 1 to 36. `aalto.csv` is the numerical projection of the [Lampio–Östergård–Szöllősi monomial table](https://wiki.aalto.fi/spaces/Butson/pages/120482304/Matrices%2Bup%2Bto%2Bmonomial%2Bequivalence) through 21. In that projection a blank denotes a forced exclusion. `status.py:11–52` builds the combined screen. There is a distinction between a literature status and an independently supplied witness.

| Code | Cells | Meaning |
|---|---:|---|
| E | 143 | Existence reported or follows by a standard construction |
| P | 138 | OBSTRUCTION by the prime-power test below |
| D | 31 | OBSTRUCTION by the determinant test below, after P |
| X | 3 | Published zero in the Aalto classification, no new proof here |
| U | 3 | Reported unknown in the cited tables, (15,12), (17,12), (30,5) |
| ? | 6 | No firm status established here for (22,10), (26,10), (29,12), (30,10), (31,10), (35,12) |

For P, a nontrivial row difference gives a polynomial divisible by Φq with value n at 1. For q a power of p, Φq(1)=p. For D, take n odd with a prime p coprime to q of odd valuation in n, satisfying p^j ≡ −1 mod q. A determinant α in Z[ζq] would have α times its conjugate equal to n^n. Mod p the ring is reduced since x^q−1 is square-free. Conjugation is the j-fold Frobenius, so α raised to 1+p^j vanishes and hence α vanishes mod p. Divide α by p, removing p² from the norm equation. Iteration contradicts the odd valuation. In particular BH(15,5) is impossible with p=3 and j=2.

For larger n see [Nuñez Ponasso, Tables 4.2–4.5](https://arxiv.org/pdf/2404.09040v2#page=126) for phases 3,4,5,6, [Zaitsev's quaternary table](https://www.cs.uleth.ca/~zaitsevv/quaternary.html), [Szöllősi's thesis](https://arxiv.org/pdf/1110.5590) for sporadic examples including (28,7), and [Czifra et al.](https://arxiv.org/pdf/2511.11230) for (34,10). A multiple phase order inherits existence. Real Hadamards give q=10 at multiples of four through 36. At (31,6), an older question mark is superseded by the [public exponent matrix](https://github.com/nia-e/hadamard-adjacent-stuff/blob/main/tensor/bh31.txt), Git blob `81ff58666cff27a8fa389ffd10b0e43b755539b6`, stored and verified here. The Aalto [order-21 seed](https://wiki.aalto.fi/download/attachments/120482261/BH-21-3.txt) uses doubled exponents to pass from 3 to 6. The other q=6 examples use periodic complementary pairs of lengths 7,11,13,17 and a Fourier product at 18 (`bh.py:13–50`). Fourier matrices supply the other phase orders. For each of the 15 N0 examples every exponent-difference histogram, after subtracting n on the diagonal, has zero remainder on division by Φq.

**Restricted OBSTRUCTION.** In `cores.txt` each row gives n, q, g, orbit count, normalized words, words with the required sum, and survivors. The core is circulant of size n−1 in a dephased matrix with one border. Its defining word is fixed by multiplying indices by g. Normalize the first core entry to 1 by a common phase, so the sum must be a **negative** q-th root and every nonzero cyclic autocorrelation must be −1. `cores.cpp:6–55` enumerates the q^(orbits−1) choices for each of 13 restrictions, 847,738,781 total, with no survivor. For q=10, `pair10.py:4–27` separately excludes complementary pairs with both words fixed by g, independently normalized at position zero, for the four cases in `pair10.txt`. Both searches use exact coefficient vectors encoded as integers in base 256 or 128. Absolute coefficient differences are at most 35 or 30 respectively, so equality is exact by successive reduction modulo the base. The longest base-256 code has six digits and fits signed 64 bits even after summation. These results say nothing about matrices outside those restrictions.

## Replay

Run `sh designs/replay.sh` from the project root for the two discovery runs, both restricted Butson searches and the frontier calculation. Add `all` for the larger auxiliary searches. To expand the seeds again use `(cd designs && python3 -I -B build_w.py && python3 -I -B bh.py)`. The central verifier is offline and reads the supplied artifacts directly.
