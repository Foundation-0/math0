# How the construction uses incomplete orbits

The two codes start with 2,401 words from cubic polynomials. A cyclic permutation supplies another 448 words at length 57 and 728 at length 60. The last step takes individual words from several orbits. This choice accounts for the improvements over the table.

## The common family

Split the first 56 positions into eight groups of seven. Use every polynomial

```text
f(t) = a + b t + c t² + d t³    modulo 7
```

with coefficients from 0 through 6. Put a one at position 7t + f(t) for each t from 0 through 6, and at position 49 + d. All further positions are zero. Two different polynomials agree at most three times. If their leading coefficients agree, their difference has degree at most two and the last group contributes one more agreement.

Every selection of one position in each of four distinct groups occurs exactly once. Indeed, no two polynomials agree there, and the number of polynomials equals the number of possible selections. This is an orthogonal array of strength four, a construction also noted in Brouwer's table.

For two supports S and T of size eight the distance is 16 minus twice the size of their intersection. Thus a new support may occupy at most three of the eight groups. A fourth group would give four positions in common with a polynomial word.

## Search for compatible orbits

An orbit consists of the supports obtained by repeatedly applying one permutation. The hexadecimal files in `data` encode positions p = 8s + g for symbol s and group g. Move p to p minus one modulo 56. At length 60 also cycle the four extra positions one step forward. To write a codeword, convert each old position p to 7g + s. The extra positions retain their indices.

The search uses three groups with two or three ones apiece. It tries every choice of the remaining ones among the extra positions. It keeps the smallest mask containing point zero in each orbit of size 56, provided distinct translates meet in at most three positions.

Two orbits are compatible if their sets of four positions never coincide under any shift. The program assigns the same label to all shifts of a four element subset. Two representatives sharing a label cannot occur together. Searching for mutually compatible representatives is a clique search in the graph whose edges join compatible pairs.

| Parameter in `discover.cpp` | Length 57 | Length 60 |
|---|---:|---:|
| Candidate orbits | 37,476 | 116,604 |
| Seed for `std::mt19937` | 123 | 360 |
| Required clique size | 8 | 13 |
| Selected distinct clique in discovery order | 105 | 34 |
| Attempt that found it | 89,155 | 213,797 |

At length 57 the orbit search uses the first 56 positions. It starts with two compatible orbits whose occupied groups coincide up to rotation. At length 60 it starts with two to five orbits that use two extra positions each. After random choices reduce the candidate list to at most 120 or 150 respectively, it searches the remaining choices recursively. The selected cliques left room for further words.

## Fill the remaining positions

With the polynomial words and chosen orbits fixed, `search.cpp` enumerates every further support of size eight. It grows supports in increasing order. For every triple already chosen, it excludes all larger points that would complete a four element subset of a fixed word. This pruning removes exactly the forbidden extensions.

| Fixed family | Further candidates | Best addition using complete orbits | Individual words added | Final size |
|---|---:|---:|---:|---:|
| 2,849 at length 57 | 456 | 56 | 67 | 2,916 |
| 3,129 at length 60 | 176 | 8 | 20 | 3,149 |

The program separates the remaining candidates into orbits and checks every union of internally compatible orbits. The maxima in that column apply only to these fixed families and this permutation. At length 57 the complete orbit restriction would tie the table. At length 60 it would fall nine words short.

The search then treats words individually. It fills greedily, picks a candidate conflicting with one or two selected words, removes those words, inserts the candidate and fills again. It restores the largest family seen if it falls more than three words behind. Each run uses seed 171 with 2,000 steps at length 57 and 1,000 at length 60.

At length 57 all 67 additions use the extra point. At length 60 eight additions use a full group of seven plus one extra point. The other twelve each use three, three and one old positions in three groups plus an extra point.

## Independent verification

`verify.cpp` counts differing characters. `oracle_a.py` counts set bits after exclusive OR. `oracle_b.py` intersects sets of column indices. Each examines all unordered pairs and checks the number, width, weight and minimum distance of the words. Neither family contains zero, so neither is a linear subspace. Generator rank and Hermitian orthogonality play no role here.

Both Python programs change one bit of a word in a closest pair and reject distance nine. They also move one of its ones to a new column, preserving weight and reducing the distance to eight. Each output line in `data/spectrum.txt` gives length, size, weight, minimum, total pairs, counts at distances 10 through 16 in steps of two, and the two rejected distances.

## Proof checked by the kernel

The proof adapts the four element subset argument from the earlier weight seven study. A binary word is a function from `Fin n` to `Bool`. The proof counts ones and proves the intersection identity by induction. It assigns an owner index to every used four element subset. For increasing indices a, b, c, d the table address is

```text
a + choose(b,2) + choose(c,3) + choose(d,4).
```

`seal.py` reproduces the packed rows and owner tables in `lean/Records.lean`. Lean checks all 70 subsets of every support, totalling 424,550 checks. If two rows shared four positions, both would read the same address and the checks would force their indices to agree. This implication requires no assumption that different subsets have different addresses.

The kernel also checks a pair attaining ten in each family. Positive separation implies distinct words, giving an injective family of the stated size. The lower bound theorems quantify over such families. No search output, Python calculation or published comparison is assumed as a proof premise.
