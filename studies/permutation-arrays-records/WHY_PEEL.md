# Checking the rows by undoing the insertions

The second Python check removes each added letter and puts the displaced symbol back. This recovers a map on a square grid. Its value at the center gives the translation, so the verifier can check the affine formula at every point without solving the equation used to generate the row.

The three implementations use different tests.

* `replay.cpp` searches each input line for its unique admissible point. It counts agreements directly across all columns.

* `oracle_a.py` solves the linear equation by modular inversion. It packs each symbol into an integer field with one spare bit. After an exclusive OR, adding a fixed mask sets that bit precisely in the fields where the two symbols differ.

* `oracle_b.py` checks the recovered grid and the input and output slopes. It subtracts the packed rows in both directions. In each ten-bit field the guard bit survives both subtractions exactly when the symbols agree. Every symbol is below 512, so no subtraction borrows from the next field.

Each verifier checks the supplied generator, group order, permutations and distinct row count. Composition of permutations is associative. For these explicit arrays the generated group contains only the identity. Its nonidentity distance condition is vacuous, and every pair of representatives is a full pair of cosets.

## What the proof checks

`Numbering` gives a bijection with a finite interval. `Matches` requires an injective choice of agreement positions. `Far` excludes $n-d+1$ such positions. `packRows` proves that a positive distance forces the row indexing to be injective, even when row equality is expressed point by point.

`leftInvariant` preserves the existence of any number of matches under a common inverse. `cosetUnion` then gives a family of size $m|G|$ from the relative group elements and the checks between representatives. The same representative on both sides lets us reindex positions by that permutation.

The eleven bounds use `construction` and `square`. These establish the insertion argument directly. The kernel checks scalar arithmetic on small finite domains and uses the resulting identities in the general proof. The distance proofs are independent of the measured minima in the files.

## Search limits and negative tests

The small search covers lengths 8 to 18 and gaps $n-d$ from 1 to 4. It samples direct rows, affine contractions and extensions, permutations of blocks and swaps. Cyclic and dihedral actions reduce equivalent choices. A dihedral action is omitted at gap one because reflections can fix two letters.

The program anneals a new representative against a growing family. It builds the exact compatibility graph of the retained sample, uses repeated tabu searches to get an initial clique, then bounds the remaining branches by greedy colorings. The maximum is exact within each sampled graph. These 121 searches yielded no claimed improvements.

The negative tests change a representative to create a pair at distance $n-2$, duplicate a row, lower the required distance in the header, or substitute a three-cycle for the generator. The last change contradicts the stated closed group of order one. The harness requires each program to raise a validation error in every mode.
