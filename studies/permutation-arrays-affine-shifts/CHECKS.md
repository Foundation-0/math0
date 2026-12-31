# How to check the arrays

The 21 reproducibly generated (not tracked) files contain 171,098 rows and 831,036,714 unordered pairs within arrays. In `counts.txt` the columns give length, measured minimum distance, rows and pairs.

## Three distance checks

The C++ generator searches the input line for the unique point mapping to the required output line. It checks permutations, groups equal images within each column and marks each agreeing pair in a bit matrix. A repeated pair fails. Read mode also requires an exact byte match with the regenerated array.

The first Python verifier uses no coordinates. For every column and symbol it stores a bit set of earlier row indices. It reads one permutation at a time and checks that the sets matching it in different columns are disjoint.

The second verifier removes each inserted letter and restores its displaced entry. It checks every recovered plane map using multiplication by powers of a generating element in the two extension fields. For each pair of different scalars it checks that their difference acts bijectively on one coordinate. This limits unchanged agreements to one.

For each scalar the second verifier checks that distinct translations differ everywhere on the plane. It groups rows by the inputs and outputs of each insertion and rejects a pair occurring twice. It also checks that the inputs and outputs at each letter belong to disjoint sets across scalars. Finally it checks the restored rows and their cyclic shifts.

All three checks require an actual agreement to certify that the minimum equals $n-1$. The negative tests force two agreements while preserving bijectivity, duplicate a row, repeat a symbol, lower the threshold, truncate a row or append extra data. Each mutation must fail in C++ and in both Python programs in three modes.

## Formal argument

`PA.restored` combines the modified rows and the separate actions on the plane and extra letters. `PA.extendedSquare` supplies the finite numberings. A cyclic inverse gives an explicit preimage in each extra column. The proof excludes an injective selection of two agreement positions for distinct rows.

For orders 9 and 16, the digit at index $qx+y$ in each packed base-$q$ numeral is the result of that field operation on labels $x,y$. The kernel verifies the required identities on all inputs. For orders 19 and 23, `PA.cyclicLaws` proves the three-variable identities by induction using repeated addition of one.

## Scope of the search

The nine columns of `screen.txt` give length, published entry, Latin square bound, product extension, square plus one bound, weighted bound, strongest comparison, candidate and positive gain. Zero marks an unavailable construction or no positive gain. There are 587 lengths after exclusions.

In `groups.txt` the columns give length, distance, affine semilinear coset union, special projective group, general projective group, single contraction and double contraction. A zero means the corresponding formula was unused. For field order $p^k$, two Frobenius exponents differing by $i$ allow up to $p^{\gcd(k,i)}$ agreements. The program enumerates subsets of exponents meeting the limit.

The separate search in `small.txt` covers lengths 10 through 30 at gaps two and three. Its columns give length, distance, group order, sample size, clique size and rows. It tries the trivial, cyclic and dihedral groups. Candidates include affine contractions, extensions by up to three letters and projective maps with unrestricted or square determinant over prime fields.

After sampling and local swaps, the search builds a compatibility graph and uses coloring bounds to find a largest clique in that sample. Only the sampled graphs have this guarantee. No small search result contributes to the 21 bounds.
