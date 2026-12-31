# Cayley and quotient searches

All discovery scores are rooted at the identity. A zero deficit triggers full, independent verification for the selected witness. A nonzero deficit describes that candidate alone. Trial counts include repeated choices. No running time enters a certificate.

## Grid

[Grid ledger](allcells.csv) covers all 81 cells for each directed class and all 108 for each undirected class. Each floor is the matching Wiki value, with the three previous directed results used as additional cutoffs for the vertex-symmetric comparison. Orders are strictly above the floor and at most the relevant Moore ceiling. In the directed case the equality obstruction reduces that ceiling by one. At diameter two, 18 directed comparisons and the Petersen and Hoffman-Singleton general comparisons already attain these ceilings.

|Class|Cells sampled|Full balls in first pass|Split-ball failures|Deferred to full bit search|
|---|---:|---:|---:|---:|
|Directed vertex-symmetric|72|102718|507|9|
|General directed|72|86544|578|0|
|Undirected Cayley|108|151038|531|167|
|General undirected|106|146113|580|148|

The 488,933 trials were on split extensions of a product of cyclic groups by a cyclic group. In [allcells.cpp](allcells.cpp) use

    (x,y,i)(u,v,j) = (x + r^i u mod a, y + t^i v mod c, i+j mod b).

The two action powers of exponent b are identities, with c = 1 allowed. Zeros in the groups column record ceiling exclusions. Positive counts include repeated presentations. In the undirected search each letter is inserted with its inverse, including single involutions. For a large candidate write the ball of radius D as the product of the balls of radii floor(D/2) and ceil(D/2). If their cardinalities multiply to less than n the candidate fails. Otherwise, one element w for which w times the inverse of the second ball misses the first ball is also conclusive.

The first pass left 324 candidates [to review](allcells.review). The word “unresolved” is a first-pass counter. The [second pass](resolve.cpp) stores the first coordinate as a circular bit string, one per pair (y,i). Right multiplication moves and rotates each string. Union with the previous ball at each round counts all endpoints of walks of length at most D. All 324 [final deficits](resolved.csv) were positive. The columns give the one-based review line, class, degree, diameter, order and deficit. [The grid checker](check_grid.py) matches every floor and disposition and cross-checks eight of these deficits with scalar BFS. These negative results concern the sampled sets only.

## Permutation and projective groups

[Group descriptions](families.py) extend the [permutation catalogue](../cosets/groups.py) by affine, general linear, Heisenberg and transvection groups. [The main search](sweep.cpp) enumerates by prepending permutation generators, assigning a parent and last extension to each element. Those labels give the right multiplication columns recursively. For smaller groups the first directed letter is drawn from representatives of conjugacy classes. Conjugation lies in the automorphism group. The score uses a queue followed by packed terminal coverage and population counts, or a byte array at larger sizes. The search alternates restarts with short tabu walks. Inverse pairs are replaced together. Some large triple searches use independent draws. Group names in the ledgers refer to the presentations in the catalogue.

* [Base](base.txt) and [product](extra.txt) passes tested 4,379,469 sets. [A second triple pass](larger3.txt) hit order 12,600 at trial 567,083. The [four-letter pass](t46.txt) hit order 1,440 at trial 310,262. The affine order 432 came from the base pass.
* [The projective search](projective.cpp) uses normalized matrices. The two- and three-letter orbit loop fixes a first letter up to projective conjugacy, reduces the second by the centralizer, then keeps nondecreasing class labels. It stops on success. The independent and local walks use the same deficit. At degree four, diameter eight, the [symmetry pass](orbits.txt) reached four misses at order 14,880. This fails to reproduce the published value.
* [Cyclic extensions](voltage.cpp) store the possible cyclic coordinates of a base element in one machine word. Each generator contributes a cyclic shift at the inverse predecessor. Modes one and two pair the letters under conjugation by an involution, optionally composed with inversion and with cyclic labels negated. Modes three and four use a four-cycle. The [order 44,640 hit](bPSL2_31_1.txt) has offsets 0, 1, 0, 2 in the cyclic factor of order three. [Decoding](decode.py) converts the selected actions on the projective line into explicit matrices. The [order 42,504 hits](prod1.txt) are superseded.
* The [small group exporter](small.g) supplies additional regular actions. For each included nonabelian group in the four pair ledgers, the first letter runs through all inner-conjugacy classes and the other through all remaining nonidentity elements. No pair succeeded among 126,897,780 trials on 3,767 groups. The order ranges and index caps are in [small.sh](small.sh). These are restricted tests, with no claim for omitted groups. The [undirected pass](selected.sh) tested 316,412,362 sets. The [order 300 hit](sg9.txt) is on the direct product of the alternating group on five letters and a cyclic group of order five. [Decoding](decode.g) supplies a permutation representation in [degree ten](sg300.txt).

## Replay

The calculations for the final certificates require only the standard library. Run the following from the project root for the grid audit or optional full searches. The four search arguments can be selected individually. Each creates its temporary files inside this workspace and compares the new ledgers against the saved ones. The last pass requires the group library used for export, version 4.14.0 with SmallGrp 1.5.4. Its permutation numbering can vary with the library. All selected permutations have been saved explicitly. Discovery builds use C++17 with `-O3 -march=native`.

```sh
python3 -I -B search/check_grid.py
python3 -I -B search/replay.py grid groups prime small
```
