# Why the distances change when the checks stay the same size

The [608-qubit code](data/codes/608-156-18.json) has three X checks and three Z checks through every qubit. Those counts explain why a logical operator cannot have weight 17. They leave open the harder question of weight 16. The two searches exclude that weight on the full matrices.

## Which choices preserve the quantum code?

The construction starts from the pair partition method of Okada and Kasai. Replace each occupied position of a small matrix by a cyclic shift of size p. If the entry in column block j has shift s, copy i reads qubit jp + ((i+s) mod p). An empty position contributes no qubit.

Treat a shift by s as multiplication by tˢ in the binary polynomial ring modulo tᵖ + 1. Transposing it changes s to −s. In the product of an X row with a transposed Z row, a shared column therefore contributes t raised to the difference of the shifts.

The two checks commute at every relative position if each exponent occurs an even number of times. Pair equal differences in the source code. Equating the two differences in each pair gives linear equations for the new shifts.

Changing the origin in a row block renumbers checks. Changing it in a column block renumbers qubits. The [solver](src/lifts.py) fixes origins along a spanning tree. It uses only pivots of 1 or −1 and checks the resulting coefficient vectors in pairs again. The equations therefore work at composite periods too.

| Public source | Column blocks | Row blocks per side | Free shifts | Periods used here | Logical qubits |
|:--|--:|--:|--:|:--|--:|
| [154, 14, 8](https://qecchallenge.com/codes/154-14-8.json) | 22 | 10 | 4 | 22, 23, 24, 26, 28 | 2p |
| [984, 82, 13](https://qecchallenge.com/codes/984-82-13.json) | 24 | 11 | 4 | 30 | 2p |
| [468, 52, 16](https://qecchallenge.com/codes/468-52-16.json) | 18 | 8 | 3 | 34 | 2p |
| [210, 42, 11](https://qecchallenge.com/codes/210-42-11.json) | 10 | 4 | 4 | 59, 61, 62, 63, 64 | 2p |
| [472, 122, 16](https://qecchallenge.com/codes/472-122-16.json) | 8 | 3 | 6 | 76, 77 | 2p + 4 |

The last column describes the selected points. Different shifts can change the ranks.

## Where do the four extra logical qubits come from?

Over the binary field the successive maps are

```text
X check combinations  →  physical operators  →  Z check outcomes
                      H_X transpose         H_Z
```

Their composition vanishes. Two operators with the same outcomes can differ by an X check combination. Among operators with zero outcomes, identifying these equivalent representatives gives the quotient ker H_Z / im H_Xᵀ. This is the first homology of the displayed sequence. Its dimension is n − rank H_X − rank H_Z.

In the eight-column family every block is occupied. The sum of all p checks in any row block is the all-ones vector. The three sums agree, giving two independent relations on each side. The period-76 matrices have rank 226 each, so those four relations account for the whole surplus over 2p.

An undetected X operator has even overlap with every Z check, hence with their all-ones sum in a row block. This forces even weight. The same argument works in the other direction. At fixed dimension, moving beyond distance 18 therefore requires ruling out weight 18 as well. A single exhibited weight-18 logical suffices to prevent that improvement at the present shifts.

## How did the search choose shifts?

A short path that alternates between checks and qubits closes only if the signed sum of the shifts vanishes modulo p. Additional coincidences can create small sets of qubits meeting every relevant check evenly. All selected points avoid pairs of checks on the same side meeting twice.

At weight seven, the search restricted each side to at most eight six-cycles per copy. From copy zero of each check block it then counted paths through two distinct qubits and an intermediate check. Two different paths ending at the same check counted as one collision.

At period 64, only 122 of the first 15,256 draws survived the restrictions and the removal of repeated points. The chosen code has 288 collisions across both sides. At period 63 the chosen code has exactly the same count and one less unit of distance.

At weight eight the search excluded six-cycles. For the X shifts, take the differences between successive row blocks, including the last and first. Within each of the three lists, form the differences of all ordered pairs of distinct entries. Let h(r) count the resulting occurrences of residue r across the lists.

The search favoured small values of the integer part of Σ h(r)(h(r)−1)/4. At periods 76 and 77 the selected values were 76 and 78. The [replay](src/construct.py) reproduces the coordinates and counts from the [draw data](data/points.json). The filters choose where to search. The numerical lower bounds come from the two exhaustive verifiers.

## Can the same weight-five patterns reach distance 13 within 640 qubits?

For both patterns the answer is no, with the source pairings fixed. Multiplying all shifts by any unit modulo p relabels the copies. A unit a fixes gcd(p,a−1) choices per coordinate. Averaging gcd(p,a−1)⁴ over the units counts the orbits of the four coordinates.

| Columns | Periods | Tuples | Orbits | Upper bound on distance |
|--:|:--|--:|--:|--:|
| 22 | 1 to 29 | 4,463,999 | 354,307 | 12 |
| 24 | 1 to 26 | 2,610,621 | 244,229 | 12 |

The [census](results/ceiling.csv) covers every tuple in the displayed ranges without cycle restrictions. At each orbit representative one program supplies a small operator and an opposite operator. Both have zero syndrome and they overlap oddly. Such a pair cannot contain a check combination. A second program verifies the pair, the order of representatives and the orbit count.

The 22-column construction reaches the bound at 484 qubits. The 24-column construction reaches distance 13 at 720 qubits. The census leaves the intervening periods 27 to 29 of that pattern open.

## What happens at smaller budgets?

For weight six, the [hardware census](results/hardware.csv) covers all 1,226,035 assignments in three more patterns, or 158,863 orbits. It tests every period giving 72 through 240 qubits. The target distance ranges from 8 through 16.

| Public source | Periods | Orbits |
|:--|:--|--:|
| [204, 34, 10](https://qecchallenge.com/codes/204-34-10.json) | 6 to 20 | 88,587 |
| [238, 34, 12](https://qecchallenge.com/codes/238-34-12.json) | 6 to 17 | 42,058 |
| [192, 24, 11](https://qecchallenge.com/codes/192-24-11.json) | 5 to 15 | 28,218 |

For each tuple the two programs compute the ranks and check a pair of operators with odd overlap. The operator of bounded weight either weighs less than eight or sets a distance ceiling at which earlier capacity already covers the dimension. Relaxing the distance requirement only increases earlier capacity.

At period 15 in the last pattern the dimension varies from 30 to 38. The entry with 38 logical qubits must have distance at most 10. The 12 in the last column bounds a different tuple. Comparing them separately would lose the exclusion.

At weight four, the [lattice calculation](src/windows.py) covers 33,044 sublattices of the square grid of index at most 200. A torus of index m has 2m edges and stores two logical qubits. A logical cycle lifts to a walk between points separated by a period vector. A shortest nonzero period is primitive in the period lattice and gives a nontrivial cycle modulo two. The dual grid has the same periods.

Write a basis as (a,0) and (b,c), with ac = m and 0 ≤ b < a. At height jc, the shortest horizontal displacement is the distance from jb to a multiple of a. Test positive j while jc is smaller than the best length so far, starting at a. This covers all possible improvements in horizontal plus vertical length.

At every distance d from 6 to 14 the smallest qualifying length is d² for even d and d² + 1 for odd d. The board already stores two qubits at each of those lengths. Substituting that block for any eligible torus cannot reduce capacity. The argument covers direct sums too. Other check patterns and boundary conditions remain open.

## What would the next distance buy?

These scores hold the length and dimension fixed. Each row is a target for a different matrix. The present witnesses rule it out for the present matrix.

| Physical and logical counts | Weight | Current distance | Next target | Target score |
|:--|--:|--:|--:|--:|
| 484, 44 | 5 | 12 | 13 | 169/11 |
| 720, 60 | 5 | 13 | 14 | 49/3 |
| 612, 68 | 6 | 18 | 19 | 361/9 |
| 640, 128 | 7 | 17 | 18 | 324/5 |
| 608, 156 | 8 | 18 | 20 | 1950/19 |
| 616, 158 | 8 | 18 | 20 | 7900/77 |
