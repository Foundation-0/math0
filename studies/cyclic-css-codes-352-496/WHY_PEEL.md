# What limits distance in these cyclic codes?

The 432-qubit code reaches distance 16 with six qubits per check. Varying all three free shifts at that period cannot give distance 17. The 496-qubit code has more free shifts and stores 14 more logical qubits, but its family stops at distance 15 at that length.

## Why do the shifts preserve commutation?

Write a block of length p as a polynomial in the ring F₂[t]/(tᵖ + 1). A check with shift u reads position i + u in copy i. Each occupied block is a permutation. Its transpose reverses the shift, which turns a mixed product of two shifts u and v into a term with exponent u − v.

An X row and a Z row have even overlap at every relative translation if the terms with each exponent occur an even number of times. Pair equal exponents in the source pattern and impose equality of the two differences in each pair. The resulting equations are linear over the integers.

Changing the origin in a row block renumbers the checks. Changing it in a column block renumbers the qubits. The [solver](src/lifts.py) fixes one shift per edge of a spanning tree, eliminates variables using pivots of 1 or −1, then checks cancellation on the coefficient vectors. The identities survive reduction modulo composite periods, including 24, 57 and 58.

## Why do some patterns store more qubits than the row count predicts?

Commutation puts the X row space inside the kernel of the Z checks. Two X operators differing by an X row combination act alike on the encoded state. The quotient of that kernel by the X row space therefore has dimension n − rank X − rank Z. The Z quotient gives the same count.

With C column blocks and r row blocks on each side, independent checks give (C − 2r)p logical qubits. Each independent relation among check rows adds one to this count.

| Source pattern | C | r | Free shifts | Periods used | k |
|:--|--:|--:|--:|:--|--:|
| [154, 14, 8](https://qecchallenge.com/codes/154-14-8.json) | 22 | 10 | 4 | 16, 18 | 2p |
| [192, 24, 11](https://qecchallenge.com/codes/192-24-11.json) | 16 | 7 | 4 | 28, 29, 30, 31 | 2p |
| [468, 52, 16](https://qecchallenge.com/codes/468-52-16.json) | 18 | 8 | 3 | 24, 27 | 2p |
| [210, 42, 11](https://qecchallenge.com/codes/210-42-11.json) | 10 | 4 | 4 | 39, 41, 44, 47, 48 | 2p |
| [472, 122, 16](https://qecchallenge.com/codes/472-122-16.json) | 8 | 3 | 6 | 57, 58 | 2p + 4 |

In the eight-column pattern every block is occupied. Adding the p checks of any one row block gives the all-ones vector. The three sums agree, giving two independent relations on each side. Elimination finds exactly these four relations at both selected points. For p = 57, the two ranks are 169. The dimension is 456 − 338 = 118.

Each column there has three entries per side. Summing all checks on one side forces every undetected error on the other side to have even weight. The next possible distance above 16 is 18. At the same rate that would raise the score from 3776/57 to 1593/19.

## Why do the coordinates matter?

Short paths through alternating qubits and checks return to their starting position only if the signed sum of their shifts vanishes modulo p. The equations for commutation fix some returns. The remaining returns depend on the coordinates. The search rejected cycles of length four on either side. It also rejected cycles of length six for the eight-column pattern.

At period 57 only 365 of the first 34,027 draws passed both cycle tests. A long shortest cycle alone gives no certificate for distance 16. A logical operator must make all checks even and survive passage to the quotient. Those two conditions are tested on the full matrices.

The [neighbourhood test](results/neighbours.csv) changes one free coordinate to any other residue, without a cycle filter. Each row supplies a logical operator for the altered matrix. The weights are upper bounds. They suffice to prove a strict local maximum in this particular choice of coordinates.

| Centre | Coordinates | Alternatives | Largest witness weight | Highest score allowed by these witnesses |
|:--|:--|--:|--:|--:|
| 470, 94, 15 | 7, 1, 36, 13 | 184 | 14 | 196/5 |
| 456, 118, 16 | 18, 10, 29, 3, 1, 2 | 336 | 14 | 2891/57 |
| 464, 120, 16 | 44, 36, 40, 10, 22, 19 | 342 | 14 | 2989/58 |

For 464 qubits, 29 neighbours store 122 logical qubits and another 29 store 124. The extra row relations increase dimension, but shorter logical operators reduce the score in every case. Improving distance from either eight-column centre requires changing at least two coordinates or leaving the chosen pattern.

## How far does the exhaustive result extend?

Multiplying all coordinates by a unit modulo p relabels every copy by that same unit. To cover m free shifts, take the least tuple in each orbit. A unit a fixes gcd(p,a − 1) choices in each coordinate. The mean of gcd(p,a − 1)ᵐ over the units counts the orbits, including tuples with extra symmetries.

The [finite census](results/ceiling.csv) checks a pair of operators at each representative. One has small weight. The other has the opposite type and overlaps it oddly. Both have zero syndrome, so neither can be a stabiliser. The second program checks the pairs, the order of the representatives and the orbit count. No cycle filter applies.

| Column blocks | Periods | Tuples | Orbits | Maximum distance over the indicated tuples |
|--:|:--|--:|--:|--:|
| 22 | 5 to 20 | 722,312 | 88,744 | 11 |
| 18 | 24 and 27 | 33,507 | 3,256 | 16 |
| 16 | 31 | 923,521 | 30,785 | 15 |

The winning codes attain all three bounds. For the 22-column pattern, distance 11 first occurs at period 16. At 17 the census bounds it by 10, and at 18 it returns to 11. Increasing the period can introduce a new short return. The first period outside this census on the high side is 21, already 462 physical qubits.

These bounds concern the displayed patterns with fixed overlap pairings. Other incidence patterns, pairings and groups remain open. For weights seven and eight the neighbourhood test covers only the stated single-coordinate changes.
