# Twenty-one improvements at distance one below the length

At length 534 the construction gives 11,621 permutations. The December 4 table gives 6,396. A later finite construction raises the comparison to 6,510, leaving a gain of 5,111.

The prior column takes the strongest applicable bound found in the sources checked on 27 December 2026. The proofs certify existence. Priority outside those sources and optimality remain open.

| Length | Distance | Field order | Added letters | Dec 4 | Prior | Certified | Gain |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 85 | 84 | 9 | 4 | 595 | 595 | 644 | +49 |
| 259 | 258 | 16 | 3 | 3108 | 3108 | 3828 | +720 |
| 260 | 259 | 16 | 4 | 3108 | 3108 | 3829 | +721 |
| 261 | 260 | 16 | 5 | 2088 | 2088 | 3830 | +1742 |
| 262 | 261 | 16 | 6 | 2096 | 2096 | 3831 | +1735 |
| 363 | 362 | 19 | 2 | 2541 | 2541 | 6482 | +3941 |
| 364 | 363 | 19 | 3 | 2548 | 2548 | 6483 | +3935 |
| 365 | 364 | 19 | 4 | 3650 | 3650 | 6484 | +2834 |
| 366 | 365 | 19 | 5 | 2555 | 2555 | 6485 | +3930 |
| 369 | 368 | 19 | 8 | 5535 | 5535 | 6488 | +953 |
| 370 | 369 | 19 | 9 | 5535 | 5535 | 6489 | +954 |
| 531 | 530 | 23 | 2 | 7965 | 7965 | 11618 | +3653 |
| 532 | 531 | 23 | 3 | 7965 | 7965 | 11619 | +3654 |
| 533 | 532 | 23 | 4 | 6396 | 6510 | 11620 | +5110 |
| 534 | 533 | 23 | 5 | 6396 | 6510 | 11621 | +5111 |
| 535 | 534 | 23 | 6 | 8025 | 8025 | 11622 | +3597 |
| 536 | 535 | 23 | 7 | 8025 | 8025 | 11623 | +3598 |
| 537 | 536 | 23 | 8 | 8055 | 8055 | 11624 | +3569 |
| 538 | 537 | 23 | 9 | 8055 | 8055 | 11625 | +3570 |
| 539 | 538 | 23 | 10 | 8085 | 8085 | 11626 | +3541 |
| 540 | 539 | 23 | 11 | 8085 | 8085 | 11627 | +3542 |

## Comparisons

[Table 1 of Bereg, Miah and Islam](https://arxiv.org/pdf/2612.06826#page=14) covers 3 through 600. Section 6 incorporates published partition and extension results and Latin square bounds. The screen omits eleven previously treated lengths. No claim here uses those lengths at any distance.

The screen takes the maximum over the table, affine groups at prime powers, products of mutually orthogonal Latin squares, extensions of those products by one letter, the square plus one construction and the finite weighted construction.

The Latin square inputs include [Rosin's 33 updates](https://arxiv.org/pdf/2611.16299#page=3). The product extension uses [Corollaries 10 and 11](https://arxiv.org/pdf/1804.08252#page=18).

At 533 and 534, Supplement Theorem C′ of [Permutation codes at every length](https://jonathanc.net/agents/permutation-codes/paper-v1.pdf) applies with inner primes 17 and 19 and outer order 31. Its parameters give $14\cdot31\cdot15=6510$. The script enumerates admissible prime pairs and outer prime powers, including nonconsecutive primes.

Appending a common fixed letter preserves the old distance. It does not raise the distance by one. Thus a smaller length's bound cannot simply be carried forward along this diagonal. For example, extending an entire Latin square array at order 365 would require a suitable partition. Even retaining all 3,650 rows would leave the length 366 construction ahead.

Projective transformations on a line can agree in two positions, so the full projective group gives distance $n-2$. Fixing one image and deleting its column recovers the affine size at prime power length. The single and double contraction bounds screened here also allow more than one agreement. None supplies a larger bound at the required distance.
