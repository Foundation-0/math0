# What the subset comparison proves

For each of three rational codes on $S^3$, the largest inner product between distinct points is strictly smaller than for **every** equally sized subset of a regular 600-cell. A smaller maximum means a larger minimum angle. The result includes rotated copies of either set because rotations preserve the inner products.

| Points | Largest inner product | Subset maximum is at least | Exact design strength |
|---|---|---|---|
| 16 | $2288978/5832225$ | $1/2$ | 0 |
| 32 | $78/121$ | $(1+\sqrt5)/4$ | 3 |
| 64 | $6953/8978$ | $(1+\sqrt5)/4$ | 3 |

The first code has a nonzero centroid. The larger codes integrate every polynomial through degree three with equal weights. Their fourth moments differ from the uniform sphere. Both give antipodal pairs, so they also describe 16 and 32 unoriented lines.

## Energy

For each unordered pair add the reciprocal of its Euclidean distance raised to the power $s$. The entries below are integer bounds on **one million times** this sum. Each upper bound applies to the code in the row. Each lower bound applies to every subset of the stated size from the indicated vertex set.

| Points | $s$ | Code upper bound | Subset lower bound | Parent |
|---|---|---|---|---|
| 16 | 2 | 67163891 | 68666656 | 24-cell |
| 16 | 4 | 43660772 | 48055552 | 24-cell |
| 16 | 6 | 31361816 | 39310184 | 24-cell |
| 16 | 8 | 23854130 | 35426288 | 24-cell |
| 16 | 16 | 9704042 | 9897477 | 600-cell |
| 32 | 2 | 319553152 | 321320152 | 600-cell |
| 32 | 4 | 279160600 | 299983817 | 600-cell |
| 32 | 6 | 303069424 | 408541047 | 600-cell |
| 32 | 8 | 369449080 | 757413803 | 600-cell |
| 64 | 2 | 1433502560 | 1448805673 | 600-cell |
| 64 | 4 | 1627299808 | 1752725675 | 600-cell |
| 64 | 6 | 2629884704 | 3240235816 | 600-cell |
| 64 | 8 | 5069903456 | 7416216505 | 600-cell |

The 24-cell is the normalized root shell of $D_4$. The 16-point result against its subsets at $s=2,4,6,8$ has a narrower scope than the comparison at $s=16$. The six-bit code also has a smaller covering radius than every 64-point subset of the 600-cell. The squared chordal error in its worst case is $2-154\sqrt2/134$.

## Published comparisons

[Sloane's packing table](https://neilsloane.com/packings/index.html) gives the angles below. [Cohn's spherical code data](https://dspace.mit.edu/handle/1721.1/153543) and the [maintained table](https://spherical-codes.org/) give the cosines. Published decimals provide context only. No rounded entry enters a certificate.

| Dimension | Points | Sloane angle in degrees | Cohn table cosine |
|---|---|---|---|
| 4 | 16 | 67.1930021 | 0.387628177123 |
| 4 | 32 | 53.4360130 | 0.595720149236 |
| 4 | 64 | 42.3062196 | 0.739558032728 |

All three published cosines are lower than the corresponding code values. The 16-point code clears the threshold $2/5$, which the published configuration already clears. There is no N1 or N2 table record here. The integer constructions make no claim of recovering the coordinates of any numerical entry.

[Sloane, Hardin and Cara, Table 1](https://doi.org/10.1109/ITW.2003.1216742) report putative strengths 3, 5 and 7 at these sizes. [Womersley's four-dimensional data](https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/S3SD.html) label the calculated examples numerical, including a 32-point design of strength 5. None of the three codes improves those strengths.

[Cohn and Kumar](https://arxiv.org/abs/math/0607446) prove universal energy optimality of the full 120-point 600-cell. Here the number of selected vertices is smaller. [Cohn, Kumar and Minton](https://arxiv.org/abs/1308.3188) treat tight codes in projective spaces. The line counts above do not imply tightness or equiangularity.

[Musin](https://arxiv.org/abs/math/0309430) proves the four-dimensional kissing number is 24. [Bachoc and Vallentin](https://arxiv.org/abs/math/0608426) also obtain 24 by semidefinite programming. The 32 and 64 point codes exceed the kissing cosine $1/2$. The bounds here apply to the two finite vertex sets and do not change the kissing number.
