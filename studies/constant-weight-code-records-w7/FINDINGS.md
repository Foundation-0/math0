# What the seven codes establish

For each length from 37 to 43 the construction raises the lower bound in [Brouwer’s table of binary constant weight codes](https://aeb.win.tue.nl/codes/Andw.html#d8). The largest increase is 72 words at length 42. The table still leaves room above every construction.

Here A(n,8,7) is the largest possible number of distinct binary words of length n with seven ones and pairwise Hamming distance at least eight. The gain column measures the increase over the printed lower bound.

| n | Printed lower | New lower | Gain | Printed upper | Lean theorem |
|---:|---:|---:|---:|---:|---|
| 37 | 918 | 924 | 6 | 1776 | `Records.A37_8_7` |
| 38 | 1080 | 1099 | 19 | 1905 | `Records.A38_8_7` |
| 39 | 1266 | 1308 | 42 | 2289 | `Records.A39_8_7` |
| 40 | 1512 | 1561 | 49 | 2525 | `Records.A40_8_7` |
| 41 | 1851 | 1861 | 10 | 2729 | `Records.A41_8_7` |
| 42 | 2109 | 2181 | 72 | 2952 | `Records.A42_8_7` |
| 43 | 2250 | 2297 | 47 | 3526 | `Records.A43_8_7` |

## Two entries already follow from another public code

The [1,851 words at length 41](https://aeb.win.tue.nl/codes/cwc/d8/a41.8.7.1851H) are the starting point for all seven constructions. They also give a stronger comparison at two lengths. Keep just the words with zeros in selected coordinates and then delete those coordinates. This preserves weight and every distance between retained words.

| New length | Removed coordinates | Best size from the public seed | Gain over that size |
|---:|---|---:|---:|
| 39 | 12 and 38 | 1278 | 30 |
| 40 | 38 | 1542 | 19 |

The search for these two baselines covered every pair and every single position in the original seed. Removing three or four positions gives at most 1,056 or 870 words respectively. These maxima concern direct shortening of this one seed. The new constructions can replace words after a cut.

## Comparison date and scope

The table copy dated 27 December 2026 at 17:55:02 UTC was retrieved at 19:29:13 and again at 19:45:50 UTC. Both copies had the same SHA256 digest. The file `data/prior.json` records the digest, the seven entries, the source paths and hashes of the public codes.

Brouwer credits Mus'ab Banat at length 37, Yair Nik Atala Ríos at 38, 39, 41 and 42, and Rafael Portugal Porto at 40 and 43. The [other binary code tables](https://codes.se/bounds/cw.html) end their distance eight section at length 28. These comparisons concern explicit entries for constant weight codes.

The certificates establish existence. The comparison is dated because public records can change and a construction may circulate before a table lists it.

## Quantization

At every length the spherical code gave less mean squared error than a scalar sign quantizer with the same fixed number of bits. A scalar scheme that spends more bits on rare, large values changed the outcome. At equal target mean rate, the spherical codes won on all seven Gaussian tests and lost on all seven Laplace tests.
