# Lower bounds for A(57,10,8) and A(60,10,8)

A(n,d,w) is the largest possible number of binary words of length n with w ones per word and at least d differences per pair. The two explicit families raise the published lower bounds by 11 and 3 words.

| Quantity | Previous lower | Construction | Upper in table | Credit for previous lower |
|---|---:|---:|---:|---|
| A(57,10,8) | 2,905 | 2,916 | 5,187 | Jack Yuam |
| A(60,10,8) | 3,146 | 3,149 | 6,697 | Kyle McCormick |

The comparison uses [Brouwer's distance ten table](https://aeb.win.tue.nl/codes/Andw.html#d10), in the section for weight eight. The request began at 20:26:02 UTC on 27 December 2026. The server reported a last modification at 17:55:02 UTC that day. The [nine entries](data/bounds.tsv) preserve the numerical comparison and credit marks.

The page had SHA256 digest `46334a0c8d9c17beb9a6aa587c0fefa4d794090b2bb1becccc5122ca12eeee71`. The proofs establish the two constructions. The table supplies the historical comparisons and upper bounds. The gap to each upper bound remains open.

## Check adjacent lengths

Appending a zero preserves weight and distance. This gives 2,849 words at length 57 and 3,073 at length 60 from the preceding entries. The new families were built directly.

For shortening, a family of M words at length L contains 8M ones. Some column has at most floor(8M/L) ones. Delete the words containing those ones and then delete the column. Iterating this guarantee from each longer entry gives the following sizes.

| Target | Starting lengths in order | Guaranteed sizes in order |
|---:|---|---|
| 57 | 58, 59, 60, 61, 62, 63, 64 | 2,578, 2,291, 2,033, 1,884, 1,857, 1,837, 1,832 |
| 60 | 61, 62, 63, 64 | 2,915, 2,872, 2,842, 2,836 |

These are guarantees from sizes alone. A chosen column of an explicit family can do better. Deleting a column without first fixing its value can change both weight and distance. Neither construction uses such a puncture.

## Exact pair counts

| Length | Distance 10 | Distance 12 | Distance 14 | Distance 16 | All pairs |
|---:|---:|---:|---:|---:|---:|
| 57 | 479,807 | 759,091 | 1,864,022 | 1,147,150 | 4,250,070 |
| 60 | 496,226 | 853,771 | 2,182,484 | 1,424,045 | 4,956,526 |

The first column of counts proves attainment once all smaller distances have been ruled out. Every distance is even because each word has the same weight. The two Python programs agree with the C++ counts for every distance.

## Other tables checked

The survey on the same date included general [binary](https://aeb.win.tue.nl/codes/binary-1.html), [ternary](https://aeb.win.tue.nl/codes/ternary-1.html) and [quaternary](https://aeb.win.tue.nl/codes/quaternary-1.html) codes. Sample entries were A₂(20,10) = 40, A₃(16,10) between 54 and 114, and A₄(12,8) between 145 and 240.

For length 60 and dimension 12, [Grassl's linear tables](https://www.codetables.de/BKLC/) gave the following distance intervals. The [binary quantum entry](https://www.codetables.de/QECC/QECC.php?q=4&n=60&k=12) gave 11 to 17. The results here concern binary constant weight families only.

| Field size | 2 | 3 | 4 | 5 | 7 |
|---|---:|---:|---:|---:|---:|
| Lower distance | 24 | 28 | 31 | 33 | 35 |
| Upper distance | 24 | 33 | 36 | 39 | 42 |
