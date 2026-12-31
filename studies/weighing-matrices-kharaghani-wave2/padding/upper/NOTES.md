# Published binary base sequences for n from 24 through 43

[upper.txt](upper.txt) has one row per integer n. The four words after n have lengths n+1, n+1, n and n in that order. The signs denote ±1. These are published inputs. All five sources were retrieved on 2026-12-29 UTC.

| n | Source and locator | SHA-256 of downloaded bytes |
|---|---|---|
| 24 to 27 | [Koukouvinos, base sequences, 13 November 1999](https://documents.uow.edu.au/~jennie/SEQUENCES/baseseq.html), first examples at HTML lines 1118, 1214, 1382 and 1448 | `00fd9ef4bdc7efa29f05fe7ffabb7245dbca057a5ee1254bf62f133a83df4dc3` |
| 28 to 38 | [Đoković, On the base sequence conjecture](https://arxiv.org/pdf/1003.1454), v1, first entries of Tables 2 through 9 for 28 to 35, then the three examples on page 3 for 36 to 38 | `70ed3e8bb1e3316bf1fb8a54c8db638bf7a27d059ec7f871fa1eee1a559f2341` |
| 39 | [Đoković, Small orders of Hadamard matrices and base sequences](https://arxiv.org/pdf/1008.2043#page=4), v1, BS(40,39) on page 4 | `e75f1c4094bcc77edbca48737c6e18c0b6d1e2882757bdacdab9e4d52bd64a71` |
| 40 | [Đoković, Hadamard matrices of small order and Yang conjecture](https://arxiv.org/pdf/0912.5091#page=5), v1, NN(40) on page 5 | `d079bd8017f204ac91eee5d43c4e98fe0d97e3151520b64dbe23e4f4f575b725` |
| 41 to 43 | [Wang and Zhu, Table 1](https://arxiv.org/pdf/2506.20296#page=6), v3, 5 February 2026, including the continuation on the next page | `bba8527d2b2e84a944ed3f29e152379acf3dfd5b9ae3e4c9905e508c81387b25` |

For 28 to 40 the paired digits use the quad encoding on page 3 of the base sequence conjecture paper. Each digit gives the leftmost and rightmost unused columns of a two-row array. A final digit for an odd length gives the middle column. For 41 to 43 the four table rows X, Y, Z and W give the four words directly.

All 20 quadruples pass the binary alphabet, length and integer aperiodic correlation checks. For each shift d from 1 through n the sum over the four words of the products at positions i and i+d, with both positions in range, vanishes. At zero the sum is 4n+2. Extending each word by zeros to any common length m at least n+1 therefore gives aggregate periodic correlation zero at every nonzero shift d, by adding the aperiodic sums at d and m−d.
