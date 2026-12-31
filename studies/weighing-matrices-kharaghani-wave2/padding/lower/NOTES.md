# Short T-sequences for padding

[lower.txt](lower.txt) supplies one verified quadruple for every length 24 through 47 and for 53, 55 and 57. Each row gives the length and four words over `+-0`. Their supports partition the positions, and their total aperiodic correlation is the length at lag zero and vanishes at every other lag.

[base.txt](base.txt) contains the binary inputs from [Christos Koukouvinos, November 13, 1999, base sequences BS(n+1,n)](https://documents.uow.edu.au/~jennie/SEQUENCES/baseseq.html), retrieved 2026-12-29 UTC. SHA-256 of the source HTML was `00fd9ef4bdc7efa29f05fe7ffabb7245dbca057a5ee1254bf62f133a83df4dc3`. The columns are n, the one-based HTML line of the selected table header for n, then A,B,C,D. For each required n we selected the first length-correct quadruple passing the full aperiodic test.

For odd t = 2n+1 use A,B of length n+1 and C,D of length n. Take (A+B)/2 and (A−B)/2 on the first interval, and (C+D)/2 and (C−D)/2 on the second, padding each by zeros on the other interval. Each column belongs to exactly one support and the sum of the four correlations is half the original sum.

For even t start with the four words of length t/2. Acting on their rows by an order-four Hadamard matrix yields four binary words, since each column initially has just one signed unit. This multiplies the aggregate correlation by four. Apply the same half-sum and half-difference operation with two equally long intervals. The recursion ends at an odd length or at the singleton. These maps are also noted in [Đoković, §2](https://arxiv.org/pdf/1003.1454#page=3).

Run `python3 -I -B build.py` from this directory to check every base sequence, regenerate all 27 quadruples, then verify the saved words and every lag. The function `verify()` checks the existing file without writing.
