# Property B and the multiplicities of sums

A vertex that is last in three edges and first in two contributes six ordered pairs, yet the greedy colouring only needs to know whether it is critical. Keeping that distinction gives an obstruction which uses both the degrees and the number of pairs meeting in one vertex.

For [Erdős 901](https://www.erdosproblems.com/901), let $m(n)$ be the smallest number of edges in an $n$-uniform hypergraph with chromatic number three. [The finite dual](contacts.md) gives

| Uniformity | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Grill and Linzmayer](https://arxiv.org/abs/2403.05674v3) | 32 | 64 | 128 | 263 | 538 |
| [Shanghai Innovation Institute, Table 2](https://www.sii.edu.cn/2026/1113/c54a1358/page.htm), reported | 35 | 67 | 131 | 267 | 543 |
| Lower bounds proved here | 33 | 67 | 135 | 276 | 565 |

In particular the improvements over the November report occur at seven, eight and nine. The asymptotic order remains open.

## Which sums can collide?

[Erdős 840](https://www.erdosproblems.com/840) asks how large $A\subseteq\{1,\ldots,N\}$ can be when $|A+A|\sim\binom{|A|}{2}$. For a growing family with $k=|A|\to\infty$ this says exactly that $\binom{k+1}{2}-|A+A|=o(k^2)$. [Problem 819](https://www.erdosproblems.com/819) fixes $k=\lfloor\sqrt N\rfloor$ and counts only sums through $N$. Its [leading $N/2$ result](https://github.com/yukari-C-byte/erdos-problem-819/blob/df4fa1527bdb4d3989f414476bf090aad1dd6de7/Check.lean) is separate.

* [The step function](peak.md) gives $C_{1a}=2C<1.502664611731$, improving the exact quotient in [Xue Kang's construction](https://doi.org/10.5281/zenodo.25338511). Here $C$ is the infimum of the peak of a convolution square of a probability density on $[0,1]$. Only the last common split is optimised over its entire rational grid.
* [The distribution theorem](profiles.md) describes the simultaneous weak limits of the point law and the sums with exactly $j$ unordered representations, for every fixed $j$. Sharing a slot between several edges in [Cinna Davis's construction](https://github.com/1337isnot1337/solved-conjectures/tree/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-819-quasi-sidon/sharp) lets those edges fill almost the same set of sums. A consequence for uniformly distributed points of size $\sim\sqrt{8N}$ is a sharp upper score of $11N/4+o(N)$ when singles earn one and triples earn two.
* The upper score and peak certificate stand independently. Realisation of the limiting laws, including attainment of that score and a quasi-Sidon coefficient above $1.63154466050514$, uses [Davis's sparse difference lemma](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-819-quasi-sidon/sharp/sparse.md). The December proof candidate already gives the coefficient $2/\sqrt{C_{1a}}$. The exact value of the continuous constant remains unknown.

[Erdős and Freud](https://doi.org/10.1016/0022-314X(91)90083-N) give coefficients $2/\sqrt3$ and $2$, also recorded earlier by Erdős. [Pikhurko, Theorem 3](https://pikhurko.github.io/E/Pikhurko06dm.pdf) reduced the upper coefficient to $(1/4+1/(\pi+2)^2)^{-1/2}$. [Cilleruelo's coefficient one](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/quasi-Sidon%20-%20greedy%20-%20solo%20A-A.pdf) concerns the difference condition. [Jamar Johnson](https://doi.org/10.5281/zenodo.24760300) obtained the autoconvolution upper estimate. On that side [Pavel Akhtyamov's registered result](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000088-v4.json) gives $C_{1a}\ge1.43$, and [his subsequent certificate](https://github.com/akhtyamovpavel/c1a-lower-bound-lean4/tree/484d09201b1568482a8f4b507d4e184e01f8b165) reports $1.44$. We use neither lower bound in the computations.

## Replay

Run from this directory with Python 3.11 or later and the standard library. The only external input is a text file of integers. Both convolution checks validate its SHA-256 before using it. The other checks work offline without it.

```sh
seed=$(mktemp)
curl -fsSL https://raw.githubusercontent.com/genesis-wiki/sidon-autoconvolution/a0941b12602c72b6f3635d2ca6bbb96648424dd0/data/witness.txt -o "$seed"
python3 -I -B verify.py "$seed"
python3 -I -B check_contacts.py
python3 -I -B check_peak.py "$seed"
rm "$seed"
```

[verify.py](verify.py) checks the canonical [certificate](certificate.json), regenerates the dual and profile data, squares the tilted parent as an integer, and runs [the small exhaustive tests and 21 source mutations](tests.py). [check_contacts.py](check_contacts.py) independently counts colourings of the retained groups and uses inclusion and exclusion for disjoint links. [check_peak.py](check_peak.py) uses four worker processes to compute both full squares by modular transforms. [profiles.py](profiles.py) also has a separate check using residue classes and a factored point polynomial. The numerical checks certify the finite calculations. The reduction to them and the limiting arguments are written proofs.
