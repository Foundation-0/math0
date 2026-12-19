# Exact integer partition certificates

This repository checks Euler's pentagonal number theorem, partition bijections
and Ramanujan congruences over explicit finite ranges. Every range starts at
zero unless indicated. The empty partition has size, width, height, rank and
crank zero. Parts appear in decreasing order with ties allowed.

## Reproduce

Run `make check` on Linux with Python 3.9 or later, a C11 compiler supporting
the flags in [Makefile](Makefile), the address and undefined behavior
sanitizers, `make`, `cmp` and `sha256sum`. Python uses only the standard library.

```sh
make check
make bench
```

`make check` sets `OMP_NUM_THREADS=1`, builds optimized and sanitized binaries,
runs every supported backend and compares both reports byte for byte. It then
recomputes the certificates and compares them with the native results and
committed files in each Python mode.

```sh
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

These commands work independently of the native build. The Makefile adds
`--native build/native.txt` for the cross-language check. `make generate`
rewrites the 12 JSON Lines files and [SHA256SUMS](SHA256SUMS). Verification
reads the data without updating it. Use an integer-preserving JSON reader.

## Counts and signed coefficients

[The Euler solver](certs/pentagonal.py) starts at $p(0)=1$ and sums the two
shifts $k(3k-1)/2$ and $k(3k+1)/2$ with sign $(-1)^{k-1}$ for $k\ge1$.
[The divisor solver](certs/divisors.py) independently sieves divisor sums
and divides $\sum_{j=1}^n \sigma_1(j)p(n-j)$ by $n$, requiring zero remainder.
The two implementations share no code. They agree on all 601 counts, including
$p(28)=3718$, $p(200)=3972999029388$ and $p(400)=6727090051741041926$.

[The series verifier](certs/series.py) multiplies the signed factors in
descending coefficient order and separately enumerates signed pentagonal
exponents. It checks both identities modulo $q^{601}$.

$$
E(q)=\prod_{j=1}^{600}(1-q^j)
=\sum_{m\in\mathbb Z}(-1)^m q^{m(3m-1)/2},
\qquad E(q)\sum_{n=0}^{600}p(n)q^n=1.
$$

[series.jsonl](data/series.jsonl) gives each count, divisor sum (zero sentinel
at degree zero), signed coefficient and coefficient of the inverse product
minus one. Every residual vanishes. Enumeration branches on the next part
from the largest permitted value down to one. Each tuple follows a unique
path. The verifier checks size, order, uniqueness and cardinality at each
degree through 35.

## Object certificates

[The maps](certs/maps.py) check both compositions and compare images with
the complete target sets. Each file groups objects by size.

| Map | Last degree | Certificate |
| --- | ---: | --- |
| [Franklin](data/franklin.jsonl) | 35 | 4,310 distinct partitions, 2,150 even-to-odd pairs and 10 fixed points |
| [Ferrers](data/ferrers.jsonl) | 28 | 18,460 partitions, one entry per conjugate pair including fixed points |
| [Glaisher](data/glaisher.jsonl) | 28 | 1,483 odd-to-distinct pairs |
| [Principal hooks](data/hooks.jsonl) | 30 | 181 self-conjugate to distinct-odd pairs |
| [Rogers–Ramanujan](data/rogers_ramanujan.jsonl) | 25 | 434 pairs for the first identity and 276 for the second |

Franklin's move compares the last row with the initial run of consecutive
decreasing parts. It distributes the last row along that slope or takes one
cell from each row on the slope to form a new last row. Each nontrivial pair
changes the number of rows by one. Apart from the empty partition, the
fixed diagrams have $k$ consecutive rows ending at $k$ or $k+1$. Their sizes
are $k(3k\pm1)/2$ and their signs are $(-1)^k$. The verifier compares the
even count minus the odd count with the product coefficient at every degree.

Ferrers conjugation reads column heights. It exchanges width and height,
preserves size and squares to the identity. Glaisher expands each odd part's
multiplicity in binary. The inverse splits each part into its odd factor
repeated according to its power of two. For a self-conjugate shape, the
diagonal hooks have lengths $2(\lambda_i-i)+1$ for $\lambda_i\ge i$.
The inverse reconstructs the diagonal rows and reflects their overhang.

For Rogers–Ramanujan identity $i\in\{1,2\}$, the first tree admits parts
at least $i$ with successive gaps at least two. The second admits parts
congruent to $\pm i$ modulo five. Counting leaves of preceding subtrees gives
a partition's decreasing lexicographic index. The inverse operation selects
the leaf at that index in the other tree. This finite matching depends on
the verified tree sizes and makes no claim of an all-degree bijective proof.

[products.jsonl](data/products.jsonl) compares unrestricted odd and distinct
part products through 150. It also compares each residue product through 120
with the gap series obtained by removing the minimal staircase from $k$ rows,

$$
\sum_{k\ge0}\frac{q^{k(k+i-1)}}{\prod_{j=1}^k(1-q^j)}.
$$

## Rank, crank and the obstruction modulo 11

Dyson rank is the largest part minus the number of parts. For $w>0$ ones,
the Andrews–Garvan crank is the number of parts strictly larger than $w$,
minus $w$. With no ones it is the largest part. This uses the
[partition definition](https://arxiv.org/pdf/0903.1297#page=2), including
crank $-1$ for $(1)$. [statistics.jsonl](data/statistics.jsonl) lists every
`[partition, rank, crank]` through 28. Row and column calculations must agree
on each object.

[Independent coefficient counts](certs/ranks.py) extend both distributions
through 200. Removing the first row and column leaves a diagram in an
$a\times b$ rectangle, with rank $b-a$ and removed size $a+b+1$.
For crank, mark the largest part in the absence of ones. Otherwise fix $w$
ones and $t$ parts larger than $w$. Removing $w+1$ from each large part
leaves a partition with at most $t$ rows. The other parts lie in $[2,w]$.
The crank is $t-w$.

| Progression | Checks through 200 | Checks through 600 | Equal bins through 200 |
| --- | ---: | ---: | --- |
| $5k+4$ modulo 5 | 40 | 120 | rank and crank |
| $7k+5$ modulo 7 | 28 | 86 | rank and crank |
| $11k+6$ modulo 11 | 18 | 55 | crank only |

All 261 divisions in [ramanujan.jsonl](data/ramanujan.jsonl) have zero
remainder. Two rows of [histograms.jsonl](data/histograms.jsonl) show why
rank alone fails. Entries run from residue 0 to residue 10.

| $n$ | $p(n)$ | Rank | Crank |
| ---: | ---: | --- | --- |
| 6 | 11 | `1 2 1 1 0 1 1 0 1 1 2` | `1 1 1 1 1 1 1 1 1 1 1` |
| 17 | 297 | `29 29 28 26 26 25 25 26 26 28 29` | `27 27 27 27 27 27 27 27 27 27 27` |

For each $r=0,\ldots,12$, [mod13.jsonl](data/mod13.jsonl) exhibits
nonzero residues of $p(13k+r)$ at both $k=0$ and $k=1$. Either set alone
rules out a uniform zero congruence in every residue class modulo 13.

## Binary64 precision

$p(300)=9253082936723602$ first exceeds $2^{53}$ and is still exactly
representable. The first rounding error occurs at $p(301)=9930972392403501$,
which rounds down by one. Conversion of $p(406)=9725512513742021729$
rounds up by 927. This is a loss of integer precision. The first count
outside the unsigned 64-bit range is $p(417)$.

[binary64.jsonl](data/binary64.jsonl) records the exact integer, rounded
integer, signed error and residues in the order 5, 7, 11. An integer
round-to-nearest, ties-to-even calculation checks every conversion.
The first false negatives below all have exact residue zero.

| Modulus | First $n$ | Exact $p(n)$ | Rounded integer | Rounded residue | Next example after 406 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 304 | 12269218019229465 | 12269218019229464 | 4 | 409 |
| 7 | 306 | 14118662665280005 | 14118662665280004 | 6 | 411 |
| 11 | 314 | 24650106150830490 | 24650106150830488 | 9 | 413 |

## Native verification and timing

[Runtime dispatch](native/main.c) always runs scalar code. On x86 it checks
CPUID features, OS vector state and population count support before running
the AVX2 and AVX-512F functions. A skipped backend is reported explicitly.

- [Series](native/series.c) builds a reference by multiplying geometric
  factors, then predicts successive batches by pentagonal convolution.
  Each backend checks 401 exact `uint64_t` coefficients through 400 and
  601 residues for each modulus through 600. Exact pentagonal pairs decrease
  weakly in magnitude, so partial sums stay between zero and $2p(400)<2^{64}$.
  A bias of $20m$ keeps modular sums in $[0,420]$. Multiplication by
  $\lceil 2^{16}/m\rceil$ and a right shift give the exact quotient there.
- [Ferrers](native/ferrers.c) packs 18,460 diagrams into 1,170 blocks of
  16 lanes. It compares every `int32_t` column, rank, crank and histogram
  with a cell-by-cell reference, then checks double conjugation and rank
  negation. Unused lanes contribute no votes. Python compares all 2,204
  coefficients and 667 pairs of histogram bins per backend.
- Fault injection must reject 66 Python mutations and 17 per native backend.
  Tests include swapped statistics with unchanged histograms, forged JSON
  with updated checksums, truncated reports, bit flips, a partition
  substitution and forced violations of all three congruences.
- `make bench` reports median microseconds per pass and speedup relative
  to scalar. Each of seven samples runs 384 complete series passes or
  24 complete packed passes. Timings include congruence tests or histogram
  updates. Input generation and reference comparisons run outside the timer.
  Automatic vectorization is disabled for the optimized build.

[Apache License 2.0](LICENSE)
