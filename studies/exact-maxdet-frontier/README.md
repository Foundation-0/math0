# Exact determinant bounds for sign matrices

Let $\Delta(n)=\max_{X\in\{\pm1\}^{n\times n}}|\det X|/2^{n-1}$.
All determinants in the following table use these units. The classical
column rounds down to an integer after scaling. The local upper column
applies to **all sign matrices**, including matrices outside the block
and perturbation lists.

| Order | Classical ceiling | Local upper | Constructed | Comparison |
|---:|---:|---:|---:|---|
| 15 | 26,284 | **25,515** | 25,515 | Exact here and in the literature |
| 19 | 3,499,393 | **3,411,968** | 3,411,968 | Exact here and in the literature |
| 22 | 205,078,125 | 198,828,124 | 195,312,500 | Published optimum 195,312,500 |
| 23 | 711,034,613 | **698,900,000** | 662,671,875 | Matches the reference witness, gap remains |
| 27 | 204,790,288,427 | **202,300,000,000** | 198,087,192,576 | Matches the reference witness, gap remains |
| 34 | 9,288,674,231,451,648 | **9,165,528,929,140,735** | 9,007,199,254,740,992 | Matches the reference witness, gap remains |

The odd calculation also gives $\Delta(11)\le320$. The even calculation
gives $\Delta(58)\le7005412531054474726467730480824319$.
The separate one-Gram relaxation has **exact maxima 199,218,750 at 22
and 9,222,703,533,785,088 at 34**. Its domain imposes positive definiteness,
integrality, diagonal, the parity split, rational congruence to the identity
and determinant divisibility. Its maximizers fail a second-Gram test.
For 22 the published classification goes further than this calculation.

**Scope and priority.** All findings are graded **N0**. The calculations
give locally reproducible finite proofs and explicit witnesses. The
priority of the numerical upper bounds and the particular exclusions
has not been established. No N1 or N2 claim is made. The sign search is
sampled, with exact certification of every recorded matrix. It improved
none of the six reference values. At 19 and 23 the search targets Gram
patterns taken from published signs. It reconstructs the signs without
reading the control matrices.

## Proof map

1. [Rational forms and binary moments](FORMS.md) derives the two parity
   classes from Hamming distance and follows the four residues through
   the determinant and the local quadratic forms. Global congruence to
   $nJ$ modulo four needs a single weight class.
2. [Odd orders](ODD.md) uses a strict determinant gain under duplication.
   An exhaustive search over one-column borders and inverse moves covers
   the high range. Both implementations recover the same 12,703 distinct
   nonblock Gram determinants. Nonsquare intermediate matrices are kept.
3. [Even orders](BOUNDS.md) bounds large entries, negative triangles
   and nonzero cross entries. All remaining cases above the cut are
   enumerated. The two Grams of a sign matrix exclude five rational
   survivors by eigenvector and support constraints.
4. [Four examples at 23](OBSTRUCTION.md) proves exclusions even after
   every local rational test passes. The full row calculation also
   excludes the remaining rational case at 700,312,500.
5. [Constructions and search](SEARCH.md) gives the factorizations,
   algorithms, deterministic budgets and exact local optimality checks.
   No pair of whole rows or whole columns improves any saved winner.
6. [Reader tests](TESTS.md) describes the mutation corpus and positive
   controls. The proofs are mathematical arguments with finite
   computations. There is no formal proof assistant dependency.

## Reproduction

Use a 64-bit Linux system with Python 3.10 or newer, GCC with 128-bit
integers, GMP headers and library, and standard shell utilities. The sign
search itself needs no external library. All commands run from this
directory without network access. The full runs can take several minutes.

~~~sh
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python -I -B archive.py
python -I -B guards.py
python -I -B replay.py --regenerate --deep
~~~

The default replay, with both optional flags omitted, still rebuilds the
C executables, regenerates the default search, independently enumerates
the high range in C, checks the full Gram file in both languages, and
tests the extra square graphs emitted by the C traversal. It compares
the verification transcripts across three isolated interpreter modes
and uses address and undefined-behavior sanitizers in the middle pass.
The final two flags also regenerate the Python catalogue and the deep
archive. Timings and process memory are outside the deterministic
transcript. Temporary build products go outside the working tree.

For the controls or a single reader use the following commands.

~~~sh
gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror search.c -o /tmp/sign-search
gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror check.c -lgmp -o /tmp/sign-check
/tmp/sign-search | cmp - hunt.txt
/tmp/sign-check gram data/gram.txt
python -I -B check.py sign hunt.txt
~~~

## Certificate guide

The Gram catalogue contains 24,423 distinct **encodings**. Different
encodings can be isomorphic. The H column counts square, divisible
determinants rejected by at least one Hilbert invariant. P means only
that the arithmetic tests passed. The other 24,018 determinants are
nonsquares. None fail solely on divisibility, as predicted in the proof.

| Order | Records | H | P |
|---:|---:|---:|---:|
| 11 | 331 | 5 | 29 |
| 15 | 621 | 4 | 9 |
| 19 | 3,259 | 16 | 32 |
| 22 | 491 | 11 | 5 |
| 23 | 6,831 | 64 | 20 |
| 27 | 11,995 | 145 | 31 |
| 34 | 394 | 10 | 5 |
| 58 | 501 | 18 | 1 |
| Total | 24,423 | 273 | 132 |

* `data/gram.txt` has seven single-space separated fields. They are
  order, nonincreasing cell sizes, symmetric edits, **unscaled** Gram
  determinant, primes dividing twice that determinant, places with
  invariant $-1$, and status N, D, H or P in first-failure order.
  Lists use commas. A dash denotes an empty list. Each edit is
  `i:j:value` with zero-based indices $i<j$ in increasing pair order.
  The baseline has entries $3,-1$ inside and between odd cells, and
  $2,0$ in the even split. Each edit replaces both entries. Checkers
  require positivity, canonical decimals, ASCII and a final LF.
* `data/report.txt` counts a repeated encoding under its first
  generating family. All partitions of the odd orders and all nonempty
  unordered two-way splits at the even orders are included. Around every
  optimal odd partition, the additional perturbation list covers any one
  pair changed to any other congruent value of magnitude below $n$, and
  every two distinct pairs each shifted by $\pm4$, modulo permutations
  within and among equal cells. These changes have rank at most two and
  four respectively. Twelve nonpositive representatives are discarded.
  The even rectangle examples negate all edges between two disjoint
  subcells in a balanced half. The proof ranges in the two reductions
  are exhaustive independently of these supplementary examples.
* `data/borders.txt`, `data/squares.txt` and `data/high.txt` give
  the unscaled border summaries, square-border inventory by deletion
  partition with multiplicities, and distinct high nonblock determinants.
* `hunt.txt` and `controls.txt` use order, scaled absolute determinant
  and row-major signs. `data/samples.txt` stores every scored matrix in
  both archives, retaining duplicates, with budget, order, scaled value,
  prime powers and a hexadecimal bit string. Pad on the left to $n^2$
  bits, with one for plus. `archive.py` verifies every factorization
  and matches the recovered byte streams to their SHA-256 digests.
  The sign readers check each generated stream independently.
* `SHA256SUMS` covers every tracked file other than itself.
  The individual readers certify arithmetic per record. Whole-catalogue
  claims require the coverage arguments, regeneration and comparisons.

## Benchmarks and prior work

* The [survey by Browne, Egan, Hegarty and Ó Catháin](https://arxiv.org/abs/2104.06756)
  presents the Hadamard, Barba, Ehlich–Wojtas and Ehlich bounds, and
  reviews the small-order exceptions. [Chadjipantelis, Kounias and
  Moyssiadis](https://doi.org/10.1016/0378-3758(87)90066-8) used a
  determinant-square Gram search at **21**. The result for **22** is
  due to [Chasiotis, Kounias and Farmakis](https://doi.org/10.1016/j.disc.2017.09.005),
  with a [corrigendum](https://doi.org/10.1016/j.disc.2018.12.003).
  The survey records $40\cdot20^{10}$ against the ceiling $42\cdot20^{10}$.
* [Orrick](https://arxiv.org/abs/math/0401179) established order 15.
  [Brent, Orrick, Osborn and Zimmermann](https://arxiv.org/abs/1112.4160)
  established order 19. Their three distinct strictly larger square
  levels in §5.1 agree after rescaling with the present enumeration.
  Their §4.3 and [Tamura](https://doi.org/10.1002/jcd.20103) give
  prior uses of quadratic-form tests in design theory.
* [Orrick, Solomon, Dowdeswell and Smith](https://arxiv.org/abs/math/0304410)
  give the 22 and 23 controls and earlier, smaller values at 27 and 34.
  At 27 the comparison is with [Tamura's higher Gram recorded by Brent](https://maths-people.anu.edu.au/~brent/maxdet/order27/).
  At 34 the archived value is $2^{53}$ in scaled units. See also
  [Orrick on the bordered constructions](https://willorrick.wordpress.com/2012/10/07/the-hadamard-maximal-determinant-problem-website-up-to-date/).
  [Brent and Osborn](https://arxiv.org/abs/1208.1805) provide general
  lower bounds. Their estimates are distinct from exact optimality.
* An [order-23 research map](https://www.proofatlas.ai/collaboration/hadamard-maximal-determinant-order-23/)
  quotes an upper endpoint of 699,323,635 with unresolved audit status.
  It discusses reverse mergers. That endpoint is not a premise here.
  The present cutoff is 423,635 smaller. This comparison alone cannot
  settle priority or the best available global bound.
* `controls.txt` contains the first matrix at each selected order
  from Alexey Ukhalov, [Matrices having the largest known determinant
  in machine-readable form](https://doi.org/10.17632/hzf94h43c5.1),
  version 1 (2019), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
  The underlying data came from the Orrick–Solomon archive.
  The six arrays were extracted from the text version and repacked as
  row-major signs with their scaled determinants. Each value is checked
  directly. The archived uncertainty flags are historical.
