# Certificate convention and verification

## Diagram interface

A signed PD row is `[s,a,b,c,d]`. The four ports are counterclockwise
beginning at the incoming underpass. The under strand runs from $a$ to
$c$. The over strand runs from $b$ to $d$ for $s=1$ and from $d$ to $b$
for $s=-1$. The labels $1,\ldots,2n$ each occur once incoming and once
outgoing. A four-entry row omits $s$. The CLI propagates directions
from the underpasses and rejects an ambiguous orientation. Supply a
sign on an all-over component to resolve it. The `--loose` option counts
crossing-free circles. For the unknot use `pd '[]' --loose 1`.

A braid word is a list of nonzero signed indices smaller in magnitude
than the width. Positive $i$ crosses rail $i$ over rail $i+1$. Read top
to bottom, number the two outgoing edges of each crossing from left
to right, and close each rail to itself. One program keeps a list of
the last edges. The other finds the next crossing on each rail. Both
check the permutation cycle count.

The small table uses half the even visit numbers in order of odd
visits. `A` stands for ten. Odd visits begin as underpasses. The string
of signs chooses crossing rotations. A set bit switches the crossing,
including its sign. The checker tests the actual partner indices.
For the knot names the handedness is exactly that of the supplied
diagram. No identifier is recovered by comparing a computed invariant
to a lookup table.

## Text grammar

Each row is ASCII with single spaces between tokens and a final LF.
Decimal integers have no plus sign, redundant zeros or negative zero.
A sparse polynomial starts with its term count then exponent and
coefficient pairs in strictly increasing exponent order. A square
matrix uses row-major order. The following fields occur in order.

| Tag | Payload |
|---|---|
| K | Name, number $n$ of crossings, loose circles, braid width, then $n$ generators if width is positive |
| PD | $n$ signed five-entry crossings |
| G | Number of components, then length and signed visits of each component in order of smallest incoming edge. Positive means over. Loose circles come last |
| E | Projection blocks with crossings, sum of their face counts, alternating flag, reduced flag, writhe |
| LK | Pairwise linking numbers in lexicographic component order |
| D | Coefficients of $A^{-2}, A^2$ in the extra-circle value |
| BR | Bracket in $A$ |
| J | Jones in $q=t^{1/2}=A^{-2}$ |
| T | Span in $t$, Jones asymmetry flag, reversed mirror shift or $-1$, absolute determinant |
| P | Full coloring dimensions for $2,3,5,7,11,13,17,19,23,29,31,37$ |
| S | Size and diagonal of the full Smith form, including zeros |
| U, V | Left and right unimodular factors of that size |
| F | Knot surface rank and Seifert matrix |
| A, C, SIG | Alexander in $t$, Conway in $z$, signature |
| X | Fixed six-cycle count on the four selected diagrams, zero elsewhere |
| H | Length then integers of a locked-unknot proof, length zero otherwise |
| END | End of record |

The four surface fields are present only on knots. A mirror shift $k$
means reverse the visit word, rotate $k$ positions left and compare.
The crossing correspondence must preserve opposite visits, switch
over and under, and negate every crossing sign. These data give an
isomorphism of oriented planar rotation systems after reversing the
knot direction and mirroring. A missing witness says nothing about
other possible isotopies.

In the Fox matrix, identify the two overpass labels at every crossing.
Order the classes by smallest edge, then adjoin the loose components.
Each row has two underpass contributions of one and an overpass
contribution of minus two, adding entries that coincide. Append zero
rows for free arcs as necessary. The two verifiers independently check
nonnegative ordered invariant factors, divisibility, $UMV=S$, and
both unit determinants. Scaling a row corresponding to a zero in $S$
can preserve the product while corrupting unimodularity. This is one
of the negative controls.

## Bounds and trust

The CLI accepts up to 16 crossings, 16 braid rails and 16 loose circles.
The C record limit is 65,535 characters before LF. Polynomial exponent
bounds are 128 in absolute value for bracket and Jones, 20 for Alexander
and Conway. Coefficients, determinants and diagonal entries have absolute
bound $10^9$, surface entries 32 and change-of-basis entries $10^6$.
Custom calculations near the limits may exceed these certificate
bounds. The verifier then rejects the record. The main Python reader
is restricted to the specified catalog and files under one million
bytes. The C single-record mode accepts the additional name `custom`
and checks a diagram without the cross-record conclusions.

For the bracket there are at most $2^{16}$ states, each with at most
48 circles, including loose components. The sum of absolute contributions
is bounded by $2^{63}$, and exponents during expansion by 110. Signed
128-bit arithmetic also accommodates the binomial recurrence and
the two matrix products. Bareiss elimination for unimodularity uses
checked products and subtraction and rejects numerators above $2^{125}$
in magnitude before exact division. The [surface proof](SEIFERT.md)
bounds the independent modular interpolation. The C verifier consumes
the text directly and has no dependency on the Python implementation.

## Reproduction and negative controls

* `make verify` runs the three primary checks, compares the results table
  and checks the 66 supplemental paths in both C builds.
* `make replay` creates three new directories containing only the package
  and entry point, each with its own home directory. The modes are
  `-I -B`, `-I -O -B` and `-I -B -W error`. Each must regenerate all
  43,360 bytes without reading the committed records, then pass both
  verifiers with identical summaries.
* `make mutate` patches temporary copies of 30 paired arithmetic
  expressions. Each has four alternatives, increment, decrement,
  negation and doubling. A selector activates exactly one source
  change per trial. Unmodified controls must pass. Separately, 327
  distinct damaged records exercise changed crossing signs, malformed
  orientations, writhe, loop coefficients, Laurent terms, Smith factors,
  signatures, spans, chirality flags, color counts and proof steps.
  Every variant must trigger a deliberate rejection in Python, optimized
  C and sanitized C. A crash, timeout or sanitizer diagnostic fails the
  test. The score describes these particular mutants only.
* `make check` combines those targets with the other regressions, an
  oriented skein test in 64 braid contexts, the 293 main path stages,
  a height-one search, both eight-crossing searches, the nine- and
  ten-crossing census and the manifest check.
* `make census` includes the slower eleven-crossing enumeration. A path
  checker validates the proofs given to it. Equality with the exhaustively
  enumerated set is a separate test. The C checker also rejects repeated
  starts up to the diagram symmetries in [the census](HARD.md).

The manifest covers every versioned file except itself. Run
`sha256sum -c SHA256SUMS` from the repository root.
