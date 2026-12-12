# Reading and checking the certificates

[The catalog](certs/catalog.txt) is plain ASCII. Each line contains one
uppercase type letter, one space, then unsigned decimal integers separated
by single spaces, followed by LF. Zero is written `0`. Other numbers start
with a nonzero digit. The limits are 15 digits per integer, 640 integers per
record and 8192 bytes per line including LF. The full file contains the 34
records in the order below. Both checkers constrain keys, counts and order
independently before using dimensions. The manifest also pins the specific
choice of representatives.

## C records

The 11 classical records follow the order in the [classical table](README.md#classical-results).

```text
C q n k d self_dual G H A B
```

- `G` has k rows and `H` has n−k rows, each with n entries in [0,q−1],
  written row by row.
- `A` and `B` have n+1 entries each, in increasing weight order including
  the zero word. Entry i multiplies x^(n−i) y^i.
- `self_dual` is a bit. Verification requires both full ranks, pairwise
  orthogonality between the two bases and exact minimum nonzero weight d.
  Python uses modular elimination and message products. C uses a base-q
  counter with row additions, checking that only one message maps to zero.

For construction, Hamming checks use the nonzero binary columns in numeric
order. The two cyclic Golay generators have ascending coefficients
`2 0 1 2 1 1` over the ternary field and `1 1 0 0 0 1 1 1 0 1 0 1` over the
binary field. Each cyclic generator matrix consists of successive shifts.
Extensions append the negative row sum. Reed–Solomon rows evaluate powers
0 through k−1 on 0 through n−1. RM(1,4) evaluates the constant and the four
binary coordinate functions.

## L and R records

The first 11 L records follow the C keys. The last five use binary (n,k,d)
equal to (8,5,4), (15,8,5), (9,5,4), (10,6,4) and (16,6,7), in that order.

```text
L q n k d singleton hn hd pn pd g cap ln ld strict P D
R q n k d g next_g residual_L_fields
```

Each pair `hn hd`, `pn pd`, `ln ld` is a reduced numerator and positive
denominator for Hamming, Plotkin and the LP optimum, respectively.
`0 1` marks Plotkin outside the positive-denominator regime. The integer
`g` is the Griesmer length at k. The integer `cap` is the largest dimension
allowed by Griesmer for the given n and d. The bit `strict` means the LP
optimum is below each of Singleton, Hamming and q^cap.

`P` and `D` are nonnegative integer vectors of length n+1 with positive first
entry, greatest common divisor 1 and coordinates at most 10^9. Divide each
vector by its own first entry. This gives the primal distance distribution
and the dual coefficients in the Krawtchouk basis, each normalized at index
zero. For example the first L record ends in

```text
1 0 0 7 7 0 0 1   3 3 1 0 0 0 0 3
```

The extra space marks the vector boundary here only. The dual coefficients
are 1, 1, 1/3, 0, 0, 0, 0, 1. The generator uses exact simplex pivots with
Bland's rule. The verifiers check both feasible points and the common objective
directly, with no dependence on the solver's pivot sequence.

The single R record concerns binary (15,8,5). It includes the two Griesmer
lengths for distances d and d+1, then a complete L record without the letter
for the forced residual (10,7,3). The dimension and length reductions, the
rounded residual distance, the residual LP and the strict contradiction are
all checked. See [the proof](WHY_ANALYSIS.md#when-equality-hides-a-linear-obstruction).

## Q and S records

Five Q records follow the [quantum table](README.md#quantum-results). The
last line is the S record for the impossible parameters (4,1,3).

```text
Q n k d css low ball logical generators A B
S n k d redundancy required
```

Site j uses bit j for X and n+j for Z, starting at bit zero. Y sets both.
`generators` contains n−k masks. The bit `css` describes whether each supplied
row is pure X or pure Z. The logical mask must commute, lie outside the row
space and have weight d. The five-qubit rows are cyclic shifts of XZZXI.
The seven- and fifteen-qubit codes use the binary Hamming check rows on both
axes. The 23-qubit code uses binary Golay check rows on both axes. The Shor
construction uses adjacent ZZ checks within triples and X checks on pairs of
adjacent triples.

`A` and `B` each have n+1 entries and count the stabilizer and its symplectic
annihilator. `low` sums A at weights 1 through d−1. `ball` includes all Pauli
labels through the correction radius. The S record checks n−k and 2(d−1)
and requires a strict violation.

## Arithmetic independence

Python expands a signed binomial sum. C computes a Krawtchouk column using
the logarithmic derivative of the generating polynomial, with exact division
checked at every step. With K₀=1 and K₁=(q−1)n−qx the recurrence is

```text
(i+1) K_(i+1) = ((q−1)(n−i)+i−qx) K_i − (q−1)(n−i+1) K_(i−1).
```

At the allowed keys, the absolute coefficient is bounded by the number of
weight-i vectors and hence by q^n. This is at most 2^24 for a classical LP and
2^46 for a quantum transform with q=4. LP inner products have at most 25 terms
and their largest factors are bounded by 10^9 and 2^24. Products needed for
comparison with a supplied 15-digit integer stay below 2^127. Quantum counts
are bounded by their group orders, at most 2^24, before multiplication. Only
checked dimensions are used in shifts. Narrow accumulators hold small field
products, bounded counts and elementary cardinalities.

## Testing the verifiers themselves

The input suite deletes every token in turn, collapsing identical results
when adjacent fields are equal. It also changes validly encoded data, including
mass-preserving histogram alterations, false ranks, noncommutation, wrong
normalizations and incorrect bounds. Positive controls include alternative
bases. Empty input, reordered catalogs, duplicates and trailing bytes exercise
the full-file boundary.

The separate source mutation suite recompiles temporary Python modules and
builds two instrumented C executables. A selector activates exactly one changed
expression at one index per trial. The following are distinct program changes.

| Operation | Indices | Count |
|---|---|---:|
| Skip a claimed primal coefficient check | weights 0–24 | 25 |
| Skip a claimed dual coefficient check | weights 0–24 | 25 |
| Omit a dot-product coordinate | sites 0–23 | 24 |
| Negate the transform contribution at input weight zero | outputs 0–24 | 25 |
| Negate the contribution at input weight n | outputs 0–24 | 25 |
| Drop one X–Z pairing coordinate | sites 0–22 | 23 |
| Delete a dual polynomial term | degrees active in at least one L record | 21 |

With the selectors disabled, 58 distinct control records must give their
expected verdicts. For a skipped comparison the mutant must accept the false
coefficient. For an arithmetic fault it must reject a valid witness. A crash,
unexpected diagnostic or missing verdict fails the suite. The score is for
these 168 first-order mutations only. It gives no guarantee against arbitrary
changes or simultaneous faults.
