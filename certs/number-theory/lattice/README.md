# lattice-certs

Exact, offline certificates for four Euclidean lattices and two sharp kissing
numbers. The minimal shells give configurations of **240** points in dimension
8 and **196,560** points in dimension 24. Positive Gegenbauer expansions with
the right signs give the matching upper bounds for **all** spherical codes
with minimum angle $60^\circ$.

Two implementations check the same [442-byte witness](certificates/witness.txt).
Python uses integers and rational numbers. C11 uses integer arithmetic with
`__int128` and has no dependency on Python. The [full report](certificates/report.json)
gives the bases, Gram and dual Gram matrices, contact counts, design strengths,
series and polynomial coefficients.

## Run

From the repository root, use Python 3.10 or newer and a C11 compiler with
signed 128-bit integer support. The quick checks require only the standard
libraries.

```sh
python3 -I -B verify.py
python3 -I -B verify.py --details
mkdir -p build
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/lattice_cert.c -o build/lattice_cert
build/lattice_cert certificates/witness.txt
python3 -I -B verify.py --generate | build/lattice_cert -
```

Both verifiers accept a witness path or `-` for standard input. On success
they emit the same compact JSON by default. An invalid witness yields a
nonzero exit and a diagnostic on standard error. The generator writes a new
witness to standard output.

For the full Linux test suite, install Make and the address and undefined
behavior sanitizer runtimes for the compiler. No package installation or
network access is needed by the scripts.

```sh
sha256sum -c SHA256SUMS
make check
```

Run `python3 -I -B -W error tools/replay.py --bench` after building both
binaries to add median wall times and peak child RSS to the replay.

## What the certificates establish

Let $r$ be the squared minimum and $G$ the Gram matrix in rank $n$. The last
column is $\gamma(L)^n=r^n/\det G$. This ratio records a packing invariant
without extracting irrational roots.

| Lattice | $\det G$ | $r$ | Even | Contacts | $\gamma(L)^n$ |
|---|---:|---:|:---:|---:|---:|
| $A_2$ at unit minimum | $3/4$ | 1 | no | 6 | $4/3$ |
| $A_2$ at root scale | 3 | 2 | yes | 6 | $4/3$ |
| $D_4$ | 4 | 2 | yes | 24 | 4 |
| $E_8$ | 1 | 2 | yes | 240 | 256 |
| $\Lambda_{24}$ | 1 | 4 | yes | 196,560 | $4^{24}$ |

The two $A_2$ rows make the scaling explicit. A unit vector already has odd
squared length. Scaling the basis by $\sqrt{2}$ restores evenness.

The extended binary Golay code has 4,096 words with weight distribution
$1+759x^8+2576x^{12}+759x^{16}+x^{24}$. A parity and sum constraint in
the Leech construction excludes all roots. Exactly 1,104 signed pairs,
97,152 signed octads and 98,304 odd vectors remain at the minimum.

Each entry of the following table counts partners **per fixed point**,
including itself. Multiply by the shell size for ordered pair counts. For
unordered distinct pairs, omit the diagonal and halve the remaining totals.

| Unit inner product | $-1$ | $-1/2$ | $-1/4$ | $0$ | $1/4$ | $1/2$ | $1$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $A_2$ | 1 | 2 | 0 | 0 | 0 | 2 | 1 |
| $D_4$ | 1 | 8 | 0 | 6 | 0 | 8 | 1 |
| $E_8$ | 1 | 56 | 0 | 126 | 0 | 56 | 1 |
| $\Lambda_{24}$ | 1 | 4,600 | 47,104 | 93,150 | 47,104 | 4,600 | 1 |

The arrays in the CLI are indexed by $m$ for the power $q^{2m}$. Direct
lattice counts agree with the modular expressions through squared norm 10.

| Series | $1$ | $q^2$ | $q^4$ | $q^6$ | $q^8$ | $q^{10}$ |
|---|---:|---:|---:|---:|---:|---:|
| $\Theta_{E_8}=E_4$ | 1 | 240 | 2,160 | 6,720 | 17,520 | 30,240 |
| $\Delta$ | 0 | 1 | −24 | 252 | −1,472 | 4,830 |
| $\Theta_{\Lambda_{24}}=E_4^3-720\Delta$ | 1 | 0 | 196,560 | 16,773,120 | 398,034,000 | 4,629,381,120 |

[Why the bounds are sharp](WHY_ANALYSIS.md) derives the contact and design
certificates, gives the exact polynomials and states the analytic inputs.
[The dimension-four proof](FOUR.md) places the infimum of the classical
one-variable LP over polynomials of all degrees strictly between
25.55842909756 and 25.55842909758. Rounding gives 25. The value $\tau_4=24$ uses Musin's separate
theorem. This project certifies lattice invariants and kissing bounds.
Global optimality of packing density is outside its proof scope.

## Evidence and adversarial tests

The witness has ten ASCII lines. Each uses one space between integers and
ends in LF. The first three lines contain 12 extended generator masks, the 24
integer coordinates of any Leech contact and the five determinant fields
($A_2$ unit numerator and denominator, then $D_4,E_8,\Lambda_{24}$).
Lines 4–8 contain six coefficients each for $E_4,E_6,\Delta$ and the two
theta series. Lines 9–10 contain numerator-denominator pairs in ascending
Gegenbauer degree. Signs, leading zeros, denominators and field counts are
checked. The grammar permits at most ten digits per integer. Polynomial
fields have magnitude at most $10^7$ and the common denominator at most $10^8$.

The replay regenerates the witness in three fresh trees, runs `-I -B`,
`-I -O -B` and `-I -B -W error`, and compares the complete reports and
summaries byte for byte. Both C builds check the same evidence. The following
suites also compare outcomes across implementations.

* [122 computational mutations](tests/source_mutants.py) perturb temporary
  copies of the algorithms on valid input. They double each basis row in
  turn, change series coefficients and Gegenbauer leading terms by one in
  either direction, and flip each Golay generator parity during enumeration.
  Every fault must activate once and fail at its designated check.
  Two extra controls remove the determinant and reduced-fraction guards
  one at a time. The corresponding bad witness must then pass, confirming
  that the refusal tests detect those omissions.
* [216 numerical mutations and 115 malformed inputs](tests/witness_mutants.py)
  exercise the production verifiers. The tests include positive values at
  contact angles, candidate Leech roots, altered determinants and every
  single-field deletion, deduplicated by payload. Another valid Leech contact
  must pass. Crashes and sanitizer diagnostics fail the suite.
* Additional tests compare the sphere search with exhaustive enumeration on
  small positive forms, change bases, check spherical means and challenge the
  four-dimensional witnesses.

The [MIT license](LICENSE) covers the code and documentation.
