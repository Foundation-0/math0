# Stepanov certificates

Over $\mathbb F_{49}$, a polynomial with 16 terms certifies that
$Y^2=X^7+X$ has at most **92 rational points** on its smooth projective
model. Its norm has degree 546. Every affine point costs six zeros, so
the bound is $1+546/6=92$. The exhaustive count is 92. On the nonsquare
twist the same calculation, combined with the two-fibre identity, gives
a lower bound of eight. All eight points occur.

[Inspect both witnesses](certificates/jets-49-g3-m6.json) ·
[Read the proof](THEORY.md) · [Compare every curve](AUDIT.md)

This repository constructs exact finite-field certificates for curve
counts, character sums, Kakeya sets and progression-free sets.
A standard-library Python implementation performs the search. An
independent C11 program reads one JSON file at a time and checks it
without running Python, consulting a database or linking an algebra package.

## Reproduce the experiment

Use Linux, Python 3.10 or later, Make and GCC with `__int128` and the
address and undefined-behaviour sanitizers. All computations run on CPU.
From the repository root run

```sh
make check
```

This checks the manifest, builds both C profiles, regenerates all 52
certificates and the ledger in memory, verifies them, runs 264 distinct
negative cases per verifier and compares three isolated Python runs
byte for byte. The [verification notes](VERIFICATION.md) describe the
format, independent checks and resource limits.

For a single curve, build the release checker and pass it the file.

```sh
make
./build/check certificates/jets-49-g3-m6.json
python3 -I -B run.py verify certificates/jets-49-g3-m6.json
```

`make verify` checks the supplied records in both languages.
`make replay` reconstructs them without writing.
`python3 -I -B run.py generate --out build/examples` writes a fresh set.
`make generate` rewrites the tracked benchmark and its ledger.

## What the witnesses show

**Curves.** The constructor finds a dependence among symbolic jet
identities before enumeration. Distinct pole orders prove that the
resulting auxiliary is nonzero in the curve's function field.
Both verifiers check all local coefficients and the norm, including
ramified points and multiple points above a single abscissa.

The 41 curve records contain 64 quadratic and 30 Artin–Schreier witnesses,
including shifts and twists. For $Y^2=X^{2g+1}+X$ the following are
projective upper bounds in genus order.

| Field and construction | $g=1$ | $g=2$ | $g=3$ |
|---|---:|---:|---:|
| $q=49$, full jets, $m=6$ | 64 | 78 | 92 |
| $q=49$, full jets, $m=7$ | 65 | 79 | 93 |
| $q=49$, square-field restriction, $m=7$ | 67 | 83 | 99 |
| $q=49$, exact counts and Weil endpoints | 64 | 78 | 92 |
| $q=101$, full jets, $m=10$ | 123 | 143 | 163 |
| $q=101$, integer Weil endpoints | 122 | 142 | 162 |
| $q=101$, exact counts | 100 | 102 | 100 |

The [dimension argument](THEORY.md) gives square-root order for fixed
cover parameters. The finite witnesses sometimes attain the sharp
constant. The ledger retains the misses and reports both signed gaps.
The general sharp Hasse–Weil theorem is a comparison, never a premise
of the computed upper or lower bounds.

**Character sums.** The trace shifts jointly bound the standard additive
character. For $X+1/X$ on $\mathbb F_{32}^\times$, the squared magnitude
and its certified upper bound are both 121. Over $\mathbb F_{25}$
the corresponding values are $(107+39\sqrt5)/2$ and
$(252+100\sqrt5)/2$. All comparisons use integers. Some lower bounds
in characteristic five give only the points over the poles.

**[Kakeya and incidence](KAKEYA.md).** Nine records compare the
total-degree method with a monomial space adapted to projective charts.
The chart bounds at $m=1,2,4$ are $21,34,35$ in $\mathbb F_3^5$,
$70,112,114$ in $\mathbb F_5^4$ and $210,374,387$ in $\mathbb F_7^4$.
Each record includes an interpolant on a set one point below the cutoff,
a missing direction, a full parallel-line histogram and a separate
Kakeya construction. The universal lower bound follows from the
dimension count and the grid proof. The finite total-degree bounds
alone need not increase with $m$.

**[Slice rank](SLICE_RANK.md).** Two explicit decompositions of the
progression indicator restrict to diagonal tensors of exact ranks
9 and 5. Compressed tensor powers give dimension-12 upper bounds of
116,532 and 35,483,775 respectively. The coefficients and ranks use
only integer arithmetic modulo the characteristic.

## Scope

This is a bounded reference implementation for inspectable proofs.
Curve fields have $q\le257$. Quadratic covers have odd degree 3, 5 or 7.
Artin–Schreier covers use characteristic 2, 3 or 5. The executable
profiles, proofs and [benchmark grid](stepanov/bench.py) specify the
remaining limits. The exhaustive oracle limits practical use to small fields.
The project makes no historical priority claim.

[MIT licence](LICENSE)
