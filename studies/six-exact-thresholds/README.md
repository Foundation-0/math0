# Seven charges, five wells and six exact threshold questions

I wanted to know how much of the geometry of a potential you could change by moving the charges alone. With six equal charges you can get four strictly stable equilibria in the plane. With seven you can get five. What changed between the two constructions is quite small. A reflection fixes one of the five equilibria and exchanges the other four in pairs.

There is a related counting question in the disk calculation below. How much do we lose by replacing individual points by a measure? At 554 points even the parity of three signed counts matters. The three signs come from the two axes and their product. Estimating them separately misses the last contradiction.

| Question | What the calculation gives | What it leaves open |
|---|---|---|
| Planar unit charges | At exponents 1 and 2, at least four minima on six vertices and five on seven or eight | Optimal multiplicity, three wells below 10 on a general weighted quadrilateral |
| Scalar moment problem | $557\le D^*_{\rm int}(9),D^*_{\rm int}(10)\le558$ at and just below half radius | Whether 555 middle atoms suffice |
| Connected swaps | Maximum 34 on eight states. Six path constructions work indefinitely. Branching trees tie at five and six | Universal upper bound and unrestricted equality list |
| Trifferent codes | $T(5),T(6),T(7)=10,13,16$ respectively, $20\le T(8)\le21$. Fourth moment at most $190/81+3(5/6)^n$ | Size 21 and the best asymptotic coefficient |
| Carry congruences | 49 exceptional steps in 75,791 pairs through 1,000. Three constant terms have order at least three | Distribution beyond the finite range |
| Riesz and grounded angle Hessians | A two-block law for arbitrary multiplicity. One negative edge has a scalar threshold | Equality for general anisotropic configurations with variable projected lengths |

The [proofs](PROOFS.md) include the exact scope of each statement. [What would change the answers?](FUTURE_BACK_UNLOCKS.md) gives the next tests. These are comparisons with the starting bounds in this study. They carry no claim of priority.

## Reproduce the finite calculations

Use Python 3.11 or later with the standard library. Run from this directory. The longest step generates and tests the punctured codes.

```sh
set -eu
sha256sum -c SHA256SUMS
python3 -I -B verify.py
sha256sum -c SHA256SUMS
python3 -I -O -B verify.py
sha256sum -c SHA256SUMS
python3 -I -B -W error verify.py
sha256sum -c SHA256SUMS
```

[verify.py](verify.py) regenerates [CERT.json](CERT.json) from the constants and searches in the file. Fractions in the record are strings. The proofs carry the quantifiers over arbitrary lengths, dimensions and heights. The finite checks include counterexamples to two tempting extensions and use integer and rational arithmetic throughout.
