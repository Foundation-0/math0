# galois-certs

Two reductions of $x^5-x-1$ suffice to rule out a solution by radicals. Modulo 3 it is irreducible. Modulo 2 it factors as $(x^2+x+1)(x^3+x^2+1)$. The first prime gives a 5-cycle, the second gives an element whose cube is a transposition. Together they force $S_5$.

[The certificate](data/proof.txt) gives the actual factors, discriminants and resolvents for 19 polynomials over the rationals. It also gives the cyclotomic polynomials through order 30 and every quadratic split in the construction of a regular 17-gon. [The mathematical argument](WHY_ANALYSIS.md) explains what these integers prove and which theorems enter the proof.

## Verify locally

The Python implementation uses the standard library. The independent C11 verifier needs a compiler supporting `__int128` and the C standard library. Run these commands at the repository root.

```sh
sha256sum -c SHA256SUMS
python3 -I -B run.py check
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/galois_cert.c -o /tmp/galois_cert
/tmp/galois_cert data/proof.txt
```

Each verifier prints `OK` for the bundled proof. Both reject any departure from the canonical certificate. The C executable takes one or more paths and returns nonzero if any fail. The checkers derive the mathematical data from their own lists of polynomials and primes. Neither consults the manifest to decide a proof.

| Command | Result |
|---|---|
| `python3 -I -B run.py generate` | Derive the certificate on standard output |
| `python3 -I -B run.py check FILE` | Check a specific copy |
| `make test` | Compare three isolated Python runs, run the unit tests and both C builds |
| `make mutations` | Exercise corrupted certificates and individual check deletions in all five modes |
| `make check` | Run both suites and verify the manifest |
| `make replay` | Rebuild three times in fresh directories and compare transcripts and every build artifact byte for byte |
| `make bench` | Measure median elapsed nanoseconds over seven fresh processes per verifier |

The full suite targets Linux with Python 3.11+, Make, `sha256sum`, a C compiler with address and undefined-behaviour sanitizers, and `cmp`. It runs offline, sequentially, with no package installation. Timing is kept out of the reproducible artifacts.

## Results

In the tables $D_n$ has order $2n$. The three solvable quintic groups have orders 5, 10 and 20. A shape lists all cycle lengths, including fixed points. Each prime in the third column gives the irreducible degree-five reduction.

| Quintic | Group | 5-cycle prime | Further evidence |
|---|---|---:|---|
| $x^5-x-1$ | $S_5$ | 3 | $2+3$ at 2 |
| $x^5-4x+2$ | $S_5$ | 3 | $2+3$ at 7 |
| $x^5-6x+3$ | $S_5$ | 5 | $2+3$ at 11 and $1+1+1+2$ at 17 |
| $x^5+20x+16$ | $A_5$ | 3 | $1+1+3$ at 7, $\Delta=32000^2$ |
| $x^5+2x^3+2x^2-x-2$ | $A_5$ | 3 | $1+1+3$ at 13, $\Delta=440^2$ |
| $x^5+x^4-4x^3-3x^2+3x+1$ | $C_5$ | 2 | Real subfield of $\mathbf Q(\zeta_{11})$ |
| $x^5-5x+12$ | $D_5$ | 7 | Sextic root 100, $1+2+2$ at 3, $\Delta=8000^2$ |
| $x^5-2$ | $F_{20}$ | 11 | $1+4$ at 3, sextic root 0, splitting field of degree 20 |

The quartic resolvent uses the pair products $ab+cd$. The last two examples exercise the case where the sum of the two roots in a block is nonzero.

| Polynomial | Group | $\Delta$ | Cubic resolvent over $\mathbf Z$ |
|---|---|---:|---|
| $x^2-2$ | $C_2$ | 8 | — |
| $x^3-3x-1$ | $C_3$ | 81 | — |
| $x^3-2$ | $S_3$ | −108 | — |
| $8x^3-6x-1$ | $C_3$ | 5184 | — |
| $x^4-5x^2+5$ | $C_4$ | 2000 | $(y+5)(y^2-20)$ |
| $x^4-10x^2+1$ | $V_4$ | 147456 | $(y+10)(y+2)(y-2)$ |
| $x^4-2$ | $D_4$ | −2048 | $y(y^2+8)$ |
| $x^4+8x+12$ | $A_4$ | 331776 | $y^3-48y-64$ |
| $x^4-x-1$ | $S_4$ | −283 | $y^3+4y-1$ |
| $x^4+5x+5$ | $C_4$ | 15125 | $(y-5)(y^2+5y+5)$ |
| $x^4-7x^2+6x+1$ | $D_4$ | 10512 | $(y+4)(y^2+3y-16)$ |

For the 17-gon the degrees are $1,2,4,8,16$. The two-term period $2\cos(2\pi/17)$ already generates the real field at degree 8. The last quadratic reaches $\zeta_{17}$. The two degree-three obstructions rule out doubling the cube and trisecting a given $60^\circ$ angle by straightedge and compass.

## Reuse and limits

Coefficients run from the constant term to the leading coefficient. From a Python session with this directory on the import path, the same arithmetic works on other small examples.

```python
from galois.proofs import classify_small, classify_quintic
from galois.poly import discriminant

classify_small((1, -1, 0, 0, 1))           # S4
classify_quintic((12, -5, 0, 0, 0, 1), [7, 3])  # D5
discriminant((16, 20, 0, 0, 0, 1))        # 1024000000
```

`classify_small` accepts integers and `Fraction` coefficients, rejects reducible inputs, and classifies irreducible polynomials of degrees 2–4. It clears denominators, rescales the roots and, in degree four, translates to depressed form. Trial division suits small coefficients. `classify_quintic` takes monic integral quintics and good primes. It requires a 5-cycle and sufficient additional evidence. It raises `ValueError` for inconclusive witnesses or colliding sextic values. Its cyclicity proof is specific to the displayed real cyclotomic example. The C executable is a bounded verifier for the published cases only.

[Verification notes](VERIFICATION.md) describe the encoding, the two algorithms, the mutation controls and the resource bounds. The mathematics is classical. The implementation and comparisons are reproducible engineering work. [MIT licence](LICENSE).
