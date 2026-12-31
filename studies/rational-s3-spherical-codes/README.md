# Rational codebooks on the unit sphere in four dimensions

The 64 directions in this study give a six-bit quantizer. They cover the sphere more closely than any 64 vertices chosen from a regular 600-cell. For the same comparison, the minimum angle is larger and the Riesz energies at exponents 2, 4, 6 and 8 are lower.

Take all signed permutations of $(109,45,45,45)/134$. To encode a vector, keep its four signs and the index of a coordinate of largest absolute value. Give that coordinate magnitude $109/134$ and the other three magnitude $45/134$. Ties can go to the first index and zeros can take a positive sign.

The worst input has two equal nonzero coordinates. The squared cosine of the covering radius is $5929/8978$. An omitted 600-cell vertex gives an upper bound of $(3+\sqrt5)/8$ for the squared cosine of any 64-vertex subset with positive covering cosine. The [proof](REPORT.md) compares the cosines directly, including subsets contained in a hemisphere.

## Files and checks

[Findings](FINDINGS.md) gives the 16, 32 and 64 point comparisons and the published packing values. These are strict improvements over specified families of subsets. The unrestricted packing and design tables remain ahead.

| File | Contents |
|---|---|
| `points.txt` | Integer rows in blocks of 16, 32 and 64. Divide by 2415, 11 and 134 respectively. |
| `search.cpp` | Deterministic search and checks of all 2,632 unordered pairs |
| `factors.txt`, `duals.txt` | Positive matrix factors and nine energy inequalities |
| `oracle_a.py`, `oracle_b.py` | Independent exact checks, including one-coordinate changes |
| `Spherical.lean` | Finite certificates, linear programming proof and covering inequality |
| `audit.py` | Checks the data against the proof constants and reads the axiom reports |

Run the following command from this directory. It needs Bash, a C++17 compiler, Python 3.10 or later, Lean 4.37.1 with its build tools and the checker installed in `$HOME/.local/bin`. All dependencies for the proofs come from `Init`. The Python checks use the standard library.

```sh
./verify.sh
```

The script verifies the hashes, compiles at `-O3`, regenerates the points and compares the two checkers in three modes each. It builds a temporary copy with warnings treated as errors, audits 24 axiom reports and replays the module in a fresh process. All build products stay in the temporary directory.
