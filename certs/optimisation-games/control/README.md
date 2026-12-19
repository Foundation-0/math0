# control-certs

**Does a feedback or stability claim survive exact arithmetic?** This repository
checks rational certificates in two independent implementations. Python uses
integers and `Fraction`. The single C11 translation unit uses checked signed
`__int128` rational arithmetic. Neither verifier calls a root finder, samples
frequencies or uses floating-point arithmetic.

For a concrete failure of finite precision, consider
$p(s)=s^3+3s^2+xs+4$ with $x=(4+2^{-55})/3$.
The second Hurwitz determinant is $2^{-55}$. Rounding just the companion
entry for $x$ to binary64 makes it $-2^{-52}$. The exact plant is stable
and the stored companion is unstable. The reverse example and a proof of
the rounded eigenvalue signs are in [the derivation](WHY_ANALYSIS.md).

## Run locally

Use Python 3.10 or newer, a C11 compiler with signed 128-bit integers and
checked arithmetic builtins, and a make utility. The full test target also
uses Linux process accounting, `sha256sum`, address and undefined-behavior
sanitizers. No installation, external packages, downloads or accelerators
are needed.

```sh
make
printf 'CT 3 6 11 6 1 1\nDT 2 0 1 1 0\n' | build/release
python3 -I -B verify.py --explain < certificates/examples.cert
build/release --explain < certificates/examples.cert
make check
make bench
```

The two example lines both print `OK`. The cubic has roots −1, −2, −3.
The second line correctly declares that $z(z+1)$ fails strict disk
stability. **OK means the claim checks out.** A false claim, bad encoding or
out-of-range calculation gives `NO`. Exit status is 0 for an entirely valid
stream, 1 for rejection and 2 for an invalid command line. Use
`--explain` for diagnostics. See [the wire format](FORMAT.md) for all tags.

From the repository root, the package also exposes the calculations directly.

```python
from fractions import Fraction as F
from control_certs import hurwitz_minors, kharitonov, ackermann, care

print(hurwitz_minors([6, 11, 6, 1]))             # 6, 60, 360
print(kharitonov([1,2,2,1], [F(3,2),3,3,2]))    # four True values

A, B = [[0,1],[0,0]], [[0],[1]]
print(ackermann(A, B, [2,3,1]))                 # (2, 3)
print(care(A, B, [[1,0],[0,2]], [[1]], [[2,1],[1,2]]))  # row (1, 2)
```

Inputs are exact integers or fractions. Coefficients start at the constant
term. Gains use $u=-Kx$. The Riccati functions verify supplied storage
matrices and recover gains. A failed witness leaves open whether another
storage matrix works.

## Reproducible results

| Claim | Checked evidence |
|---|---|
| Strict left half-plane | Routh and coefficient signs with odd Bareiss minors agree on 1,587 records. 32 are strictly stable. |
| Open unit disk | Jury–Marden and Cayley agree on 1,588 records. 113 are strictly stable. A root at −1 fails the degree check. |
| Robust interval boxes | Six boxes, including a positive-width quintic. Three cubic boxes differ only at one endpoint and give 16, 15, 15 stable vertices out of 16. The last two distinguish marginal and strictly unstable behavior. |
| Affine uncertainty | One segment has minimum second determinant 383/128 inside a failing box. Another dips to −13/64 between two stable endpoints. |
| Precision | Opposite margins of size 2⁻⁴⁰ yield identical rounded companions. Two more cubics have strict sign reversals in opposite directions. |
| State space | 18 complete Kalman/PBH systems, 17 feedback obstructions, 21 Ackermann placements. Both input and output ranks are checked. |
| Optimal control and gain bounds | Seven continuous and seven discrete regulator solutions and eight strict bounded-real witnesses, including a gain bound with slack 2⁻⁶⁰. |

These counts describe [145 worked records](certificates/examples.cert) and
[a grid of 3,120 records](certificates/grid.cert). Each grid label comes from
one algorithm and is tested against its independent counterpart and both C
algorithms. The grid uses every lower coefficient in {−2,−1,0,1,2} and
leading coefficient in {1,2} through degree four. Counts include repeated
examples across files. The grid tests finite coverage. The interval and
gain claims use mathematical certificates over continua.

## Verification and scope

* `make check` checks [the manifest](SHA256SUMS), builds fresh optimized and
  sanitized executables, regenerates evidence in three temporary directories
  and compares all bytes against one another and the committed records.
  The interpreter modes are `-I -B`, `-I -O -B` and `-I -B -W error`.
* The five modes check 3,265 valid records and 4,140 negative controls.
  The latter comprise 3,264 mathematical counterclaims, 184 field omissions
  and 692 malformed records. The [report](certificates/report.json)
  pins the counts and input hashes. Empty input and truncated framing have
  separate tests.
* [Mutation testing](tests/mutations.py) instruments temporary source copies.
  It reverses 65 Routh pivot signs and 30 minor signs, forces 55 Jury
  reflections to the boundary, toggles 12 corner results and alters 60
  rank, gain, pivot and residual entries. Eight guard deletions test false
  acceptance. All **230/230** activated faults change the expected verdict in
  every mode. Each must fire once, with identical controls accepted or
  rejected correctly when dormant. These are coordinate-specific program
  mutations. They are distinct from input corruption. No claim of exhaustive
  coverage of all possible source edits is made.
* `make bench` reports median wall time over five fresh processes per mode,
  including start-up, parsing and output, for the same 3,265 records.
  Timing and memory figures are intentionally outside deterministic hashes.
* Wire records support polynomial degree 1–10, box degree 1–8 and matrix
  dimensions 1–5. C rejects a signed intermediate outside its arithmetic
  domain, even when the final result would fit. The tests include two such
  cases outside the parity corpus. The Python API has arbitrary precision.
  PBH records require the full spectrum to split over the rationals.
  Regulators use strictly positive definite costs. The continuous-time
  bounded-real test assumes zero feedthrough.

The [mathematical explanation](WHY_ANALYSIS.md) distinguishes classical
theorems from the local examples and implementation. The
[verification plan](PROTOCOL.md) gives the predictions and failure criteria.

[MIT license](LICENSE)
