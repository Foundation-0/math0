# Height-15 diagonal cubics: Brauer-Manin census and quadratic torsion

This bundle classifies the diagonal cubic surfaces $a_0x_0^3+a_1x_1^3+a_2x_2^3+a_3x_3^3=0$ with positive cube-free coefficients bounded by 15. Exactly two everywhere locally soluble surfaces in this box have no rational point, and both failures are proved by an explicit Brauer-Manin class.

The bundle also gives exact elliptic models with full torsion $C_{13}$, $C_{16}$, $C_{18}$, $C_3^2$, and $C_4^2$ over quadratic fields, with complete bad-prime data.

The **primary verifier** recomputes the census, the Brauer evaluations, and the torsion data from the coefficient box upward. The **independent oracle** recomputes the same certificate through different algorithms: a meet-in-the-middle local solver with Newton lifts, zeta-basis cyclotomic arithmetic, log-table binary fields, and discriminant point counting.

The engines share mathematical conventions and certificate labels but import no code from one another.

| Test | Result |
| --- | --- |
| Coefficient box, height 15 | 2,380 cube-free ordered tuples |
| Everywhere locally soluble | 2,292 (88 locally insoluble) |
| Rational points of height at most 100 | 2,290 |
| Brauer-Manin obstructions | exactly (3,4,10,15) and (5,9,10,12) |
| Smallest obstructed Picard conductor | 7,873,200 |
| Quadratic torsion models | $C_{13}$, $C_{16}$, $C_{18}$, $C_3^2$, $C_4^2$, all exact full groups |
| Bad-prime rows | 14 Kodaira and Tamagawa certificates |

## Replay

From the bundle directory, with Python 3.10 or later and a writable temporary directory outside the bundle:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --check
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --root . --check
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --root . --check
```

A pass writes one stable JSON line to stdout and nothing to stderr. The check validates the manifest, replays both engines in ordinary and optimized mode, and runs live fault, crash, and path controls. It works on a read-only copy. Exit statuses are 10 MATH-REJECT, 11 CERT-REJECT, 12 GUARD-REJECT, and 13 TIMEOUT.

To inspect an engine alone, run it with `--root .`. Both accept `--math` for a replay without certificate input and `--emit` to print the certificate they independently reconstruct.

## Files

- [Manuscript](MANUSCRIPT.md) states the theorems, the census, and the torsion models with N0, N1, and N2 labels.

- [Primary verifier](verify_cubic_brauer_torsion.py) and [independent oracle](independent_oracle.py) compute the mathematics, and each checks [the exact certificate](CERTIFICATES.json).

- [Mutation suite](mutate_cubic_brauer_torsion.py) runs 18 paired source faults, 26 damaged certificates, and 44 authenticated runtime crashes.

- [Bundle verifier](verify_bundle.py) runs the full replay. Use `--seal` in place of `--check` to measure a fresh run and refresh the two seal files.

- [Runtime receipt](BUNDLE_RECEIPT.json) records counts and elapsed integer nanoseconds from the seal run. [The SHA-256 manifest](SHA256SUMS.txt) binds the other eight files.
