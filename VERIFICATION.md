# Reproducing the checks

Run `make clean && make check` from the repository root. The build uses C11, `-Wall -Wextra -Werror` and either `-O3` or `-O1 -fsanitize=address,undefined -fno-sanitize-recover=all`. The C translation unit needs only its local headers and the standard C library in the optimised build. The test target uses the compiler's sanitizer runtime. All checks are local and CPU-only.

## What each reader knows

The file supplies rational inputs, claimed results and optional witnesses. Both readers reconstruct the mathematics. A successful run does not consult a list of acceptable labels, a result digest or a table of expected matrices. Only the outer reproducibility gate compares the regenerated examples and manifest.

| Object | Python | C |
|---|---|---|
| Determinant | Integer Bareiss after row denominator clearing | Pivoted minor recurrence over reduced fractions |
| Spectrum | Real determinant interpolation in squared nodes | Newton identities from even traces |
| Root count | Sturm chain in $x$ | Sturm chain in $x^2$ on the nonnegative half-line |
| Uncertainty | Complex pairs and Hermitian factors | Lower triangular complex Schur updates |
| Negative witness | Complex quadratic product | Real and imaginary vectors, direct real expansion |
| Verlet | Closed block polynomial | Kick, drift and kick product |
| Midpoint | Eliminate the average momentum | Full Cayley solve and residual |
| Standard Yoshida | Regular representation in rational blocks | Cubic field multiplication and modal projectors |
| Long orbits | Integer vectors with a common denominator | Componentwise reduced fractions |

Within Python the Hermitian code imports only the rational scalar type. It never calls the spectral routine. Within C the Hermitian decision uses scalar arithmetic and the covariance but builds the imaginary entries directly, independently of the matrix product and Sturm path. Both readers require agreement. Their algebra, data format and theorem assumptions are public. Their implementation independence cannot exclude a common mathematical misconception.

## Positive and negative controls

The test runner makes four fresh directories and runs isolated Python with bytecode writing disabled, adding optimisation, warnings-as-errors and then both. Each must regenerate the identical certificate file and produce identical stdout, unit results and diagnostic for a malformed record. Both C builds verify each regenerated stream. The unit suite has 23 tests and permits no skips. It includes permutation determinants, repeated-root endpoint counts, Hermitian reconstruction, changes of basis and exact coefficient recovery through order five.

| Evidence | SHA-256 |
|---|---|
| Certificate bytes | `6b4a02bb778b3cca38bccb09d8971fdc93578f4f23433fec71f1bdee396e7e71` |
| Successful verifier stdout | `ad32a40ae84cb007e0a4efe8af9516faed4b4e3f71aebf25f0b2104efda7e800` |
| Altered input corpus | `af9f1d964efe0c58c352458194db3e60342aed460828a68caf0b8fe4f7d3e26e` |
| Source mutation exercises | `06ea0dbd3fc78f6ab999cea60c5936d130ce93cb8b0fb2f427f647239f3985cf` |

[Input mutations](tests/tamper.py) use 51 accepted controls. The 200 distinct single-field changes are canonical mathematical claims, with 22 group, 35 spectral, 48 uncertainty, 48 rational step and 47 cubic-field changes. Another 79 cases cover invalid syntax, range, omitted evidence, false witnesses, a zero pivot with a nonzero residual column and a determinant-one map that changes the form. All three engines reject all 279. Crashes, sanitizer findings, partial stdout and unexpected exit codes fail the suite.

[Source mutations](tests/mutate.py) run against disposable copies. A selector chooses one source change at a time in the Python modules and both freshly built C executables. The unmodified setting must first pass. The source suite kills **232/232** in each engine.

* In a dense six-dimensional product, each of the $6^3=216$ indexed contributions $A_{ik}B_{kj}$ is deleted separately. These are distinct faults in one contraction operator.
* Sixteen additional changes exercise pivot parity, the Gram determinant, characteristic signs, endpoint inclusion, zero pivots, the commutator scale, partial transpose, witness sign, squeeze sign, Euler, Verlet, midpoint, rational composition, two cubic-field cases and an omitted time step.

The suite separately isolates 191 scalar comparisons. Each selected lie must fail with all guards present and pass when just its equality check is disabled. The token is still parsed and the other checks remain live. This count is separate from the source score. The tests cover the specified mutation families and do not claim exhaustive defect coverage. Long orbits in mutation controls are reduced to map-only claims. Full orbits remain mandatory in every unmodified replay.

## Resource and scope limits

The memory gate measures the maximum resident set of an individual process in KiB on Linux, including compiler children. It checks each stage with `wait4` and the controller with `getrusage` against a strict 250 MiB ceiling. Builds run serially. Sanitizer quarantine is bounded to 16 MiB globally and 128 KiB per thread. An early combined run reported 366,980 KiB and failed the ceiling. That spike could not be isolated on repetition. With bounded quarantine, the instrumented repeat passed at 152,576 KiB. The test command reports current measurements.

For local timing, `python3 -I -B tools/benchmark.py` measures complete verifier processes on the same stream. It requires identical output, warms each once, alternates order and reports the median of three wall times per implementation. Startup, parsing and 400,000 long-orbit steps are included. Timings and process memory depend on the host and do not enter the mathematical evidence.

The manifest covers every versioned file except itself. A digest verifies byte integrity relative to that manifest. It supplies no independent proof of the mathematics or of authorship.
