# Spectral PDE certificates

What changes when a stability test is exactly on its boundary? For a heat step with diffusivity `1/100`, time step `81/50` and spacing `9/50`, the highest-frequency mode has amplification **−1**. Evaluating the same expression in binary64 gives **−1 − 2⁻⁵¹**.

This repository checks 48 small, reproducible examples of spatial operators, time integration and rounding error. Python uses integers and reduced fractions. A separate C11 program rechecks 45 bounded algebraic proofs. Five integer stencil kernels run on scalar, AVX2 and AVX-512F paths.

## Run

Use Python 3.10 or newer, a C11 compiler with GNU-compatible flags, Make and standard command-line utilities on Linux. The Python code needs only the standard library. The rounding examples assume round-to-nearest binary64.

```sh
make check
make bench
```

`make check` verifies the file hashes, builds the native code, checks the records and runs 41 tests in each of three modes. The modes are `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. Their standard output must match byte for byte. All targets use one thread.

```sh
python3 -I -B tools/certify.py --python-only
make verify
make test
make clean && make CPPFLAGS=-DSTENCIL_PORTABLE check
```

For the default runtime dispatch after a portable build, run `make clean` before rebuilding. To refresh the [catalogue](data/certificates.jsonl), run `make regenerate`, inspect the diff and run `make manifest` after staging new files. The hash list covers every tracked file except itself.

## Exact results

| Problem | Verified result |
| --- | --- |
| Unit mesh, five sites or 3 × 3 sites | 12 symmetric operators, 8 positive definite, 4 with a one-dimensional constant nullspace |
| Spectra | 69 disjoint isolating intervals across the individual problems, each of width 1/4096, covering 84 eigenvalues with multiplicity |
| Five-site Dirichlet Laplacian | LDLᵀ pivots 2, 3/2, 4/3, 5/4, 6/5. Gershgorin interval [0, 4]. Rayleigh quotients 2/5 and 18/5 |
| Periodic 3 × 3 Laplacian | Eigenvalues 0, 3, 6 with multiplicities 1, 4, 4 |
| Discrete maximum principle | 6 strict and 2 weak row-sum cases. All 424 entries of the eight verified inverses are nonnegative |
| Centered advection–diffusion | Cell Péclet number 6. The first row, second column of the inverse is −5/42 |
| Schrödinger Cayley step | Exact U*U = I and squared norm 5/2 at every step through 128. Perturbing one entry by 1/1000 gives 282675313/113000000 after one step |
| Velocity Verlet | Modified energies 15/32 for the oscillator and 195/128 for the three-site string over 128 steps |
| Forward Euler oscillator | Energy multiplies by (5/4)¹²⁸ |

The constant-coefficient Neumann and periodic problems have no inverse. The variable-coefficient examples add positive reaction at each site. Their discrete Green identities, pivot signs and inverse entries are checked separately.

### Stability thresholds

Each row uses a ratio exactly 1/1000 above the positive threshold for its growing mode. For multidimensional heat flow the mode alternates along every axis. Transport and leapfrog also have negative-speed cases.

| Scheme | Admissible ratio | Mode beyond threshold | Exact squared gain |
| --- | --- | --- | --- |
| FTCS heat, one dimension | 0 ≤ ν ≤ 1/2 | π | 63001/62500 |
| FTCS heat, two dimensions | 0 ≤ ν ≤ 1/4 | (π, π) | 15876/15625 |
| Upwind | −1 ≤ C ≤ 1 | π | 251001/250000 |
| Lax–Friedrichs | −1 ≤ C ≤ 1 | π/2 | 1002001/1000000 |
| Leapfrog wave equation | −1 ≤ C ≤ 1 for modal root moduli | π | strictly above 252005004001/250000000000 |
| Fourier–Galerkin heat, cutoff 4 | 0 ≤ Δt ≤ 1/8 | k = 4 | 16129/15625 |

For heat, ν = α Δt / Δx². For transport and waves, C = c Δt / Δx. The finite-difference certificates give polynomial identities over the **entire** frequency interval. At the leapfrog endpoint, the repeated root −1 also admits the sequence n(−1)ⁿ. A root-modulus bound alone cannot guarantee power boundedness. The spectral heat cases also check Crank–Nicolson contraction in every retained mode.

Twelve stable one-step records include conditional Lax–Richtmyer error bounds. The [derivations and checker scope](docs/checks.md) specify regularity, grid scaling and boundary assumptions. The dense examples certify the listed finite problems. They give no general convergence result for arbitrary grids or boundary closures.

### Binary64 contrasts

| Calculation | Exact | Binary64 in the recorded operation order |
| --- | --- | --- |
| Borderline heat ratio | 1/2 | 1/2 + 2⁻⁵³ |
| Grounded three-site path, last inverse diagonal | 2⁴⁹ | −2⁵¹ |
| Scalar Cayley step repeated 65,536 times, squared norm error | 0 | 13845 / 2⁵² ≈ 3.0742 × 10⁻¹² |

The grounded matrix has exactly representable entries. Its final Schur pivot changes sign during elimination. These examples depend on evaluation order and conditioning.

## Stencils and verification

The [C API](csrc/stencil.h) reads signed 32-bit samples and returns signed 64-bit numerators with a shared positive denominator. It supports zero Dirichlet, zero-flux Neumann and periodic boundaries. Native rollouts stop with an overflow error if the next input numerator would exceed 32 bits. The independent Python path uses unbounded integers.

```sh
python3 -I -B - <<'PY'
import sys
from fractions import Fraction
sys.path.insert(0, "src")
from spectral import stencil, temporal

proof = temporal.cfl("ftcs2", Fraction(251, 1000))
temporal.verify_cfl(proof)
print(proof["witness"])
print(stencil.rollout([1, 2, 3, 4], 2, 2, "heat", "periodic", 3, "python"))
PY
```

With all three paths available, 1,560 one-step comparisons including automatic dispatch and 135 five-step rollouts have zero mismatches. The tests cover narrow grids, vector tails, corners and extreme signed inputs. The mutation suite kills 120/120 compiled coefficient and scale mutations. The record suite rejects 768/768 distinct corruptions and 45/45 altered C proofs.

### Example single-thread timings

One 384 × 513 periodic step, in milliseconds. Native kernel timings use prepared buffers. The last column includes input validation and copies through the Python interface.

| Kernel | Python | Scalar C | AVX2 | AVX-512F | AVX-512F / scalar speedup | Full AVX-512F call |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Five-point Laplacian | 46.6415 | 0.2656 | 0.0865 | 0.0696 | 3.81× | 43.6257 |
| Nine-point Laplacian | 78.3288 | 0.4276 | 0.1391 | 0.1031 | 4.15× | 44.0446 |
| Centered advection–diffusion | 76.1462 | 0.3110 | 0.0854 | 0.0687 | 4.52× | 41.8747 |

The nine-point kernel was 759.4× faster than Python with prepared buffers and 1.78× faster including the interface. Peak benchmark RSS was 46,324 KiB. Timings are medians of seven batches of 30 native calls and three single calls for Python and the full interface. Hardware, compiler and load affect these results.

[MIT license](LICENSE)
