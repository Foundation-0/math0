# Arithmetic Tensor Curve: Operator Index and Finite Shadows

This study indexes 40 manuscripts from the arithmetic tensor curve family:
29 numbered papers, 10 lettered companions, and one guide. For each
manuscript it extracts the bare algebraic or spectral operator, tags the
transfer potential, and maps connections to existing Foundation-0 work.
A companion script verifies 80 exact checks across 8 distinct parts using
only integer and rational arithmetic.

Upstream source: `openai/math`.

## Files

- `ARITHMETIC_TENSOR_CURVE_OPERATOR_INDEX.md` lists all 40 manuscripts.
  Each entry gives the file path, verbatim title and main theorem with
  line citations, the extracted operator, core targets found, and a
  transfer-potential tag. The index closes with the top 5 open operator
  frontiers ranked by finite-shadow extractability and connection to
  existing work.

- `verify_arithmetic_tensor_curve_shadows.py` runs 80 exact checks across
  8 parts: I (tensor rank bounds), II (Hilbert-Pólya divisor), IV (spectral
  determinants and functional equation), V (Frobenius integrality and
  monodromy grades), VII.A (lattice modifications and Smith normal form),
  XII/XIII (Bloch-Kato central order), XVIII (spectral flow and heights),
  and XX (quartic point count and pole structure).

  Pure stdlib, exact `int`/`Fraction` arithmetic, zero floats in exact
  claims, zero bare asserts.

## Run the checks

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_arithmetic_tensor_curve_shadows.py
python3 -I -O -B verify_arithmetic_tensor_curve_shadows.py
python3 -I -B -W error verify_arithmetic_tensor_curve_shadows.py
sha256sum -c SHA256SUMS.txt
```

All three Python modes produce byte-identical stdout, exit 0, and write
nothing to stderr.

## Result

80 checks pass, 0 fail. The 8 verified parts span the family from
Strassen tensor rank bounds in Paper I to the quartic point count
encoding all cuspidal L-function zeros in Paper XX.

The top 5 open operator frontiers:

1. Paper XX: quartic point count encoding all cuspidal L-function zeros
   of bounded rank.
2. Paper XVIII: spectral flow and the height decomposition
   `Σ‖P_j‖² = 2ĥ(P)`.
3. Paper VII.A: lattice modifications, Smith normal form, and flag
   varieties.
4. Paper V: Frobenius semisimplicity and sharp integrality bounds.
5. Papers XII/XIII: Bloch-Kato central order formula.
