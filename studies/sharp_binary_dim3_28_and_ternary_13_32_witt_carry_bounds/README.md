# Sharp Binary and Ternary Witt-Carry Obstruction Bounds

This study proves sharp lower bounds for the shortest zero-target Witt-carry obstruction. In binary with one mode of dimension at most three the sharp minimum length is 28, with the other two dimensions both at least seven. In ternary the obstruction length satisfies 13 ≤ L₃* ≤ 32, and no ternary obstruction exists in any 3×4×k shape at any length.

The results concern zero target. For a prescribed nonzero lift, subtract that target before dividing by the prime; the zero-target bounds do not carry over by that substitution.

## Results

| Status | Statement |
|---|---|
| Proved | 13 ≤ L₃* ≤ 32 for ternary. No ternary obstruction exists in 3×4×k at any length. |
| Proved | With a binary mode of dimension at most three the sharp minimum is 28. The other two dimensions must both be at least seven. |
| Input and upper certificate | 16 ≤ L₂* ≤ 28. The lower endpoint is supplied. The binary shape table also uses the supplied all-length 4×4×k result. Neither input is claimed as independently verified here. |
| Proved | For both primes a shortest obstruction has L ≥ a+b+c. All connected pair spans of rank a+b in the proved boxes lift coherently. |
| Proved | The ternary plane-diagonal class has minimum 32. Explicit diagonal detectors certify both upper bounds. |
| Open | No improvement to either upper bound is established. Length 13 ternary and length 16 binary remain undecided. |

## Verify

Run from this directory with Python 3.8 or later and the standard library.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_witt_carry_bounds.py
```

The verifier runs five independent Python workers with deterministic output order, constructs explicit witness tensors for both primes, and enumerates all remaining shape candidates through the stated bounds. It prints PASS on success.

## Files

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Definitions, constructions and general proofs |
| `verify_witt_carry_bounds.py` | Standalone finite verifier |
| `SHA256SUMS.txt` | Detached integrity manifest |
