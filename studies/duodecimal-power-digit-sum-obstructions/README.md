# Duodecimal power digit-sum obstructions

No positive integer power of exponent at least three has base-twelve digit sum three. This study proves that result unconditionally and gives bounded classifications for digit sums four, five and six.

## Main results

**Sum three, all exponents k >= 3.** For all positive integers n and all k >= 3, s_12(n^k) != 3. The proof combines four small-exponent tests, joint congruences across 657 primes recorded in `three_witnesses.txt` (2,589 distinct witness primes, largest 42,554,231), and a logarithmic tail bound below 0.822 from Laurent's Theorem 2.

The threshold is sharp: 5^2 = 1 + 2*12 has digit sum three.

**Sum six, exponents 3 <= k <= 40.** No power n^k with 3 <= k <= 40 has base-twelve digit sum six.

**Sum five, primitive pairs.** Through primitive root n <= 12^(10^26), the only pairs (k, n) with s_12(n^k) = 5 are (3, 3), (4, 2) and (6, 6). The eighth-power case is open above this root bound.

**Four-term cutoff.** For every prime q >= 4327, no positive n satisfies s_12(n^q) = 4. This lowers the previous cutoff of 7369.

**Square classification (k = 2).** If s_12(n^2) = 4 and the span of n^2 is at most 34,559 or s_12(n) <= 418, then n = 12^d * z with z in {2, 42} or z = 12^m + 1 for some m >= 1. Roots outside both bounds remain open.

## Files

- `COMPOSITE_BASE_DIGIT_SUM_REPORT.md` gives full proofs and theorem statements.
- `RECURSIVE_WHY_PEEL_COMPOSITE_BASE.md` explains why the method works.
- `COMPOSITE_BASE_VERIFICATION_RECEIPT.md` summarises verified counts and scope.

- `VERIFICATION_SHA256.txt` records source and stdout SHA-256 for each program.
- `SHA256SUMS.txt` is the manifest for all files in this directory.
- `check_modes.sh` runs all 19 programs in three modes and compares output byte for byte.

- Nineteen Python programs (`verify_*.py`, `scan_composite_bases.py`) use stdlib only with exact integer arithmetic.
- Witness files: `three_witnesses.txt`, `upper_witnesses.txt`, `sparse_periods.txt`, `scan_output.txt`, `verify_spec_families_output.txt`.

## Verification

Run `bash check_modes.sh`. Each program runs under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. Outputs are byte-identical across modes, stderr is empty, and no bytecode caches appear. All 19 programs pass.
