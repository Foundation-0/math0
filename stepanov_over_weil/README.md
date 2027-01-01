# Stepanov over Weil

A standalone Lean 4.37.1 module. It proves the polynomial Mason-Stothers `abc` theorem and the polynomial Fermat's Last Theorem for `n >= 3`.

It also proves exact point-count certificates on concrete curves over finite fields, and the exact separation between a Stepanov operator and a diagonal Weil operator. Two independent Python verifiers and a fresh kernel replay check every claim.

## What is proved

- Rational homogeneous kernel existence: every system with fewer equations than unknowns (`N < M`) has a nonzero solution.

- Polynomial Mason-Stothers `abc` over the rationals, in both the sharp and the standard form.

- Polynomial Fermat's Last Theorem for `n >= 3`, plus the coprime exponent-two identity.

- The exact interpolation threshold: a nonzero polynomial of degree at most `d` vanishing to order `m_a` at distinct sites forces `Y = sum_a m_a < d + 1`.

- Nine axiom-free finite-field certificates on `E_5 mod p` for `p = 5..23` and on two genus-2 quintics, each meeting the Hasse bound `(N - p - 1)^2 <= 4p`.

- The separation between the Stepanov operator and the diagonal Weil operator, and the signed defect budget that rules out excess and, given a positive floor, saturation.

## Honest scope

The module proves polynomial `abc` over the rationals, exact prime-field certificates on the listed curves, and a comparison of two operators. It does not establish unconditional integer `abc`, a general `GL_n` motivic Riemann hypothesis, or an unconditional effective Subspace Theorem over number fields.

## Files

- `StepanovOverWeilEngine.lean`: the standalone module. It imports only `Std`. Of its 59 declarations, 11 are axiom-free and the rest use only `propext`, `Classical.choice` and `Quot.sound`.

- `verify_stepanov_over_weil.py`: dense rational arithmetic, Euclidean gcd, Gauss-Jordan elimination, binomial jets and direct pair counts.

- `verify_stepanov_over_weil_independent.py`: sparse coefficients, Sylvester ranks, Horner translation, split-fibre partition and explicit block eigenvalues. It shares no code with the first verifier.

- `MONOGRAPH.md`: the full derivation and theorem map.

- `SHA256SUMS.txt`: integrity manifest covering every file in this folder.

## Reproduce

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
mkdir -p build
lean -o build/StepanovOverWeilEngine.olean StepanovOverWeilEngine.lean
LEAN_PATH=build leanchecker --fresh StepanovOverWeilEngine
python3 -I -B verify_stepanov_over_weil.py
python3 -I -B verify_stepanov_over_weil_independent.py
sha256sum -c SHA256SUMS.txt
```

Both verifiers print the same byte-identical report and exit 0. Each rejects 13 planted controls, and an unexpected rejection or a surviving control ends the run.
