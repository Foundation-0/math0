# Finite defects and the price of positivity

This study proves how many rational measurements are needed to make unseen vectors satisfy an exact condition and a nonnegative quadratic form. It gives matching bounds, a minimum price for nested tests, four constructions, and a worked calculation on three variables.

## Contents

| File | Purpose |
| --- | --- |
| `ARITHMETIC_MOTIVES_TENSOR_OBSTRUCTION_MONOGRAPH.md` | Proofs, constructions, examples, and scope |
| `RECURSIVE_WHY_PEEL_MATH_MONOGRAPH.md` | Structural review and rejected shortcuts |
| `MATH_MONOGRAPH_ADVERSARIAL_AUDIT.md` | Independent audit and source comparisons |
| `MATH_MONOGRAPH_RECEIPT.md` | Detailed reproduction record |
| `verify_math_unification_monograph.py` | Primary exact-arithmetic verifier |
| `verify_math_unification_monograph_independent.py` | Independent verifier |
| `SHA256SUMS.txt` | Digests for the other seven files |

## Verification

Run these commands from this directory. Neither verifier needs data files or a `refs` directory.

```sh
sha256sum --check --strict SHA256SUMS.txt
python3 -I -B verify_math_unification_monograph.py
python3 -I -O -B verify_math_unification_monograph.py
python3 -I -B -W error verify_math_unification_monograph.py
python3 -I -B verify_math_unification_monograph_independent.py
python3 -I -O -B verify_math_unification_monograph_independent.py
python3 -I -B -W error verify_math_unification_monograph_independent.py
```

Each verifier returned zero in all three modes. Standard output was byte-identical across modes, standard error was empty, and no bytecode caches were written. The primary verifier reports 50,098 checks and 26 rejected mutations. The independent verifier covers 5,832 plane cases.

The results concern finite rational models. They do not resolve global conjectures or determine an asymptotic matrix multiplication exponent.
