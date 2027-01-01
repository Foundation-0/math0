# Verification receipt for the three Lean modules

All 40 theorem declarations across 551 lines remain `uncompiled_source`. The static checks passed on the submitted files. No Lean compilation or kernel replay ran during this work. The scheduled build and fresh kernel check remain outstanding.

| Module | Theorems | Exact checks |
|---|---:|---|
| [IntegralSpectralGestalten](IntegralSpectralGestalten.lean) | 18 | Degrees 2, 0, -2. Open leg 1. Negative unit -1. Quarter turn -2 and 2. |
| [WeilLiPolyaObstructions](WeilLiPolyaObstructions.lean) | 12 | Zero at (5,3,1). Li sum -441/12100. Real root counts 3, 3, 2. |
| [NonErasingSKICube](NonErasingSKICube.lean) | 10 | Five contextual rules. Fibres of size 3 and 27 require 2 and 5 bits. |

The [static verifier](verify_lean4_wave5_static.py) reads its Python syntax tree and tokens, checks imports and parses the Lean declarations in a restricted grammar. It checks the module digests, rejects forbidden constructs and evaluates scalar expressions with exact fractions.

The [independent verifier](verify_lean4_wave5_independent.py) uses separate code. Neither script elaborates Lean terms or inspects compiled dependencies.

Each script ran from the submitted directory with no `refs/` directory. Python 3.14.8 returned exit code 0 in all six runs. Each script produced byte-identical standard output across its three modes. Every run had 0 B stderr and `PYCACHE=0`.

| Verifier | Rejected mutations | Stdout bytes | SHA-256 of stdout |
|---|---:|---:|---|
| Static | 63 | 418 | `c4cde95a647623d3380e7ece1ebf7505f33f528b6c598fdecf7a0b28e4975730` |
| Independent | 75 | 562 | `7f680363e2d78319b90a73bcb049af2733254f2645a7e29aa097d7e58526e93c` |

The [manifest](SHA256SUMS.txt) covers ten files, including this receipt and the [README](README.md). Run the following commands from the directory containing the files.

```sh
sha256sum -c SHA256SUMS.txt
for script in verify_lean4_wave5_static.py verify_lean4_wave5_independent.py
do
  python3 -I -B "$script"
  python3 -I -O -B "$script"
  python3 -I -B -W error "$script"
done
```

The [report](LEAN4_WAVE5_ORIGINAL_THEOREMS_REPORT.md), [why peel](RECURSIVE_WHY_PEEL_LEAN4_WAVE5.md) and [audit](LEAN4_WAVE5_ADVERSARIAL_AUDIT.md) distinguish the hypotheses from the numerical tests. **NO_FORCED_LINK.** These finite results establish neither global RH nor a physical cost of erasure.
