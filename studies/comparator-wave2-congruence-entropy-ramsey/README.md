# Comparator challenges: three exact proofs

Three theorems from the `openai/math` comparator challenges are proved
here in full, with two independent Python verifiers that check finite
instances of each argument by exact integer and rational arithmetic.
The Lean fragments quoted in the proofs are `uncompiled_source`; no
proof-assistant build was run.

## What is proved

1. **Finite congruence graph criterion.** A finite lattice with a bottom
   element is the congruence lattice of a finite algebra exactly when it
   admits a graph colouring witness on the same carrier set. Both
   directions are proved. The converse builds a unary algebra whose
   operations are all admissible placements.

2. **Gaussian finite entropy regularisation.** The seven-clause
   regularisation statement holds for every dimension `n >= 3`. The
   threshold `n0 = 3` is optimal: an explicit product measure on 4,096
   leaves in dimension 2 violates the required inequality.

3. **Euclidean Ramsey nine.** Nine points on a circle with algebraically
   independent parameters form an injective unit-radius configuration
   that is not Ramsey. The proof strengthens this: seven independent
   parameters already suffice, using `16^7` colours.

## Files

| File | Role |
| --- | --- |
| `COMPARATOR_WAVE2_SOLVES.md` | The three complete proofs |
| `verify_comparator_wave2.py` | Primary exact verifier |
| `COMPARATOR_WAVE2_ADVERSARIAL_AUDIT.md` | Independent audit and scope limits |
| `verify_comparator_wave2_independent.py` | Second verifier, zero shared code |
| `RECURSIVE_WHY_PEEL_COMPARATOR_WAVE2.md` | T1-T4 false-bedrock sieve |
| `COMPARATOR_WAVE2_RECEIPT.md` | Verification receipt |
| `SHA256SUMS.txt` | Integrity manifest |

## Running the verifiers

```
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_comparator_wave2.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_comparator_wave2_independent.py
```

Both scripts exit 0 with empty stderr. Three invocation modes
(`-I -B`, `-I -O -B`, `-I -B -W error`) give byte-identical stdout.
The verifiers use only integer and exact `Fraction` arithmetic from the
Python standard library. Upstream source line-pin checks skip cleanly
when `refs/` is absent; every mathematical check runs regardless.

Challenge statements originate from `openai/math`, retained here as
upstream provenance. The source `.lean` and `.json` files are not
redistributed in this study.
