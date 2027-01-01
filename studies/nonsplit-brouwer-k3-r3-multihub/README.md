# Non-split Brouwer, k = 3, simultaneous hub peeling

Conditional on the unshipped hypotheses in the report, for finite simple non-split graphs the rank-three Brouwer gap `gap_3` is at least `1/200`, and at least `1/6` when the maximum degree is at least 39. The sharp infimum `2 - sqrt(2)` is not established. The missing earlier rank-three note is a prerequisite and the proof is not self-contained. [Math0 #308](https://github.com/Foundation-0/math0/pull/308) is related but does not establish all of these prerequisites as stated. The argument is a conditional paper deduction with exact rational computations for the finite cases.

- `verify_brouwer_k3_r3_multihub.py`: stdlib-only exact verifier (`Fraction` arithmetic, no floats, no bare asserts).
- `REPORT_BROUWER_K3_R3.md`: argument, dependencies and open questions.

## Reproduce

```
python3 -I -B verify_brouwer_k3_r3_multihub.py
python3 -I -O -B verify_brouwer_k3_r3_multihub.py
python3 -I -B -W error verify_brouwer_k3_r3_multihub.py
```

Each exits 0 with identical 327-byte standard output, SHA-256 `94448c9dfe1edb70a503db61db9ce699a735db9168f800ec5449496c782ab5ef`.

| File | SHA-256 |
|---|---|
| `verify_brouwer_k3_r3_multihub.py` | `4b9bb538d0092974512535815f58aa096d80c72827ffce8db1029a1cd5417b7f` |

Status: exact rational Python verified for the finite cases; the rest is a conditional written argument, not Lean-checked.
