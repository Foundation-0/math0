# Zarankiewicz counterexample deliverable

This directory packages a machine-verified counterexample to Conjecture 9.1 of Sadhu's paper on Roman's bound for Zarankiewicz numbers, together with an exact infinite family of Zarankiewicz values. The headline result is z(10, 61; 3, 6) = 301, where the published conjecture predicts 302.

## Contents

- `lean/Zarankiewicz.lean`: the complete formal proof. It imports `Init` only, uses no `sorry`, no `admit`, no custom `axiom`, and no `native_decide`.

- `lean/lakefile.toml` and `lean/lean-toolchain`: minimal project files pinning the Lean 4.37.1 toolchain.

- `python/verify.py`: the standard-library verifier extracted byte-exact from the source report.

- `python/independent_oracle.py`: a second oracle written from scratch during local verification. It shares no code with `verify.py`.

## Reproduce

```bash
cd lean
lake build --wfail
lake env leanchecker --fresh Zarankiewicz
cd ../python
python3 -I -B verify.py
python3 -I -B independent_oracle.py
```

Both Python programs use exact integer arithmetic only, raise explicit exceptions on any failure, and contain no bare `assert` statements and no floating point. Expected outputs and full verification receipts are recorded in `REPORT.md`. The mathematical claims and the hypothesis audit are in `FINDINGS.md`.

## Result summary

| Quantity | Conjectured | Proven |
|---|---:|---:|
| z(10, 61; 3, 6) | 302 | 301 |
| z(10, 61+36j; 3, 6+3j), j >= 0 | 302+180j | 301+180j |
| z(10, 25; 3, 3) | 122 | between 119 and 121 |

The exact-value theorem holds unconditionally for matrices with repeated columns. The counterexample claim against the conjecture is made under the strict simple-design interpretation for the 10 by 61 and 10 by 25 cases; see `FINDINGS.md` for the design-capacity caveat that affects the larger family members. Worldwide priority is not established and remains a bibliographic question.
