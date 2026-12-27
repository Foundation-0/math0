# F0-D1 exact fugacity verifier

This offline Python 3.10+ suite checks the scalar certificate for Taletskii's variable-demand graph bound. It verifies the cubic boundary `6 * lambda^3 <= 5 * lambda + 2` and the sharp unit interval `[(11/5)^(1/4), sqrt(3/2)]`.

## Evidence

- The repaired inequality (2′) has `lambda * x` on the right. The square-root branch covers 37 coarse rows and 12 refined rows on one interval. The cube-root branch splits `(2, 5, 0)` at `11/10`.
- Exact Newton interpolation reconstructs all 256 polynomials used in the Möbius certificates. The Möbius coefficient signs certify each whole interval. The square-root `K_4` case uses the exact cubic hypothesis.
- The unit bracket `[12167/10000, 1225/1000]` covers the local checks, including the heavy-neighbor credit `z <= 1`. The exact `K_4` and mixed-demand `K_2` witnesses supply the two sharp endpoint constraints.
- The census checks 336,535 labelled cases through order five by weighting 52 graph representatives by their orbit sizes. A separate scan confirms the counts and inequalities on 9,587 directly enumerated cases through order four.
- The four-gate grader checks 11 SHA-256 pins and 23,896 frames. Its final score is `1.000000000000`. Verification never rewrites the verdict.

## Run

```sh
./verify_all.sh
python3 -I -B f0d1_fault_suite.py --audit < audit.md
```

The shell runner compares stdout and verdict bytes across isolated, optimized and warnings-as-errors runs. It checks 77 faults and 77 clean twins across 41 error codes for Aletheia #171 through #175. The Markdown audit reads claim rows from stdin and exits with status 2 for empty or header-only input.

The shipped verdict is checked read-only. No script in this folder writes to `verdict_f0d1_fugacity.json`.
