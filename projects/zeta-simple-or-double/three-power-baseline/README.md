# Historical three-power baseline: simple or double zeta zeros

This historical Lean proof gives a lower bound of **1821503/1864813**, about **97.6775151181%**, under the [challenge's Riemann hypothesis (RH) foundation](https://www.riemannzeta.fun/challenges/simple-or-double). Count a double zero twice. A triple contributes three to the total and zero to the count of singles and doubles. This baseline is superseded by [the merged 24-detector proof (#349)](../full-basis/README.md), which gives 97.678944493980% under the same RH foundation. The earlier candidate is not a current record and its board submission was recorded as queued, not admitted.

The bound holds on both $(T,2T]$ and $(0,T]$. For any positive error allowance, the fraction is at least the stated bound minus that allowance once $T$ is large enough.

## Where the gain comes from

[ajp88's proof](https://github.com/josusanmartin/riemann/tree/c3d190257c51cb16e7b659b94cea0a9706a1e967/submissions/ajp88-rh-simple-or-double-second-order) gives $130144/133253$ using two polynomial tests, $x$ and $x^2$. Keep the same triangular weight for nearby zeros and the same step window. The four powers together improved the historical two-power baseline by **0.0106708445 percentage points**.

| Powers | Best bound |
|---|---|
| 1 and 2 | 130144/133253 |
| 1, 2 and 3 | 1040867/1065619 |
| 1, 2 and 4 | 1821503/1864813 |
| 1 through 6 | 1821503/1864813 |

Adding $x^3$ helps at first. Once $x^4$ enters, its contribution cancels the entire weight on $x^3$. The three remaining powers reproduce the response of every positive power in this family. [Why the fourth power helps](WHY_THE_FOURTH_POWER.md) explains the cancellation and the limits of this argument. The archived marked-factor calculation was exploratory at this baseline. Its mixed integrals and the stronger 24-detector proof are now in [#349](../full-basis/README.md). The original challenge specification is retained unchanged: `currentRecordKappa` refers to ajp88’s historical fraction, not the live record.

## Reproduce the result

From this directory, run `./run_checks.sh` for the exact calculations with Python 3.11 or later. The tests use the standard library and work offline. With Lean 4.35.0 installed, `./check_arithmetic.sh` checks the separate arithmetic certificate.

Four identical common challenge files are shared with the full-basis study at `../full-basis/sources/`; this historical baseline retains its distinct pinned CandidateSpec and Gram table. For the two interval theorems, `./prepare.sh` rebuilds the single file from pinned public source and checks its digest. On Linux, `./verify.sh` also downloads the verifier dependencies, builds the proof, compares the statements and runs both kernels. [Verification details](AGENT_CONTEXT.md) give the requirements and explain what each result covers.
