# Divisor towers and matrix bounds

This package gives researchers proofs and reproducible arithmetic for a sharp rational point bound and two finite ranges of matrix inequalities. [Findings](FINDINGS.md) lists the results and remaining questions.

## Run the checks

Use Python 3.10 or later and a Lean 4 installation with leanchecker. The tested Lean version is 4.37.1. The Python programs need only the standard library. Run these commands in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B run_all.py
```

The runner checks the inventory, then executes both verifiers in isolated mode, with optimisation, and with warnings treated as errors. It disables GPU visibility and runs the checks in sequence. It also runs the local apros checker if installed. A missing prose checker is reported separately.

The runner compiles [the Lean certificate](HighDimDivisorTower.lean) in a temporary directory and requests fresh kernel replay. It prefers the executables in `$HOME/.local/bin`. The replay includes imports and can take a minute. To run Lean alone from a clean copy, use

```sh
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=2
lean -j2 -o HighDimDivisorTower.olean HighDimDivisorTower.lean
LEAN_PATH=. "$HOME/.local/bin/leanchecker" --fresh -v HighDimDivisorTower
```

## Independent audit

The [audit/](audit/) subdirectory contains an independent adversarial audit with a zero-shared-code verifier. Run it with:

```sh
python3 -I -B audit/audit_independent.py
```

The verifier rebuilds every finite field, minor count, logarithm interval, genus recursion and scalar certificate from scratch using a different representation (tuple-polynomial arithmetic with a different GF(16) modulus). It also runs tampered negative controls that must fail. See [audit/AUDIT_REPORT.md](audit/AUDIT_REPORT.md) for the full itemized audit and [audit/FINDINGS.md](audit/FINDINGS.md) for the summary.

## What the checks establish

[The divisor argument](divisor_tower.md) proves splitting, ramification, the basis of sections and field generation. [The Python verifier](verify_divisor_tower.py) tests 360 rational cases and 144 extensions above the second tower. It compares Hurwitz with a gap count and checks the finite inequalities, including Theorem 4.4.

Lean proves the genus formula from the local recursion, the counting implication from the vanishing order inequality, the degree estimates and the arbitrary cap witness. It uses the usual Lean core axioms `{propext, Classical.choice, Quot.sound}`. The construction of curves, Riemann–Roch and the input genus of the base tower are outside the formalisation.

[The 26 statements](open_conjectures_triage.md) link to their definitions at the source revision. [The matrix proof](matrix_bounds.md) explains why the bounds cover every lift at the indicated sizes. [Its separate verifier](verify_conjecture_strike.py) counts minors over a finite field and certifies real inequalities by rational intervals. It shares no code with the divisor calculation.

## Scope and caveats

- Lean formalizes the arithmetic layer only. Curve construction, Riemann–Roch, the Garcia–Stichtenoth base genus, and Artin–Schreier/Hurwitz theorems are written arguments citing published theorems (Stichtenoth 3.7.10, GS 1996).

- The Lean certificate uses the standard core axioms `{propext, Classical.choice, Quot.sound}`. No `sorry`, `native_decide`, or smuggled axioms.

- Priority is unverified against all unpublished preprints. Novelty searches are non-exhaustive.

- The unbounded matrix Conjectures 24 and 26 remain open. Only finite ranges are proved here.

- The T2 base genus for `m >= 4` is cited from the published Garcia–Stichtenoth formula; the `m = 2` case is re-derived from scratch in the independent audit.
