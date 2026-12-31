# Formal-conjectures related arithmetic lemmas

This study retains its standalone Lean/Mathlib 4.33.1 package, original build and axiom receipts, and independent integer verifiers. The 17 public declarations are not 17 upstream conjecture solutions: two match the continuants upstream statements; the others are auxiliary or related results.

- [FC #12502](https://github.com/google-deepmind/formal-conjectures/pull/12502), MathOverflow 487169: continuant periodicity. Original sequence/targets credit The Formal Conjectures Authors (Apache-2.0; license in lean4/UPSTREAM_APACHE_LICENSE).
- [FC #12529](https://github.com/google-deepmind/formal-conjectures/pull/12529), MathOverflow 496222: local Franel statements use F(n,r), not the upstream notation. Binary difference and resonance cover 2≤q≤20; the transition above q=20 is open here. The upstream fixed-threshold claim has prior refutation [MO 496222](https://lefttosolve.com/p/mo-496222); odd-prime proof prior art [open-math-agents #249530](https://github.com/lefttosolve2/open-math-agents/pull/249530). No new upstream disproof theorem or corollary in upstream notation is claimed.
- [FC issue #9678](https://github.com/google-deepmind/formal-conjectures/issues/9678): finite prefix screening for fixed B, quantifying over all 3≤j≤k; two minima, not universal solution.

## Evidence

FINDINGS_ROUND2_LEAN gives statement scopes. The original build, axiom and fresh-check receipts are retained. The independent review machine lacked Mathlib and did not rebuild; no fresh formal verification is asserted for this correction. The wrapper now supports fetching pinned Mathlib cache and finding a compatible leanchecker on PATH or through LEANCHECKER. Neither is installed in this correction environment.

Run `python3 -I -B lean4/verify_round2.py` and `python3 -I -B lean4/verify_conjecture_results.py`, then `sha256sum -c SHA256SUMS`. For the original formal checks use `bash lean4/verify.sh` after installing the pinned Lean toolchain and compatible leanchecker. The third-party survey ledgers, verbatim extracts and unrelated audits have been omitted. Squash merge is required to keep deleted historical bulky materials out of main's history.
