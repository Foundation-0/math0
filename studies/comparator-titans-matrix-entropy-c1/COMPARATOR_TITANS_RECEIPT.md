# Comparator proof receipt

Three mathematical proofs with verbatim targets from [openai/math](https://github.com/openai/math/tree/main/lean/ComparatorChallenges) are in [the main report](COMPARATOR_TITANS_SOLVES.md).
- MatrixRemoval.lean:63-71 gives a strict counterexample for every positive pair of parameters. We also compute the exact edit profile.
- MetricEntropyDuality.lean:45-53 has both covers and a strict integer-power comparison.
- C1EntropyCounterexample.lean:65-67 has a seven-dimensional witness with zero entropy and total homology radius two.

The [sieve](RECURSIVE_WHY_PEEL_COMPARATOR_TITANS.md) and [independent audit](COMPARATOR_TITANS_ADVERSARIAL_AUDIT.md) separate proofs from finite evidence.
Lean status is `uncompiled_source`. **NO_FORCED_LINK** from finite tests to the universal claims.
Both standalone scripts use exact arithmetic and need no reference tree. Each passed in isolation with `-I -B`, `-I -O -B` and `-I -B -W error`.
Per script the three outputs matched byte for byte, stderr was 0 B and PYCACHE=0.
Primary stdout was 328 B. Independent stdout was 335 B.
With the supplied source snapshot, `python3 -I -B verify_comparator_titans.py --check-refs` also checks hashes and verbatim statements.
Run `sha256sum -c SHA256SUMS.txt` from this directory to verify the six payload files.
