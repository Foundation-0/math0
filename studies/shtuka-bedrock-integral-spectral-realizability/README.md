# Finite shtuka bedrock: integral spectral realisability

This study proves exact criteria for when ordered flag data can be
realised by a chain of subspaces, and what a positive pairing recovers
about a finite operator. Two independent verifiers check every result
with exact standard-library arithmetic.

## Main results

A solution exists for prescribed ordered leg types if and only if the
entries of each row can be permuted into columns with nonnegative prefix
sums and zero final sums (Theory §1.3).

The same pairwise counts give a signed elementary-divisor spectrum
(Theory §2). Low height and shortness select a unique lattice precisely
when the forward hull of the lower bound meets the invariant part of the
upper bound (Theory §3).

Section 4 determines which part of a finite operator a positive pairing
and its marked moments recover.

## Verified counts

- Primary verifier: 158,643 checks including 3,638 matched controls and
  14 verbatim source ranges when `refs/` is present; 158,629 checks
  standalone without `refs/`.

- Independent verifier: all 6,624 action and interval pairs over the
  rank-two module modulo four.

- Both scripts exit zero with 0 B stderr and PYCACHE=0. Standard output
  is byte-identical across `-I -B`, `-I -O -B` and `-I -B -W error`.

## Files

- `SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md` states and proves the
  finite criteria.

- `SHTUKA_BEDROCK_ADVERSARIAL_AUDIT.md` records independent tests and
  obstruction examples.

- `RECURSIVE_WHY_PEEL_SHTUKA_BEDROCK.md` gives four review tests for
  each section.

- `verify_shtuka_bedrock.py` is the primary checker.

- `verify_shtuka_bedrock_independent.py` shares no code with the primary.

- `SHTUKA_BEDROCK_RECEIPT.md` records replay commands and output digests.

- `SHA256SUMS.txt` covers every file above.

## Scope

NO_FORCED_LINK applies beyond the finite hypotheses. No global
realisation, analytic comparison or arithmetic interpretation is
certified.

The finite examples establish non-determination in a finite language.
They do not refute any global conjecture.

Upstream provenance for the quoted manuscripts is `openai/math`.
