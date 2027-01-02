# Even-m plurality-with-veto universal threshold

This study proves the exact universal electorate threshold for
plurality-with-veto scoring on an even number of alternatives, closing the
open even-m question left by Flowers. The proof covers every q >= 2 with no
computational base case, and an independent standard-library verifier
re-checks every lemma, threshold and extremizer.

## Theorem

For the score vector (0, 1, ..., 1, 2) on m = 2q alternatives, the least
positive electorate n_univ(2q) for which every weak order of the alternatives
occurs is

    n_univ(2q) = q^2 - 1   if q is even
                 6         if q = 3
                 q^2 - 4   if q >= 5 is odd

The proof also gives sharp maxima separately for each number T of score
levels, with H = q(q+1)/2 and J = (q-1)(q+3)/2:

| Levels | q even | q odd | A maximizing pattern |
|---|---:|---:|---|
| T = 1 | 2 | 2 | (2q) |
| T = 2 | q^2 - 1 | q^2 - 4 | (q-e, q+e), e = 1 resp. 2 |
| T = 3 | H - 1 | J | (q-1, 1, q) |
| T >= 4 | H | H | (1, ..., 1) |

For T = 1 the minimum mass is 0 but the minimum positive electorate is 2,
since one voter cannot tie all alternatives. For every q >= 4 the T >= 3
maxima lie strictly below q^2 - 4, so the universal maximizers are exactly
the two-level patterns (q-e, q+e) and their reversals, plus (1,3), (3,1),
(1,1,1,1) at q = 2 and (2,1,3), (3,1,2), (1,1,1,1,1,1) at q = 3.

## Relation to prior work

[Karpov and Karabekyan](https://arxiv.org/abs/2612.15764v1) introduce the
scoring-range problem and motivate scoring rules beyond Borda.
[Flowers](https://github.com/lflowers01/karpov-karabekyan-scoring-range)
specializes to the balanced three-valued vector (0, 1, ..., 1, 2), proves the
odd-m cases, and leaves the even-m case open in the final section of the
paper. This study answers that question for all even m.

## Files

- `PROOF_REPORT.md` is the standalone proof and audit report. Section 1
  defines the model and audits the original verifier. Section 2 proves the
  theorem for all q >= 2, with the level-separated maxima and every
  extremizer. Sections 3 and 4 record the companion checks, the scope of
  each check, and the independent verifier run.

- `verify_karpov_karabekyan_all_q_certified.py` is an independent verifier
  using only the Python standard library, integer arithmetic only, and no
  input files. It raises on failure instead of using assert, so no check can
  be silenced. It re-derives minima from ballots and sumsets, certifies the
  algebraic lemmas, and evaluates the full census of
  2,863,311,528 ordered patterns for even m = 4 to 32.

## Replay

Run from this directory:

```sh
python3 -I -B verify_karpov_karabekyan_all_q_certified.py
python3 -I -O -B verify_karpov_karabekyan_all_q_certified.py
python3 -I -B -W error verify_karpov_karabekyan_all_q_certified.py
```

All three modes exit 0 with empty stderr and byte-identical stdout of 659
bytes.

Stdout SHA-256:
`3dc9a35e441c6a4ee2c70d23f3bc002b3dfb503c9b52fafefc5db57b159b42ae`.
