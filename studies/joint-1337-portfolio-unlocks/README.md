# Which extra distance changes a packing?

A set avoiding $1,3,4$ can occupy two sites in every seven. Forbid $7t$ as well and the best density drops to $2t/(7t+1)$. What surprised me was that moving the new distance two places in either direction gives precisely the same answer. We can even forbid all three at once. One extra unit in the last gap of a periodic packing pays for all three restrictions.

Joint work by **Cinna Davis and Ahraz Arifuddin**, building on [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) at [main `dadaaae8c`](https://github.com/1337isnot1337/solved-conjectures/tree/dadaaae8c4a91f953740c790566281c5850c27d4) and [research `31b04f4f4`](https://github.com/1337isnot1337/solved-conjectures/tree/31b04f4f4be3e6b5796200fa24d802bc22fbe113).

[Statements and proofs](THEOREMS_AND_PEEL.md) · [Open questions](FUTURE_BACK_UNLOCKS.md)

N0 marks inherited results, classical bounds and numerical controls. N1 marks deductions relative to the linked material. These are local comparisons. Priority in the wider literature remains open.

| Question | N0 input | N1 conclusion |
|---|---|---|
| Three distances | Character equality and the two gap tables | Two neighbours per winding suffice at every gap |
| Last exception | Pairwise interval intersection | Closed cutoff, complete even-gap list and arbitrarily late unique odd winners |
| Nonmixed packing | Two anchored counts | Forbidden multiples, every single extra distance for $1,3,4$ and simultaneous equality |
| Several possible periods | Finite interval inequality | Forced empty successor and $33/107\le\mu(\{1,50,57,58\})\le287/920$ |
| Second permanental compound | Malek’s transform and the uniform quotient | Sharp coefficient of the squared distance from uniformity, variance coefficient at least $7/20$ and a directed obstruction |
| Labelled permanents | Weighted Saxton–Yu theorem and covering recursion | Deletion bounds and the sharp two-row minimum $\lfloor(c+2)^2/4\rfloor$ |
| Unequal grids | Finite-grid footprint and the Boolean cover theorem | Capacity criterion, fibre bound and sharp mixed covers from affine permutations |

The two packing arguments share the same count of consecutive equality blocks. In the matrix questions the sum of the degree-two permanents is exactly the uniform bilinear form up to scale, while a labelled permanent is a squarefree coefficient. Neither identity supplies a spectral estimate for signed support.

## Reproduction

From this directory with Python 3.11 or later, using only the standard library, run

```sh
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"
do
  python3 $flags verify_1337_portfolio_unlocks.py
  python3 $flags verify_sop27_1337_portfolio_peel.py
  sha256sum -c SHA256SUMS
done
```

The [first verifier](verify_1337_portfolio_unlocks.py) writes the [first certificate](PORTFOLIO_1337_UNLOCKS_CERT.json). Its controls include 6,483 rotation comparisons, 199 doubly stochastic matrices and 27,136 coefficient identities. The independent N0 check of 35 facets uses [farilyaz’s numerical witnesses](https://github.com/1337isnot1337/solved-conjectures/blob/5b5d3ef7d80a9c5c6e4fd2938e6227fe660576cd/results/searles-counterexample/witnesses.csv) under the [upstream licence](UPSTREAM_LICENSE.txt).

The [second verifier](verify_sop27_1337_portfolio_peel.py) recomputes the [second certificate](SOP27_1337_PORTFOLIO_PEEL_CERT.json), writing it if absent and requiring byte equality if present. Pass `--check FILE` to compare a separate copy. It tests 22,260 even-gap pairs, 1,688 full parity rectangles, 84 forbidden sumsets, 328 matrix and reflection choices and 19,116 column multisets. The finite checks complement the general arguments. Those arguments take the linked three-distance, nonmixed and weighted nonvanishing results as inputs.
