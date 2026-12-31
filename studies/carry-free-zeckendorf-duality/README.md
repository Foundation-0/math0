# Carry-free rectangles in Fibonacci numeration

Choose two lists of distinct nonnegative integers. Every entry of one list must add to every entry of the other without a carry. How many pairs can the two lists supply?

In a window of 89 integers, the Fibonacci representation allows a rectangle of size 2 by 34. The best square is 8 by 8. The largest rectangle has 68 cells, and there are exactly 68 inclusion-maximal rectangles, counting both orientations and the two one-sided cases.

The same equality holds at every cutoff from four onward. A bijection explains it. In the construction attaining the bound, one input selects a starting colour. The other marks the gaps where the colour switches. The resulting pattern specifies one maximal rectangle.

## Reading the results

* [Findings](FINDINGS.md) states the bounds, the comparison with seven other systems and the limits of the novelty claim.
* [Proofs and experiments](PROOFS_AND_THEOREMS.md) gives the search history, constructive proof, counterexamples, reproduction instructions and data conventions.
* [Exact data](results.json) records the optima, witnesses, period tests and finite table statistics in one deterministic document.

## Reproduction

The search is single-threaded and uses exact integer arithmetic. The independent enumerator also uses rational intervals. The proof project pins its toolchain and has no package dependencies.

The [reproduction guide](PROOFS_AND_THEOREMS.md#reproduction) covers anonymous exploration, decoding, checking the saved data and replaying the proofs in a clean directory. The [checksum list](SHA256SUMS) covers every other distributed file.

## Scope

Chart names are hidden during scoring. The choice of representations, relations and window sizes is explicit. The proof establishes the Fibonacci result for arbitrarily large windows. Statistics for the other representations describe the stated finite experiments.
