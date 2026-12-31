# Tree evaluation and block simulation specification

This revision reconciles the source extraction with the executable tests. The source is [Ryan Williams, *Simulating Time With Square-Root Space*, version 1](https://arxiv.org/abs/2502.17779v1). The tree algorithm is attributed there to Cook and Mertz, *Tree Evaluation Is in Space O(log n · log log n)*, STOC 2024. The algebra below uses the exposition in Williams, Appendix A.

All comparisons concern the stated models.

## Source claims and parameter dependencies

| Location | Content |
|---|---|
| Theorem 1.1 | For time at least input length, deterministic multitape time t is contained in space O(√(t log t)). |
| Corollaries 1.2 and 1.4 | For space-constructible s at least input length, space s escapes time s^(2−ε) for every positive ε. Size-s bounded-fan-in circuits admit branching programs of size 2^O(√s polylog s). |
| Theorem 1.5 | With tape dimension j, the space exponent on t log t is 1−1/(j+1). |
| Lemma 2.1 | For constructible block length k between log t and t and constructible time t, the block-respecting conversion takes an extra tape and O(t) time. |
| Theorem 2.2 | Cook-Mertz tree evaluation with word width b, fan-in d and height h uses O(db + h log(db)) space, with logarithms bounded below by one. |
| Theorems 3.1 and 3.2, Claim 3.3 | The warm-up uses an oblivious two-tape simulation in O(t log t) steps and polylogarithmic-space edge lookup. For t at least n² it yields O(√t log t) space. |
| Claims 3.4 and 3.5 | With p fixed tapes and B time blocks, movement symbols in {−1,0,1} encode the graph in O(B) bits. Prefix sums give a head's block. Edge membership uses O(log t) extra bits. |
| Section 3.2 | A vertex gets control from the previous time block and data from the last writer on each tape or an initial source. Fan-in is at most 2p. Local replay checks the guesses and propagates failure. Height is O(B), word width O(k) for k at least log t. The resulting O(k+(t/k) log k) budget gives the main bound. |
| Corollary 3.6 | A logspace algorithm for tree evaluation would give a square-root simulation without the logarithmic factor in the radicand. This is conditional. |

The paper provides asymptotic bounds. Its constants for machine conversion, local replay, control and scratch cannot be recovered by assigning unit cost to each big-O term. The two-tape family in WILLIAMS_BLOCKS.md has its own exact count.

## Algebraic acceptance conditions

An invocation translates one designated block by the encoded node value, leaving all other blocks identical on return. An inverse invocation translates by its negative. Read-only gate values must be deterministic and defined on every grid input. Unfolding a DAG repeats a shared child once per use.

In Appendix A, a binary field of order Q gives Q−1 nonzero scales. Enumerate all scales once, for example by powers of a **primitive** generator. The unweighted sum extracts the constant for degree **strictly less than Q−1**. Degree Q−1 fails on the corresponding monomial. The implementation instead uses D+1 weighted probes, each invertible and with invertible pairwise differences.

This works over odd fields too. The binary shortcut of adding twice becomes subtraction on the inverse visit.

For bits grouped into m chunks of widths u_i, the tensor extension degree is bounded by D=d·∑(2^u_i−1). The equal-width estimate in the source uses approximately half the field bits per chunk. The implementation keeps the exact short last chunk and separately allows balanced partitions.

Ring coefficients modulo a power of two can be lifted to a polynomial extension, or the separate scalar algorithm can distribute finite differences without division.

## Falsifiable checks

1. Compare every audited return against the unchanged complement of its target on nonzero, wrapping and patterned tapes. Check the root against ordinary evaluation.

2. Reject wrong head histories including an early wrong guess. Check a nonlocal revisit, opposite scan directions and the final written blocks.

3. Include controller, output, path, counter and graph bits. minimise integer budgets including ceilings. Keep linear and log-squared comparisons on their specified workloads.

4. Check typed mutable rows against direct walks, a scrambled gather, a no-borrow pebbling game and a one-bit truncation. A lost bit can defeat restoration. There is no universal probability-one failure law.

5. Separate rereadable input from a one-pass prefix that must support arbitrary late queries. The typed table and the additive constraint field of the staged graph report are separate operators. The endpoint proofs cover the table.

The static disjoint allocation in the staged sibling report reserves separate columns for modules. The catalytic alternative allows temporary writes only while the owner is suspended. No learned extraction, hardware speed or accelerator memory claim is inferred.
