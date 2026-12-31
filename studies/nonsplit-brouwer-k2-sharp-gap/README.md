# Sharp Brouwer gap at k = 2 for graphs that are not split

This study proves a sharp bound for a question about graph spectra. Every graph has a list of numbers called its Laplacian eigenvalues. Brouwer's conjecture says that the sum of the two largest is at most m + 3, where m is the number of edges. For graphs that are not split graphs, the sum stays below m + 3 by a fixed amount, and the study finds the best such amount: 2 - sqrt(2).

The full argument is in [PROOF_NONSPLIT_BROUWER_K2.md](PROOF_NONSPLIT_BROUWER_K2.md). It is computer assisted.

## Theorem

All graphs are finite and simple. A graph is split if its vertices divide into a clique and an independent set. Let S_2(G) be the sum of the two largest Laplacian eigenvalues of G and set gap_2(G) = m(G) + 3 - S_2(G).

**Every non-split graph G has gap_2(G) > 2 - sqrt(2).** The constant cannot be improved: inf { gap_2(G) : G non-split } = 2 - sqrt(2), and the infimum is not attained. It is the limit of gap_2 along the 4-cycle with p pendant vertices attached to one vertex, as p grows.

## Prior art

- Haemers, Mohammadian and Tayfeh-Rezaie [proved the case k = 2](https://doi.org/10.1016/j.laa.2009.03.038) of Brouwer's inequality. The proof uses it as an input.

- Kothari and Tudose [announced the inequality for all graphs and all k](https://arxiv.org/abs/2606.12197) (preprint). Nothing here claims that result.
- Zheng, Chang and Li computed the characteristic polynomial of the 4-cycle with pendant vertices in [Lemma 3.3 of their paper on unicyclic graphs](https://doi.org/10.1186/s13660-015-0794-1). The upper bound 2 - sqrt(2) follows from it.

- Cooper's [work on cones](https://doi.org/10.1016/j.laa.2020.12.028) gives the join identity used in the proof.

The new part is the lower bound: a constant that does not depend on the graph size, with its exact value. A bounded literature search found no earlier statement of it. That reports the search and does not prove priority.

## Scope

- The proof bounds the three largest degrees by hand. A finite search then rules out every remaining graph.

- The search is `work/bfs_exact.cpp`. Every pruning decision rests on exact integer arithmetic, and floating point only suggests where to look. It finished with no uncertified graph and no graph left at 43 edges.
- The trusted base is that program, the compiler and the hardware. The program is not formally verified.

- `BrouwerSharpBounds.lean` formalises only the algebraic core: the two-hub inequality, the cone identity and the integer thresholds. It has zero imports and no `sorry`. It does not formalise the theorem.
- The result is for k = 2 only. Larger k is not treated.

## Files

- `PROOF_NONSPLIT_BROUWER_K2.md`: the proof, with the search described in Section 9.

- `BrouwerSharpBounds.lean`: Lean 4 source, 8 axiom checks (7 depend on `propext` only, 1 on nothing).
- `test_nonsplit_gap.py`: exact checker using `int` and `Fraction` only. It rechecks the hand lemmas, the certificate hashes and totals, and an independent replay of the search up to 9 edges.

- The checker also re-certifies each of the 421 undecided graphs as an exact tie, m - S_2 = 2 - sqrt(2). Two negative controls, a theta graph and two disjoint copies of P4, are rejected because their two largest eigenvalues coincide.

- `work/bfs_exact.cpp`: the exhaustive search.
- `work/cert_exact.txt`: its output. It ends with `CERTIFIED`.

- `SHA256SUMS`: checksums of all files in this folder.

## Reproduction

Run from this folder. The search takes about one minute on 16 cores.

```bash
sha256sum -c SHA256SUMS
lean BrouwerSharpBounds.lean
python3 -I -B test_nonsplit_gap.py
g++ -O3 -std=c++20 -Wall -Wextra -Werror -pthread -o bfs_exact work/bfs_exact.cpp
./bfs_exact 29 11 5 80 > cert_new.txt
cmp cert_new.txt work/cert_exact.txt
```

Lean 4.36.0 was used. The Python checker needs Python 3.10 or later and the standard library, and takes under a minute. The search output is deterministic.
