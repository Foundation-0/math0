# Erdős 23: graphs with no triangle and no 5-cycle lose at most N²/49 edges to a bipartition

For a finite graph G on N vertices, let D₂(G) be the fewest edges whose removal leaves a bipartite graph. [Erdős problem 23](https://www.erdosproblems.com/23) asks whether every triangle-free graph has D₂(G) ≤ N²/25. Erdős (1986, "Two problems in extremal graph theory", Graphs Combin. 2:189-190) conjectured more generally that odd girth at least 2k+1 gives D₂(G) ≤ N²/(2k+1)².

This is Conjecture 14.12 and reference [75] (p. 84) in Füredi and Simonovits, [arXiv:1306.5167](https://arxiv.org/abs/1306.5167).

This study settles the case k = 3 and proves a partial result for k = 2. The triangle-free conjecture itself stays open.

## Results

Lean proves these for every simple graph given as `(N : Nat) (adj : Fin N -> Fin N -> Bool)`, in `Erdos23EndToEnd.lean`:

* `Erdos23E2E.erdos_odd_girth_7_bipartization`: if G has no triangle and no 5-cycle, then D₂(G) ≤ N²/49. Having neither is the same as odd girth at least 7.

* `Erdos23E2E.c7_blowup_sharp`: the balanced blow-up of the 7-cycle on 7m vertices has neither, and D₂ = m² = (7m)²/49 exactly. So N²/49 cannot be improved.

* `Erdos23E2E.erdos23_low_c5_bipartization`: if G is triangle-free with at most N⁵/60000 five-cycles, then D₂(G) ≤ N²/25.

The proofs rest on finite certificates: seven cut inequalities and six positive semidefinite integer matrices for the first result, with a similar set for the third. Lean checks them over all admissible colourings of five sample points (`enumA_ok`, `enumB_ok`) and then converts them to statements about graphs.

That coverage does not depend on the 127-entry colouring table that the Python verifier lists.

## Checks

* `Erdos23EndToEnd.lean` has no imports, no `sorry` and no `native_decide`. It compiles on Lean 4.36.0 and 4.37.1, `leanchecker --fresh` accepts it, and `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

* `Erdos23Bounds.lean` holds the Gram, Bernstein and curve arithmetic used by the older triangle-free bound in the report.

* `verify_erdos23.py` re-checks the certificates in exact rational arithmetic (no floats). It gives the same output under `python3 -I -B`, `-I -O -B` and `-I -B -W error`. Run it with `python3 -I -B verify_erdos23.py`; it prints `ALL EXACT CHECKS PASSED`.

* The same script verifies an obstruction: a 38-weight order-six flag system on triangle-free graphs shows that the row family used here cannot prove a constant below 93/2000, since its minimum four-root ratio is 3728561333/80150983996 > 93/2000. This is not checked in Lean and says nothing about the conjecture itself.

## Prior work

I scanned 104 works that cite Füredi and Simonovits (via OpenAlex), arXiv:1306.5167, the erdosproblems.com page, Erdős, Faudree, Pach and Spencer (1988) and Balogh, Clemen and Lidický (2021). I found no proof for odd girth at least 7 or for the five-cycle threshold. A scan can miss papers, so this is a report of what I found, not a claim of priority.

## Not covered

* The triangle-free conjecture (N²/25) is open. The five-cycle result needs the cycle count to be below N⁵/60000.
* The case k ≥ 4 is open.
* The order-six obstruction and the link between the Bernstein coefficient lists and the original curve formulas are checked only in Python or not at all. [REPORT_ERDOS23.md](REPORT_ERDOS23.md) lists each item and its status.

## Files

* `REPORT_ERDOS23.md`: definitions, proofs and the scope table.
* `Erdos23EndToEnd.lean`, `Erdos23Bounds.lean`: Lean 4 files.
* `verify_erdos23.py`: exact verifier.
