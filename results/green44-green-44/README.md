# Green's Problem 44 as formalized fails at N = 100000 for a degenerate reason (the statement has no "N sufficiently large" hypothesis)

**Classification:** Misformalization found (upstream statement does not match the problem)  
**Area:** Number theory  
**Source problem:** Ben Green's 100 open problems, #44  
**Date:** 2026-10-17

## Result

Green's Open Problem 44 (from Erdős 1980, Section 6, Problem 3): sieve [N] by removing half the residue classes mod p_i, for primes 2 ≤ p_1 < ... < p_1000 < N^{9/10}. Does the remaining set have size at most N/10? The formal statement Green44.green_44 says yes: for all N, all strictly increasing p : Fin 1000 → ℕ of primes with p_999^10 < N^9, and all A_i ⊆ ZMod p_i with |A_i| = ⌊p_i/2⌋, the set {x ∈ [1,N] : x mod p_i ∉ A_i for all i} has 10·|remaining| ≤ N. We prove the negation. Counterexample: N = 100000, p_0 < ... < p_999 the 1000 consecutive primes 20011, ..., 30161, and A_i the upper half {⌈p_i/2⌉, ..., p_i − 1} of the residues mod p_i. The witness works only because N is small: here N^{9/10} ≈ 31623 is above N/5 = 20000, so 1000 primes fit between N/5 and N^{9/10}, every x ≤ 10005 lies below half of each of them and avoids the upper-half classes, and exactly 10005 > N/10 numbers survive. Once N ≥ 5^10 ≈ 9.8·10^6, N^{9/10} ≤ N/5, so no admissible prime exceeds N/5 and this block construction is impossible. The proof therefore says nothing about Green's question, which concerns large N. That question has separately been answered in the negative (Price and GPT-5.4 Pro; Erdős Problem #1202) by a construction for large N, which this file does not formalize.

## Verification

The Lean file [`lean/Math0/GreensOpenProblems/Green44_green_44.lean`](../../lean/Math0/GreensOpenProblems/Green44_green_44.lean) refutes (proves the negation of) the upstream statement [`Green44.green_44`](https://github.com/google-deepmind/formal-conjectures/blob/c77fdd446d23539302aa73bcfae4a9fa962b8382/FormalConjectures/GreensOpenProblems/44.lean) (formal-conjectures at commit `c77fdd4`, upstream category `research open`). Its final command `#math0_refutes` checks that our theorem's type is syntactically identical to the upstream statement (negated) and that the proof uses no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Notes

Reclassified on 30 Nov 2026 from "Independent formal proof" to "Misformalization found": the Lean proof settles the upstream statement only through the small-N degenerate case described in the summary, which is this catalog's definition of a misformalization. The LeftToSolve maintainers flagged a disproof by the same block construction (their PR 1457, 27 Nov 2026) as misstated for this reason. Upstream, formal-conjectures issue #6702 and the open PR #8125 propose marking green_44 as false, citing Price's large-N construction (a witness at N = 10^12 with primes in (10^9, 10^9 + 50000]). The statement at the pinned commit `c77fdd4` and on upstream main (checked 30 Nov 2026) is unchanged, so the refutation still checks.

Sources:
- Erdős, "A survey of problems in combinatorial number theory", Ann. Discrete Math. 6 (1980) 89-115, p.107, §6 Problem 3 (scan at https://users.renyi.hu/~p_erdos/1980-03.pdf).
- B. Green, 100 Open Problems, Problem 44 (https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf, Dec 2025 version; no update recorded).
- Erdős Problem #1202 (https://www.erdosproblems.com/1202): "resolved in the negative by Price and GPT-5.4 Pro". It identifies the problem with Green #44. Last edited 2026-04-12; local DB marks it solved on 2026-04-04. Write-up: https://www.overleaf.com/read/qyhdmrchqnvb.
- #1202 forum thread (https://www.erdosproblems.com/forum/thread/1202): Z. Hunter and T. Bloom, 16-17 Apr 2026, on large-sieve bounds and refinements.
- Justin Sun Prize catalog entry JSP-001007 (TheJustinSunPrize/awards, problems/catalog-1001-1022.md): "Solved, Price and GPT-5.4 Pro".
- Existing Lean formalization: github.com/tester-lean/awards @ f26433803cfbd924569aebbdcc1c39321ecb9971, submissions/jsp-001007. Theorems JSP001007.green44_counterexample (every k ≥ 1, all large N, more than N/10 survivors, p^10 < N^9, |A_i| = (p-1)/2) and JSP001007.not_green44_conjecture. Submitted as https://github.com/TheJustinSunPrize/awards/issues/104 on 2026-09-16; pending and unreviewed. Its header cites formal-conjectures Green44.

(Abridged.)

## Citation

```bibtex
@misc{math0:green44-green-44,
  author       = {{math0}},
  title        = {{Green's Problem 44 as formalized fails at N = 100000 for a degenerate reason (the statement has no "N sufficiently large" hypothesis)}},
  howpublished = {\url{https://github.com/Foundation-0/math0/tree/main/results/green44-green-44}},
  note         = {Produced by Claude (Anthropic); Lean-verified},
  year         = {2026}
}
```
