# Erdős problem 934: local degree-sensitive bound and a spectral gap proof

[Erdős problem 934](https://www.erdosproblems.com/934) asks for the least edge count $h_t(d)$ that forces two edges at distance at least $t$ in every graph of maximum degree at most $d$. Thus $h_t(d)-1$ is the largest edge count of a graph in which every pair of edges has an endpoint pair at distance at most $t-1$. This directory proves an upper bound that depends on the degree of a chosen root vertex, and gives a second proof that the limsup of $h_t(d)/d^t$ stays strictly below $3/2$.

**Status: N1.** Independent refinement and alternate proof. The global form of the upper bound, the exact value $h_3(4)=71$, and a quantitative version of the strict asymptotic gap all appear in prior work cited below. What is new here is the degree-sensitive local form of the bound and a self-contained non-quantitative spectral proof of the strict gap.

## Results

* [Proof document](ERDOS934_LOCAL_BOUND_AND_SPECTRAL_PROOF.md). Theorem 1 bounds $m$ by $d_u R + (d + d_u/2)(d-1)^{t-1}$ for every non-isolated vertex $u$, where $R = \sum_{i=0}^{t-2}(d-1)^i$. This is strictly tighter than the global bound whenever the graph has a vertex of degree less than $d$. Equality holds for the odd graph $O_4$ and for odd cycles. Theorem 2 proves $\limsup_{d\to\infty} h_t(d)/d^t < 3/2$ for all $t \ge 2$ by a spectral fourth-moment argument. The proof gives no explicit gap.

## Prior art

The global bound $m \le |E(T_{t,d})| + \tfrac12 d(d-1)^{t-1}$ appears on page 9 of [Cambie, Cames van Batenburg, de Joannis de Verclos and Kang](https://arxiv.org/abs/2103.11898), immediately after their Proposition 13. The exact value $h_3(4) = 71$ follows from that page together with the lower bound in [Kumar, Mohar and Pragada (KMP26)](https://arxiv.org/abs/2607.02698), and was independently formalised in Lean by [Bitter Lemma](https://github.com/bitterlemma/erdos-934). A quantitative strict gap $m \le 3d^t/(2(1+4^{-(t-1)}/400))$ was proved by [Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-934-line-diameter/gap/) in December 2026. The two contributions claimed here are the arbitrary-root local refinement and the independent non-quantitative spectral proof.

## Replay

From this directory with Python 3.10 or later and the standard library only:

~~~sh
python3 -I -B verify_erdos934.py
python3 -I -O -B verify_erdos934.py
python3 -I -B -W error verify_erdos934.py
~~~

All three commands print identical output and exit 0. The verifier uses only integers and `fractions.Fraction`; there are no floating-point literals and no `assert` statements. It checks the known extremal graphs ($O_4$, the truncated Witt graph, projective-plane incidence graphs, cycle blow-ups), every step of the proof of Theorem 1 on all labelled graphs on six vertices, the algebra of Lemma 1 and Theorem 2 on rational grids, and fourteen negative controls. The projective-plane builder covers prime orders $q$ only (tested for $q \in \{2,3\}$); a primality guard rejects composite $q$.

## Files

| File | What it is |
|---|---|
| `ERDOS934_LOCAL_BOUND_AND_SPECTRAL_PROOF.md` | Full proofs of Theorem 1 and Theorem 2, with prior art attribution |
| `verify_erdos934.py` | Exact verifier, standard library only |
| `SHA256SUMS` | SHA-256 checksums of the files above |
