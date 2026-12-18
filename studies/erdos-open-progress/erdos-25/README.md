# Erdős #25

Open. Neither a proof for arbitrary residues nor a counterexample was obtained. The positive result is an upper logarithmic density theorem with an explicit estimate on the exceptional scales, proved under a compatibility hypothesis on the earlier congruences; a construction shows that the extra logarithmic factor in its single-modulus bound cannot be removed, while leaving open whether such losses can accumulate. The arguments are written mathematics with exact finite checks and a small Lean development covering structural lemmas only. They have not been formally verified in full or externally refereed.

## Main results

For a set $D$ of moduli with one residue $a_q$ per modulus, $A$ is the set of positive integers that avoid every delayed class $B_q=\{m\ge q: m\equiv a_q \bmod q\}$, and the question is whether $L_A(X)=(\log X)^{-1}\sum_{m\in A,\,m\le X}1/m$ converges. Let $e_q$ be the periodic density of first removals by $q$, $d_q=qe_q$, $\delta=1-\sum_q e_q$ and $\ell_q=\log(2q)$. Without any assumption, $\limsup L_A(X)\le\delta$.

**Hypothesis (H).** For each $q$ with $e_q>0$, the earlier classes that meet the full class of $q$ are pairwise compatible. A common profinite phase satisfies this, and so do disjoint classes; the classes $0 \bmod 2$ and $1 \bmod 4$, which both meet $0 \bmod 5$, violate it.

| Scope | Result | Proof |
|---|---|---|
| Each first removal, under (H) | $\sum_{m\le X,\ m\in E_q}1/m \ll e_q(\log 2X+\ell_q b_q)$ with $b_q=1+\min\{\log(1/d_q),\log(1+\ell_q)\}$ and an absolute constant | [Sections 3–4](PROOFS.md#3-quotients-and-the-uniform-upper-sieve), [the upper sieve](downset.md) |
| Limsup, under (H) | $\limsup L_A(X)=\delta$, the limit of the finite-prefix densities. For each $\eta>0$ the indices $j$ for which some $X\in[\exp(2^j),\exp(2^{j+1})]$ has $\lvert L_A(X)-\delta\rvert>\eta$ have finite $\sum 1/j$. | [Section 4](PROOFS.md#4-proof-of-the-theorem) |
| Convergence, under (H) | $L_A(X)\to\delta$ when $\sum_{q\le X}e_q\ell_q b_q=o(\log X)$, in particular when $\sum_q e_q\log(1+\ell_q)<\infty$, or when the quotient tests have thin prime support. A power gap $q\le m^{1-\epsilon}$ never contributes a persistent excess. | [Sections 4–5](PROOFS.md#5-additional-convergence-criteria) |
| Arbitrary residues | With $f_q\ge e_q$ the least new density of $q$ over compatible predecessor subsets (a finite minimum), $\sum f_q<\infty$ gives the limsup equality and the exceptional-band bound, and the analogous $o(\log X)$ condition on $f_q$ gives convergence. Under (H), $f_q=e_q$. | [Section 5](PROOFS.md#measuring-the-loss-from-incompatible-predecessors) |
| Sharpness for one modulus | With all primes through $q$ and suitable compatible labels, $\sum_{m\le q^2,\,m\in E_q}1/m\gg(\log\log q)/q$ while $e_q\log(q^2)\asymp 1/q$, so a bound $\ll e_q\log 2X$ per first removal is false. This refutes a proposed estimate, not the conjecture. | [Section 6](PROOFS.md#6-sharpness-for-one-modulus) |
| Counterconstructions | Bounded-quotient deletions cost at most $H_K\mu(U_F)$ in normalized harmonic mass for any finite family, which rules out the small-total-measure route; the exact missing input for an alternating-epoch counterexample is isolated. | [Section 7](PROOFS.md#7-counterconstruction-analysis) |

### How the bounds work

* The first removals $E_q$ partition the deleted integers and are periodic beyond a finite segment, so each fixed prefix has survivor logarithmic density $1-\sum_{\rm prefix}e_q$ up to $O(1/\log X)$, which already gives $\limsup L_A\le\delta$.
* Under (H), along $m=a_q+qt$ each earlier test becomes a quotient congruence $t\equiv B \bmod v_r$ with $v_r=r/\gcd(r,q)$. Dropping tests with a prime factor above $T$ leaves a decreasing valuation condition, and a uniform upper sieve bounds its count on any interval of length $T$ by $T$ times its probability under independent geometric prime exponents. The discarded large primes cost the factor $\prod_{p>T}(1-1/p)^{-1}$, which is where the extra $\log\log$ term in $b_q$ comes from.
* Summing over dyadic ranges of the quotient gives the per-modulus bound; grouping the moduli by the size of $\ell_q$ and convolving with a geometric kernel turns $\sum_i\theta_i\le1$ into the finite $\sum 1/j$ over exceptional bands.
* The sharpness construction chooses random labels $b_p\in\{\lceil\sqrt p\rceil,\dots,p-1\}$ so that small quotients $t\equiv1 \bmod 210$ escape every earlier prime with probability $\gg1/\log 2t$, and takes the lexicographically first maximizing labelling.

### What remains

The theorem permits infinitely many exceptional bands, so it cannot by itself give the limit: a summable sequence such as $\theta_{2^k}=2^{-k}$ does not force $i\theta_i\to0$, though no sieve realizing such a sequence is known. Without (H) the earlier tests may exclude several residues at one prime, and the decreasing valuation condition behind the sieve has no justification. A counterexample by alternating epochs would follow from finite families of arbitrarily large moduli and arbitrarily small total measure whose delayed deletions reach a fixed fraction $c\log Y$ at some cutoff; the bounded-quotient bound shows such families need unbounded quotients, and no such family is constructed here. Unrestricted convergence and an infinite counterexample both remain unresolved.

## Exact experiments and verification

Run from this directory with Python 3, and optionally Lean 4.37.1:

~~~sh
./replay.sh
./replay.sh --lean
~~~

The driver regenerates the input corpus, runs both oracles and the audit under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, requires byte-identical transcripts across the three modes and byte-identical oracle outputs equal to [results.json](results.json), and fails on cached bytecode. The transcript is [logs/replay.txt](logs/replay.txt).

| Check | Scope |
|---|---|
| [oracle_a.py](oracle_a.py) | Scans each integer directly and computes periodic fractions by conditioning on one prime digit at a time. |
| [oracle_b.py](oracle_b.py) | Generalized CRT inclusion–exclusion with integer weights scaled by $\operatorname{lcm}(1,\dots,600)$; shares no code with oracle A. |
| [cases.py](cases.py), [audit.py](audit.py) | 4,066 input rows (3,031 globally compatible lists, $X\le600$, at most eight moduli in $[1,30]$, signed representatives). The audit compares the two outputs, rejects 32 output mutations and 36 deliberately wrong mathematical answers in each oracle's results, and scans all four sources for float literals, true division and bare assertions. Each oracle's self-test also rejects its own malformed-input suite (37 and 38 cases). |
| [lean/Sieve25.lean](lean/Sieve25.lean) | Activation, gcd cancellation and the finite-phase quotient test, avoidance under passage to a divisor, exactness of dropping nonsmooth tests for a smooth residual, uniqueness of the first divisor, and a scaled integer harmonic bound over dyadic ranges. Core Lean only (imports `Init`). [lean/check.sh](lean/check.sh) is meant to build it and replay it with `leanchecker --fresh`, but no log of a run is committed (`*.log` is ignored by git) and no CI job builds this project, so this file is not replayed by anything in this repository. A text search finds no `sorry`, `admit`, `native_decide` or `axiom` in it, but that it compiles, and that `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`, is unverified until someone runs the script. |

The finite checks test the exact quantities in the theorem, including the identity (8) of [Section 5](PROOFS.md#5-additional-convergence-criteria); they do not verify infinite limits. The analytic sieve, probability bounds, limiting arguments and the conjecture itself are outside the Lean formalization.

## Problem record and prior work

See the [problem page](https://www.erdosproblems.com/25), the [forum thread](https://www.erdosproblems.com/forum/thread/25) and the [formal declaration](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/25.lean). [Chojecki](https://www.ulam.ai/research/erdos25.pdf) supplies the first-removal decomposition, special cases and a quotient-sieve strategy. [Wang](https://github.com/ShouqiaoW/erdos/blob/main/486/paper.pdf) treats #486 with repeated moduli bearing many different residues, and explicitly does not resolve #25. [Mian and Siddique](https://github.com/ibrahimmian36/Triarius/blob/main/main.tex) give a profinite reduction and further regimes, and the [independent notes on #25](https://erdosproblems.ai/wiki/research/erdos_25/independent/bounded_quotient_blocks_and_recentering) contain the bounded-quotient obstruction and the translation example used in Section 7. Public searches found no resolution, within the limits of their indexing. No claim of priority is made.
