# Erdős #1073

Open. Let $A(x)$ count the composite $u<x$ dividing $n!+1$ for some $n\ge1$. Is $A(x)\le x^{o(1)}$? Neither answer is settled here. What follows is an unconditional upper bound of order $x/\log x$, an exact reduction of the question to semiprimes inside polynomial windows, and two independent complete enumerations through $10^{12}$ that reproduce a list Bhav Jain had already published. A global bound $O(x^{1/2})$ does **not** follow from the range of the witness alone, and there is no proof here of $O(x^c)$ for any fixed $c<1$.

Write $F_n=n!+1$ and $U$ for the set counted without the cutoff; permitting $n=0$ changes nothing since $0!+1=2$. Every prime $p\mid u\mid F_n$ exceeds $n$, otherwise it divides $n!$, so for composite $u$ one has $(n+1)^{\Omega(u)}\le u\le F_n$ and only $n<\sqrt x$ matter. Every composite divisor of a member of $U$ is again in $U$. The [problem page](https://www.erdosproblems.com/1073) and the [teorth registry](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml) list the problem as open.

## Prior work

A [July working report](https://www.erdosproblemaday.com/report/1073) gives a density bound of order $x/\log\log x$. Jain's [December 2026 preprint](https://zenodo.org/records/25141004) already gives $O(x/\sqrt{\log x\,\log\log x})$, the complete list of qualifying $u<10^{12}$ and a heuristic against the conjecture; the [corrected heuristic](https://aixiv.online/abs/2612.04324) predicts $(16+2\sqrt2)\sqrt x/\log^2x$, which would make the answer negative. The census below is an independent re-derivation of Jain's list, not a new one. Earlier public reductions separated Wilson-type semiprimes from the rest and reduced the complement to squares and triples; the triangle estimate below removes the separate triple hypothesis. No priority is claimed for anything here.

## Reduction to semiprimes in polynomial windows

Let $B(x)$ count the members of $A(x)$ with $\Omega(u)=2$, **squares included**, and for fixed $K$ let $B_K(x)$ count only those semiprimes having a witness $n$ with $u\le n^K$. Then

$$
A(x)=x^{o(1)}\iff B(x)=x^{o(1)}\iff \forall K,\ B_K(x)\le x^{o(1)},
$$

and the Dirichlet series of $U$ and of its semiprimes converge at exactly the same positive real exponents, endpoint included ([Lean](lean/Dirichlet.lean), [polynomial windows](lean/Scale.lean), [proof](methods/semiprime-exponent.md)). The mechanism is short. Put $a_{ij}=\mathbf 1_{ij\in U}(ij)^{-s/2}$ over pairs of primes; if the semiprime mass $M=\sum b^{-s}$ is finite, every qualifying triple $ijk$ contributes to $\sum a_{ij}a_{jk}a_{ki}\le(2M)^{3/2}$ by two applications of Cauchy–Schwarz, and no common witness for the triangle is needed. Removing two prime factors from a longer modulus leaves a composite cofactor still in $U$, which closes a self-bounding inequality for the partial masses. Finally $\omega(F_n)\le n$, so semiprimes without a witness in the window $u\le n^K$ have mass at most $\sum n^{2-Ks}$, which converges once $Ks\ge4$. A disproof therefore needs polynomially many **distinct semiprimes** along a subsequence inside one fixed polynomial window; higher products cannot supply a counterexample on their own.

## An unconditional $x/\log x$ bound

With $L=\log x$ and $\ell=\log L$,

$$
A(x)\le\log(8/5)\,\frac{x}{L}+O\!\left(\frac{x\ell}{L^2}\right),\qquad A(x)-B(x)\ll\frac{x\ell^2}{L^3}.
$$

The order bound $A(x)\ll x/\log x$ holds with the explicit constant $2+8\cdot10^6e^{30}$ for every integer $x\ge2$ by an [elementary argument](methods/log-bound.md) that is fully formalized in [Upper.lean](lean/Upper.lean). The sharper constant $\log(8/5)$ is a paper proof ([analytic note](methods/upper.md)) that uses the prime number theorem; nothing asserts it is optimal.

The constant comes from splitting by the least prime. For $W(p)=\{n<p:p\mid F_n\}$, interior visits in a block of length $H$ with neighbouring gaps $a,b$ satisfy two polynomial congruences, $\prod_{i<a}(n-i)\equiv1$ and $\prod_{j=1}^{b}(n+j)\equiv1\pmod p$, whose integer resultant is nonzero and at most $H^{10H^2}$ ([gap bound](notes/gaps.md), [Gaps.lean](lean/Gaps.lean)). This gives $\sum_{P\le p<2P}|W(p)|\le256P^{8/5}$, and [Average.global_semiprimes](lean/Average.lean) shows that semiprimes with a prime factor at most $Y$ number at most $1024Y^{13/5}$, without any bound on the other factor. That is a power saving for $P^-(u)\le x^{5/13-\delta}$; the remaining pairs $x^{5/13}/L<p\le\sqrt x$ contribute $\int_{5/13}^{1/2}dt/(t(1-t))=\log(8/5)$ by partial summation. Rankin's inequality handles small indices separately: witnesses $n\le L^b$ give a fixed power saving, and $n\le L$ gives $x^{o(1)}$ ([Rankin.lean](lean/Rankin.lean)).

## Lower bounds and families

Wilson's theorem makes $F_{p-1}$ composite for $p\ge5$, so $A(x)\gtrsim\log x/(\log\log x)^2$. Reflection, $p=n+j+1\mid F_n\iff j!\equiv(-1)^j\pmod p$, gives two further families ([notes](notes/families.md), [OddFamily.lean](lean/OddFamily.lean)): an odd-index family whose count adds to the Wilson count, and unboundedly many even $n\equiv2\bmod6$ with $n+1$ composite carrying semiprimes $pq\mid F_n$, $p,q\equiv2\bmod3$. Neither places both primes at polynomial size in $n$. The linear families $q=3n+1$ and $q=4n+1$ are impossible by finite-field power sums ([exclusions](methods/elementary-exclusions.md), [Exclusions.lean](lean/Exclusions.lean), [Quarters.lean](lean/Quarters.lean)). A direct route to a negative answer would be polynomially many primes $p\le Y$ each admitting a prime $p<q<p^2$ with $(q-p)!\equiv1\pmod q$; nothing here shows such primes exist.

## The census through $10^{12}$

Two exhaustive searches that start from the cutoff alone and share no code or prime tables enumerate **all** pairs $(u,n)$ with composite $u<10^{12}$ and $u\mid F_n$. [Oracle A](compute/prime.cpp) bounds each prime by $q(n+1)<x$, iterates factorial residues forward, lifts to prime powers and [combines multisets](compute/combine.py) per index; [Oracle B](compute/reflected.c) scans Wilson tails backwards to $\lfloor\sqrt{x-1}\rfloor$, builds small cofactors and attaches the single possible large prime through a separate segmented sieve. Both outputs ([A](compute/pairs_1e12.txt), [B](compute/reflected_1e12.txt)) have SHA-256 `2c8ccdcf7fc248f08dd45b47b1bd58d76d6f2258cfb5c7625a048e181a05f320` and are byte-identical to [Jain's published list](https://github.com/BhavJain07/open-problems-results/blob/main/results/erdos-1073/data/u_1e12.txt), including the 39 terms with a prime factor at least $355{,}000{,}000$ where Jain reports incomplete coverage by his second search. A [third program](compute/direct.cpp) re-derives every listed modulus's witnesses directly; the first 4,562 terms match the OEIS b-file of [A256519](https://oeis.org/A256519) ([data/b256519.txt](data/b256519.txt)). Algorithm proofs and overflow bounds are in [compute/README.md](compute/README.md).

| Strict cutoff | $A(x)$ | Semiprimes incl. squares | $\Omega=3$ | $\Omega\ge4$ |
|---:|---:|---:|---:|---:|
| $10^6$ | 131 | 113 | 16 | 2 |
| $10^8$ | 719 | 689 | 23 | 7 |
| $10^{10}$ | 4,562 | 4,490 | 64 | 8 |
| $10^{11}$ | 11,602 | 11,476 | 118 | 8 |
| $10^{12}$ | **29,985** | 29,765 | 208 | 12 |

Every one of the 29,985 moduli has exactly one witness in this range, over 23,071 distinct indices. Seven semiprimes are squares, $(p,n)\in\{(5,4),(11,5),(13,12),(47,23),(71,7),(563,562),(613,229)\}$. In the polynomial windows, $B_3(10^{12})=28{,}308$ and $B_{10}(10^{12})=29{,}765=B(10^{12})$; the largest exponent needed is $K=10$, for $537913\cdot1000357$ at $n=17$ ([classification](data/structure.py), [log](data/structure.log)). These finite observations cannot replace the quantifier over all fixed $K$.

## Lean scope

Seventeen modules (Lean 4.33.1, Mathlib v4.33.1, entry point [Erdos1073.lean](lean/Erdos1073.lean)) build with `lake build` RC=0 and replay with `lake env leanchecker --fresh -v Erdos1073` RC=0 ([results](lean/results.log), [checker](lean/checker.log), [build and axiom report](lean/build.log)). Every printed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, with no placeholders and no `native_decide`.

| Statement | Declaration |
|---|---|
| Witness bound, Wilson lower count, reflection, pair criterion | [Erdos1073Partial](lean/Erdos1073Partial.lean) |
| Equal Dirichlet exponents for $U$ and its semiprimes; equivalent subpower bounds | `Erdos1073.mass_iff`, `Erdos1073.erdos1073_iff` ([Dirichlet.lean](lean/Dirichlet.lean)) |
| Equivalence with every fixed polynomial window | `Erdos1073.polynomial_iff` ([Scale.lean](lean/Scale.lean)) |
| Explicit $x/\log x$ bound | `Erdos1073.global_upper` ([Upper.lean](lean/Upper.lean)) |
| Initial segments and polylogarithmic indices | `Erdos1073.rankin_segment`, `Erdos1073.rankin_polylog` ([Rankin.lean](lean/Rankin.lean)) |
| Fixed gap pairs; semiprimes with a small prime factor | `Gaps.sum_centers`, `Average.global_semiprimes` |
| Cubic and three-block incidence estimates | `Incidence.cubic`, `Incidence.triples` |
| Odd-index lower bound; even non-Wilson pairs | `OddFamily.combined_lower`, `OddFamily.even_pair` |
| Thirds and quarters exclusions | `Erdos1073.thirds_excluded`, `Erdos1073.quarters_excluded` |

The prime number theorem and Stirling asymptotics, the final dyadic summations behind $\log(8/5)$ and $x\ell^2/L^3$, and the census itself are outside Lean. The formal statements neither assume nor prove an answer to #1073.

## Where it stops

A single index with $n^{1-o(1)}$ distinct primes of size $O(n)$ dividing $F_n$ would already give $n^{2-o(1)}$ semiprimes below $O(n^2)$, and the size and roughness constraints on $F_n$ allow that many small primes; replacing $F_{P-1}$ by the product of the primes in $[P,2P)$ satisfies every inequality used and supplies order $P^2/\log^2P$ pairs. So the upper-bound method cannot reach a fixed power saving without new arithmetic input about $n!+1$. A sufficient extra hypothesis for $A(x)\le x^{1/2+o(1)}$ is that, for each fixed $K$, $F_n$ has $n^{o(1)}$ prime divisors below $n^K+1$; it is also necessary for a subpower result, but does not by itself give the joint rarity across indices. No usable estimate came out of GRH, abc or Elliott–Halberstam: progressions in the prime leave a factorial target that moves with the prime, abc bounds the radical of $n!F_n$ from below, and per-modulus exponential-sum errors of size $\sqrt p$ swamp the main term $(p-1)/pq$. The question that remains is precise: for some fixed $K\ge3$ and $\delta>0$, do arbitrarily large $x$ admit at least $x^\delta$ distinct semiprimes $pq<x$ with $pq\mid n!+1$ and $pq\le n^K$ for a common $n$? Yes disproves the conjecture; no proves it.

## Reproduction

`bash check.sh` (under a minute on Linux with GCC, OpenMP and Python 3) verifies [SHA256SUMS](SHA256SUMS), compiles the three programs, and in each of `python3 -I -B`, `-I -O -B` and `-I -B -W error` replays the [audit and 39 negative controls](compute/audit.log), rebuilds the full $10^{12}$ list from the prime-hit certificate, reruns the [167 small-cutoff comparisons](compute/boundaries.log) against exact unreduced factorials and the census classification, then scans the sources for floating point, bare `assert` and bytecode caches ([log](parity.log)). The prime-hit certificate [compute/prime_1e12.hits](compute/prime_1e12.hits) (4.0 MB, columns `n q v`) is the intermediate output of Oracle A.

The full searches are heavier: `bash compute/run.sh` regenerates both $10^{12}$ lists (each search runs under a 30-minute cap, with ten OpenMP threads on an 8-core x86-64 laptop using AVX-512 IFMA) and `bash compute/parity.sh` repeats the three compiler and Python modes, regenerating both searches at $10^{10}$ ([log of the recorded run](compute/parity.log)). `bash lean/replay.sh` rebuilds and replays the Lean modules (run `lake exe cache get` in `lean/` first; the fresh kernel replay took about ten minutes on the same laptop).

Each analytic bound has a single written proof unless it is listed in the Lean table. No claim of priority is made.
