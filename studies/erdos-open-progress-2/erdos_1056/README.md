# Erdős #1056

Open · 18 December 2026

No proof or disproof for all $k$ was obtained. The results below are an infinite construction with prescribed equal block lengths, an obstruction showing that blocks of bounded length cannot carry the problem, and a growing upper bound on the largest factorial fibre for almost all primes. None of them decides whether the fibres are unbounded.

## Exact question

The statement on [erdosproblems.com/1056](https://www.erdosproblems.com/1056):

> Let $k\geq 2$. Does there exist a prime $p$ and consecutive intervals $I_1,\ldots,I_k$ such that $\prod_{n\in I_i}n \equiv 1\pmod{p}$ for all $1\leq i\leq k$?

The question is whether this holds for **every** $k$. Noll and Simmons asked equivalently whether $q_1!\equiv\cdots\equiv q_k!\pmod p$ with $q_1<\cdots<q_k$ has solutions for arbitrarily large $k$. See also the [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1056.lean). The intervals are read as adjacent; without adjacency the blocks $[2+jp,p-2+jp]$ answer it trivially. With adjacency the question is exactly whether
$$
M(p)=\max_{r\ne0}\#\{1\le n<p:\ n!\equiv r\pmod p\}
$$
is unbounded over primes ([reduction](REDUCTION.md)). Allowing the index $0$ changes $M(p)$ by at most one.

## Main results

| Result | Proof |
|---|---|
| For **every** $d\equiv6\pmod{12}$ there is a prime $p\equiv3\pmod4$, $p\ge2d+7$, dividing $(2d-1)!!-2^d$, at which $m=(p-1)/2$ gives $(m-d)!\equiv m!\equiv(m+d)!\equiv\pm1$: two adjacent central unit blocks of the prescribed length $d$, extended by Wilson's theorem to five equal factorials (sign $+1$) or four (sign $-1$). | [Central blocks](CENTRAL.md#every-d6pmod12-occurs), Lean |
| Exact criterion: for a set $E$ of even $d\ge4$, every prime divisor of $\gcd_{d\in E}\big((2d-1)!!-2^d\big)$ has $M(p)\ge2\lvert E\rvert+1$, and conversely for this centred pattern. With $E=\{1014,1718,2564,2584\}$ the gcd is the prime $5171$, giving the nine equal factorials $n!\equiv1$ at $n=1,21,867,1571,2585,3599,4303,5149,5169$; a direct scan gives $M(5171)=9$. | [Theorem 1](CENTRAL.md#the-sequence-a_d), [example](CENTRAL.md#nine-hits-modulo-5171) |
| For distinct finite $S,T\subset\mathbb Z$ the polynomials $\prod_{s\in S}(X+s)-1$ and $\prod_{t\in T}(X+t)-1$ are irreducible with nonzero resultant $R$, $\lvert R\rvert\le((D+1)^{\lvert T\rvert}+1)^{\lvert S\rvert}$, and $h$ common roots modulo $p$ give $p^h\mid R$. Hence for fixed lengths $(a,b)$ only finitely many primes have $x!\equiv(x+a)!\equiv(x+a+b)!$, and a window of span $H$ eventually holds at most one pair of equal factorials. This strengthens the earlier three-block obstruction (Theorem E: no complex point has three adjacent unit blocks). | [Theorem 2](OBSTRUCTIONS.md#2-two-blocks-already-suffice), [Theorem E](OBSTRUCTIONS.md#1-three-unit-blocks-at-one-complex-point), Lean in part |
| $\#\{X\le p\le2X:M(p)\ge T\}\ll X^4/T^5$ for $8\le T\le2X$. So for each fixed $\varepsilon>0$, $M(p)\le p^{3/5+\varepsilon}$ for all primes outside a set of relative density zero, and almost all primes have no three equal factorials within a span $p^{1/4-\varepsilon}$. | [Theorem 3](OBSTRUCTIONS.md#3-a-tail-bound-for-mp) (written proof) |
| For fixed $b\ge3$, outside $o(X/\log X)$ primes $p\equiv1\pmod b$ in $[X,2X]$, every fibre in the union of neighbourhoods of radius $X^{1/(3\varphi(b))-\varepsilon}$ around all $j(p-1)/b$ has at most three elements. | [Theorem 4](SPLIT_PRIMES.md) (written proof) |

The tetrad family (four equal factorials $\equiv1$ at infinitely many primes) and the reduction lemmas are re-proved in [REDUCTION.md](REDUCTION.md) with credit below, together with an exact reformulation of the whole problem as a gcd condition on odd double factorials with no size condition on the prime.

### How the arguments work

* **Central blocks.** Since $2m\equiv-1$, the products of the $d$ integers on either side of $m$ are $\pm2^{-d}(2d-1)!!$, so both equal 1 exactly when $p\mid A_d=(2d-1)!!-2^d$. For $d\equiv6\pmod{12}$ the number $A_d$ is $\equiv3\pmod4$, so it has a prime factor $\equiv3\pmod4$, and that factor exceeds $2d+3$. Wilson's theorem forces $m!\equiv\pm1$ at odd $m$ and supplies the end hits. Several distances share a prime exactly when their $A_d$ share a factor.
* **Bounded blocks.** A block product equal to 1 at a complex point needs a factor of modulus at most 1. For three adjacent blocks this pins the point to an integer inside the middle block (Theorem E). For two blocks, the polynomial $P_S$ takes the value $-1$ at $\lvert S\rvert$ integers, which rules out a monic factorisation; distinct irreducibles have nonzero resultant, and its size is bounded because every root lies within distance 1 of some $-s$.
* **Density bound.** Every triple of equal factorials with gaps $(a,b)$ is a common root of two such polynomials, so all primes in $[X,2X]$ together carry at most $\log\lvert R\rvert/\log X$ such triples. Many hits in an interval force many short triples, and summing over gap pairs gives $X^4/T^5$.
* **Split primes.** For $p\equiv1\pmod b$ the factorials at $j(p-1)/b$ are Jacobi sums under a reduction map. Writing these as monomials in conjugates of a small element of $\mathbb Z[\zeta_b]$ and eliminating one coordinate turns each possible collision into a nonzero polynomial whose values have few large prime divisors.

### What remains

The problem asks for one prime with unboundedly many equal factorials. The central construction produces a new prime for each $d$ and nothing here forces one prime to divide $A_d$ for many $d$; covering the distances $d\equiv6\pmod{12}$ in $[N/2,N]$ by $o(N)$ primes would suffice but only $\gg N^{1/3}$ distinct primes are proved necessary. In the exact reformulation the free parameter depends on the whole set of distances and cannot be fixed. Theorems 3 and 4 allow exceptional primes, and an existential problem can be decided on exceptions; Theorem 3 also allows $M(p)$ to grow. A positive answer seems to need either an algebraic mechanism with block lengths growing with $p$, or higher collision moments for $n!\bmod p$, for instance a positive upper limit of $\sum_{p\le X}\sum_{r\ne0}\binom{N_p(r)}{u}\big/\sum_{p\le X}(p-1)$ for every fixed $u$, where $N_p(r)$ is the fibre size. No such estimate is established here. Under a random-allocation model $M(p)$ grows like $\log p/\log\log p$, so the expected answer is yes.

## Verification

Run from this directory with Python 3, a C compiler and optionally Lean 4.36.0:

~~~sh
./replay.sh
./replay.sh --lean
~~~

The script runs every Python checker under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, compares the three output trees byte for byte, compares each pair of independent implementations, compiles the C record checker into a temporary directory and compares it with the Python one, audits the Python sources for bare assertions, inexact literals and conversions and true division (allowed only for the exact `Fraction` determinant in `corollary_f.py`), and fails if bytecode is present. It takes about three minutes, mostly in the record checker at $p=169916011$. Outputs are in [logs/base](logs/base), [logs/optimized](logs/optimized) and [logs/warnings](logs/warnings), and the combined transcript, ending `MODE_PARITY=3/3`, `PYCACHE=0` and `LEAN=PASS`, is [logs/replay.txt](logs/replay.txt).

| Check | Scope | Negative controls |
|---|---|---|
| [resultant_sylvester.py](checks/resultant_sylvester.py) and [resultant_norm.py](checks/resultant_norm.py) | All 1,953 pairs of distinct nonempty subsets of $\{0,\dots,5\}$ against the 25 primes up to 97: nonzero resultant, size bound, $p^h\mid R$ (1,055 prime–pair combinations with common roots, 1,056 roots). The 18 positive-index triples of span at most 12, their prime-power budget by gap pair, the mod-17 failure of the converse, and the gcd reformulation on all 89 repeated upper-half fibres. One uses a fraction-free Sylvester determinant, the other a multiplication determinant by permutations and a separate factor search; outputs, including a SHA-256 of the signed resultant stream, are identical. | 32 each |
| [central_binomial.py](checks/central_binomial.py) and [central_field.py](checks/central_field.py) | The gcd $5171$ and its nine cuts; every $d=6,18,\dots,90$ against all primes $p\equiv3\pmod4$ below $10^5$ dividing $A_d$ (four cases, both signs); 5,478 character-sum reductions for 164 pairs $(p,b)$. Binomials and integer products against direct field sums and recurrences; identical outputs. | 32 each |
| [fibre_scan.py](checks/fibre_scan.py) | Full fibre table modulo 5171: the residue-1 fibre is exactly the nine cuts and no other fibre exceeds 6. | none |
| [records_check.py](checks/records_check.py) and [records_check.c](checks/records_check.c) on [records.txt](checks/records.txt) | The 13 OEIS A060427 record tuples ($k\le16$) and 20 tetrad instances. Forward factorial tables with trial division against direct block products with Miller–Rabin; identical verdicts. | 35 (shifted indices, wrong prime, composite moduli, range, order, singleton, both collapse cases of the tetrad, even $q$, non-divisor, composite $p$) |
| [tetrad_instances.py](checks/tetrad_instances.py) | Regenerates the 20 tetrad instances ($q\le31$, $p\le3\cdot10^7$) by factoring $q!-1$, matched against `records.txt`. | none |
| [corollary_f.py](checks/corollary_f.py) | Corollary F for all 27 length patterns in $\{1,2,3\}^3$ (primes below 1500) and all 125 in $\{1,\dots,5\}^3$ (primes below 700). | none |
| [Lean](lean/README.md) | Theorem E, the transfer lemmas, $(p-2)!\equiv1$, the central family for every $d\equiv6\pmod{12}$, irreducibility and nonzero resultant for arbitrary distinct sets, and the valuation from several common roots. Only `propext`, `Classical.choice`, `Quot.sound`. [Build log](lean/build.log). | n/a |
| [C searches](search/README.md) | Maximal fibres at the 13 record primes and the distribution of $M_0(p)$ over all 33,858 primes up to $4\cdot10^5$ (maximum 13). Single implementation, not in `replay.sh`. | none |

The finite checks exercise the algebraic identities and the finite records. They do not establish the asymptotic estimates, which are written proofs, and they do not touch the unrestricted problem.

## Problem record and prior work

Erdős observed $3\cdot4\equiv5\cdot6\cdot7\equiv1\pmod{11}$ in a 1979 letter reported in Guy's *Unsolved Problems in Number Theory*, problem A15, and Makowski found the case $k=3$ at $p=17$. Finite witnesses are in OEIS [A060427](https://oeis.org/A060427): the [forum thread](https://www.erdosproblems.com/forum/thread/1056) records $k\le14$ (StijnC, KentaKitamura), and the current records $a(15)=34614961$ and $a(16)=169916011$ are due to Paul J. Lee ([repository](https://github.com/Paulee314/erdos1056)). They are only re-verified here; no new record was found. The tetrads giving four equal factorials at infinitely many primes are due to Hernández Santiago and octavioalberto ([note and Lean](https://github.com/octavioalberto/tetrads)), with Woett's one-line summary and Dogmachine's pointer to Hardy and Subbarao's modified Pillai problem in the same thread; LorenzoLuccioli formalised the Noll–Simmons reduction. The preprint [Distinct prime divisors of polynomially shifted factorials](https://hexagonmath.org/abs/2612.01395v1), Corollary 5.1, counts primes with three intervals of length at least two via the same Wilson symmetry. The gap count in [CENTRAL.md](CENTRAL.md) follows [Garaev, Luca and Shparlinski, Theorem 12](https://citeseerx.ist.psu.edu/document?doi=6185a4e93de195aebbcbc34fea96fb1886871652&repid=rep1&type=pdf#page=16). When read on 18 December 2026 the problem page listed nine comments and no proof claims. No claim of priority is made.
