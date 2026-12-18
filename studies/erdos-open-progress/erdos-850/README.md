# Erdős #850

Open. Are there positive integers $x<y$ such that $x+i$ and $y+i$ have the same prime divisors for each $i\in\{0,1,2\}$? No witness and no global exclusion is obtained here. What is proved: every solution has $x>1{,}000{,}000$ with **no bound on $y$**, the common gap has at least six distinct prime factors, the exponent growth from $x+i$ to $y+i$ obeys a joint reciprocal inequality, and polynomial families satisfying even one-way containment need a doubled degree. None of this depends on an abc estimate.

Writing $P(n)$ for the set of primes dividing $n$ and $\operatorname{rad}(n)=\prod_{p\in P(n)}p$, the question is exactly

$$
\exists\,x,y\in\mathbb Z,\quad 1\le x<y,\qquad \forall i\in\{0,1,2\},\quad P(x+i)=P(y+i),
$$

equivalently equality of the three radicals. The [problem page](https://www.erdosproblems.com/850) says "integers"; [Bloom's reply 3438](https://www.erdosproblems.com/forum/thread/850#post-3438) fixes positivity, after Somani's posts 3437 and 3439 raised the convention. The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/850.lean) uses natural numbers, and a zero start is impossible because the shift-one equality would force the other start plus one to equal 1. The variant with an unspecified block length is a separate question.

## A million starts excluded at every partner height

Every support prime divides $y-x$, and if two aligned ratios $(y+i)/(x+i)$ are rational squares the two starts coincide, by a fundamental-solution argument for Pell equations. Each ratio is then a product of its support primes raised to unknown **signed** exponents. At primes from another column that product must be $1$ modulo the prime; at auxiliary primes outside the support the three products must give the same residue of $y-x$. The [proof and algorithm](notes/SIEVE.md) follow every compatible residue, accumulating linear congruences on the exponents along each branch until two squares are forced.

| Starts $1\le x\le10^6$ | Count |
|---|---:|
| support of size at most one in some column | 227,932 |
| two squares forced by support congruences alone | 694,077 |
| resolved only with auxiliary primes | 77,991 |
| unresolved branches | **0** |

The records at $x=103{,}923$ and $x=165{,}487$ needed characters of additional orders 433 and 23. The certificates are [proof1.txt](proof1.txt) and [proof2.txt](proof2.txt), one line per start; the verifiers treat recorded splits as hints and derive every consequence themselves, so no lift from small $y$ and no heuristic about the likelihood of a match enters the proof. Two exact-integer checkers with **no shared code** replay every branch and reconstruct the factor sets: [checks/a.py](checks/a.py) updates a translated lattice of exponent vectors, [checks/b.py](checks/b.py) builds prime-power characters and eliminates in the dual module. Each run also executes built-in negative controls (such as the $2^k-2$ family and mutated proofs for $x=414$): A rejects 37 deliberately mutated control certificates and B rejects 32, on every run. These rejections are not records of `proof1.txt` or `proof2.txt`, which contain no malformed lines.

For comparison, [Chowdhury](https://github.com/saajidchowdhury/erdos-850) reports exclusion through $y=5{,}876{,}736{,}000{,}002$, and through $x=1{,}455{,}010{,}000{,}000$ subject to $y\le10^{38}$; a [separate draft](https://research.muzz.in/erdos-woods/) reports a census through $y=10^{16}$. Those searches were not rerun and are not premises here. The quantifier differs: a bound on the smaller start with the partner height left free is not implied by a bound on $y$, and conversely.

## Unrestricted results

| Result | Proof |
|---|---|
| $\omega(y-x)\ge\omega(x(x+1)(x+2))\ge6$, so the common radical is at least $30030$. When the outer columns both contain 2 their union still has at least three odd primes. | [Classification](notes/FIVE.md) |
| If the outer columns each have one odd prime, Zsigmondy and Ljunggren leave exactly $(u,v)=(6,27),(48,27),(24,9),(80,5),(242,11)$ for starts $2u,2v$; each has coprime middle entries, and the same-parity case reduces to the two-position power family. | [Classification](notes/FIVE.md); both checkers test the five pairs |
| With $k_i$ least such that $y+i\mid(x+i)^{k_i}$: $\prod_i(2(y+i))^{1/k_i}\le\gcd(x,2)(y-x)$ and $\sum_i 1/k_i<1$. Hence at three **distinct** primes the exponents jump by factors strictly above 3, 2 and 1. | [Joint growth](notes/GROWTH.md); the $t=3$ and two $t=2$ jumps are in Lean |
| Congruences on numerators and denominators of the ratios, a Scott–Styer restriction on adjacent integral quotients, and a cyclotomic obstruction when the middle ratio is a power of two, each under its stated hypotheses | [Valuations](notes/VALUATIONS.md) |
| For distinct integer polynomials with $\deg g=d>0$, infinitely many positive specializations with $P(g+i)\subseteq P(f+i)$ at all three shifts force $\deg f\ge2d$, and this is sharp for one-way containment. With equality of supports no fixed nonconstant pair yields even a sparse infinite family. | [Polynomials](notes/POLYNOMIALS.md), via exceptional-root counting and the effective two-variable unit equation |

The six-prime bound resolves the parity case left open in a [handoff note on the solved-conjectures research branch](https://github.com/1337isnot1337/solved-conjectures/blob/e5e20a37dff36cd8bd57eb29dbaa24e94d9a3bb6/research/erdos-woods/handoff-worker-27.md), and the first two growth conclusions extend the three-term estimates of [the valuation-growth note](https://github.com/1337isnot1337/solved-conjectures/blob/e5e20a37dff36cd8bd57eb29dbaa24e94d9a3bb6/research/erdos-woods/valuation-growth.md) there. That branch contains substantive partial arguments on square classes, growth and support characters, credited in the notes where used.

[Erdos850.lean](lean/Erdos850.lean) (Lean 4.37.1, `Init` only) proves the gap divisibilities, that $\operatorname{rad}(y(y+1)(y+2))$ divides $y-x$ and is strictly below $y$, the cubic exclusion behind the $t=3$ jump, and two $t=2$ jumps at distinct shifts covering both start parities; the threshold lemma takes its radical bound as an explicit hypothesis ([statement list](lean/README.md)). The sieve, the six-prime classification, the joint reciprocal inequality and the polynomial theorem are outside the formalization.

## Where it stops

The classical pair $(2,8)$ fails at $(4,10)$, as does every $x=2^r-2$, $y=x(x+2)$, because $x+2$ is a power of two while $y+2$ is twice an odd number above 1; Makowski's $(75,1215)$ fails at the coprime pair $(77,1217)$. These two-position matches serve as controls in both checkers.

With $R=\operatorname{rad}(y(y+1)(y+2))$ one has $R\mid y-x<y$, so $1+y(y+2)=(y+1)^2$ is an abc triple whose largest term exceeds $R^2$. [Shorey and Tijdeman, Theorem 9.1](https://arxiv.org/pdf/1612.05438#page=13) exclude this under Baker's explicit abc conjecture, which is not assumed. Even granting the explicit threshold announced in a December 2026 effective abc preprint (its Theorem A, not verified here), taking $\varepsilon=1$ gives only $(y+1)^2\le\operatorname{tow}_6(2\cdot10^{15})$, with $\operatorname{tow}_0(t)=t$ and $\operatorname{tow}_{j+1}(t)=2^{\operatorname{tow}_j(t)}$, far beyond any certificate. Bounds for powerful progressions and full integers do not close the gap either, because equal supports allow primes that occur once: the simple-prime product exponent $5/3-\sqrt{5/2}<1$ falls short of $R\ge y$.

The sieve is driven by the three factorizations at the start. Neither the number of congruences it needs nor its ability to force two squares is controlled uniformly in $x$, and even a procedure guaranteed to decide every fixed start would still need a global reduction. Nothing here excludes $10^6<x<y$ with at least six support primes.

## Reproduction

```bash
timeout -k 5 710 bash lean/replay.sh      # lake build, axiom audit, leanchecker --fresh (about 1 min)
timeout -k 5 7300 bash parity.sh          # both checkers, both halves, three Python modes, then audit.py
bash parity.sh a 1 1 500000               # one checker on one half
```

Each checker on one 500,000-line half takes roughly 1.5–3 CPU-minutes; the full twelve-run parity replay took 3.5 minutes wall clock with the runs in parallel on a 16-thread x86-64 machine (about 20 CPU-minutes), Python 3 standard library only. The modes are `python3 -I -B`, `-I -O -B` and `-I -B -W error`, required to give byte-identical output and empty stderr; [validation/parity.txt](validation/parity.txt) records the counts and file digests, and [audit.py](audit.py) also rejects floating-point constants, true division and bare `assert` in the checkers. To regenerate a certificate line, `python3 -I -B checks/a.py build 103923 103923` (inclusive endpoints); generation is not needed for verification. The Lean logs are in [lean/](lean/): build, fresh kernel replay and axiom report all RC=0, and every audited theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

The forum discussion and the repositories cited above are background; no proof here depends on them. Each analytic result has a single written proof. No claim of priority is made.
