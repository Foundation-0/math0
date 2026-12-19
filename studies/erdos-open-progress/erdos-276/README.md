# Erdős #276

Open. Is there a sequence $a_{n+2}=a_{n+1}+a_n$ of composite positive integers with no integer $m>1$ sharing a factor with every term? Neither existence nor impossibility is settled here. The results below concern one explicit all-composite coprime pair: every finite prime cover of it would need more than $3\cdot10^{551}$ primes of a restricted kind, every tail of it carries more than $10^{551}$ pairwise coprime terms whose prime factors all exceed $10^{1107}$, and a classification of recurrence factorizations shows why the usual finite compositeness proofs cannot be combined with automatic avoidance at a unit term.

Use $F_0=0$, $F_1=1$ and write $z(p)$ for the least $n>0$ with $p\mid F_n$. A finite prime cover is the same as an integer $m>1$ with $\gcd(m,a_n)>1$ for all $n$, so absence of a cover forces coprime seeds; for all-composite sequences it is equivalent to an infinite pairwise coprime subsequence. The step $(x,y)\mapsto(y,x+y)$ is invertible modulo every $m$, so a cover of a tail covers the whole two-sided recurrence. The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/276.lean) agrees, and [formal-conjectures PR 10587](https://github.com/google-deepmind/formal-conjectures/pull/10587) proves the finite-cover equivalence.

## The fixed pair

Let $q$ be the 277-digit prime in [the certificate](verify/certificate.json), $T=2q+1$ and $C=q+\phi$ with $\phi=(1+\sqrt5)/2$. The sequence is $x_n=\mathcal F(C^2\phi^n)$, the $\phi$-coefficient, started at $x_1$ since $x_0=T$ is prime:

$$
a_0=q^2+2q+2,\qquad a_1=q^2+4q+3 .
$$

Primality of $q$ and $T$ follows from Pocklington-type order checks ($2^{900}<q<2^{930}$, $3^{(q-1)/2}\equiv-1\bmod q$, $2^q\equiv-1\bmod T$, with the 2-part of $q-1$ exceeding $\sqrt q$), and $z(T)=2q$ by Cassini's identity since $T\equiv3\bmod8$. Even-index terms factor as $x_{2j}=g_j(2g_{j+1}-g_j)$ with $g_j=\mathcal F(C\phi^j)$; odd-index terms are covered by the 30 primes of [Ismailescu and Son, Table 3](https://cs.uwaterloo.ca/journals/JIS/VOL17/Ismailescu/ism8.pdf) over one period of 5040, after a rotation that the certificate reconstructs from the published residues. The parameter $q$ was found by a short sieve over that CRT class ([explore/safe.py](explore/safe.py), [explore/make_cert.py](explore/make_cert.py)); the search is unnecessary for verification.

## Which primes can hit a selected index

If $p\mid x_n$ then $C^2\phi^n$ is a scalar modulo $p$, so every hitting prime has a single zero class $r_p\bmod z(p)$ and the order $e_p=z(p)/\gcd(z(p),r_p)$ of $[C^2]$ in $(O/pO)^\times/\mathbf F_p^\times$ satisfies $p\mid N_{e_p}=\mathcal F(C^{2e_p})<(q+2)^{2e_p}$. Group the primes with $z(p)=b_pq^j$, $q\nmid b_p$, $b_p\mid r_p$, $q\nmid r_p$ into levels $\mathcal P_j$; the distinction between order and rank matters, since a prime of order $q^j$ whose rank is divisible by $q^{j+1}$ is excluded.

**Projection.** For any finite prime set $P$ and $q$-unit $t$, the Chinese remainder theorem gives indices $n$, arbitrarily far out, at which exactly the primes of $P\cap\mathcal P_j$ with $t\equiv r_p\bmod q^j$ divide $x_n$. **Selection.** At any depth $d$, units modulo $q^d$ avoiding the shallower projected classes, minus the classes of a further finite exclusion set $Z$, each yield one term, all pairwise coprime and avoiding $Z$, in any tail. Both are proved in Lean ([Projection.lean](lean/Projection.lean), [Selection.lean](lean/Selection.lean)) for arbitrary depth and arbitrary finite $Z$.

## Bounds for the fixed pair

An elementary Selberg sieve over primes $p=2hi\pm1$, with explicit constant $G(D)\ge\frac25\log D$ and no hypothesis on the distribution of primes, bounds how many primes of rank divisible by $h=q^j$ can divide a single $N_{q^j}$.

| Result | Proof |
|---|---|
| $\lvert\mathcal P_1\rvert<q-1-\lfloor q/300\rfloor$, so at least $\lfloor q/300\rfloor$ unit classes modulo $q$ survive the first level | Sieve with $D=2^{410}$ against $N_q<(q+2)^{2q}$, [PROOFS §§4–5](PROOFS.md#4-an-elementary-sieve-with-an-explicit-constant) |
| Every tail has at least $B=q\lfloor q/300\rfloor>3\cdot10^{551}$ pairwise coprime terms; every finite cover of any tail needs at least $B$ distinct primes of rank divisible by $q^2$ | [PROOFS §5](PROOFS.md#5-the-first-level-cannot-cover-all-units); `lift_count`, `square_count` in Lean |
| Every tail has more than $q^2/900>10^{551}$ pairwise coprime terms whose prime factors all satisfy $p>q^4>10^{1107}$ and $z(p)>2q^2$; any cover needs more than $q^2/900$ primes with both properties and $q^2\mid z(p)$ | [PROOFS §6](PROOFS.md), sieve with $D=2^{840}$, then selection |
| Any finite cover $P$ satisfies $\sum_{(j,b)\in\mathcal D(P)}b/j>17/2$ over pairs with a prime $p\in\mathcal P_j$, $j\ge2$, $z(p)=bq^j$, $p>(q^j)^{199/100}$; outside any set of pairs of weight at most $42/5$ it needs more than $q^2/25000$ further such primes | [PROOFS §7](PROOFS.md) |
| Unconditionally, $B$ pairwise coprime terms with least prime factor above $q^3$ occur among $x_n$, $1\le n<2^{65540q^3}$ | [qadic/EXTENSION.md](qadic/EXTENSION.md), finite random stride |

[PROOFS.md](PROOFS.md) is the full write-up. The sieve, the first-level count and the constants are paper proofs whose integer inequalities are checked by both oracles; Lean covers the projection, the counting lemmas and selection.

## What recurrence factorizations can and cannot do

[algebra/OBSTRUCTION.md](algebra/OBSTRUCTION.md) classifies the indices $r$ at which a coprime Fibonacci-type sequence admits a genuine product $b_{r+dk}=U(k)V(k)$ into eventually nontrivial integral factors satisfying rational constant-coefficient recurrences, neither of which becomes geometric under a dilation. With $A=b_1-b_0+b_0\phi$, exactly the indices with $A\phi^r=\pm D^\ell$, or $A\phi^r=\pm\sqrt5D^\ell$ for odd $\ell$, qualify ($\ell$ prime, $D$ primitive and prime to $\sqrt5$). The proof reduces a product of recurrences to a factorization of a Laurent binomial invariant under conjugation and inversion; the fourth-power binomial alternative is excluded by the parity of 2-adic valuations of rational norms. Consequently, when the two-sided sequence contains $\pm1$, every proof of compositeness by finitely many prime tests and such products leaves a set of positive lower density uncovered, including the exceptional norms $\lvert N(A)\rvert\in\{1,5\}$. For the pair above $N(C)=q^2+q-1$ has 19-adic valuation 2, so only exponent 2 is eligible and the eligible indices are exactly the even ones.

The appendix also restricts the specific prime lists in the literature: with the union of the 23 primes of Graham, Knuth, Wilf, Nicol and Vsemirnov the primes must already cover everything; with the 30 Ismailescu–Son primes every miss lies in one eligible square parity; with the six primes of [Dubickas, Novikas and Šiurys, §4](https://web.vu.lt/mif/j.siurys/files/2013/10/sdarticle.pdf#page=11) only 2 can divide a primitive sum of two squares from the opposite parity. Its last section gives a local necessary and sufficient condition for CRT realization with any finite prime list and prescribed power identities. None of this classifies arbitrary integer factorizations, infinite families of identities or norm arguments that supply no recurrence product.

## An earlier 30-prime construction

The [earlier investigation](earlier/) found a different square-seed parameter $x_0=1+q^2$, $x_1=q^2+2q$ by a covering search over Fibonacci ranks (period 5040, [earlier/explore](earlier/explore/); `sa.c` is a simulated-annealing helper, its binary omitted). Its [certificate](earlier/verify/cert276.json) records odd indices 403 and 3691 whose terms are coprime and free of every prime up to $10^7$ and every prime of rank up to $10^4$, with [two independent checkers](earlier/verify/) (10/10 checks, 30/30 negative controls each). The prime list of that search is reused above. [Erdos276.lean](lean/Erdos276.lean) proves the rank criterion, the single zero class per prime, the square-seed identities, the two-squares obstruction, and that a negative answer to #276 would force infinitely many Fibonacci primes: if only finitely many $F_n$ were prime, a late tail would be all composite and periodicity would reproduce $F_1=1$ modulo any prescribed product.

## Where it stops

For depth $k$ let $V_k$ be the units modulo $q^k$ avoiding every $r_p\bmod q^j$ with $p\in\mathcal P_j$, $j\le k$. If every $V_k$ is nonempty the pair solves #276; equivalently a finite cover forces some $V_k$ empty. Only $\lvert V_1\rvert>\lfloor q/300\rfloor$ is proved. Writing $U_j$ for the number of distinct surviving residues hit at level $j$, a cover would need some $j\ge2$ with $U_j>q^j/(300j(j-1))$, and more than half of those hits from primes below $(q+2)^{1200j(j-1)}$. A bound $\lvert\mathcal P_j\rvert\le\log N_{q^j}/(\log\log N_{q^j})^2$ for $j\ge2$ would suffice for full closure ([qadic/EXTENSION.md](qadic/EXTENSION.md)); it is unproved, and the product bound alone gives only $O(1/j)$ per level, a divergent sum. A finite cover using sufficiently many primes of high rank at higher powers of $q$ is not excluded.

## Prior work

Graham and successors (Knuth, Wilf, Nicol, Vsemirnov) give all-composite coprime pairs with a finite cover; [Ismailescu and Son, Theorems 1 and 3](https://cs.uwaterloo.ca/journals/JIS/VOL17/Ismailescu/ism8.pdf) combine one covered parity with a factorization on the other, and the construction here starts from their Table 3. The [fixed-seed working report](https://erdosproblemaday.com/report/276) discusses a line break in their parameter. [Nistal, §§2, 5, 6 and Appendix A](https://aixiv.online/pdf/2612.06067) rotates the cover, uses two large primes and estimates multiplicative orders for seeds that vary with the target number of terms; the construction here uses a different rotation, a second parameter equal to 1, and an elementary sieve for one specified safe prime, with no distribution hypothesis for pairs of primes and no analytic input from that preprint. The [problem page](https://www.erdosproblems.com/276), its [forum thread](https://www.erdosproblems.com/forum/thread/276) (three comments, no proof claims on 18 December 2026) and the [teorth catalogue](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml) list the problem open; targeted searches found no full solution. No claim of priority is made.

## Reproduction

~~~sh
bash verify/run.sh            # two oracles, three Python modes each, about 3 s
bash earlier/verify/run.sh    # earlier certificate, two checkers, three modes, about 50 s
cd lean && lake exe cache get && lake build
lake env leanchecker --fresh Projection
lake env leanchecker --fresh Selection
lake env leanchecker --fresh Erdos276
~~~

[Oracle A](verify/oracle_a.py) checks the published residues, the construction and both covered parities by forward exact recurrences, proves small primalities by factoring $p-1$, and counts permitted residue classes for the two prime lists. [Oracle B](verify/oracle_b.py) uses trial division, modular fast doubling, rank reduction, residue unions and scaled integer sums, and checks $z(T)=2q$ directly. They share no code; each rejects 56/56 negative controls, and [run.log](verify/run.log) records byte-identical output within each oracle under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, plus an AST scan for floating literals, true division and bare assertions. The oracles check the finite inputs and arithmetic, not the astronomically large sets of terms. The earlier checkers' [run.log](earlier/verify/run.log) records the same three-mode parity; one search-range bug in the earlier second checker (its trial-division sieve could stop just below $\sqrt p$ for the largest cover prime, making P01 fail spuriously) was fixed in packaging by extending the sieve margin.

Lean files use Lean 4.33.1 and Mathlib v4.33.1 (see [lean/README.md](lean/README.md)). `lake build` and `leanchecker --fresh` return 0 for all three modules ([build.log](lean/build.log), [checker.log](lean/checker.log)); every audited declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The numerical instance, the sieve, the algebraic classification and the quantitative estimates are outside the Lean theorems.
