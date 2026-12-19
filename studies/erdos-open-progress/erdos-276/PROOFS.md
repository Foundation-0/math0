# Erdős #276 — a fixed pair, projected covers and the limits of recurrence factorizations

**Full write-up with proofs, 18 December 2026. The existence question remains open.**

For one explicit coprime positive pair with every term composite, I prove all of the following. Here $q$ is a specified 277-digit prime, $H=q^2$, and $z(p)$ is the least positive $n$ such that $p\mid F_n$.

* Every tail contains at least $B=q\lfloor q/300\rfloor>3\cdot10^{551}$ pairwise coprime terms. Every finite prime cover of any tail would require **at least $B$ distinct primes of rank divisible by $H$**.
* Every tail contains **more than $H/900>10^{551}$ pairwise coprime terms** all of whose prime factors satisfy **both** $p>q^4>10^{1107}$ and $z(p)>2H$. Any finite cover would require more than $H/900$ distinct primes satisfying these two inequalities and $H\mid z(p)$ simultaneously.
* A countable family of **finite** tests on powers of this same $q$ suffices for full closure. I prove survival of the first test. I do not prove survival at all depths.

There is also an exact algebraic obstruction. The [algebraic appendix](algebra/OBSTRUCTION.md), part of this report, classifies product identities with rational constant-coefficient recurrence factors on progressions, including identities obtained after passing to a subprogression. It proves that a two-sided term $\pm1$ rules out every finite proof of compositeness by these products and fixed prime divisors. It also restricts what can be done with the specific prime lists used by Graham and successors, and by Ismailescu–Son. Those results leave other possible methods open.

## 1. Statement, scope and prior work

Use $F_0=0,F_1=1$ and $a_{n+2}=a_{n+1}+a_n$. A finite prime cover is equivalent to an integer $m>1$ with $\gcd(m,a_n)>1$ for every $n$, by taking its prime factors or the product of the cover. Thus absence of a cover already forces coprimality of the seeds. For composite terms, absence of a cover is equivalent to an infinite pairwise coprime subsequence. For the forward implication, forbid the prime factors of the finitely many terms already chosen and of the prefix through the last chosen index. The converse follows by pigeonhole. The step $(x,y)\mapsto(y,x+y)$ is invertible modulo every $m$, so a cover of a tail covers the entire two-sided recurrence.

I checked the [problem page](https://www.erdosproblems.com/276), [thread](https://www.erdosproblems.com/forum/thread/276) and [proof claims](https://www.erdosproblems.com/forum/thread/276/proof-claims) on 18 December 2026. Three comments, zero proof claims and zero expositions were visible. The [teorth catalogue](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml) lists the problem open. The current [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/276.lean) still designates the main question open. [PR 10587](https://github.com/google-deepmind/formal-conjectures/pull/10587) proves the finite-cover equivalence. Searches of [humanfia/math](https://github.com/humanfia/math), [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) and [0thernes](https://github.com/0thernes) found no full solution. These were targeted indexed code and PR searches. They cannot certify absence of every unpublished or unindexed claim.

The [earlier investigation](earlier/) found a different parameter by a 30-prime covering search, with zero-class period 5040. Its certificate lists odd indices 403 and 3691 against primes through $10^7$ and ranks through 10000. I read the saved search, seed, checks and Lean results and reused the prime list, without rerunning that search. The old Lean file also proves that a negative solution would imply infinitely many Fibonacci primes. Indeed, if only finitely many $F_n$ were prime, a sufficiently late tail would be all composite, and periodicity would reproduce $F_1=1$ modulo each prescribed product. A negative solution would likewise force infinitely many primes for every positive increasing Fibonacci recurrence with a two-sided unit term.

[Ismailescu and Son, Theorems 1 and 3](https://cs.uwaterloo.ca/journals/JIS/VOL17/Ismailescu/ism8.pdf) combined one covered parity with a factorization on the other. The [fixed-seed working report](https://erdosproblemaday.com/report/276) discusses the line break in their parameter. I reconstructed the least nonnegative CRT solution of Table 3, given by concatenating the blocks. [Nistal, §§2, 5, 6 and Appendix A](https://aixiv.online/pdf/2612.06067) rotates the cover, uses two large primes and estimates multiplicative orders for seeds varying with the target number of terms. The construction below uses a different rotation, takes the second parameter equal to 1, and proves a saving for a specified safe prime by an elementary upper-bound sieve. It uses no distribution hypothesis for pairs of primes and no analytic result from the preprint.

## 2. Reproducible fixed seed

Let $O=\mathbf Z[\phi]$, $\phi=(1+\sqrt5)/2$. A bar denotes conjugation, $\mathcal F(X)=(X-\bar X)/\sqrt5$ is the coefficient of $\phi$, and $\mathcal L(X)=X+\bar X$. Thus $F_n=\mathcal F(\phi^n)$. Define

$$
T=2q+1,\qquad C=(T+\sqrt5)/2=q+\phi,\qquad
x_n=\mathcal F(C^2\phi^n),\qquad a_n=x_{n+1}.
$$

The **candidate sequence** begins at $x_1$, since $x_0=T$ is prime. Its two starting values are

$$
\boxed{a_0=q^2+2q+2,\quad a_1=q^2+4q+3.}
$$

The decimal value of $q$ is

~~~text
9646047823667762154193421014220651640536165219947823052209648912777260435704853740516796911598622559461918652176169157882704416022854053682469985077423942068852744417799459453821926152390623669278543767328149404825628864800307461334674479558527434611189856437641866089571811329
~~~

The [certificate](verify/certificate.json) contains all the data, including $T$, $B$, and rows $(p,z,r,q_0\bmod p)$ where $p\mid x_r$ and $0\le r<z=z(p)$. Here is an alternative recipe for $q$ using only the published Table 3.

1. Let $2M$ be the product of those 30 primes and $q_0$ the least nonnegative solution of the table. Put $a+b\phi=(1+q_0\phi)\phi^{44}$. The integer $b$ is invertible modulo $4M$.
2. Let $R$ be the residue of $(2a+b)/b$ modulo $4M$. It is 3 modulo 4. Let $t$ be the least nonnegative residue of $(R-3)2^{-481}$ modulo the **odd** $M$.
3. Take $q=1+2^{480}(t+39587M)$. Thus $T\equiv R\bmod 4M$. For the published sequence $y_n=\mathcal F((1+q_0\phi)^2\phi^{n-1})$ this gives $b^2 x_n\equiv y_{n+89}\bmod 2M$, since $bC\equiv a+b\phi\bmod 2M$.

The following are exact modular checks, with small enough exponents in binary for repeated squaring.

$$
2^{900}<q<2^{930},\quad 3^{(q-1)/2}\equiv-1\pmod q,\quad
2^q\equiv-1\pmod T,\quad 3\nmid T,\quad T\equiv4\pmod5,\quad T\equiv3\pmod8.
$$

For each prime divisor of $q$, the order of 3 contains the entire 2-part of $q-1$, hence is at least $2^{480}>\sqrt q$. This proves $q$ prime. For each prime divisor of $T$, the order of 2 must be $2q$ since order 2 would force the divisor 3. This proves $T$ prime. Also $4x_1=T^2+2T+5$, so $\gcd(x_0,x_1)=1$. The gcd is invariant under a step.

Put $g_j=\mathcal F(C\phi^j)$, so $g_0=1$, $g_1=q+1$. Squaring in $O$ gives
$$
 x_{2j}=g_j(2g_{j+1}-g_j),\qquad
 x_{2j+1}=g_j^2+g_{j+1}^2.
$$
Both factors of $x_{2j}$ exceed 1 for $j\ge1$. For odd indices the certificate covers one period. A short complete alternative to checking the rows is to form $x_0=T,\ x_1=q^2+2q+2$, then add successive pairs modulo $2M$ and test $\gcd(x_{2j+1},2M)>1$ for $0\le j<2520$. All 2520 tests pass. One also gets $F_{5040}=0\bmod 2M$ and $F_{5041}$ a unit there. The step matrix raised to 5040 is consequently a scalar unit modulo $2M$, which suffices for periodic **divisibility**. As $x_1>T>2M$ and the terms increase, these divisors are proper. This proves all required assertions about positivity, compositeness and the seed gcd.

## 3. Which primes can meet a selected index?

Work with the unshifted $x$. Write
$$
 \mathcal G_p=(O/pO)^\times/\mathbf F_p^\times.
$$
The order of $[\phi]$ in this group is $z(p)$ by taking the $\phi$ coefficient. For $p\ne2,5$ the order of the group is $p-\chi_p$ where $\chi_p=(5/p)$ equals 1 for $p\equiv\pm1\bmod5$ and $-1$ for $p\equiv\pm2\bmod5$ by quadratic reciprocity. Indeed the quadratic algebra is respectively split or the field of $p^2$ elements. The ranks at 2 and 5 are 3 and 5. In particular $z(T)\mid T-1=2q$, and $z(T)>2$ since $F_1=F_2=1$. Thus $q\mid z(T)$. In fact $z(T)=2q$ because $F_q$ has no prime divisor congruent to 3 modulo 4 by Cassini’s identity $F_{q+1}^2-F_qF_{q+2}=(-1)^q$, and $T\equiv3\bmod8$.

If $p\mid x_n$ then $C^2\phi^n$ is scalar modulo $p$, and it cannot be zero because $p$ would divide $x_{n+1}$ too. Hence $C$ is a unit there. The zero condition is exactly $[C^2][\phi]^n=1$. Consequently each prime that occurs has just one zero class $r_p\bmod z(p)$, and
$$
 e_p=\operatorname{ord}([C^2])=\frac{z(p)}{\gcd(z(p),r_p)},\qquad
 p\mid N_{e_p},\qquad N_d=\mathcal F(C^{2d}).
$$
Here $0<N_d<(q+2)^{2d}$ since $0<\bar C<C<q+2$. In particular each given order contributes only finitely many primes. The only prime of order 1 among hitting primes is $T$.

For $j\ge1$, let $\mathcal P_j$ consist of all hitting primes with
$$
 z(p)=b_p q^j,\qquad (b_p,q)=1,\quad b_p\mid r_p,\quad q\nmid r_p .
$$
These primes have $e_p=q^j$. The distinction between order and rank matters. A prime of order $q^j$ whose rank is divisible by $q^{j+1}$ is excluded.

**Projection.** Given any finite set of primes $P$ and a $q$-unit integer $t$, write each rank as $b_p q^{j_p}$ with $q\nmid b_p$. Choose $n$ by the Chinese remainder theorem, arbitrarily far out, with
$$
 n\equiv0\pmod{\operatorname{lcm}_{p\in P} b_p},\qquad
 n\equiv t\pmod{q^{\max(1,\max_{p\in P}j_p)}}.
$$
For empty $P$ use 1 as the exponent. Since $q\mid z(T)$ and $q\nmid n$, the prime $T$ misses this index. A hitting prime with $j_p=0$ could only hit at $n$ if it hit at zero, already excluded. For the rest, exactly the primes of $P\cap\mathcal P_j$ with $t\equiv r_p\bmod q^j$ hit. These equivalences follow by resolving the zero class in the two coprime moduli. The same construction can keep $n$ even by adjoining 2 to the first modulus by lcm.

**Selection lemma.** For any depth $d\ge1$, take distinct units $t\bmod q^d$ avoiding the projected classes of all $\mathcal P_j$ with $j<d$. Let $Z$ be any additional finite set of primes. Delete the residue $r_p\bmod q^d$ for each $p\in Z\cap\mathcal P_j$ with $j\ge d$. One can choose one term per remaining residue, in any tail, all pairwise coprime and avoiding $Z$.

In fact apply the projection successively with $P$ equal to $Z$ together with all prime divisors of the previously chosen terms, imposing $n\equiv t\bmod q^d$ as well. A previous prime at level $j\ge d$ could only occur in the residue already used for that term. All other possibilities were excluded by the projection and the lower-level tests. This is a finite induction, with no assumption on prime values of the factors. For a lower bound on primes in a hypothetical cover, one may instead include that whole finite cover in $P$ at every step, without forbidding its higher-level primes. Each residue then needs a separate covering prime at level $j\ge d$ outside $Z$.

## 4. An elementary sieve with an explicit constant

For $h$ a positive power of $q$ and $D$ an integer with $2\le D<q$, count primes $p>5$ with $h\mid(p-\chi_p)$ of the form
$$
 p=2hi+\sigma,\qquad 1\le i\le I,\qquad \sigma=\chi_p\in\{1,-1\}.
$$
This form is necessary because $h$ and $p$ are odd. The count includes every prime with $h\mid z(p)$ and also every prime where $[C^2]$ has order divisible by $h$, since both orders divide the group size. Neither exceptional prime 2 nor 5 is relevant. For each sign, $p\bmod5$ has two possibilities, so there are four choices of sign and residue class of $i\bmod 5$ in all. The total count is at most
$$
 \frac{4I}{5G(D)}+4D^2,\qquad
 G(D)=\sum_{\substack{l\le D\\(l,10)=1}}\frac{\mu(l)^2}{\varphi(l)}
 \ \ge\ \frac25\log D, \tag{1}
$$
where $\mu$ is Möbius and $\varphi$ Euler's totient. Here and below log denotes natural logarithm.

Here is the Selberg sieve calculation so no estimate on the distribution of primes is needed. Fix one of the four choices. Use the divisor-closed set of squarefree $d\le D$ prime to 10. For each such $d$, take weights $\lambda_d$ specified by
$$
 y_l=\sum_{l\mid d}\frac{\lambda_d}{d}
     =\frac{\mu(l)}{\varphi(l)G(D)}.
$$
All sums over weight indices are in this finite set. Inversion gives
$$
 \lambda_d=\frac{\mu(d)d}{\varphi(d)G(D)}
 \sum_{\substack{k\le D/d\\(k,10d)=1}}\frac{\mu(k)^2}{\varphi(k)}.
$$
Thus $\lambda_1=1$ and $|\lambda_d|\le1$, since adjoining each divisor of $d$ to each $k$ in the sum contributes a factor $\sum_{u\mid d}1/\varphi(u)=d/\varphi(d)$ inside $G(D)$, with all products distinct. Every candidate prime exceeds $D$ and so contributes 1 to the sum over the chosen $i$ of $(\sum_{d\mid 2hi+\sigma}\lambda_d)^2$. For $d,e$ in the weight set, $2h$ is invertible modulo $[d,e]=\operatorname{lcm}(d,e)$ and 5 is coprime to this modulus. Hence the corresponding count is $I/(5[d,e])$ with error at most 1. The total error is at most $D^2$. The main coefficient is
$$
 \sum_{d,e}\frac{\lambda_d\lambda_e}{[d,e]}
 =\sum_l\varphi(l)y_l^2=\frac1{G(D)}
$$
by the divisor sum for $\gcd(d,e)$. This proves the upper bound. For the lower bound, grouping the reciprocals $1/n$ for $n\le D$ coprime to 10 by their radical $l$ gives at most $1/\varphi(l)$ per radical by geometric series. The restricted harmonic sum is at least $(1-1/2)(1-1/5)$ times the unrestricted one by successively removing multiples of 2 and 5. This proves (1).

## 5. The first level cannot cover all units

I claim
$$
 |\mathcal P_1| < q-1-\lfloor q/300\rfloor. \tag{2}
$$
Use $D=2^{410}$ in (1). Since $\log2>2/3$ by strict convexity of $1/x$ on $[1,2]$, $G(D)>100$. At most $I/125+4D^2$ candidates have $i\le I$. Suppose that we can take $L=q-1-\lfloor q/300\rfloor$ distinct primes from $\mathcal P_1$, ordered by increasing $i$ with ties allowed. After skipping $4D^2$ primes, the $k$th remaining one has $i\ge125k$ and $p\ge(2q-1)125k$. All divide the single integer $N_q$. Write $m=L-4D^2$. Then
$$
 N_q\ \ge\ ((2q-1)125)^m m!
 \ \ge\ \left(\frac{(2q-1)125m}{\exp(1)}\right)^m
 > (88q^2)^m.
$$
The factorial bound follows from integrating $\log x$. The last step uses $\exp(1)<11/4$ and the two integer comparisons
$$
 299m\ge298q,\qquad 4(2q-1)125m>11\cdot88q^2.
$$
But $88^{298}>2^{1861}>2q^2$. Therefore
$$
 (88q^2)^m > 2^{q/299}q^{2q}
 > 81q^{2q} > (q+2)^{2q} > N_q,
$$
using $(1+2/q)^{2q}<\exp(4)<81$. This contradiction proves (2).

At least $\lfloor q/300\rfloor$ unit classes modulo $q$ survive. Each has $q$ lifts modulo $H$. Section 3 with $d=2$ and $Z$ empty proves the bound $B$ and the rank condition on cover primes. The elementary improvement here is small in relative terms but strict. Counting only by $p\ge2q-1$ would allow more than $q$ primes and give no surviving class.

## 6. Avoiding every prime through $q^4$ and every rank through $2H$

Take $Z$ to contain precisely the primes satisfying $p\le q^4$ or $z(p)\le2H$. This set is finite since primes with bounded rank divide a finite product of Fibonacci numbers. Only members with $H\mid z(p)$ can cause new deletions. Apply (1) with $h=H$, $D=2^{840}<q$, so $G(D)>224$. For $p\le q^4=H^2$ the integer $i$ is at most $H/2$ even with the minus sign, since $H$ is odd. The number of possible such primes is at most
$$
 H/560+4\cdot 2^{1680}.
$$
The remaining ones have rank $H$ or $2H$ and all divide $F_{2H}$. Each exceeds $q^4>2^{3600}$. Since $\phi^{10}<128$ and $F_{2H}<\phi^{2H}$, these cost less than $14H/36000$. Exact arithmetic gives
$$
 B-H/560-4\cdot2^{1680}-14H/36000 > H/900>10^{551}.
$$
Apply the selection lemma at depth 2 to prove the second assertion, including the simultaneous restrictions on cover primes. Even one such surviving term yields by periodicity a full progression avoiding this $Z$.

## 7. The unresolved step, with an explicit numerical threshold

For depth $k$ let $V_k$ consist of units modulo $q^k$ avoiding every $r_p\bmod q^j$ with $p\in\mathcal P_j$ and $1\le j\le k$. Each test is finite since the relevant primes divide $\prod_{j=1}^k N_{q^j}$. The classes can in principle be found by factoring, computing ranks and checking one rank period. No factorization of an integer of size comparable to $N_q$ was needed here.

If all $V_k$ are nonempty, the candidate solves #276. Given a finite $P$, take $k$ greater than every $q$-valuation of its ranks, then project a surviving unit by §3. Equivalently, a finite cover forces some $V_k$ empty. Emptiness at one depth would defeat this projection method alone, since other choices of non-$q$ coordinates are possible. The proven estimate is $|V_1|>\lfloor q/300\rfloor$. The many terms selected at depth 2 use distinct lifts and avoid prescribed primes. They need not avoid **all** primes of $\mathcal P_2$.

To expose exactly how the count can fail, write $U_j$ for the number of *distinct* residues of $\mathcal P_j$ whose reductions survived level $j-1$, counting every first-level residue. Then
$$
 |V_k|/q^k = 1-1/q-\sum_{j=1}^k U_j/q^j.
$$
The identity follows by lifting each surviving residue in $q$ ways. A finite cover would therefore force, for some $j\ge2$,
$$
 U_j > \frac{q^j}{300j(j-1)}.
$$
Indeed the finite partial sums of $1/(j(j-1))$ are less than 1. For such a $j$ more than $q^j/(600j(j-1))$ **distinct surviving lifts** must be hit by primes at most $(q+2)^{1200j(j-1)}$. Otherwise the product of the larger primes alone exceeds $N_{q^j}$. This necessary condition involves both the number and the positions of roots.

The [quantitative supplement](qadic/EXTENSION.md) proves two further statements.

* Unconditionally there are $B$ pairwise coprime terms whose least prime factors exceed $q^3$ among $x_n$ with $1\le n<2^{65540q^3}$. It uses a finite random choice of exponents for a stride, with a slightly stronger first-level count. This index bound concerns a smaller cutoff than §6.
* A sufficient condition for **full** avoidance is the bound
$$
 |\mathcal P_j|\le \frac{\log N_{q^j}}{(\log\log N_{q^j})^2}\qquad(j\ge2).
$$
In the supplement one may count all primes having the indicated orders, which certainly includes the projected hits. The same summation works directly for $|\mathcal P_j|$, or even $U_j$. The total additional cost would be below $1/300$ since $\log q>600$. This estimate is unproved. From the product bound and $p\ge2q^j-1$ one gets only $O(1/j)$ after dividing the count by $q^j$. That upper bound has divergent sum. Even a per-level saving of the same order leaves the difficulty. Nothing here justifies interchanging a changing seed and an unbounded number of primes.

### A constraint across unbounded powers of $q$

The preceding argument also obstructs a class of covers with **no upper bound on rank or prime size**. For any finite putative cover $P$ of the fixed sequence, form the set of distinct pairs
$$
 \mathcal D(P)=\{(j,b):j\ge2,\ \exists p\in P\cap\mathcal P_j,
 z(p)=bq^j,\ p>(q^j)^{199/100}\}.
$$
Then
$$
 \boxed{\displaystyle\sum_{(j,b)\in\mathcal D(P)}\frac b j>\frac{17}2.} \tag{3}
$$

In fact write $h=q^j$. At level $j$ each prime blocks a fraction $1/h$ of all residues, counting also nonunits in the denominator. By $p=2hi\pm1$ there are at most $h^{199/100}/h$ candidates up through $h^{199/100}$, adding the two sign bounds $(h^{199/100}\mp1)/(2h)$. Over **all** $j\ge2$ their combined fraction is below
$$
 \sum_{j=2}^\infty 512^{-j}=\frac{1}{512\cdot511},
$$
because $q>512^{100}$. All larger primes at one pair $(j,b)$ divide the same $F_{bh}<2^{7bh/10}$, and each exceeds $2^{1791j}$. Even counting all their classes separately, they cost at most $7b/(17910j)$. After removing nonunits and the first level, the fraction left exceeds $1/300$ by (2) and integrality. Thus a cover requires
$$
 \frac7{17910}\sum_{\mathcal D(P)}\frac b j
 > \frac1{300}-\frac1{512\cdot511}>\frac7{17910}\frac{17}2,
$$
as asserted. All fractions can be evaluated in one common period for the finite cover.

More concretely, fix **any** set of pairs of total weight $\sum b/j\le42/5$. A cover needs more than $H/25000$ distinct primes beyond those pairs, with $p>(q^j)^{199/100}$ and $p\in\mathcal P_j$, $j\ge2$. Indeed
$$
 \frac1{300}-\frac1{512\cdot511}-\frac7{17910}\frac{42}5 > \frac1{25000},
$$
and each such additional prime costs at most $1/H$. For instance take $b=1$ and $2\le j\le4096$, using $\sum_{j=2}^{4096}1/j\le12\log2<42/5$ (the fourth-degree Taylor lower bound for $\exp(7/10)$ exceeds 2). One may instead take $b=1$ and $j=2,4,8,\ldots$ without end. These statements concern every finite subset of the specified prime families. They do not yield an integer avoiding an infinite family all at once. The unrestricted sum over pairs is not bounded by this argument.

## 8. What the algebraic approach can and cannot do

Here is a guide to the [classification and proof](algebra/OBSTRUCTION.md). For any coprime recurrence $b_n$ put $A=b_1-b_0+b_0\phi$. A genuine factorization through $r$ means a product for $b_{r+dk}$ with some $d>0$, valid on a tail, into two eventually nontrivial integral factors satisfying rational constant-coefficient linear recurrences. Require that neither factor becomes a single geometric progression after any dilation of $k$. This prevents a constant divisor from masquerading as a growing two-factor identity. Exactly the following indices admit such products, with $\ell$ prime and $D\in O$ primitive and prime to $\sqrt5$.
$$
 A\phi^r=\pm D^\ell,\qquad\text{or}\qquad
 A\phi^r=\pm\sqrt5D^\ell\quad(\ell\text{ odd}).
$$
The proof reduces a product of general recurrence sequences to a factorization of a Laurent binomial invariant under conjugation and inversion. In particular a square root of $\overline{A\phi^r}/(A\phi^r)$ with norm $-1$ alone is insufficient, because conjugation interchanges the two factors. The exceptional fourth-power binomial alternative cannot occur, by the parity of the 2-adic valuation of rational norms. The proof also treats finite collections of partial identities that are tried only at selected indices.

When $|N(A)|\notin\{1,5\}$ the eligible set is a finite union with at most one residue per possible prime exponent. Any proof by finitely many prime tests and recurrence products forces a finite prime cover of its complement. For a recurrence with a two-sided unit term, the appendix proves that every such proof attempt misses a set of positive lower density, including in the exceptional norm cases. Thus the convenient automatic avoidance at a unit term cannot be combined with this broad class of finite compositeness proofs.

For the particular $x$ here, $A=C^2$ and $N(C)=q^2+q-1$ has valuation 2 at 19. Hence only exponent 2 is possible. The eligible class consists exactly of the even indices, and a finite prime cover of the odd indices is already provided. For arbitrary seeds, Theorem 3 in the appendix gives the following restrictions when one uses the specified primes and genuine product identities with no geometric factors on subprogressions.

| Available primes | How a partial cover can be completed |
|---|---|
| Union of the 23 Graham, Knuth, Wilf, Nicol and Vsemirnov primes listed in the appendix | The primes must already cover all indices. |
| The 30 Ismailescu–Son primes, also used in Nistal's rotation and here | Every miss must lie in a single eligible square parity, unless there are no misses. |
| The six primes of [Dubickas, Novikas and Šiurys, §4](https://web.vu.lt/mif/j.siurys/files/2013/10/sdarticle.pdf#page=11) for the parity recurrence | Only 2 can divide a primitive sum of two squares from the opposite parity, and it hits only one class modulo 3. |

These are restrictions for those lists. The last section of the appendix gives a local necessary and sufficient condition for CRT realization with **any** prescribed finite prime list and specified power identities. Different lists may lead to other constructions. None of these conclusions classifies arbitrary integer factorizations, infinite families of identities or a norm argument that supplies no recurrence product.

## 9. Reproduction and verification boundary

Use the following from the report directory. The finite certificate is self-contained. The optional search scripts in [explore](explore/) use the earlier investigation's prime list and are unnecessary for verification.

~~~sh
timeout -k 5 220 bash verify/run.sh
cd lean
timeout -k 5 1200 lake build
timeout -k 5 800 lake env leanchecker --fresh Projection
timeout -k 5 800 lake env leanchecker --fresh Selection
~~~

* [Oracle A](verify/oracle_a.py) checks the published residues, the construction and both covered parities by forward exact recurrences. It proves small primalities by factoring $p-1$ and certifying orders, and counts permitted residue classes directly for the two lists.
* [Oracle B](verify/oracle_b.py) uses trial division, modular fast doubling, rank reduction, residue unions and scaled integer sums. It also checks $z(T)=2q$ directly. The programs were written independently with no shared implementation. Both use the common certificate, the defining congruences for the large primes and integer inequalities for the proof constants.
* Each program rejected 56 of 56 negative controls. [Run log and hashes](verify/run.log) record 3/3 byte-identical replays **within each oracle** under Python -I -B, -I -O -B and -I -B -W error. The two outputs have different formats. The runner checks syntax for floating literals, true division and bare assertions, and checks the directory for Python caches. The oracles verify the finite inputs and arithmetic, without enumerating the massive sets of terms.
* [Projection.lean](lean/Projection.lean) proves the rank rule, uniqueness, simultaneous CRT projection, tail-cover necessity and the general lift and square counting bounds. [Selection.lean](lean/Selection.lean) proves the selection lemma for arbitrary depth and finite exclusion set. Both use Lean 4.33.1 with Mathlib v4.33.1 as described in the [Lean notes](lean/README.md). The [build](lean/build.log) and fresh replays in [checker.log](lean/checker.log) returned zero. The audited declarations use only standard axioms. The algebraic classification, the finite instance, sieve and quantitative estimates are mathematical proofs with separate arithmetic checks, outside those Lean theorems.

**Conclusion.** The results exclude a large class of possible finite covers for a single, completely specified all-composite sequence. A finite cover involving sufficiently many primes of high rank has not been excluded. The full existence or nonexistence assertion is unresolved.

