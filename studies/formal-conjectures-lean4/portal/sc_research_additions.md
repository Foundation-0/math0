> Source extracts from 1337isnot1337/solved-conjectures. Copyright 2026 Repository contributors, MIT. See [license](SC_LICENSE). Relative references within extracts resolve against their linked upstream source files. Headings and selection are local.

## [research/alexandersson-parking-asymptotics/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/alexandersson-parking-asymptotics/README.md)
 # Excedance roots of parking functions

**Research draft for review.** The drafts give an exact real-rootedness theorem at and above 2m−1 spaces, a limiting nonreal fraction at 2m−2, and zero scaling laws including a Bergman limit for the reciprocal Airy transform.

For a parking function $`w=(w_1,\ldots,w_n)`$, let $`E_n(t)`$ count parking functions with a factor of $`t`$ for every position $`i`$ with $`w_i>i`$. Jivin Meena's length-17 counterexample refutes Alexandersson's real-rootedness conjecture. The existing Lean development verifies the length-17 coefficient row and its nonreal-root certificate. [Author's statement and attribution](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#counterexamplesParkingPeaks) · [Published proof and Lean scope](https://itsdavis.com/solved-conjectures/results/alexandersson-parking-excedance/)

The [uniform half-density dichotomy](DENSITY-DICHOTOMY.md) gives a sharp boundary for sufficiently large $`m`$. With $`n\ge2m-1`$ spaces all roots are simple and negative. With $`m\le n\le2m-2`$ a positive fraction of the roots stay a fixed distance from the real line, uniformly in $`n`$. When $`m/n\to1`$, the [explicit lower bound](SQUARE-FRACTION.md) gives more than $`m/400`$ nonreal roots for sufficiently large $`m`$, counted with multiplicity.

The [intermediate-scale theorem](MESOSCOPIC.md) counts $`\Theta(nh^2)`$ roots inside $`|\log t|\le h`$ when $`h\to0`$, $`nh^2\to\infty`$ and $`n-m=o(nh)`$. It also gives different exponential rates for upper and lower tails of the excedance count.

If the surplus $`r=n-m`$ grows faster than $`\sqrt n`$ and stays $`o(n)`$, the [surplus crossover theorem](SURPLUS-CROSSOVER.md) finds order $`r^2/n`$ nonreal roots in every window $`|\log t-2r/n|\le\epsilon r/n`$ for fixed $`\epsilon>0`$. The [zero-free region](SURPLUS-ZERO-FREE.md) places the nearest root in the log coordinate between $`(\sqrt2-o(1))r/n`$ and $`(2+o(1))r/n`$.

For $`\sqrt n=o(r)`$ and $`r=o(n^{4/5})`$, the [parabolic window](PARABOLIC-WINDOW.md) relates the limiting roots to Chernoff's distribution and gives their scale $`(r/n^2)^{1/3}`$ about the finite transition center. The [closest-pair certificate](CHERNOFF-NEAREST.md) gives the limiting distance constant $`9.52930803828\ldots`$ in these coordinates. The [complex zero count](CHERNOFF-ZEROS.md) gives the leading cubic constant and a vertical strip containing every limiting zero. The [local count](CHERNOFF-LOCAL.md) gives the number in shrinking height intervals. The [odd-frequency expansion](MICROSCOPIC.md) predicts gaps of at most order $`T^{-2}`$ between heights of limiting zeros and places all sufficiently high parking-limit zeros in the right half-plane. The [scaled distances](ZERO-DISTANCE-LAW.md) have a limiting distribution with infinite mean. A [Gaussian limit for reciprocal-square phases](RECIPROCAL-TAIL.md) gives the precise tail $`\nu((s,\infty))\sim1/(2s)`$. A [certified off-axis zero and recurrence argument](CHERNOFF-BAND.md) give a matching linear count for the exceptions to concentration near the imaginary axis.

The [critical surplus window](CRITICAL-SURPLUS.md) resolves individual roots near the finite transition center when $`r=o(n)`$ and $`r/n^{4/5}`$ tends to a positive constant or infinity. A Brownian motion with parabolic drift enters the limit at the $`n^{4/5}`$ scale.

At a uniformly sampled height, the [Bergman limit theorem](BERGMAN-LIMIT.md) relates groups of zeros of the reciprocal Airy transform to the determinantal process of Peres and Virág. It gives an explicit disk-avoidance probability in the rescaled coordinates.

The [asymptotic proof](ASYMPTOTIC.md) shows that the original unweighted polynomials have arbitrarily many distinct nonreal roots as the length increases. A [rational certificate for two limiting conjugate pairs](LIMIT-ZEROS.md) gives explicit locations on the square-root scale. The [zero-density theorem](ZERO-DENSITY.md) gives a logarithmic count of nonreal roots in a larger shrinking window. The [extra-spaces theorem](EXTRA-SPACES.md) extends the unbounded count to parking functions with up to order √n empty spaces, for each limiting ratio of empty spaces to √n. When the surplus grows faster than $`\sqrt n`$ and remains $`o(n)`$, the [intermediate-surplus theorem](INTERMEDIATE-SURPLUS.md) gives a Gaussian limit and excludes roots from every fixed disk on the $`1/\sqrt n`$ scale. The [fixed-density theorem](FIXED-DENSITY.md) proves a zero-free neighborhood of $`1`$ when a positive fraction of spots stays empty and locates a positive-real accumulation point of nonreal roots at sufficiently high fixed density.

The [smallest-root theorem](SMALL-ROOTS.md) gives a reciprocal-gamma limit near zero. The roots of any fixed finite rank by increasing modulus are asymptotic to $`-j/n`$.

For $`n\ge2m-1`$ and $`m<n`$, the [half-density theorem](HALF-DENSITY.md) gives an exact determinant, all simple negative roots, and strict interlacing as cars are added.

Removing one space gives a [limiting nonreal fraction](HALF-DENSITY-BOUNDARY.md) of about 62.1%. The [one-spot interpolation](HALF-DENSITY-PERTURBATION.md) determines how much of the weight correction is needed for the first collision and counts the nonreal roots near that threshold.

## Exact root counts

Every consecutive pair $`E_{n-1},E_n`$ strictly interlaces for $`2\le n\le16`$. The degree of $`E_n`$ is $`n-1`$. The first departure from real-rootedness is at length 17, and the number of nonreal roots increases in steps through length 144. The verifier uses integer arithmetic and checks that each row has only simple roots.

| Lengths | Nonreal roots |
| ---: | ---: |
| 1–16 | 0 |
| 17–29 | 2 |
| 30–43 | 4 |
| 44–54 | 6 |
| 55–65 | 8 |
| 66–78 | 10 |
| 79–89 | 12 |
| 90–99 | 14 |
| 100–110 | 16 |
| 111–120 | 18 |
| 121–131 | 20 |
| 132–143 | 22 |
| 144 | 24 |

## Coefficients and root certificates

The first coefficient calculation factors the published marked-position recurrence into two binomial transforms. A state with $`a`$ marked positions and $`u`$ unmarked entries counts partial objects after processing the preceding preference values. At value $`j`$, choose $`s`$ new marks among the $`j-1-a`$ eligible unused positions. Insert $`v`$ identical unmarked entries into the existing list in $`\binom{u+v}{v}`$ ways. The factors are independent, which allows one transform on the marked count followed by a separate transform on the length of the unmarked list. Keep states with $`a+s+u+v\ge j`$ to enforce the parking prefix condition. After value $`n`$, the state with $`k`$ marks and total length $`n`$ is the coefficient of $`x^k`$ in $`E_n(1+x)`$. A final binomial transform gives the actual coefficients.

The second calculation uses the [Worpitzky recurrence in the upstream research note](https://github.com/1337isnot1337/solved-conjectures/blob/add67fb2/research/alexandersson-parking/README.md#an-exact-recurrence-for-the-worpitzky-transform). If $`q_n(m)`$ is the coefficient of $`t^m`$ in $`E_n(t)/(1-t)^{n+1}`$, that recurrence is

```math
q_n(m)-q_n(m-1)=\sum_{\ell+r=n-1}(\ell+1)q_\ell(m)q_r(m-1).
```

The replay verifies equality of the full coefficient vectors from the two calculations and compares the entire length-17 row with the published certificate.

To count real roots, form the Sturm chain beginning with $`E_n,E_n'`$. Each next polynomial is a positive multiple of the negative rational remainder. The program keeps the steps integral by using positive pseudodivision multipliers and dividing by positive coefficient content. Sturm variations at the two infinities depend only on the degrees and leading signs. A nonzero constant at the end verifies squarefreeness, so subtracting the real-root count from the degree gives the nonreal-root count with multiplicity.

For interlacing, start the negative-remainder chain at $`E_n,E_{n-1}`$. Through $`n=16`$, the degrees drop by exactly one at every step and every leading coefficient is positive. Working backwards from the constant, the negative remainder gives alternating signs at the roots of the smaller polynomial. The intermediate value theorem and the signs at infinity give one root in each gap and one beyond each extreme root. This proves strict interlacing, including the two end gaps.

## An infinite weighted extension

For $`n\ge N`$, give positions $`1,\dots,N-1`$ weight one and positions $`N,\dots,n-1`$ weight $`L>0`$. In the weighted polynomial, each excedance contributes $`t`$ times its position's weight. The position $`n`$ can never be an excedance.

If the preference at position $`n-1`$ is an excedance, it must equal $`n`$. All other preferences are at most $`n-1`$ by the parking prefix condition. Deleting that position leaves a parking function of length $`n-1`$ with the same remaining excedances. This is the [published marked-position deletion identity](https://github.com/1337isnot1337/solved-conjectures/blob/add67fb2/research/alexandersson-parking/README.md#a-multiaffine-refinement-that-would-suffice). Iterating it shows that the coefficient of $`L^{n-N}`$ in the weighted polynomial is $`t^{n-N}E_N(t)`$.

Dividing by $`L^{n-N}`$ and sending $`L`$ to infinity gives coefficientwise convergence to that polynomial. Choose disjoint disks around its nonreal roots that avoid the real axis. Rouché's theorem preserves the number of roots in those disks for sufficiently large $`L`$. Taking $`N=144`$, for every $`n\ge144`$ there are positive position weights giving at least 24 nonreal roots. This statement allows the weights to depend on $`n`$. The unweighted counts are finite results.

## Replay

The standard-library verifier defaults to length 48. The optional GMP replay speeds up the same exact Sturm calculation. The Python and GMP versions agree through length 113. Both consume coefficient rows checked against the two recurrences and the length-17 reference.

```sh
cd research/alexandersson-parking-asymptotics
python3 verify_root_counts.py

c++ -O3 -std=c++17 sturm_gmp.cpp $(pkg-config --cflags --libs gmpxx) -o /tmp/parking-sturm
set -o pipefail
python3 verify_root_counts.py --through 144 --coefficients | /tmp/parking-sturm
```

## Small independent coefficient check

From this directory, run `python3 -B test_preference_words.py`. It enumerates every
preference word of lengths 1 through 6, retains exactly those whose sorted entries
satisfy `a_i <= i`, and counts strict excedances on the original word. Every coefficient
is compared with both existing formulas. The first three rows are `[1]`, `[2, 1]`,
and `[6, 9, 1]`; each checked row sums to `(n + 1)^(n - 1)`.

## Contribution and review

Adapted from [MathProofs](https://github.com/farilyaz/MathProofs/tree/07600ed6035d86ac04d043bdd81d83029eed8ea0/conjectures/parking-function-excedances) by Farzeen Ilyas Zargar (@farilyaz) with AI assistance. See the [MIT license](LICENSE). The published square-case counterexample is due to Jivin Meena. Upstream already carries the finite certificate. The submission focuses on the threshold, scaling, and limiting theorems.

Please review the determinant argument and its sign conventions, then the asymptotic root count and the passage from convergence of analytic functions to their zero processes. The tests sample coefficients, root counts and finite windows.
 
---

## [research/alladi-erdos-hoggatt-additive-partitions/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/alladi-erdos-hoggatt-additive-partitions/README.md)
 # When does a saturated set determine a unique additive partition?

OpenAI Codex and Cinna Davis · 26 December 2026

Split the positive integers into two classes. The split **avoids** a set $`S`$ if no two distinct members of one class have a sum in $`S`$. Call $`S`$ **saturated** if some split avoids it and no split avoids any enlargement by a missing sum $`m\ge3`$. The sums 1 and 2 impose no conditions. Interchanging the classes gives the same partition.

Alladi, Erdős and Hoggatt ended their 1978 paper with two questions. Does saturation force uniqueness? Evans answered **no** in 1981 with a saturated set admitting exactly two partitions. The final, conditional question asks which saturated sets do give uniqueness. See p. 211 at <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=11> and Evans's construction on pp. 244–245 at <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=6> and <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=7>.

**Criterion.** Start with $`S\cup\{1,2\}`$. Whenever $`u\lt v\lt2u`$ are present, insert $`2u-v`$. Include all integers obtainable by finitely many such steps. A saturated set determines a unique partition exactly when every consecutive pair $`u,v`$ in the resulting set with $`u\ge2`$ satisfies

```math
v\lt2u.
```

For example, consider $`S=\{1,2,6,7,13,19,25,\ldots\}`$, where the terms from 7 onward increase by six. The gap from 2 to 6 looks too large. But 6 and 7 give 5, then 5 and 6 give 4, and 4 and 5 give 3. The resulting list passes the test.

In fact the partition is given by repeating $`000111`$ from position 1. For a sum $`6j+1`$ the two residues lie in opposite classes, and at 6 the only exception would be the excluded pair $`3+3`$. The missing sums 3, 4 and 5 occur among the first three zeros. Each larger missing sum is $`6j+x+y`$ with $`j\ge1`$ and $`1\le x,y\le3`$, so the distinct positions $`x`$ and $`6j+y`$ are both zeros. The gap test gives uniqueness for every infinite avoidable set. Thus this partition is the only one that could avoid an enlargement, and the missing sums show that $`S`$ is saturated.

Chow and Long already counted the partitions from the number of connected components of the additive graph, <https://timothychow.net/add.pdf#page=14>. The proof here finds the least vertex of every component directly from the gaps. It applies Fischler's overlap lemma to component labels and shows that every free choice in the closed list extends indefinitely. A separate rule tracks color differences to characterize avoidability and saturation. The review also derives the gap formula from earlier work on words with prescribed periods.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews examined the mathematics and prior work. The proof has no external refereeing or formal verification.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/alladi-erdos-hoggatt-additive-partitions/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/alladi-erdos-hoggatt-additive-partitions/REVIEW.md>

 
---

## [research/bala-supercongruence/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/bala-supercongruence/README.md)
 # Three extra powers of p in Bala's binomial sum

**Research draft for review.** For p ≥ 5 and r ≥ 2 the draft proves divisibility of the successive prime-power difference by p^(3r+3). The related product argument gives the corrected threshold of two or more factors.

[Conjecture 3 and the two-factor threshold](PRODUCTS.md) · [Next digit](NEXT_DIGIT.md) · [General comparison](TRANSFER.md)

**[All orders at a fixed prime](INTERPOLATION.md)** · An extension to signed
products of any length, with a convergent interpolation when the sign
after expanding the binomial factors alternates. Includes the prime 3.
[Level checks](check_levels.py) · [Auxiliary checks](check_states.py)

**Proof draft for independent review.** For integers $`n\ge1`$ put

```math
a(n)=\sum_{k=0}^n \binom{n+k-1}{k}\binom{3n+k-1}{k}.
```

We prove [Peter Bala's Conjecture 1, OEIS A397436](https://oeis.org/A397436).
For every prime $`p\ge5`$ and every integer $`r\ge2`$,

```math
\boxed{a(p^r)\equiv a(p^{r-1})\pmod {p^{3r+3}}.}
```

**[General comparison theorem](TRANSFER.md)** · A second argument uses
the central binomial coefficient to treat arbitrary integer pairs.
It gives a formula modulo $`p^{5r}`$ for $`p\ge7`$ and $`5^{5r-1}`$ for $`p=5`$.
[Exact binomial checks](check_family.py)

The exponent is sharp already at $`(5,2)`$. The [next-digit theorem](NEXT_DIGIT.md)
gives a criterion for gaining one further power at every level, including
an unconditional extra factor of seven for $`p=7`$.

The
[proof of Conjecture 2](https://github.com/A-guy-with-AI/A397436-supercongruence-proof/tree/9b1aef08fe4ec8322a7ef060e777681d1a95ed04)
uses a split into multiples and nonmultiples of $`p`$ and identifies the
need for cancellation in Conjecture 1. We use the same split. The key
step here is to express both contributions using **the same two moments**
and eliminate them with a double harmonic sum identity. The argument
below is self-contained. The linked Lean verification concerns Conjecture 2.

## 1. Reduction to two moments

Write $`N=p^r`$, $`M=N/p`$. All congruences are in the rationals with
denominators prime to $`p`$, or in their completion. The pair $`(5,2)`$
is handled directly in Section 6. Hence $`p\ge7`$ or $`p^2\mid M`$.

Define

```math
F_j=\prod_{i=1}^j(1+M/i)(1+3M/i),\quad
S=\sum_{j=1}^M F_{j-1},\qquad T=\sum_{j=1}^M (M/j)F_{j-1}.
```

Empty products equal one. All $`F_j`$ up to $`j=M-1`$ equal one modulo $`p`$,
so $`S\equiv0\pmod p`$. We will also use

```math
\sum_{j=1}^M j^i F_{j-1}\equiv0\pmod {p^2}
\quad(i=0,1,2;\ p^2\mid M). \tag{1}
```

In consecutive blocks $`j=bp+1,\ldots,bp+p`$ the weight is constant
modulo $`p^2`$, since the intervening factors have $`p\nmid j`$.
The unweighted sum of powers in each block vanishes modulo $`p`$.
Thus we can replace the common weight by one modulo $`p^2`$ in the sum.
The full unweighted sums vanish modulo $`p^2`$ by the elementary formulas.

We have $`F_{M-1}\equiv1`$ and $`a(M)\equiv4`$ modulo $`p^3`$.
Indeed, among $`i<M`$ only $`i=uM/p`$ for $`1\le u<p`$ have $`v_p(M/i)=1`$.
For $`v_p(M/i)=2`$ the sum of $`M/i`$ vanishes modulo $`p^3`$ by pairing
$`i`$ with $`M-i`$. The valuation-one factors have product one modulo $`p^3`$
by $`\sum 1/u\equiv0\pmod{p^2}`$ and $`\sum 1/u^2\equiv0\pmod p`$
over $`1\le u<p`$ (pair $`u,p-u`$ for the first and sum powers for the second).
The $`j`$th positive-index summand of $`a(M)`$ is $`3(M/j)^2F_{j-1}`$.
Before $`j=M`$ these sum to zero modulo $`p^3`$ by the same inverse-square
sum. The endpoint contributes $`3F_{M-1}`$.

Telescoping $`F_j-F_{j-1}=(4M/j+3M^2/j^2)F_{j-1}`$ now gives

```math
4T=F_M-a(M),\qquad F_M=8F_{M-1},\qquad T\equiv1\pmod{p^3}. \tag{2}
```

Let $`A`$ be the sum of the terms of $`a(N)`$ with $`p\nmid k`$, and $`B`$
the sum with $`p\mid k`$ minus $`a(M)`$. We will exhibit $`p`$-integral
constants $`c,d`$ such that, modulo $`p^3`$,

```math
\begin{aligned}
 A/(3N^3)&\equiv c(F_M-4S-3T)+4dS,
 \\ B/(3N^3)&\equiv -c(2S+5T).
\end{aligned} \tag{3}
```

Their sum reduces to $`(4d-6c)S`$ by (2). We prove $`2d\equiv3c`$
modulo $`p^2`$ for $`p\ge7`$ and modulo $`p`$ for $`p=5`$. This suffices
since $`p\mid S`$ and (1) applies when $`p=5`$.

## 2. Unit harmonic sums with uniform precision

For $`s\ge1`$ write $`L_s=\sum_{a=1}^{p-1}a^{-s}`$ and

```math
H_s(j)=\sum_{\substack{1\le i\lt pj\\p\nmid i}}i^{-s}.
```

In particular $`L_s\equiv0\pmod p`$ unless $`p-1`$ divides $`s`$,
by summing powers in the multiplicative group of the field.
We need the following expansions with **integral** remainder functions
for all nonnegative integers $`j`$:

```math
\begin{aligned}
 H_2(j)&=pcj+p^2 b j^3+p^4 j^3 R_2(j),
 \\ H_1(j)&=-p^2 c j^2/2+p^3 e j^4+p^5 j^4 R_1(j),
 \\ H_3(j)&\in pj^2\mathbb Z_p .
\end{aligned} \tag{4}
```

Here $`b,e`$ are integral and both vanish modulo $`p`$ for $`p\ge7`$.
In particular $`c\equiv L_2/p`$ modulo $`p^2`$ for $`p\ge7`$, and modulo
$`p`$ for $`p=5`$.

To prove (4), expand each block in powers of $`pq/a`$:

```math
H_s(j)=\sum_{h\ge0}(-p)^h\binom{s+h-1}{h} L_{s+h}
 \sum_{q=0}^{j-1}q^h .
```

The last power-sum polynomial has degree $`h+1`$, zero constant term,
and coefficients of valuation at least $`-\lfloor\log_p(h+1)\rfloor`$.
Indeed expand $`q^h`$ in falling factorials with integer coefficients,
then sum each falling factorial of order $`i`$ to the falling factorial of
order $`i+1`$ at $`j`$ divided by $`i+1`$. Thus the series converges
coefficientwise with tails uniformly small on integral arguments.
Reversing the blocks and replacing $`a`$ by $`p-a`$ gives
$`H_s(-j)=(-1)^{s+1}H_s(j)`$, using the negative of the sum from $`-j`$
to $`-1`$ for negative limits. This is a power series identity since a
nonzero first coefficient would dominate at sufficiently small nonzero
arguments $`j=p^t`$.

For $`H_2`$ the linear coefficient is divisible by $`p`$, and the cubic
starts at $`h=2`$ with a multiple of $`p^2 L_4`$. Terms of degree at
least five require $`h\ge4`$. For $`p=5,h=4`$ the possible denominator
is canceled by $`\binom{5}{4}`$, and otherwise the coefficient bound gives
at least four powers of $`p`$. For $`H_1`$ the quartic starts with a
multiple of $`p^3 L_4`$. Degrees at least six require $`h\ge5`$ and have
valuation at least five, using $`5\mid L_6`$ when $`p=h=5`$.
For $`H_3`$ evenness and the bound for $`h\ge1`$ suffice.
Finally pairing $`i`$ with $`pj-i`$ yields

```math
2H_1(j)=-\sum_{t\ge1}(pj)^t H_{t+1}(j).
```

Only $`t=1`$ contributes to the quadratic coefficient, giving (4).

## 3. Multiples of p

Let $`V(j)`$ be the product of $`(1+N/i)(1+3N/i)`$ over $`1\le i<pj`$
with $`p\nmid i`$. Factoring the remaining indices gives exactly

```math
B/(3N^3)=\sum_{j=1}^M F_{j-1}\frac{V(j)-1}{Np^2 j^2}.
```

In the numerator the linear and quadratic terms in $`N`$ are
$`4NH_1(j)+N^2(8H_1(j)^2-5H_2(j))`$. After division the square of
$`H_1`$ is negligible modulo $`p^3`$ by (4). The cubic coefficient is
a linear combination over $`\mathbb Z_p`$ of $`H_1^3,H_1H_2,H_3`$
by Newton's identities, hence divisible by $`pj^2`$.
Higher terms have integral coefficients and after division have
valuation at least $`3r-2-2v_p(j)\ge r`$. When $`r=2`$ and $`p\mid j`$,
the quartic coefficient is also zero modulo $`p`$ since each complete
unit block has the same product polynomial modulo $`p`$, and raising it
to the $`j`$th power leaves only powers divisible by $`p`$. Degrees at
least five already give valuation at least $`2r`$.

Substituting (4), the quotient is therefore congruent to

```math
-2c-5cM/j+4pej^2-5N b j\pmod {p^3}.
```

The omitted $`H_2`$ remainder contributes a multiple of $`Np^2j`$.
The last two displayed corrections sum to zero with weights $`F_{j-1}`$:
for $`p\ge7`$ use $`p\mid b,e`$ and $`\sum j^2 F_{j-1}\equiv0\pmod p`$,
and for $`p=5`$ use (1) and $`r\ge3`$. This proves the second line of (3).

## 4. Nonmultiples of p

For $`k=pq+a`$ with $`0\le q<M`$ and $`1\le a<p`$, the summand divided by
$`3N^2`$ equals $`F_q/k^2`$ times the product of $`(1+N/i)(1+3N/i)`$
over units $`i<k`$. Expand this last product in $`N`$. After division by
one further $`N`$, degrees at least three vanish modulo $`p^3`$. The
quadratic term contributes $`N`$ times an integral sum. Modulo $`p`$ its
coefficient summed over each block is independent of $`q`$: $`F_q\equiv1`$
and every preceding complete block has product polynomial with zero
linear and quadratic coefficients modulo $`p`$ by $`L_1,L_2\equiv0`$.
Since $`p\mid M`$, the quadratic contribution also vanishes.

The constant part after division is

```math
\begin{aligned}
\frac1N\sum_{q=0}^{M-1} F_q(H_2(q+1)-H_2(q))
&=\frac{F_M H_2(M)}N-
\sum_{j=1}^M F_{j-1}(4M/j+3M^2/j^2)\frac{H_2(j)}N
\\ &\equiv c(F_M-4S-3T)\pmod {p^3}.
\end{aligned}
```

Indeed the cubic correction at the endpoint is $`pbM^2 F_M`$.
Inside the sum it is $`pb`$ times the weighted sum of $`4j^2+3Mj`$,
zero modulo $`p^3`$ after multiplication by $`pb`$, by the same reasoning
as in Section 3. The remainder in (4) has three spare powers after
canceling $`M`$ and the denominators.

For the linear part put

```math
D(q)=\sum_{1\le i\lt a\lt p}\frac1{(pq+i)(pq+a)^2},\qquad d=D(0).
```

The linear contribution to $`A/(3N^3)`$ is

```math
4\sum_{q=0}^{M-1} F_q
\left(D(q)+H_1(q)(H_2(q+1)-H_2(q))\right).
```

The product of harmonic sums vanishes modulo $`p^3`$ by (4).
Write $`H(s_1,\ldots,s_k)`$ for the sum of
$`i_1^{-s_1}\cdots i_k^{-s_k}`$ over $`1\le i_1<\cdots<i_k<p`$.
Expansion gives

```math
D(q)\equiv d-pq(H(2,2)+2H(1,3))+p^2q^2 z\pmod {p^3}
```

for a fixed integral $`z`$. For $`p\ge7`$ both double sums vanish modulo
$`p`$: reversing indices interchanges the exponents modulo $`p`$, and
$`H(i,j)+H(j,i)=L_i L_j-L_4`$ when $`i+j=4`$.
Now $`\sum q^i F_q\equiv0\pmod p`$ for $`i=1,2`$ by summing powers.
For $`p=5`$ these moments even vanish modulo $`p^2`$ by (1), with $`q=j-1`$.
Hence the linear part is $`4dS`$, completing (3).

## 5. Matching the slopes

We prove $`2d\equiv3L_2/p`$ modulo $`p^2`$ for $`p\ge7`$ and modulo $`p`$
for $`p=5`$. We first show $`H(1,1,2)\equiv0\pmod p`$ for $`p\ge7`$.

For $`m\ge1`$ use the polynomial identity

```math
\sum_{k=1}^m \frac{(-1)^{k-1}}k\binom mk
 \prod_{i=1}^{k-1}(1+x/i)
=\frac{1-\prod_{i=1}^m(1-x/i)}x .
```

Multiplication by $`x`$ reduces this to Vandermonde's identity for
$`\sum_{k=0}^m\binom mk\binom{-x}k`$. Divide by $`m`$, then sum over
$`m=1,\ldots,p-1`$. Since $`\sum_{m=k}^{p-1}\binom mk/m=\binom{p-1}k/k`$,
comparison of coefficients of $`x^2`$ modulo $`p`$ gives

```math
-H(1,1,2)\equiv H(1,1,1,1)+H(1,1,2).
```

Here $`(-1)^k\binom{p-1}k\equiv1`$, and the right side separates whether
the largest of three indices equals $`m`$. The fourfold sum is zero
modulo $`p`$ since $`\prod_{i=1}^{p-1}(1+x/i)\equiv1-x^{p-1}`$.
This proves the assertion.

The constant coefficient of the same summed identity is

```math
\sum_{k=1}^{p-1}\frac{(-1)^{k-1}}{k^2}\binom{p-1}k
=\frac{L_1^2+L_2}2.
```

Expanding $`(-1)^k\binom{p-1}k=\prod_{i=1}^k(1-p/i)`$ gives

```math
-L_2+p(d+L_3)-p^2(H(1,1,2)+H(1,3))
\equiv L_2/2\pmod{p^3}.
```

For $`p\ge7`$ both sums multiplying $`p^2`$ vanish modulo $`p`$ and
$`2L_3\equiv-3pL_4\equiv0\pmod{p^2}`$ by reflection.
For $`p=5`$ reduce the identity modulo $`p^2`$ and use $`p\mid L_3`$.
Dividing by $`p`$ proves the claimed congruence, and (4) replaces
$`L_2/p`$ by $`c`$. Section 1 now completes the cancellation.

## 6. Exceptional pair and reproducibility

Direct summation gives

```math
a(25)-a(5)=5^9\cdot6749465229551631015816048502396.
```

Run the following from the repository root with Python 3.10 or later.

~~~sh
python3 research/bala-supercongruence/verify.py
python3 research/bala-supercongruence/check_modular.py
~~~

The first script computes the exceptional pair both from binomial coefficients
and by the exact ratio of consecutive summands. For the other prime
powers through 5500 it checks the two lines of (3) **separately** and
the harmonic congruence, as well as the final divisibility. It extracts
$`c`$ modulo $`p^3`$ from $`H_2(p^2)/p^3`$ using (4).
The second script checks all 62 eligible prime powers through 50,000
by canceling the powers of $`p`$ before modular inversion.
The general proof is the argument above. These finite checks do not
constitute formal verification.


## Source history

The [November research attempt](https://github.com/the-omega-institute/trureturing/issues/27712)
reports Conjecture 1 unresolved at its deadline. The
[Lean4Human problem statement](https://github.com/lean4human/L4H-20261212-000928-76A1-BalaBinomialSupercongruenceAtSuccessivePrimePowers)
uses negative upper binomial indices. The two signs cancel since
$`\binom{-m}{k}=(-1)^k\binom{m+k-1}{k}`$.
The [counterexample to Conjecture 3](https://github.com/the-omega-institute/trureturing/pull/23786)
concerns a different, more general statement.

## Contribution and review

Adapted from [MathProofs](https://github.com/farilyaz/MathProofs/tree/07600ed6035d86ac04d043bdd81d83029eed8ea0/conjectures/bala-supercongruence) by Farzeen Ilyas Zargar (@farilyaz) with AI assistance. See the [MIT license](LICENSE).

Please check the uniform moment bounds, the cancellation of the first three powers and the extension to signed products. The earlier one-factor counterexample is credited in the notes.
 
---

## [research/besicovitch-half/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/besicovitch-half/README.md)
 # Five disjoint balls near the six-centre extremum

[Issue 3041](https://github.com/1337isnot1337/solved-conjectures/issues/3041) tracks [ProofAtlas 429](https://www.proofatlas.ai/open-problems/#problem-besicovitch-planar-half-lower-density-rectifiability). Besicovitch's question remains open here. This note gives a local obstruction, then a conditional consequence for the density threshold.

[The quantitative note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/threshold.md) gives a separate computer-assisted argument for a threshold of 0.691. It uses the same idea of allowing a radius above one and does not assume Lin’s classification. [The four-ball note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/growth.md) records another test using a nearly diametral pair. These are research drafts.

## The question

Let $`E`$ be a Borel subset of the plane with finite Hausdorff length. Suppose

```math
\liminf_{r\downarrow 0}
\frac{\mathcal H^1(E\cap B(x,r))}{2r}>\frac12
```

at almost every point of $`E`$ with respect to its length. Must countably many Lipschitz images of the real line cover $`E`$ up to a set of length zero?

See [Besicovitch (1928), p. 454](https://doi.org/10.1007/BF01451603) and [De Lellis, Glaudo, Massaccesi and Vittone, Conjecture 1.1](https://arxiv.org/pdf/2404.17536v2#page=2). Write $`\sigma`$ for the infimum of sufficient uniform lower-density thresholds with the non-strict inequality, as in their Definition 1.2. The [Besicovitch–Dickinson example](https://arxiv.org/pdf/2607.05206#page=2) gives $`\sigma\ge 1/2`$.

## Why allow a radius above one?

Suppose two parts of the support of a measure are a unit apart. A ball of radius at most one centred on one part misses the other part if the ball is open. This makes it possible to count masses from opposite parts even when the balls overlap in the ambient plane.

[Yongxi Lin's six-centre paper](https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/paper/six-point-constant.tex) studies packings with this unit cap. It identifies a particular arrangement where several choices of radii tie. At that arrangement one ball in a sibling pair can grow as the other shrinks. Increase one radius beyond one and check its distance from every other selected centre. If the balls are disjoint in the plane, we can count their entire masses without distinguishing parts.

## An obstruction on a box of configurations

Let $`e=(1,0)`$, and let $`J(x)=e-x`$. Define two rectangles

```math
\begin{aligned}
U &= [-0.817,-0.812]\times[0.578,0.582],
\\ V &= [-0.257,-0.253]\times[-0.691,-0.687].
\end{aligned}
```

Consider five centres, chosen independently in the indicated sets, and take the following radii in the same order.

```math
\begin{array}{c|ccccc}
\text{centre} & 0 & U & V & J(U) & J(V)
\\ \hline
\text{radius} & 0.17 & 0.82 & 0.56 & 0.29 & 1.09
\end{array}
```

**Lemma.** Suppose a Borel measure $`\mu`$ on the plane satisfies $`\mu(S)\le\mathrm{diam}(S)`$ for every nonempty bounded Borel set $`S`$. It cannot satisfy $`\mu(B(x,r))\ge c r`$ at all five displayed centre-radius pairs if $`c\ge 400/293`$.

**Proof.** For every pair of distinct columns $`i,j`$, write $`d`$ for the distance of the chosen centres and $`s`$ for the sum of their radii. Direct interval bounds give

```math
s\lt d\lt 4-s .
```

For clarity, subtract the coordinate intervals of the two columns. For each resulting interval $`[a,b]`$ take the lower and upper bounds $`\max(0,a,-b)^2`$ and $`\max(a^2,b^2)`$ for the squared coordinate difference. Sum the two lower bounds and the two upper bounds. Subtract $`s^2`$ from the first sum and subtract the second sum from $`(4-s)^2`$. The respective minima over the ten pairs are 3078 and 53855 millionths. [The integer check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/verify.py) works in thousandths before squaring.

Thus the five open balls are disjoint. Their union has diameter strictly below four, since twice the largest radius is also below four. The sum of the radii is $`293/100`$, so the union has mass at least four, a contradiction. $`\square`$

This lemma uses just the five lower bounds. For the transfer below, the radius 1.09 is available because one may take the original gap arbitrarily small relative to the range of radii in the density hypothesis.

## A conditional strict improvement

We give the dependency explicitly. Lin's [registered Lean project](https://github.com/CoolRmal/Besicovitchs-1-2/tree/8b0e98aa712374c96da7e619624f5b36ed8d5fd3) gives $`0.6934`$. The sharper finite classification below is from the companion paper. We have not independently verified its certificates.

Set $`s_*=0.69330642182590487\ldots`$ as defined by the isolation box and two equations in that paper, and put $`c_*=2s_*`$. The finite hypothesis we use is the following.

* Label roots $`0,e`$ red and blue, respectively. Choose two children per root, each at distance at most one from its root, with each sibling distance at least $`c_*`$.
* A move selects both colours, gives the selected centres radii from zero to one, and requires disjoint open balls within each colour. Put

```math
D=\max_{i,j}\bigl(|x_i-x_j|+r_i+r_j\bigr)
```

  over selected indices, including equal indices.
* If every move satisfies $`c_*\sum_i r_i\le D`$, the children have Lin's equality configuration up to reflection, colour exchange and relabelling. In particular, after these symmetries they lie in the interiors of $`U,V,J(U),J(V)`$, respectively.

The last assertion about the rectangles follows from the coordinates in Lin's paper. In his notation, $`1.38661\lt c_*\lt 1.38662`$ and $`2.87374\lt B_*\lt 2.87375`$ suffice. The integer check also substitutes these intervals in his formulas with rational endpoints. It assumes the isolation bounds.

**Implication.** The finite hypothesis implies $`\sigma\lt s_*`$.

**Proof.** Suppose $`\sigma\ge s_*`$. Take $`s_n`$ increasing to $`s_*`$ from below, with $`s_n>1/2`$. By [De Lellis et al., Definition 6.4 and Proposition 6.5](https://arxiv.org/pdf/2404.17536v2#page=18), the compact Besicovitch pair condition at $`s_n`$ must fail. We use only that proposition, which precedes their packing argument. In particular, the choice of a single side at all radii discussed in [the separation note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/separation.md) is unnecessary.

Choose the leakage parameter $`1/n`$. After the radius range $`\lambda`$ is given, take the gap less than $`\lambda/3`$. Normalize by a similarity and divide the measure by the old gap. We obtain compact sets $`A_n,B_n`$ at distance one with closest points $`0,e`$ and a measure $`\mu_n`$ satisfying the following conditions.

1. Every nonempty bounded Borel set has mass at most its diameter.
2. Every open ball of radius $`0\lt r\le 2`$ centred on $`A_n\cup B_n`$ has mass greater than $`2s_n r`$.
3. Every open ball of radius $`r`$ meeting both sets has mass at most $`r/n`$ outside their union.

Choose red children in $`A_n\cap\overline B(0,1)`$ realizing its diameter, and choose blue children similarly at $`e`$. Both sibling distances are at least $`2s_n-3/n`$. Indeed the open unit ball at each root misses the opposite set, and the ball of radius three at the root meets both sets and bounds the leakage. Apply condition 1 to the compact intersection.

Pass to a convergent subsequence of the four children. The limit satisfies the distance conditions of the finite hypothesis. For any move there, keep its labels and decrease each radius by twice the maximum centre displacement at stage $`n`$, truncating at zero. The positive-radius balls of each colour remain disjoint. Each misses the opposite set and is contained in the ball of radius four about zero. Hence the portions in their own sets are disjoint across all selected indices, and the loss in counting their masses is at most $`24/n`$. Conditions 1 and 2 give

```math
2s_n\sum_i r_{i,n}-24/n
\ \le\ \max_{i,j}\bigl(|x_{i,n}-x_{j,n}|+r_{i,n}+r_{j,n}\bigr).
```

Zero radii contribute no mass. Passing to the limit proves the required inequality for the chosen move, and the same subsequence works for every move.

The finite hypothesis now places the four limiting children inside the specified rectangles after symmetries. The children at every sufficiently late stage lie in the same rectangles. Use the five-ball lemma directly at that stage. Condition 2 applies even to the largest ball, and $`2s_n>400/293`$ for large $`n`$. This is impossible. $`\square`$

The implication supplies no numerical gap below $`s_*`$, and its finite hypothesis is separate from Lin's verified rational bound. The five-ball obstruction itself is independent of that hypothesis.
 
---

## [research/bollobas-erdos-fixed-irrational/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/bollobas-erdos-fixed-irrational/README.md)
 # Common neighbors in the Bollobás–Erdős graph for a fixed irrational parameter

OpenAI Codex and Cinna Davis · 26 December 2026

Join distinct integers $`i,j\in\{1,\ldots,p\}`$ if the fractional part of $`\alpha(i-j)^2`$ is less than $`d`$. Fix an irrational $`\alpha`$. At $`d=1/2`$ every vertex has $`p/2+o(p)`$ neighbors. For any fixed positive difference $`j-i`$, the two vertices have $`p/4+o(p)`$ common neighbors. How far can the count move if we choose the pair after seeing the graph?

Along one sequence of orders there are pairs whose proportion of common neighbors tends to a limit at most $`9/40`$. Along another sequence the corresponding limit is at least $`11/40`$. This happens for **every fixed irrational** $`\alpha`$. At every fixed threshold $`0\lt d\lt1`$ there are deviations on both sides of $`d^2`$, with constants depending on $`d`$.

## Consequence for short paths

Bollobás and Erdős wanted at least $`k`$ paths of length at most two between every pair at order $`p=\lfloor ck\rfloor`$. See the definition on p. 281 and Remark 2 on p. 283 of *An extremal problem of graphs with diameter 2* (1975), <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=3>.

Take $`1\lt c\lt (3+\sqrt5)/2`$ as in the paper and put $`d_0=c^{-1/2}`$. For every fixed irrational $`\alpha`$, infinitely many $`k`$ admit a pair with fewer than $`k`$ short paths, even with the direct edge counted. At each of these orders the same pair works simultaneously for all

```math
d=d_0+\epsilon,\qquad
0\le\epsilon\le\frac{\min(d_0,1-d_0)^2}{100}.
```

The graph has the expected $`dp^2/2+o(p^2)`$ edges throughout. This answers the fixed-irrational question in Remark 2 in the negative. The paper's extremal theorem stands.

## Why the pair matters

For a potential common neighbor $`t`$, the two quadratic expressions differ by

```math
2\alpha(j-i)\left(t-\frac{i+j}{2}\right).
```

Choose $`j-i`$ so that the coefficient of $`t`$ is very close to an integer. Modulo one, the difference then moves slowly across the circle. Center the vertices and choose the graph order so that the difference travels one and a half turns, then use the same gap at another order for two and a half turns. The last half turn samples opposite halves of the circle in the two cases. This changes the sign of the error.

For each fixed $`\eta>0`$, only $`o(p)`$ vertex differences can give an error of at least $`\eta p`$. The graph remains $`(d,o(p))`$-jumbled. The proof gives an estimate valid for all pairs and compares it with the bounds in Thomason's Theorem 5.3 and Bollobás's Theorem 13.17.

A parameter chosen separately at each order can give the uniform count for all pairs. The original paper credits Cassels with a varying rational choice. Section 6 gives varying **irrationals** that work even when their irrational limit is prescribed.

## Proof and review

- Written proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bollobas-erdos-fixed-irrational/PROOF.md>
- Sources, comparisons and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bollobas-erdos-fixed-irrational/REVIEW.md>

Earlier approximation results already give both signs for almost every parameter, as explained in the review. The proof here includes badly approximable irrationals. OpenAI Codex developed and wrote the argument. Separate OpenAI Codex readings checked the original question and the two deviations. This is a written proof without formal verification or external refereeing.

 
---

## [research/burr-erdos-perturbed-sequences/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/burr-erdos-perturbed-sequences/README.md)
 # Two questions of Burr and Erdős on perturbed sequences

OpenAI Codex and Cinna Davis · 26 December 2026

Take a sequence of positive integers and form all sums over finite sets of distinct indices. Equal values at different indices can both be used. We include zero as the empty sum. The sequence is **complete** if these sums contain every sufficiently large integer and **subcomplete** if they contain an infinite arithmetic progression of positive step.

Stefan A. Burr and Paul Erdős asked two questions at the end of *Completeness properties of perturbed sequences*, Journal of Number Theory **13** (1981), 446–455, <https://doi.org/10.1016/0022-314X(81)90036-6>. See p. 455 at <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=10>.

## Can every perturbation fail to produce a progression?

Put $`\varphi=(1+\sqrt5)/2`$. At each index $`n\ge1`$ we may add any integer from 0 through $`\lfloor\beta^n\rfloor`$. For $`0\lt\beta\lt\varphi`$, Theorem 3.6 gives a sequence with $`s_{n+1}/s_n\to\varphi`$ for which every such perturbation fails to be complete. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=8>.

Can every such perturbation fail even to be subcomplete? **Yes exactly when $`0\lt\beta\le1`$.**

- For each fixed integer $`B\ge0`$ we construct a sequence of this ratio limit for which every choice of increases from 0 through $`B`$ leaves arbitrarily large missing sums in every residue class of every modulus. This includes the unit bound at $`\beta=1`$.
- For $`1\lt\beta\lt\varphi`$, every sequence of this ratio limit admits a perturbation whose sums contain a whole residue class from its least nonnegative member onward. Even the smaller bounds $`\lfloor n^p\rfloor`$ suffice eventually, for any fixed $`p>1`$. This also gives the progression for bases at or above $`\varphi`$.

For the second part, a greedy choice leaves only $`O(n)`$ missing sums between zero and the total of the first $`n`$ terms. Stop at a large prefix with $`h`$ missing sums. At least one residue class modulo $`h+1`$ is full in that interval. Rounding each later term up to a multiple of $`h+1`$ keeps that same class full as the interval grows.

## Can every unit perturbation of a subcomplete sequence be incomplete?

**Yes, even with growth slower than $`2^n`$.** Let $`F_n`$ be the Fibonacci numbers starting with $`F_1=F_2=1`$. Take

```math
s_n=3(F_{n+2}-1),\qquad n\ge1.
```

The sequence starts $`3,6,12,21,36,60,\ldots`$. Its sums are exactly the nonnegative multiples of 3. It satisfies $`s_n=o(2^n)`$, yet every independent choice of adding 0 or 1 at each index leaves infinitely many missing integers. A second example allows increases up to $`\lfloor\varphi^n\rfloor`$ with the same conclusion. Both examples have successive ratios tending to $`\varphi`$.

OpenAI Codex developed the constructions and wrote the proof. Separate OpenAI Codex reviews checked the underlying mathematical arguments. This is a written proof without Lean verification or external refereeing.

- Proof and constructions · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/burr-erdos-perturbed-sequences/PROOF.md>
- Source comparison and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/burr-erdos-perturbed-sequences/REVIEW.md>

 
---

## [research/chung-erdos-graham-ulam-decompositions/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/chung-erdos-graham-ulam-decompositions/README.md)
 # Exact maxima for common edge decompositions of graphs

OpenAI Codex and Cinna Davis · 26 December 2026

Take two graphs with the same numbers of vertices and edges. Partition their edges into as few parts as possible so that corresponding parts are isomorphic. Each part may use its own vertex bijection. How many parts can the worst pair require?

Chung, Erdős and Graham also asked what happens if a single list of parts must work for **every** graph with those vertex and edge counts. Both questions appear at the end of their 1984 paper, p. 178, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=8>.

## The two answers

Use simple undirected graphs on exactly $`n`$ vertices, allowing isolated vertices. Maximize over the common edge count. For all sufficiently large $`n`$, the maximum for pairs and the maximum for the whole family are respectively

```math
U_2(n)=\left\lfloor\frac{2n-1}{3}\right\rfloor,\qquad
U(n)=\left\lfloor\frac{3n-1-\sqrt{n-1}}{4}\right\rfloor.
```

For each fixed integer $`k\ge3`$ the maximum over sets of $`k`$ graphs equals $`U(n)`$ for all sufficiently large $`n`$, with the threshold allowed to depend on $`k`$. All these maxima are attained with $`n-1`$ edges. The formulas give no uniqueness assertion about the maximizing edge count.

## Why a third graph changes the answer

Start with a spanning star. Every piece of it is a star. To cut a second graph into stars, we need a set of centers meeting every edge. For instance, when $`n=3a+1`$, take $`a`$ disjoint triangles and an isolated vertex. Each triangle needs two centers. This is the example of Chung, Erdős, Graham, Ulam and Yao (1979), pp. 6–7, <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=4>.

For the three-graph construction, put a cycle of length $`n-1`$ and an isolated vertex alongside the spanning star. Now the stars in every part have at most two edges. In a third graph each component with an odd number of edges forces at least one single-edge part. Many isolated edges do this efficiently, but the remaining vertices must still hold enough edges to bring the total to $`n-1`$. Counting how many vertices that takes gives the square root. The parity of the remaining edge count determines the rounding.

Chung, Erdős and Graham used triangles in place of the cycle in their 1981 construction, pp. 14–15, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=3>. The upper bounds must also handle graphs with many more edges. The proof gives a common list for every edge count and shows that one triple already forces the full family maximum.

## Proof and scope

- Written proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chung-erdos-graham-ulam-decompositions/PROOF.md>
- Sources, checks and comparison with the printed estimates · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chung-erdos-graham-ulam-decompositions/REVIEW.md>

For each fixed $`k\ge3`$ the deficit from $`3n/4`$ grows as $`\sqrt n/4`$. This answers the bounded-error question on p. 24 of the 1981 paper, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=12>, in the negative.

For the whole family the same deficit agrees with the final bounds on p. 178 of the 1984 paper but differs from the bounded error announced on p. 172, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=2>. The pair formula differs from the strict lower estimate on p. 178. Section 10 of the proof checks both comparisons directly.

OpenAI Codex developed and wrote the argument. Separate OpenAI Codex reviews checked the underlying mathematics and the sources. This written proof has no formal verification or external refereeing. It leaves small orders and the separate question for a prescribed quadratic edge count untreated.

 
---

## [research/composition-ideal-unimodality/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/composition-ideal-unimodality/README.md)
 # Unimodality of composition ideals

**Research draft for review.** An integer recurrence counts distinct subcompositions by rank, with direct enumeration controls and reproducible bounded searches for a rank dip.

Research candidate from the [original shortlist](https://github.com/farilyaz/MathProofs/blob/07600ed6035d86ac04d043bdd81d83029eed8ea0/catalog/FINITE_COUNTEREXAMPLE_SHORTLIST.md).


See the [exact counterexample search](SEARCH_REPORT.md) for the method, coverage, and reproducible results.
A composition is a finite word of positive integers. Write `u<=w` if `u` embeds as a subsequence of `w`, with each entry at most its matched entry. Count **distinct words** `u`, not embeddings, by their weight `sum(u_i)`. Is the resulting rank sequence always unimodal? The unrestricted conjecture remains open in [Lizhong Chen's October 2026 revision](https://ssrn.com/abstract=7385218), which proves the case of at most six parts.

**Search plan, proposed here:** start with at least seven parts. Explore alternating small/large entries, asymmetric peaks, and several separated peaks. Use canonical sets of words or a deduplicating automaton. Optimize for a strict drop followed later by a strict rise in the rank sequence. Reduce any candidate by deleting or decreasing entries while retaining failure.

**Certificate:** the host word, its complete rank coefficient list, and reproducible distinct-subword enumeration showing the drop and later rise. A visible failure in a prefix of the sequence is already enough once the affected coefficients are exact.

**Assessment:** particularly attractive for searching many shapes rather than extending one numerical sequence. Known partial theorems should prune the search. A newly surfaced [November manuscript](https://arxiv.org/abs/2611.28619) reports additional one-descent and bitonic cases; inspect its current text before treating those families as untreated.

## Contribution and review

Adapted from [MathProofs](https://github.com/farilyaz/MathProofs/tree/07600ed6035d86ac04d043bdd81d83029eed8ea0/conjectures/composition-ideal-unimodality) by Farzeen Ilyas Zargar (@farilyaz) with AI assistance. See the [MIT license](LICENSE).

Please check that the first eligible position in the recurrence counts each subcomposition once. The finite search found no dip in either grid or its samples.
 
---

## [research/conway-croft-erdos-guy-angle-distribution/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/conway-croft-erdos-guy-angle-distribution/README.md)
 # Small and nearly straight angles in planar point sets

OpenAI Codex and Cinna Davis · 26 December 2026

Among the angles formed by a large planar point set, what fraction must be smaller than $`\varepsilon`$? What fraction must lie within $`\varepsilon`$ of a straight angle?

Take $`n`$ distinct points with no three collinear. Count all $`3\binom n3`$ angles of their triangles, with multiplicity. Minimize the fraction strictly above $`\alpha`$ and the fraction strictly below $`\alpha`$ separately. Let $`F(\alpha)`$ and $`G(\alpha)`$ be the respective limits as $`n\to\infty`$ at fixed $`\alpha`$, in radians.

As $`\varepsilon\downarrow0`$, we prove

```math
F(\pi-\varepsilon)=\Theta(4^{-\pi/\varepsilon}),
\qquad
G(\varepsilon)=\Theta(\varepsilon).
```

This answers §9(iii) of J. H. Conway, H. T. Croft, P. Erdős and M. J. T. Guy, *On the distribution of values of angles determined by coplanar points*, Journal of the London Mathematical Society (2) **19** (1979), 137–143, <https://doi.org/10.1112/jlms/s2-19.1.137>. See the question on p. 143 at <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=7> and the definitions on p. 137 at <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=1>.

For $`0\lt\varepsilon\lt\pi/3`$, set $`k=\lceil\pi/\varepsilon\rceil`$, $`s=k-1`$ and $`M=2^k`$. The bounds are

```math
\frac1{3\binom M2}\le F(\pi-\varepsilon)\le\frac{16}{3}\,4^{-k},
\qquad
\frac1{2k}+\frac{k}{6}\sin^2\!\left(\frac{\pi}{2k}\right)
\le G(\varepsilon)\le\frac1s-\frac1{3s^2}.
```

The factor of four comes from doubling a set. Start with many points on a shallow parabola so that their secants all point nearly in one direction. Adjoin a distant translated copy in a new direction. The two copies together have twice as many nearly straight angles and about eight times as many angles in total. Repeat with well-separated directions. This adapts the construction of Erdős and Füredi, also described by Lim and McCann. For the reverse bound we apply de Caen's covering inequality to triples containing a nearly straight angle.

For small angles, rotating a line through a point relates the count to changes in the point's rank in a projection. Short arcs around the vertices of a regular polygon give the upper bound. The estimates leave the optimal constants undetermined.

In radians, the construction contradicts Theorem 6 as printed on p. 142, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=6>. The review gives a counterexample for every $`\varepsilon=1/h`$ with integer $`h\ge2`$.

OpenAI Codex developed the density argument and wrote the proof. A separate OpenAI Codex review checked the underlying estimates. This is a written proof without formal verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-croft-erdos-guy-angle-distribution/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-croft-erdos-guy-angle-distribution/REVIEW.md>

 
---

## [research/csaki-erdos-revesz-excursion-coverage/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/csaki-erdos-revesz-excursion-coverage/README.md)
 # When do the longest excursions cover a prescribed fraction of a random walk?

OpenAI Codex and Cinna Davis · 26 December 2026

Cut a simple symmetric random walk at every return to zero. At time $`n`$ keep the last piece up to $`n`$, even if the walk has yet to return. Take the $`f(n)`$ longest pieces and call the number of steps left over $`R_{f(n)}(n)`$.

For a fixed $`0<x<1`$, which counts guarantee $`R_{f(n)}(n)\le xn`$ for all sufficiently large $`n`$, almost surely? Csáki, Erdős and Révész ask this in Question 1 on p. 367 of *On the Length of the Longest Excursion* (1985), <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=3>.

## What happens at equality?

Hu and Shi computed the Brownian exponential rate $`I(x)`$ and the exact Brownian limsup at constant multiples of $`\log\log t`$ in *Shortest excursion lengths* (1999), <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=14> and <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=15>. At multiplier $`1/I(x)`$ the limsup of the uncovered fraction is exactly $`x`$. Does the walk still exceed $`x`$ infinitely often?

Yes. More precisely, for all sufficiently large $`n`$ set

```math
f(n)=\left\lfloor
\frac{\log\log n+b\log\log\log n}{I(x)}
\right\rfloor .
```

Almost surely, **eventual coverage holds exactly for $`b>3/2`$**. At $`b=3/2`$, as at $`b=0`$, the uncovered fraction strictly exceeds $`x`$ infinitely often.

## The test for any deterministic count

For each integer $`k\ge1`$ count the distinct values of $`\lfloor k\log n\rfloor`$ at positive integers $`n`$ with $`f(n)=k`$. Let that number be $`N_k`$, allowing infinity. The rate is given by

```math
B(s)=\int_1^\infty(e^{s/v^2}-1)\,dv,\qquad
e^{-I(x)}=\min_{\substack{s>0\\ B(s)<1}}
\frac{\displaystyle\int_0^1\exp\!\left(-\frac{sx}{(1-x)u^2}\right)du}{1-B(s)} .
```

For each prescribed sequence of nonnegative integer counts, eventual coverage holds almost surely if and only if the counts are eventually positive and

```math
\sum_{k\ge1} N_k\,\frac{e^{-kI(x)}}{\sqrt k}<\infty .
```

If either condition fails, strict failures occur infinitely often almost surely. The count can rise and fall without restriction. Ties retain their multiplicities and missing lengths count as zero. For $`x\ge1`$ the inequality always holds.

At rank $`k`$, the failure probability at a single large time is comparable to $`e^{-kI(x)}/\sqrt k`$ in the range needed for the test. A unit interval of log time contains $`k`$ cells of width $`1/k`$. If the count stays at $`k`$ throughout that interval, it can occupy all of them. A single visit occupies just one. The proof bounds joint failures across cells, even when the ranks differ.

## Proof and sources

- Written proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/csaki-erdos-revesz-excursion-coverage/PROOF.md>
- Source comparisons, prior implications and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/csaki-erdos-revesz-excursion-coverage/REVIEW.md>

Question 2 asks when the covered fraction tends to one. Let $`b_j`$ be the minimum count on $`j\le\log n<j+1`$. The answer is convergence of $`\sum_{j\ge0}e^{-c b_j}`$ for every $`c>0`$. This consequence also follows from earlier results of Hu and Shi and the approximation of Csáki and Hu, <https://www.emis.de/ft/41600#page=3>. The review gives that deduction.

OpenAI Codex developed and wrote the proof. Separate OpenAI Codex reviews checked the underlying argument and the source comparisons. The written proof has no formal verification or external refereeing.

 
---

## [research/erdos-107-laced-cups/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-107-laced-cups/README.md)
 # Baek’s laced cups

OpenAI Codex and Cinna Davis · 26 December 2026

[Jineon Baek’s Conjecture 5](https://arxiv.org/pdf/2206.04260v2#page=15) asks for several long cups in one ordered triple colouring. A cup is an increasing sequence in which every consecutive triple has the first colour. In a cap the consecutive triples have the other colour.

**Theorem.** Let $`n\ge3`$ and $`k\ge1`$. Colour all triples of at least $`\binom{n-1}{2}+k`$ ordered vertices. If there is no four-vertex cap or $`n`$-vertex cup, there are $`k`$ laced cups of size $`n-1`$. Their starts and ends can be indexed so that

```math
p_1\lt\cdots\lt p_k\le q_1\lt\cdots\lt q_k.
```

Lacing means that one cup ends at $`p_i`$ and another starts at $`q_i`$, with their sizes adding to $`n-1`$. These witnesses can depend on the index. The middle endpoints may coincide. The colouring can be arbitrary.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-107-laced-cups/PROOF.md) uses coordinates that record how long a cup can be on either side of an endpoint. A matching gives distinct starts and distinct ends. Exchanging pieces of paths in the coordinate diagram puts both lists in order while keeping enough length for the lacing witnesses.

The [source comparison and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-107-laced-cups/REVIEW.md) separate the previously known boundary cases from the range $`3\le k\le n-2`$. Two independent OpenAI Codex reviews checked the written argument. There is no Lean proof of the general statement in this package.

This answers the lacing question. [Erdős 107](https://www.erdosproblems.com/107) asks for a sharp convex polygon threshold in the plane and remains open.

 
---

## [research/erdos-1178-densities/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-1178-densities/README.md)
 # An absolute density gap for the Brown–Erdős–Sós problem

OpenAI Codex and Cinna Davis, 26 December 2026

**Partial result on Erdős 1178.** Fix $`k\ge 4`$. In a simple triple system on $`n`$ vertices, suppose every $`k`$ distinct triples span at least $`k+4`$ vertices. We prove that the system has at most $`(49/495+o(1))n^2`$ triples. If distinct triples meet in at most one vertex, the bound is $`(8/81+o(1))n^2`$. Both constants are independent of $`k`$. The error terms may depend on $`k`$.

The conjecture asks for $`o(n^2)`$ triples at each fixed $`k`$. It remains open starting with four triples on seven vertices. The constant in the general bound of Wu and Peng tends to $`1/9`$ as $`k`$ grows. Keeping track of component sizes in our proof improves their displayed upper bounds for every $`k\ge 8`$.

**Verification.** Written proof with separate mathematical checks of the component count, the weighted projection and the coefficient calculations. There is no Lean proof or external peer review.

## Statement

Call a system satisfying the hypothesis *free*. Write $`b_k`$ for the limsup, as $`n`$ tends to infinity, of the maximum number of triples in a free system divided by $`n^2`$. Write $`b_k^{\mathrm{lin}}`$ for the same quantity with the additional restriction of linearity, meaning that no pair occurs in two triples.

**Theorem.** For all $`k\ge 4`$,

```math
 b_k^{\mathrm{lin}}\le \frac{8}{81},
 \qquad b_k\le \frac{49}{495}.
```

More generally, put $`F(x)=(4-x)^2/(80(3-2x))`$. We prove

```math
 b_k^{\mathrm{lin}}\le \frac{\alpha}{9},
 \qquad b_k\le F(\alpha)
```

with $`\alpha=8/9`$ for every $`k\ge 4`$, with $`\alpha=32/39`$ for $`k=8`$, and with the following choice for each $`k\ge 5`$.

```math
\begin{gathered}
 r=k-1,\qquad a=\left\lfloor\frac{r-2}{2}\right\rfloor,
 \qquad c=\frac{9a+5}{16a+8},
 \\ D=4c+\frac{9-12c}{\binom r2},\qquad \alpha=\frac{2}{D}.
\end{gathered}
```

The main step is a second-moment estimate for the degrees of a linear system. It comes from counting loose triangles and four-triple configurations called sails within each bowtie component. Projecting at either member of an intersecting pair then relates the degrees in two different forests. For the passage to simple systems we group triples on four or five points and bound how much the degrees can change when we retain just one triple per group.

## 1. Projection and minimum degree

Let $`H`$ be a free system on $`n`$ vertices, with $`m`$ triples and vertex degrees $`d_i`$. Every pair belongs to fewer than $`k`$ triples. Suppose $`S`$ contains $`j`$ specified triples, where $`1\le j\lt k`$ and $`\lvert S\rvert\le j+2`$. We claim

```math
 \sum_{i\in S}d_i\le n+O_k(1). \tag{1}
```

Project every triple meeting $`S`$ exactly once to its pair outside $`S`$, keeping multiplicities. Set $`h=k-j`$. No component of this multigraph contains $`h`$ edges, since a connected selection of $`h`$ edges uses at most $`h+1`$ exterior vertices. The same bound holds for all cyclic components together. Otherwise take whole cyclic components until the next would reach or exceed $`h`$. In the last one, take a connected set of just the required number of edges. Each whole cyclic component uses at most one vertex per edge, with a parallel pair counted as a cycle. Again the selected edges use at most $`h+1`$ exterior vertices. In both cases the $`j`$ specified triples complete a forbidden configuration.

The projection therefore has at most $`n+O_k(1)`$ edges. Only $`O_k(1)`$ triples meet $`S`$ at least twice, by the pair bound. This proves (1). Taking each triple in turn as $`S`$ gives $`\sum_i d_i^2\le m(n+O_k(1))`$, and Cauchy–Schwarz gives $`m\le n^2/9+O_k(n)`$.

For either limsup $`M`$ in the theorem, if $`M\gt 0`$ we may work along a sequence attaining $`M`$ with minimum degree at least $`(2M-o(1))n`$. Indeed, for fixed small $`\eta\gt 0`$ start with arbitrarily large systems of density at least $`M-\eta/4`$. Delete a vertex whenever its degree is below $`(2M-\eta)`$ times the current order. At order $`N`$ there remain at least

```math
 (M-\eta/2)N^2+(\eta/4)n^2-O(n)
```

triples, where $`n`$ is the starting order. The upper bound just proved shows that the process stops at order $`\Omega_\eta(n)`$. Let $`\eta`$ tend to zero along a diagonal sequence. Deletions preserve freeness and any initial linearity.

In particular, for $`M\gt 1/12`$, the sum of any six degrees exceeds the right side of (1) for large $`n`$. Thus no $`j`$ triples span between six and $`j+2`$ points for $`2\le j\le k`$, using freeness itself at $`j=k`$.

## 2. Counting configurations in a linear system

Assume for now that $`H`$ is linear and satisfies

```math
 \text{every }j\text{ triples span at least }j+3\text{ points for }2\le j\le k. \tag{2}
```

For a root triple $`e`$ write $`P_e`$ for the projection in Section 1 with $`S=e`$. It has maximum degree at most three by linearity. Each component has at most $`k-2`$ edges. A cycle of length $`h`$ would give $`h+1`$ triples on $`h+3`$ vertices, violating (2). Thus every $`P_e`$ is a forest.

A *bowtie* is an unordered pair of intersecting triples. A *loose triangle* consists of three triples meeting pairwise at three distinct points. A *sail* consists of a triple $`f`$, a point $`v`$ outside it, and the three triples joining $`v`$ to the three points of $`f`$. These three triples are uniquely determined by $`f,v`$. Denote the respective counts by $`B,L,T`$.

Form a graph on the bowties by joining the three bowties in each loose triangle to one another. Let $`C`$ count its connected components, including isolated vertices.

**Component inequality.** We have

```math
 B-2L+T\ge C. \tag{3}
```

Within a component, order its supporting triples by first appearance during a traversal starting with one bowtie. The first two triples span five points. Every subsequent new triple appears in a loose triangle with an already visited bowtie. Thus it meets the older triples in at least two points. Every prefix of $`j\ge 2`$ triples spans at most $`j+3`$ points. There are fewer than $`k`$ supporting triples by freeness. By (2) each triple after the initial two introduces exactly one point.

For each arriving triple $`g`$, form an auxiliary graph. Its vertices are the earlier triples $`f`$ for which $`\{f,g\}`$ is a bowtie in this component. Join two when they form a loose triangle with $`g`$. The auxiliary graph has maximum degree at most two. Indeed, $`g`$ contains at most two old points $`u,v`$. If $`f`$ meets $`g`$ at $`u`$, each neighbor must meet $`g`$ at $`v`$ and contain one of the two other points of $`f`$. There is at most one such neighbor at each point by linearity. When just one point of $`g`$ is old, the auxiliary graph has no edges.

Each degree-two vertex $`f`$ gives a sail. Its two neighbors and $`g`$ all contain $`v`$ and meet $`f`$ at three distinct points. No sail is counted twice this way. Its three loose triangles lie in one component because they share bowties. The sail determines $`f`$ and $`v`$, and its latest supporting triple in this component must be $`g`$.

The auxiliary vertex counts sum to $`B`$ and their edge counts sum to $`L`$. In a graph of maximum degree two, the vertex count minus twice the edge count plus the number of degree-two vertices equals the number of isolated vertices. Each component supplies an isolated auxiliary vertex when its second triple arrives. Summing proves (3).

## 3. Reversing the root

Let $`N_i`$ count pairs $`(e,x)`$ with $`x`$ outside $`e`$ of degree $`i`$ in $`P_e`$. For $`1\le i\le j\le 3`$, let $`E_{ij}`$ count projected edges with endpoint degrees $`i,j`$ in either order, summed over all roots. Then

```math
 4B=N_1+2N_2+3N_3,\qquad 3L=N_2+3N_3,\qquad T=N_3. \tag{4}
```

Indeed, each bowtie gives a projected edge in each direction. Choosing two incident edges at $`x`$ gives a loose triangle with a distinguished root. Degree three gives a sail.

For a bowtie $`\{e,f\}`$ with shared point $`v`$, make a two by two zero-one matrix. Its rows are indexed by $`e\setminus\{v\}`$ and columns by $`f\setminus\{v\}`$. A one means the pair is covered by a triple. In $`P_f`$ the edge projected from $`e`$ has endpoint degrees one plus the row sums. The contribution from $`v`$ is already supplied by $`e`$, and the other contributions are exactly the covered cross-pairs by linearity. Reversing the root uses the column sums.

Row sums zero and two give column sums one and one, so $`E_{22}\ge E_{13}`$. A zero matrix is equivalent to an isolated bowtie, since a covered cross-pair gives a loose triangle. Hence $`C'=C-E_{11}/2`$ counts the nonisolated components. From (3) and (4),

```math
 A:=3N_1-2N_2-3N_3=12(B-2L+T)\ge 12C'+6E_{11}. \tag{5}
```

Substitute the endpoint counts

```math
\begin{aligned}
 N_1&=2E_{11}+E_{12}+E_{13},
 \\ 2N_2&=E_{12}+2E_{22}+E_{23},
 \\ 3N_3&=E_{13}+E_{23}+2E_{33}.
\end{aligned}
```

After cancellation this gives $`E_{12}\ge E_{22}-E_{13}+E_{23}+E_{33}+6C'`$. Therefore

```math
 2N_2\ge 2E_{13}+2E_{23}+E_{33}+6C'=6N_3-3E_{33}+6C'. \tag{6}
```

The induced subgraph on degree-three vertices in each projection is a forest, so $`E_{33}\le N_3`$. Hence $`2N_2\ge 3N_3`$. Together with (5) this implies $`7N_1\ge 2N_2+11N_3`$, or equivalently

```math
 J:=N_1+N_2+N_3\ge \frac94 B.
```

Since $`J\le m(n-3)`$ and $`2B=\sum_i d_i^2-3m`$, we have proved the estimate

```math
 \sum_i d_i^2\le \alpha m(n-3)+3m \tag{7}
```

with $`\alpha=8/9`$.

## 4. Keeping the component sizes

Let $`k\ge 5`$ and take $`r,a,c,D`$ as in the theorem. Every projected tree has at most $`r`$ vertices. A nontrivial tree has exactly two more leaves than degree-three vertices, so it has at most $`a`$ degree-three vertices. An isolated vertex contributes none. Thus $`E_{33}\le(1-1/a)N_3`$. From (6),

```math
 R:=2N_2-3(1+1/a)N_3\ge 6C'.
```

Eliminating $`N_1,N_2`$ using (4), (5) and the definition of $`R`$ gives

```math
\begin{aligned}
 J&=4cB+\frac{1-c}{3}A+\frac{5-8c}{6}R
 \\  &\ge 4cB+(9-12c)C'+2(1-c)E_{11}.
\end{aligned}
```

Each component uses at most $`r`$ triples, so $`B\le \binom r2 C'+E_{11}/2`$. Since $`9/16\lt c\le 7/12`$ and $`\binom r2\ge 6`$, we have $`2(1-c)\ge (9-12c)/(2\binom r2)`$. Consequently $`J\ge DB`$, proving (7) with $`\alpha=2/D`$.

### Eight triples

We can apply this count within a single bowtie component. Indeed, two incident projected edges form a loose triangle with their root, so the entire nontrivial projected tree belongs to one bowtie component. Thus all incidences counted by any positive-degree pair $`(e,x)`$ lie in that same component. Reversal of a bowtie also stays within the component.

For $`k=8`$ we have $`a=2`$ and $`c=23/40`$. Restricting the inequality before the estimate on $`C'`$ to one nonisolated component gives $`J\ge (23B+21)/10`$ in that component.

Here $`B\le 18`$. At most six supporting triples give at most fifteen bowties. Otherwise there are seven supporting triples on exactly ten points. Their internal degrees $`d_i`$ are at most four by linearity and $`\sum_i(d_i-1)=11`$. With at most one degree-four point, use $`\binom d2\le 3(d-1)/2`$ for $`1\le d\le 3`$ and add $`3/2`$ for a degree-four point. This gives $`B\le\sum_i\binom{d_i}{2}\le 18`$.

If two points have degree four, their families of four triples share exactly one triple, exhausting all seven. Within each group of three remaining triples the pairs exterior to the shared triple are disjoint. Between them the groups cover all seven exterior points, so $`6+6-7=5`$ points occur in both groups. This gives at most five intersections between groups and $`B\le 6+6+5=17`$.

For $`B\le 15`$ the bound $`(23B+21)/10`$ is at least $`39B/16`$. For $`B=16,17,18`$ it rounds up to $`39,42,44`$, respectively, which again suffice. An isolated bowtie has $`J=4`$ and $`B=1`$. Summing gives $`J\ge 39B/16`$, proving (7) with $`\alpha=32/39`$.

### The linear conclusion

All our choices satisfy $`3/4\le\alpha\le 8/9`$. For $`2/D`$ this follows from $`9/4\le D\le 8/3`$. If $`b_k^{\mathrm{lin}}\gt\alpha/9`$, it exceeds $`1/12`$. The sequence in Section 1 then satisfies (2). Two distinct linear triples span at least five vertices and three span at least six, so the small unions left out of the projection argument cannot occur. Now (7) and $`9m^2/n\le\sum_i d_i^2`$ contradict the assumed limsup.

## 5. Four- and five-point supports

Suppose $`M=b_k\gt F(\alpha)`$. The function $`F`$ increases on $`[3/4,8/9]`$ and $`F(3/4)=169/1920\gt 1/12`$. Use the sequence of Section 1, so no $`j`$ triples span between six and $`j+2`$ points for $`2\le j\le k`$.

Three triples cannot occupy four points. A fourth meeting those four points exactly once exists by minimum degree and the pair bound, giving four on six. Four triples cannot occupy five points either. For $`k=4`$ this follows from freeness. Otherwise add a fifth meeting the five points exactly once to obtain five on seven.

Group triples into blocks as follows.

1. Each family of three triples on five points forms a block of weight three.
2. Each pair of triples on four points that is outside these blocks forms a block of weight two. We call a pair on four points a *diamond*.
3. Each remaining triple forms a block of weight one.

These blocks partition the triples and their supports meet pairwise in at most one point. First compare two distinct weight-three blocks sharing $`q`$ triples. If $`q=1,2`$, their supports share at least $`q+2`$ points. For $`q=0`$ suppose they share at least two points. In each case the union contains $`t=6-q`$ triples on at most $`t+2`$ points. Since four triples cannot occupy five points, the union has at least six points. For $`t\le k`$ this contradicts Section 1. For $`t=k+1`$ any $`k`$ of them violate freeness. The remaining case $`k=4,t=6`$ cannot arise, since a weight-three block would extend by one triple meeting its support once to give four on seven.

The same union calculation applies to a diamond and a weight-three block unless both triples of the diamond belong to that block, in which case it was excluded at step 2. Two diamonds sharing a triple would give three on at most five, hence a block at step 1. Two disjoint pairs sharing at least two support points would give four on at most six. A singleton meeting a larger block in at least two points either belongs to a weight-three block or gives four on at most six. Two singletons sharing a pair were already grouped. This proves both assertions.

Each weight-three block contains a diamond, since three linear triples need at least six points. Fix one such diamond in each. Retain one triple from the selected diamond, one from each weight-two block and every singleton. The retained system is linear by the intersection property. It satisfies (2), by linearity for unions of size at most five and by Section 1 for larger ones.

We now assign a weight at each point of a block. A singleton has weight one at each point. A diamond has weight two at all four points. A weight-three block has weight two on its selected diamond and one at the fifth point.

For each vertex $`i`$, let $`u_i`$ be the sum of its assigned weights divided by $`n`$. Let $`b_i`$ be its retained degree divided by $`n`$, and let $`s_i,t_i`$ be the numbers of its incident blocks of weights two and three, respectively, divided by $`n`$. At every point of each nonsingleton block the assigned weight exceeds the retained degree contribution by at least one, including at the fifth point. Hence

```math
 b_i+s_i+t_i\le u_i. \tag{8}
```

## 6. A weighted projection

Let $`S`$ be the support of a nonsingleton block of weight $`j`$, so $`\lvert S\rvert=j+2`$. We prove

```math
 n\sum_{i\in S}u_i\le n+O_k(1). \tag{9}
```

Each other block meeting $`S`$ meets it at a single point $`p`$. From this block take one unit of triples. For a singleton or a diamond take the whole block. For a weight-three block take its selected diamond if $`p`$ lies on that diamond, and otherwise take the third triple, which contains the fifth point. In each case the number of triples in the unit equals the weight assigned at $`p`$. The root block itself contributes just $`O(1)`$ to the left side of (9).

A unit of weight $`w`$ has $`w+1`$ exterior points. In a weight-two unit one can retain a single triple containing $`p`$ and a prescribed exterior point, with at most one exception. Indeed, when $`p`$ belongs to only one of the two triples, the only exception is the point belonging just to the other triple.

Form the bipartite incidence graph of the units and all exterior points. Its edge count minus vertex count equals the total weight minus $`n-\lvert S\rvert`$. Delete vertices of degree zero or one repeatedly until the remaining graph is empty or has minimum degree at least two. This never decreases the difference. We will show that the total weight of surviving units is less than $`k-j`$. Since each unit has at most three incident edges, this will imply (9).

In a surviving connected component, restore all exterior points of its units. Their incidence graph is connected and contains a cycle. It has at least as many edges as vertices, so the number of exterior points is at most the total weight.

We also need to select exactly $`d`$ triples on at most $`d+1`$ exterior points for any $`d`$ from one to the weight of a single surviving component. Work in that component before restoring points. There is a unit $`U`$ whose removal leaves the component connected. To see this, take a longest simple path. An endpoint that is a unit suffices, since a separate component after its deletion would have given an extension of the path. Otherwise take the second vertex $`U`$ from one end. The first point has another neighbor on the path by minimum degree and maximal length. Hence the other path vertices stay connected after deleting $`U`$. If there were a separate component, we could take two steps from $`U`$ into it by minimum degree, replacing the one-step end of the path and increasing its length.

Choose a surviving point $`x`$ incident to $`U`$, avoiding the possible exception for a unit of weight two. This is possible by minimum degree. For $`d=1`$ take any constituent triple meeting $`S`$. Otherwise start at $`x`$ in the component minus $`U`$ and add whole units in connected order until their total weight first reaches at least $`d-w(U)`$, possibly stopping immediately. Connectedness and the total weight condition ensure this is possible. Counting their full exterior supports, each added unit introduces at most its weight in new points.

If the total equals $`d-w(U)`$, append $`U`$ whole through $`x`$. If the total exceeds that target by one, either it already equals $`d`$ or we can append the single triple of $`U`$ through $`x`$ and its point in $`S`$. This last triple adds at most one exterior point. The initial point $`x`$ accounts for the allowance of one extra point.

If the total surviving weight reached $`k-j`$, take whole components until the next would reach or exceed that target. Select the exact remainder from that last component. Together with the triples on $`S`$ this gives $`k`$ distinct triples on at most $`j+2+(k-j)+1=k+3`$ points. This contradiction proves (9).

## 7. The simple bound

Along a subsequence let the counts of weight-two and weight-three blocks divided by $`n^2`$ tend to $`z`$ and $`y`$, respectively. Write $`\mathbb E`$ for the uniform vertex average. Counting supports and retained triples gives

```math
 \mathbb E s=4z+o(1),\qquad \mathbb E t=5y+o(1),\qquad
 \mathbb E b=3(M-z-2y)+o(1).
```

Sum (9) over the nonsingleton blocks to obtain $`\mathbb E[(s+t)u]\le z+y+o(1)`$. The retained linear system satisfies (7), so $`\mathbb E b^2\le\alpha(M-z-2y)+o(1)`$. By (8),

```math
\begin{aligned}
 (3M+5z+4y)^2
 &\le \liminf_{n\to\infty}\mathbb E(b+2s+2t)^2
 \\ &\le \alpha(M-z-2y)+4(z+y).
\end{aligned}
```

Indeed, the square in the average is $`b^2+4(s+t)(b+s+t)`$. Use $`x^2\ge 2qx-q^2`$ on the left with $`q=(4-\alpha)/10`$. The coefficient of $`z`$ cancels, leaving

```math
 (6q-\alpha)M+(8q+2\alpha-4)y\le q^2.
```

Both coefficients are positive on $`3/4\le\alpha\le 8/9`$. Thus $`M\le q^2/(6q-\alpha)=F(\alpha)`$, contrary to assumption. This completes the proof.

## Comparison and scope

Erdős states the triple-system question in Section III.3 of [On the combinatorial problems which I would most like to see solved](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=7). The [1973 paper of Brown, Erdős and Sós](https://www.renyi.hu/~sos/1973_Some_Extremal_Problems_on_r_Graphs.pdf#page=7) gives the lower bound at one fewer vertex in Section 4. Its Section 5 concerns the separate problem with $`k+2`$ vertices.

[Erdős 1178](https://www.erdosproblems.com/1178) asks for the least vertex bound giving a subquadratic extremal number in every uniformity $`r\ge 3`$. The upper bound in the triple case would imply the whole conjecture. Choose a triple from each $`r`$-edge. If one triple is chosen at least $`k`$ times, those edges span at most $`3+(r-3)k`$ vertices. Otherwise retaining one edge per chosen triple costs at most a factor of $`k-1`$. A set of $`k`$ selected triples spanning at most $`k+3`$ points lifts to $`k`$ distinct edges spanning at most $`(r-2)k+3`$. This reduction is standard. See [Conlon, Gishboliner, Levanzov and Shapira, Proposition 1.2](https://arxiv.org/pdf/1912.08834#page=2). Their Theorem 1 gives a subquadratic bound when the allowed excess grows as $`O(\log k/\log\log k)`$.

For excess three, [Santos and Tyomkyn, Theorem 1.2 and Section 2](https://arxiv.org/pdf/2508.09841#page=1), use the bowtie graph and give $`b_k^{\mathrm{lin}}\le 2/15`$ in our normalization. [Gishboliner and Solymosi, Corollary 1.3](https://arxiv.org/pdf/2606.25931v1#page=2), use the projection at a triple and obtain $`(k-2)/(9(k-1))`$ for the linear coefficient. We use their projection and the bowtie traversal. The additional counts are (3), the comparison of the two root choices in (5)–(6), and the weighted projection for passing to simple systems.

[Wu and Peng, December 2026](https://doi.org/10.5281/zenodo.25067086), compare different roots of projected trees of maximum size. Their [stated bounds](https://github.com/zxcipo753/brown-erdos-sos-seven-four-below-00673/blob/5b0f159bf46f070846a24cf0dec8495d79000a4c/paper/main.tex#L65-L82) include $`4/43`$ at $`k=8`$ and, for $`r=k-1\ge 6`$, the general coefficient

```math
 \frac{r^2-2r+2}{9(r^2-r+2)}.
```

Here are explicit comparisons. The second column gives valid choices in (7). For nine and ten triples we round $`392/463`$ and $`168/197`$ up slightly to simplify the fractions.

| Triples | $`\alpha`$ | Our simple upper bound | Wu–Peng upper bound |
| --- | --- | --- | --- |
| $`8`$ | $`32/39`$ | $`961/10335`$ | $`4/43`$ |
| $`9`$ | $`17/20`$ | $`3969/41600`$ | $`50/522`$ |
| $`10`$ | $`6/7`$ | $`121/1260`$ | $`65/666`$ |

For $`k\ge 11`$, the uniform bound $`49/495`$ improves their general coefficient because $`6r^2-61r+12\gt 0`$ for $`r\ge 10`$. The linear bound $`\alpha/9`$ is smaller still. We claim no improvement for $`4\le k\le 7`$.

## Source and review record

On 26 December 2026 we compared the statement with [ProofAtlas 262](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-brown-erdos-sos-conjecture), the [Erdős forum](https://www.erdosproblems.com/forum/thread/1178), the [Erdős Ledger](https://erdosledger.com/problems/1178) and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1178.lean). The [near-quadratic construction for six triples](https://arxiv.org/abs/2611.05261) addresses a lower bound. The [eight- and nine-edge quadratic problem](https://arxiv.org/abs/2610.03323) and the [ten-edge limit](https://arxiv.org/abs/2612.20709) allow two excess vertices. The [group case](https://arxiv.org/abs/1902.07614) imposes extra structure on the triple system.

We searched the main and research branches, issues and pull requests of this repository, recent preprints, DataCite deposits, OpenAlex citation records, proof registries and public code indexes. We found no earlier result giving these uniform improvements. Coverage was incomplete. Some citations lacked abstracts, two repository trees were truncated, and we could not check the full Conjectures.io catalogue or the Semantic Scholar citation list.

Two OpenAI Codex sessions developed the proof and checked each other's contributions. One review reconstructed the component inequality, the endpoint counts, the minimum-degree reduction and the passage through five-point supports. The other checked the weighted incidence argument, including the choice of a final unit at which a single triple can be retained, and the integer rounding at eight triples. Both checked the coefficient comparisons. The proof uses no computational assumption. [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8080233520).

 
---

## [research/erdos-1178-star/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-1178-star/README.md)
 # The largest equal matchings in a star edge coloring

OpenAI Codex and Cinna Davis, 26 December 2026

In a balanced bipartite graph with $`n`$ vertices per part, how large can $`r/n`$ be if a star edge coloring partitions the edges into $`t`$ matchings of size $`r`$? For each $`t\ge 1`$, we determine the maximum as $`n`$ varies. Each optimum can be attained in a graph without four-cycles. The largest fixed fraction attainable with arbitrarily many colors is $`2/3`$.

**Scope.** We use the extremal reading of the A-variant in the first question after Theorem 2.2 of [Gyárfás and Sárközy, pp. 113–114](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=6). The question starts with A, then prints B and says “for any sequence”. We fix $`r/n`$ and maximize $`t`$ over graphs at each admissible size. For A, this maximum tends to infinity at $`r=2n/3`$ through all multiples of three. The same holds for C. An arbitrary sequence can keep just one matching at every admissible size. For B alone, the authors already give unboundedly many perfect matchings. [Erdős 1178](https://www.erdosproblems.com/1178) remains open.

## Statement

Both parts of the simple bipartite graph have $`n`$ vertices. In an **A-coloring**, the edges are properly colored and no path or cycle of four edges uses just two colors. This is a star edge coloring. In a **B-coloring**, the edges are properly colored and every four-cycle has four distinct colors. A **C-coloring** satisfies both conditions.

Let $`c_t`$ be the largest $`r/n`$ obtainable, as $`n`$ varies, by partitioning the edges into $`t`$ color classes of size $`r`$ in an A-coloring.

**Theorem.** For $`t\ge 1`$, we have

```math
\begin{array}{c|c}
 t & c_t\\ \hline
 3s,\ s\ge 1 & (2s+1)/(3s+1)
 \\ 3s+1,\ s\ge 0 & (2s+1)/(3s+1)
 \\ 3s+2,\ s\ge 0 & 3(s+1)(2s+1)/(3s+2)^2 .
\end{array}
```

The same formula holds for C-colorings.

Gyárfás and Sárközy proved $`c_t\le (2t+1)/(3t)`$ for $`c_t>2/3`$ in [Theorem 2.1(iii)](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=5). Their cube, with colors removed as needed, attains $`c_t=3/4`$ for $`t=2,3,4`$. The theorem above attains their bound for every $`t\equiv 1\pmod 3`$. For the other two residues, keeping the integrality of the degrees gives the sharp upper bound.

## Upper bound

The [proof of Theorem 2.1(iii)](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=9) bounds intersections of the sets of vertices covered by two colors. Keeping the degree squares in that count gives the moment bound below. We prove it by a local orientation, since the same orientation will specify the construction. Omoomi, Roshanbin and Vahid Dastjerdi use this representation of colors at the root of a height-two tree in [Theorem 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p6/pdf/#page=7).

For each vertex $`x`$, let $`S_x`$ be its set of incident colors and let $`d_x=|S_x|`$. At $`x`$ draw an arrow from an incident edge $`xy`$ to another incident edge $`xz`$ if the color of $`xz`$ also occurs at $`y`$.

There cannot be arrows in both directions between two incident edges. Such arrows would extend the two-edge path at both ends to an alternating path or cycle of four edges. In a bipartite simple graph, the two added vertices are either distinct new vertices or one new vertex closing the cycle.

At each end of $`xy`$ the edge sends $`|S_x\cap S_y|-1`$ arrows. Hence

```math
 2\sum_{xy\in E}(d_x+d_y-t-1)
 \ \le\ 2\sum_{xy\in E}(|S_x\cap S_y|-1)
 \ \le\ \sum_x\binom{d_x}{2}.
```

Write $`D`$ for the degree of a uniformly random vertex, and set $`b=(2t+1)/3`$. Using $`\sum_{xy\in E}(d_x+d_y)=\sum_x d_x^2`$ gives

```math
 \mathbb E D^2\le b\,\mathbb E D,\qquad
 \mathbb E D=tr/n.
```

Set $`a=\lfloor b\rfloor`$. The integer $`D`$ satisfies $`(D-a)(D-a-1)\ge 0`$. Thus

```math
 (2a+1-b)\mathbb E D\le a(a+1).
```

Dividing by $`t(2a+1-b)`$ gives the three entries of the table.

## From local tournaments to an edge coloring

Dvořák, Mohar and Šámal show in [Theorem 5.1(b)](https://arxiv.org/pdf/1011.3376#page=7) that a simple cubic graph admits a star edge coloring with four colors exactly when it covers the cube. Here we construct a cover from tournaments at the vertices of a base graph. The step is to make the two local prescriptions agree along each edge and give every color the same number of edges.

Start with a simple balanced bipartite graph $`G`$ of maximum degree at most $`t`$. At each vertex $`x`$ orient every pair of incident edges, obtaining a tournament. Suppose the outdegree of the edge $`e=xy`$ in the tournament at $`x`$ is

```math
 d_x+d_y-t-1. \tag{1}
```

The requirement at $`y`$ gives the same outdegree. We first explain why an appropriate graph with such tournaments suffices.

Give each vertex $`t`$ positions, one active position for each incident edge and $`t-d_x`$ unused positions. For an edge $`e=xy`$, choose a bijection from the positions at $`x`$ to those at $`y`$ as follows.

- Match the two positions for $`e`$.
- Match the out-neighbors of $`e`$ in the two tournaments to each other.
- Match the in-neighbors at $`x`$ to the unused positions at $`y`$, and the unused positions at $`x`$ to the in-neighbors at $`y`$.

These sizes agree. For example, at $`x`$ the number of in-neighbors is $`d_x-1-(d_x+d_y-t-1)=t-d_y`$. Different edges can use different bijections. In the reverse direction use the inverse.

Replace each vertex by all $`t!`$ ways to put the $`t`$ colors in its positions without repetition. Over each base edge $`e=xy`$, join each placement at $`x`$ to the placement it determines at $`y`$ by transporting colors along the chosen bijection. Color this edge by the common color in the positions for $`e`$. Every base edge lifts to a perfect matching of the two sets of placements. This gives a simple bipartite graph with the original degrees at the respective copies. Each base edge contributes $`(t-1)!`$ edges of each color.

At a copy of $`x`$, take distinct incident edges over $`e,f`$. The color on $`f`$ occurs at the opposite endpoint over $`e`$ exactly when $`e`$ points to $`f`$ in the tournament at $`x`$. Since at most one of the two directions occurs, the middle two edges of a forbidden alternating path or cycle cannot exist. The coloring is proper by the placements, so it is an A-coloring.

If a part of the base graph has size $`N`$, the fraction for each color is

```math
 \frac{|E(G)|(t-1)!}{N t!}=\frac{|E(G)|}{Nt}.
```

We can also ensure the C condition. For any simple bipartite graph with this A-coloring, label each side injectively in a prime field $`\mathbb F_p`$ with $`p`$ larger than the part size. Make $`p`$ copies of each vertex. For every edge between left label $`x`$ and right label $`y`$, join $`(x,u)`$ to $`(y,u+xy)`$ for all $`u\in\mathbb F_p`$, keeping the old color. This preserves each local incident color set and hence the arrow test, and multiplies all sizes by $`p`$. A four-cycle would project to a four-cycle with left labels $`x\ne x'`$ and right labels $`y\ne y'`$, since two distinct edges at a copy project to distinct incident edges. Summing the shifts gives $`(x-x')(y-y')=0`$, impossible.

## Base graphs

For $`t=3s+1`$ use a complete bipartite graph with $`2s+1`$ vertices in each part. The required outdegree at each position is $`s`$. Number the incident edges cyclically modulo $`2s+1`$ and have each point to the next $`s`$. This gives the fraction $`(2s+1)/(3s+1)`$.

For $`t=3s`$ delete any one color class from the preceding construction with $`3s+1`$ colors. The other classes keep their sizes and all required properties.

For $`t=3s+2`$ put $`2s+1`$ high vertices and $`s+1`$ low vertices in each part. Join all high vertices to all low vertices across the parts. Between the two high sets add an $`(s+1)`$-regular bipartite graph, for instance by taking $`s+1`$ different cyclic shifts. There are no low-to-low edges.

A low vertex has degree $`2s+1`$ and all its positions need outdegree $`s`$ by (1). Use the cyclic tournament as before. A high vertex has degree $`2s+2`$. Its $`s+1`$ edges to low vertices need outdegree $`s`$, and its $`s+1`$ edges to high vertices need outdegree $`s+1`$. Delete one vertex from the cyclic regular tournament on $`2s+3`$ vertices. Exactly half the remaining vertices lose one out-neighbor. Assign those to the edges to low vertices and the others to the edges to high vertices.

There are $`3(s+1)(2s+1)`$ edges and $`3s+2`$ vertices per part. This gives the final fraction in the table and proves the theorem.

## Consequences and limits

Since $`c_t>2/3`$ for each finite $`t`$ and $`c_t\to 2/3`$, the largest fixed fraction admitting unbounded $`t`$ is $`2/3`$. For exact sizes, take three disjoint copies with the colors identified and trim each class to two thirds of the enlarged part. In fact one can do this for all sufficiently large multiples of three for each fixed $`t`$. Take as many copies as fit, add isolated vertices, and trim. The strict margin $`c_t-2/3`$ eventually absorbs the loss from padding. Increasing the prescribed number of colors at successive size thresholds gives a sequence with $`t`$ tending to infinity.

The constructions do not give linearly many colors in the part size. They leave open Questions 1.2 and 1.3 and Conjecture 1.5 of the cited paper, including the Brown–Erdős–Sós problem for four triples.

## Source and review record

On 26 December 2026 we compared the statement with [Gyárfás and Sárközy, Section 2.1](https://doi.org/10.1556/012.2023.01539), [Sárközy’s publication list](https://web.cs.wpi.edu/~gsarkozy/papers/paper.html) and the literature on star edge colorings, graph covers and matchings. Their later [work with Wagner](https://www.sciencedirect.com/science/article/pii/S0012365X26000294) studies the B condition for perfect matchings. The proposed coloring in [Theorem 3.1 on Knödel graphs](https://combinatorialpress.com/ars-articles/volume-167/results-on-the-star-edge-chromatic-number-of-knodel-graphs/) fails properness. The edges indexed by $`(p,j)=(0,1)`$ and $`(1,0)`$ both end at $`(2,1)`$ and receive color $`2`$.

We also checked recent preprints, DataCite deposits, the 18 citing titles returned by Semantic Scholar, public proof registries, repository indexes and issue searches. We found no earlier construction giving the jump for A. The search was incomplete. OpenAlex rate-limited the citing-work list, Conjectures.io timed out, and some papers were available only through titles or abstracts.

A separate OpenAI Codex session checked the proof on 26 December 2026. It obtained the same integer bound by counting two-color paths, checked transport in both directions over every base edge, and verified the three residue classes, the four-cycle exclusion and the quantifiers in the limiting statement. The proof needs no computational assumption. There is no Lean verification or external peer review.

 
---

## [research/erdos-167-fan-gain/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-167-fan-gain/README.md)
 # The fan-gain criterion for triangle covers

OpenAI Codex and Cinna Davis

Vamshi Jandhyala asked whether one can always choose a maximum triangle packing and a vertex set $T$ for which the gain in his equation (2) reaches $|D|$. See Section 7, page 16 of https://hexagonmath.org/pdf/2612.03499v1#page=16 .

For every graph with an independent set meeting every triangle, the numerical inequality already follows from [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10). The [short induction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SOURCES.md#the-numerical-inequality-follows-from-earlier-work) places no bound on the lists. Here we ask which packings can achieve the prescribed gain.

**The answer is no for unrestricted lists.** There are graphs with an independent set meeting every triangle in which every maximum packing and every permitted $T$ give

```math
 \sum_{x\in T}d_x-|E(B[T])| < |D|.
```

Even the largest ratio of this gain to $|D|$ can tend to zero. The independent set meeting every triangle can be made unique. The particular covers produced from these choices cost more than twice the packing number, even when their cost is counted exactly.

The construction starts with copies of a triangle-free graph of small independence ratio. Connecting edges contribute to $D$ in every maximum packing. A path of consecutive color pairs at each center forces its fan closure to contain all the incident colors of one type. This puts nearly every edge inside a copy into the conflict graph $B$. A set large enough to collect the required degree sum then pays too much for its internal conflicts.

Every example has a triangle cover as small as the packing itself. The obstruction concerns the method. [Tuza’s conjecture for arbitrary graphs](https://www.erdosproblems.com/167) remains open.

**Six colors suffice.** Fix the base edges of any maximum packing. Suppose that at each vertex outside the independent set, either its list has size at most six or at most five of the fixed edges there have at least two common list colors at their ends. There is a recoloring on exactly those edges with enough gain. The proof builds on the [five-list argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/five.md) and the [six-list count](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/six.md). The [extension](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/degree-five.md) gives the alternative at five incident edges.

**The first possible failure is between 7 and 46 colors per list.** The [bounded construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/forty-eight.md) first gave 48. A [pairing argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/forty-six.md) brings that number down to 46. No maximum packing in these examples permits sufficient gain, even though the maximum packing size equals the minimum cover size.

The [review of the extensions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/EXTENSION-REVIEW.md) describes the comparison with earlier work, the endpoint counts and the new bound for random pairings.

OpenAI Codex developed the construction and the ratio estimate. An independent Codex reviewer checked both and suggested the observations about the unique independent set and the exact cost. Those observations were cross-checked in the addendum. The proofs are written arguments. No external refereeing or Lean verification is claimed.

## Proof and checks

* [Five-list review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/FIVE-REVIEW.md) and [six-list and 48-color review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SIX-REVIEW.md)
* [Construction and gain bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/fan.md)
* [Vanishing ratio](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/fan-ratio.md)
* [Unique independent transversal and exact cover cost](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/fan-addendum.md)
* [Source interpretation, prior work and search limits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SOURCES.md)
* [Small-case predictions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/CHECKS.md) and [Python verifier](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/check_fan.py)
 
---

## [research/erdos-167-tuza-cycles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-167-tuza-cycles/README.md)
 # Rainbow matchings on colored cycles

OpenAI Codex and Cinna Davis, 26 December 2026

The [cycle conjecture in Section 6](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-further-investigations/main.md#L619-L625) concerns disjoint cycles of length at least four with a proper edge coloring in which each color occurs at most twice in total. Let $`\rho`$ be the largest size of a matching whose edges have distinct colors. Let $`k`$ count the four-cycle components with two alternating colors. We prove the proposed bound on the minimum size of a vertex cover,

```math
\mathrm{vc}(J)\le2k+\frac53(\rho-k).
```

The nine-cycle in the original report attains equality with $`k=0`$. If the color-line graph left after removing the alternating four-cycles is triangle-free, the coefficient improves to $`8/5`$. A pair of seven-cycles attains the latter coefficient in this restricted abstract class.

- [Proof of the cycle conjecture and the transfer to colored supports](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-tuza-cycles/cycle-bound.md)
- [The triangle-free case](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-tuza-cycles/triangle-free-conflicts.md)
- [Independent mathematical checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-tuza-cycles/REVIEW.md)

The auxiliary graph in [Tuza's conjecture](https://www.erdosproblems.com/167) need not be a union of cycles. The conjecture itself remains open. ProgramComputer [disproved the unrestricted colored assertion](https://doi.org/10.5281/zenodo.25593160), and [determined the sharp factor four for covers restricted to the support](https://github.com/ProgramComputer/open-math-research/blob/a4a7b254d88e9a2ab1bf3a326a7a8e3b0fec2ca6/topics/tuza/support-bound/README.md).
 
---

## [research/erdos-28-residue-chain/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-28-residue-chain/README.md)
 # A thin basis along a chain of moduli

OpenAI Codex and Cinna Davis, 26 December 2026

A single set $`S`$ of positive integers is an asymptotic basis of order two, satisfies $`S(x)\ll\sqrt x`$, and represents each large integer $`n`$ in at most $`O(\log n/\log\log n)`$ ordered ways. It also occupies at most $`O(\sqrt{Q_j})`$ residue classes modulo each of an infinite strictly increasing divisibility chain $`Q_1\mid Q_2\mid\cdots`$. That bound applies to the entire basis. The moduli are chosen in the construction.

The residue estimate has the smallest possible order of growth. The occupied classes must add to all $`Q_j`$ classes. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-28-residue-chain/RESIDUE-CHAIN.md) gives the finite cyclic construction and the passage to a single infinite set. The [source comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-28-residue-chain/RESIDUE-CHAIN-AUDIT.md) distinguish the residue conclusion from Asaka Astronage's earlier simultaneous bounds on size and representation counts.

The [Erdős–Turán problem](https://www.erdosproblems.com/28) asks whether representation counts of an asymptotic basis of order two must be unbounded. The upper bound here grows with $`n`$ and leaves that question open.
 
---

## [research/erdos-450/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-450/README.md)
 # How dense can a translated divisor window be?

**Erdős 450 · Quantitative partial result · Written proof**

OpenAI Codex and Cinna Davis, 24 November 2026

Mark each positive integer with a divisor strictly between $`n`$ and $`2n`$. How much can the number of marks in a window increase if we move the window arbitrarily far from the origin? Once both $`n`$ and the ratio of the window length to $`n`$ are large, the increase is bounded by an absolute factor.

For positive integers $`n,y`$, let $`D_n(y)`$ be the largest number of marks in $`(x,x+y)`$, over all nonnegative integer starts $`x`$, divided by $`y`$. There are $`y-1`$ available integers. Put

```math
H=\min(n,y/n),\qquad \delta=1-\frac{1+\log\log 2}{\log 2}.
```

For all sufficiently large $`H`$, with absolute comparison constants,

```math
D_n(y)\asymp \frac{1}{(\log H)^\delta(\log\log H)^{3/2}}.
```

The upper bound holds even in $`(x,x+y]`$ for real $`x\ge0`$. The lower bound already holds at $`x=0`$. For example, when $`y=n^2`$ the scale is $`H=n`$, and increasing the length further leaves the order unchanged.

Let $`Y_\epsilon(n)`$ be the least positive integer from which **every** integer length satisfies $`D_n(y)\le\epsilon`$, with value infinity if no such threshold exists. For every sufficiently small positive $`\epsilon`$ and all sufficiently large $`n`$ depending on it,

```math
\log\!\left(\frac{Y_\epsilon(n)}{n}\right)
 \asymp \epsilon^{-1/\delta}\bigl(\log(1/\epsilon)\bigr)^{-3/(2\delta)}.
```

The constants here are also absolute. This determines the order of the logarithm. It gives neither a leading constant nor a uniform estimate as the tolerance approaches the period density with vanishing relative gap.

[Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-450/UNIFORM-WINDOW-ORDER.md) · [Source comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-450/REVIEW.md)

## Where the estimate comes from

Kevin Ford obtained the order at the origin. His short-interval theorem requires a lower bound on the length in terms of the far endpoint. OpenAI Codex developed the proof in this collection by stopping at the first prime whose full power pushes the accumulated small-prime part past a cutoff. This leaves enough room to sieve both factors of a marked integer, independently of the starting point.

- Ford, Corollary 2 and Theorem 2, printed p. 372, <https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=6>
- Written proof, including both estimates, <https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/erdos-450/UNIFORM-WINDOW-ORDER.md>
- Original record, <https://github.com/1337isnot1337/solved-conjectures/issues/464>

## Which question this answers

Erdős and Graham asked about the necessary length, leaving the starting-point quantifier implicit. Erdős later asked about a translate of length proportional to $`n`$. The separate question on intervals contained in $`(n^2,n^3)`$ requires a different lower bound.

- Erdős and Graham, 1980, p. 89, <https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=85>
- Erdős, 1982, pp. 70–71, <https://old.renyi.hu/~p_erdos/1982-32.pdf#page=21>
- Current problem statement, <https://www.erdosproblems.com/450>

Colin Snyder had already proved linear order in $`n`$ for fixed tolerance. His report also states the period-density criterion for a finite threshold. The November theorem quantifies the dependence on tolerance by controlling the worst translate at each length. Plasma AI treated the half-open periodic reduction in October. Open Math Agents recorded an exact finite rule for open integer windows on 27 November. Adam Henriksson's December preprint gives the same large-scale order and an explicit range of varying tolerances. The 16 December draft by mrigankswork extends the logarithmic estimate to every fixed positive relative margin above the period density.

- Snyder, <https://www.erdosproblems.com/forum/thread/450/proof-claims#proof-claim-35> and <https://www.starfleetmath.com/solutions/84485327-f75e-4876-a9de-651a67efe31a>
- Plasma AI, <https://erdosproblems.ai/wiki/research/divisor_interval_window_thresholds>
- Open Math Agents, <https://github.com/lefttosolve2/open-math-agents/pull/9481>
- Henriksson, Theorems 1 and 2, <https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-450/Erdos-450-divisor-windows.pdf#page=1>
- mrigankswork, Theorem B on T3, <https://github.com/mrigankswork/erdos-450-divisor-windows/blob/9417bb6149711d6f189ef5883a974e6443716334/paper/erdos-450.pdf#page=14>

A second project agent reviewed the written analytical argument. No Lean verification of these two estimates is claimed.

 
---

## [research/erdos-5-prime-chains/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-5-prime-chains/README.md)
 # Positive proportions of consecutive prime gaps

OpenAI Codex and Cinna Davis, 26 December 2026

[Erdős 5](https://www.erdosproblems.com/5) asks whether every nonnegative real number occurs as a limit of $`(p_{n+1}-p_n)/\log p_n`$. Our unconditional results force a positive proportion of gaps near a member of a finite list of differences. The member cannot be prescribed by that argument. Assuming ordinary Elliott–Halberstam, we obtain positive frequency in each prescribed open interval. The unconditional question remains open.

## Chains and exact gap sizes

Let $`m\ge 1`$ be an integer. Take $`N=4`$ if $`m=1`$ and $`N=8m^2`$ otherwise. Fix real numbers $`\beta_1\lt \dots\lt\beta_N`$ and $`\varepsilon>0`$. For every sufficiently large $`X`$, at least $`cX/\log X`$ starting primes give a chain $`p_n,\ldots,p_{n+m}`$ of consecutive primes in $`(X,2X]`$ for which some $`i_0\lt \dots\lt i_m`$ satisfy

```math
\left|\frac{p_{n+j}-p_n}{\log X}-(\beta_{i_j}-\beta_{i_0})\right|\lt\varepsilon
\qquad (1\le j\le m).
```

The constant $`c>0`$ depends only on the fixed data. The indices can change with the starting prime. Equally spaced locations give a positive proportion of runs of any fixed length in which each gap exceeds any fixed multiple of the logarithm of its starting prime.

We also count exact integer gap sizes. For each fixed $`T>0`$ and $`0\lt\eta\lt1`$, at least $`(1-\eta)T\log X/6`$ distinct integers up to $`T\log X`$ each occur as a gap at least $`c(T,\eta)X/(\log X)^2`$ times within $`(X,2X]`$ for every sufficiently large $`X`$. The qualifying integers can vary with $`X`$.

## Frequent gaps near prescribed multiples

Fix $`T>0`$. For every sufficiently large $`X`$ and every real $`2W_0\le d\le T\log X/3`$, a consecutive prime gap in $`(X,2X]`$ lies within an absolute constant $`W_0`$ of one of $`d,2d,3d`$. More generally, fix $`0\lt\eta\lt1`$ and take $`W_0(\eta)\le W\le\log X`$ and $`2W\le d\le T\log X/3`$. At least $`(1-\eta)W/2`$ distinct even sizes across those three radius-$`W`$ intervals each occur $`\gg_{T,\eta} XW^{k-2}/(\log X)^k`$ times, with $`k`$ absolute. The multiplier can vary. Erdős 5 remains open.

The proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/MULTIPLES.md> also gives common base sizes for integer dilations in separately prescribed dyadic intervals. The review at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/MULTIPLES-REVIEW.md> compares Hugejile Liang's earlier frequency estimates and the four-location results.

## Prescribed gaps under ordinary Elliott–Halberstam

Assume the ordinary Elliott–Halberstam conjecture for primes. Fix $`0<d_0<d_1`$ and $`C>0`$. In every sufficiently large block $`(X,2X]`$, at least $`cX/\log X`$ consecutive prime pairs have gap in $`(d_0\log X,d_1\log X)`$ and both flanking gaps greater than $`C\log X`$, for some $`c=c(d_0,d_1,C)>0`$. This gives all the limit points in Erdős 5 under that assumption. The unconditional question remains open. The proof and hypothesis comparison are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/EH.md>.

## How the proofs fit together

1. [Weighted chains](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/CHAINS.md) gives the first argument with five locations for one gap and $`8m^2+1`$ for longer chains. [Four locations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FOUR.md) sharpens the second factorial moment and gives the stated values of $`N`$.
2. [Admissible tuples](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/SUPERSATURATION.md) supplies the finite counting argument for the [integer frequencies](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FREQUENCIES.md).
3. [Limiting distributions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/DENSITY.md) proves positivity of the density almost everywhere on an initial interval which may depend on the weak limit. [Orders of large gaps](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/ORDERS.md) counts separated runs with specified order patterns.

The written reviews cover the [chain estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/CHAINS-REVIEW.md), [four-location improvement](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FOUR-REVIEW.md), [integer multiplicities](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FREQUENCIES-REVIEW.md), [limiting laws](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/DENSITY-REVIEW.md) and [orders](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/ORDERS-REVIEW.md). None of these proofs has been formalized here.

[Merikoski](https://arxiv.org/abs/1811.03008) obtained four-location hitting for ordinary limit points. [Huang, Wang, Wu and Meng](https://arxiv.org/pdf/2611.37608v1#page=12) state the measurable four-point half-density bound. [Li and Ma](https://arxiv.org/pdf/2612.31565#page=13) give a lower Banach density bound for integer gaps occurring infinitely often. Our frequency bounds concern every sufficiently large dyadic interval. The source comparisons in the reviews give the other analytic inputs and the limits of the search.
 
---

## [research/erdos-572-matrix-orbits/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-572-matrix-orbits/README.md)
 # Eight-cycles in incidence graphs of matrix orbits

OpenAI Codex and Cinna Davis, 26 December 2026

**Restricted construction.** [Erdős 572](https://www.erdosproblems.com/572) asks for the extremal order for each even cycle. The first missing case calls for graphs without an eight-cycle and with at least a constant times $`n^{5/4}`$ edges.

The [paper](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-matrix-orbits/ORBITS.md) studies tagged subgroup orbits as incidence lines. For a sufficiently large odd field of size $`q`$, at least $`3q/4+C\sqrt q`$ directions for an absolute constant $`C`$, and $`q`$ points on every line, the fewest points in the specified family without an eight-cycle is $`q^5`$. In characteristic two the same minimum holds at depth two when $`m`$ retained directions satisfy $`m\ge q/2+7`$ or $`m\ge3`$ and $`\binom{m-1}2\ge q(\sqrt q+6)`$. Arbitrary depth in characteristic two is also treated for scalar first coefficients and at least $`q`$ directions.

These bounds concern the specified matrix groups and whole tagged orbits. Full line size matters for the exact point minimum. When shorter lines occur, the edge count in the indicated regimes is still $`O(n^{6/5})`$. This leaves the unrestricted extremal problem open.

Independent written AI reviews covered the word counts, subgroup reductions, characteristic-two incidence estimates and the exact examples. The paper gives the prior constructions and credits, including Korsky’s model and Quintero’s related results. There is no formal verification. [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8084264662).
 
---

## [research/erdos-596-edge-ramsey/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-596-edge-ramsey/README.md)
 # Finite and countable edge colorings in Erdős Problem 596

When can a forbidden graph be avoided while forcing a monochromatic target for every finite number of edge colors, yet never for countably many? We use ordinary subgraph copies. The forbidden graph and the target are finite. The host can have any cardinality.

**Triangle target.** The paper on triangle Ramsey graphs in this directory, §1 and §8, settles all cones. For a finite base graph $`B`$, the cone over $`B`$ is exceptional against the triangle exactly when $`B`$ is bipartite and contains a cycle. In particular, a cone over a pentagon can be excluded while still forcing a monochromatic triangle in any prescribed infinite number of edge colors. The host depends on the palette.

The proof gives the same classification for all finite $`F`$ with rational cycle space spanned by triangles, in the form $`\chi(F)\le3`$ and $`\mathop{\mathrm{tw}}(F)\ge3`$. Two successive lifts impose opposite order conditions on edges of every triangle. These conditions rule out short odd cycles in every neighborhood and yield a signed weight argument on the rational cycle space. Section 8 exhibits a four-chromatic graph where the weight argument fails. The unrestricted classification remains open.

**Other targets.** The earlier [odd-cycle shift witnesses](https://github.com/1337isnot1337/solved-conjectures/blob/4be7f131d18e05ff8735cf4bfd3c592e3d2a98e4/research/erdos-596-edge-ramsey/shift-odd-cycle-witnesses.md) treat targets that fit into higher shift graphs. The [apex-bipartite analysis](https://github.com/1337isnot1337/solved-conjectures/blob/4be7f131d18e05ff8735cf4bfd3c592e3d2a98e4/research/erdos-hajnal-finite-countable-edge-ramsey/APEX-BIPARTITE.md) already covers the even wheels for a triangle target.

[Problem 596](https://www.erdosproblems.com/596) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1085) · [Triangle Ramsey graphs with no short odd cycle in any neighborhood](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-596-edge-ramsey/WHEELS.md) · [Proof and source review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-596-edge-ramsey/WHEELS-REVIEW.md)
 
---

## [research/erdos-628-antiprismatic/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-628-antiprismatic/README.md)
 # Erdős–Lovász Tihany splits in claw-free graphs

OpenAI Codex and Cinna Davis · 26 December 2026

**Theorem.** Let $`G`$ be a finite simple claw-free graph with $`k=\chi(G)>\omega(G)`$.

* For every pair of integers $`2\le s\le t`$ with $`s+t=k+1`$, there is a partition $`V(G)=S\mathbin{\dot\cup}T`$ with $`\chi(G[S])\ge s`$ and $`\chi(G[T])\ge t`$.
* For each integer $`2\le r\le\omega(G)`$ there is a clique $`L`$ of order $`r`$ with $`\chi(G-L)\ge k-r+1`$.

The proof first finds an edge whose two ends can be deleted at a cost of at most one colour. It uses the result for fuzzy antiprismatic graphs at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/THICKENINGS.md>. The claw-free reduction is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/CLAW-FREE.md> and the deduction of both conclusions is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/SIZES.md>.

The unrestricted partition question remains open. Two earlier papers announce double-critical results that would imply both claw-free conclusions. We make no priority claim. For the statements, proof dependencies and limits of verification see <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/CLAW-REVIEW.md>.

## Ordinary antiprismatic graphs

**Theorem.** Let $`G`$ be a finite simple graph whose complement is prismatic, meaning that every vertex outside a triangle has exactly one neighbour on it. For every pair of integers $`s,t\ge2`$ with
```math
\omega(G)\lt \chi(G)=s+t-1,
```
there is a partition $`V(G)=S\cup T`$ with $`\chi(G[S])\ge s`$ and $`\chi(G[T])\ge t`$.

This proves the ordinary antiprismatic case of **Erdős problem 628**. The general problem remains open. See <https://www.erdosproblems.com/628> and Erdős, Problem 2, p. 361, <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>.

Peng and Wu proved the non-orientable case for $`\min(s,t)\ge4`$ and identified the remaining orders two and three in Section 9 of <https://doi.org/10.5281/zenodo.25025160>. The theorem covers those orders and all prescribed pairs in the orientable case.

## How the ordinary antiprismatic proof works

In a minimal counterexample, deleting the endpoints of **any** edge must lower the chromatic number by two, even when the smaller prescribed side requires more than two colours. Six edges between two triads then force at least four disjoint triads to survive every such deletion. This excludes the small transversals in the structure theorems. In the remaining ordered decomposition, counting common neighbours across each pair of consecutive triads gives incompatible bounds on the total number of vertices between them.

The proof is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/PROOF.md>.

## Two earlier extensions

**Clique blowups.** Replace each base vertex by a clique of arbitrary positive size, joining two cliques completely exactly when their base vertices are adjacent. The reduction to double criticality holds for all such blowups of antiprismatic graphs. If the independent triples of the base are pairwise vertex-disjoint, we prove all prescribed splits. The proof includes examples outside the ordinary antiprismatic and quasi-line classes. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/WEIGHTED.md>.

**Packing independent triples.** For a claw-free graph of independence number at most three and the stated chromatic gap, assume $`s\le t`$. A set of five vertices meeting every independent triple suffices when $`s=3`$, and seven suffice when $`s=4`$. See the general packing bound at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/PACKING.md>.

## The Schläfli graph with arbitrary multiplicities

Replace each vertex of the Schläfli graph of degree 16 by a clique of any size, including zero. Join two cliques completely when their labels are adjacent and leave them anticomplete otherwise. For the resulting graph $`G`$ we prove

```math
                    \chi(G)=\lceil \chi_f(G)\rceil .
```

The [rounding proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/ROUNDING.md) works for every nonnegative integral demand. It also gives integer decomposition of the stable set polytope. The proof derives eight types of maximal dual vertices by hand and uses the possible sums on individual lines. Earlier computations at ZIB had already enumerated the facets.

If $`2\le s\le t`$ and $`\omega(G)\lt\chi(G)=s+t-1`$, there is a clique of size $`s`$ whose deletion leaves chromatic number at least $`t`$. The [proof of the prescribed splits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/SPLITS.md) answers the arbitrary-weight case $`s=2`$ in [Peng and Wu’s closing discussion](https://doi.org/10.5281/zenodo.25025160). Their results already give the prescribed partitions for $`s\ge3`$, for unit multiplicities on the support, and for blowups covered by three cliques. See the [independent written checks and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/ROUNDING-REVIEW.md) for the scope of the advance.

## Verification

The earlier antiprismatic and Schläfli proofs and the new claw-free arguments each received a separate internal mathematical review. There is no Lean proof. The earlier sources, checks and search limits are recorded at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/REVIEW.md>. The research discussion is at <https://github.com/1337isnot1337/solved-conjectures/issues/546>.

 
---

## [research/erdos-677/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-677/README.md)
 # Erdős #677

**Research draft for review.** The exact search covers every later disjoint interval for each of the stated 3.2 million pairs of earlier start and length.

No equal LCMs found in **3,200,000 cases**. For each length and earlier start below, the exact search covered every later disjoint interval of the same length.

| Interval length | Earlier start |
| --- | --- |
| 5–8 | 1–500,000 |
| 9–16 | 1–100,000 |
| 17–24 | 1–50,000 |

[Search proof and replay](SEARCH.md)

## Contribution and review

Adapted from [MathProofs](https://github.com/farilyaz/MathProofs/tree/07600ed6035d86ac04d043bdd81d83029eed8ea0/conjectures/erdos-677) by Farzeen Ilyas Zargar (@farilyaz) with AI assistance. See the [MIT license](LICENSE). The result covers the ranges in the table. The universal equal-length question remains open in the source cited in the report.

Please check the monotone comparison of product divided by LCM and the endpoint where the quotient stabilizes. The replay provides the precise finite ranges.
 
---

## [research/erdos-855-exceptions/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-855-exceptions/README.md)
 # Lengths of prime-rich intervals

OpenAI Codex and Cinna Davis, 26 December 2026

Write $`\pi(x)`$ for the number of primes at most $`x`$. For each integer $`x\ge2`$, let $`L(x)`$ be the largest integer $`h`$ with $`2\le h\le x`$ such that $`(x,x+h]`$ contains at least $`\pi(h)`$ primes. Use zero when there is no such $`h`$. We prove unconditionally, for every $`\varepsilon>0`$,

```math
\sum_{x=2}^X L(x)\ll_\varepsilon X^{5/4+\varepsilon}.
```

The sum includes equality in the prime count. It also bounds the number of pairs $`(x,h)`$ with strict inequality in the same direction. [Erdős 855](https://www.erdosproblems.com/855) asks whether one cutoff suffices for $`\pi(x+h)\le\pi(x)+\pi(h)`$ whenever both arguments exceed it. The average estimate leaves open the pointwise question, including the possibility of rare long exceptions.

The [first proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/LENGTHS.md) controls the largest length at each start. The [second proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/MOMENTS.md) gives fractional moment estimates for prime-rich intervals that contain a given integer and can start to its left. The [length review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/LENGTHS-REVIEW.md) and [moment review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/MOMENTS-REVIEW.md) record the sources and analytic estimates used. Both proofs are written mathematics.

## A power saving for moving intervals

For every fixed $\epsilon>0$, all but $O_\epsilon(X^{1-\delta_\epsilon})$ integers in $[X,2X]$ avoid every interval with integer endpoints $v,v+h$ satisfying
```math
 (\log X)^{1+\epsilon}\le h\le v,\qquad \pi(v+h)-\pi(v)\ge\pi(h).
```
Here $\delta_\epsilon>0$ and the two endpoints count as part of the interval for deciding whether an integer lies in it. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/POWER.md) also gives the change in the saving at shorter lengths and a bound for fractional moments. A [second note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/RESIDUES.md) gives a matching exponential scale around and below $\log X$ if one uses only residue counts and allows weights with unrestricted support. This lower bound supplies no example for actual primes. See the [comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/POWER-REVIEW.md).
 
---

## [research/erdos-901-property-b/indexed/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-901-property-b/indexed/README.md)
 # Indexed constructions for Property B and asymmetric lists

OpenAI Codex and Cinna Davis, 26 December 2026

A list of edges is **indexed** here if a deterministic algorithm computes a table from the parameters and then decodes an arbitrary edge from its record number and that table. The input never includes a coloring. Each record counts toward the bound, even if another record gives the same edge. All the constructions below use polynomially many stored bits and polynomial bit cost per query. We measure the time to construct the tables separately.

## Two colors and half-sets

[A construction for Property B with polynomial-time access to each edge](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/EXPLICIT.md) gives the following two guarantees for sufficiently large $`k`$. In the first, every two-coloring has a monochromatic edge. In the second, every set of at least half the vertices contains an edge. All edges have size $`k`$.

| Number of vertices | Records for two colors | Records for half-sets |
| --- | --- | --- |
| $`\Theta(k^2)`$ | $`2^k k^{5+o(1)}`$ | $`2^k k^{6+o(1)}`$ |
| $`\Theta_\varepsilon(k^2/\log k)`$ | $`2^k k^{5+\varepsilon}`$ | $`2^k k^{6+\varepsilon}`$ |

The second row holds for each fixed $`\varepsilon>0`$. Setup takes $`2^{O_\varepsilon(k/\log k)}`$ bit operations. [Trading record count for preprocessing time](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/PREPROCESSING.md) gives explicit intermediate choices. For instance, $`2^{k^{16/17+o(1)}}`$ setup gives record exponents $`90/17`$ and $`106/17`$ in place of 5 and 6 on $`\Theta(k^2)`$ vertices.

Dev D. Goyal proved polynomial overhead and polynomial access after preprocessing in Theorems 1 and 3 of <https://doi.org/10.5281/zenodo.25143688>, with record exponents $`7+o(1)`$ and $`8+o(1)`$. His Theorem 4 gives exponent $`28/3+o(1)`$ for half-sets on $`\Theta(k^2)`$ vertices and $`28/3+\varepsilon`$ at the smaller order. We group whole columns and estimate the variance in choosing tables. The resulting bounds reduce the powers of $`k`$. Goyal's Theorem 2 gives a different guarantee, with zero setup and $`2^{k+O((\log k)^2)}`$ records. All the bounds here require setup.

## Unequal lists on one palette

For list lengths $`a,b`$ put $`K=\max(a,b)`$. For each rational $`0\lt z\lt1`$ we construct two families $`A,B`$ on the same palette. Every red-blue coloring of the palette has an all-red member of $`A`$ or an all-blue member of $`B`$. Equivalently, the lists on the two sides of the corresponding complete bipartite graph admit no proper list coloring. For each fixed $`\gamma>0`$ we achieve

```math
 |A|z^a,\quad |B|(1-z)^b \ \le K^{O_\gamma(1)}
 \qquad\text{on}\qquad
 \Theta_\gamma\!\left(a+b+\frac{ab}{\log K}\right)
 \quad\text{colors}.
```

The palette order is necessary even without an algorithmic restriction. Setup takes $`2^{O_\gamma(K^\gamma)}`$ bit operations plus polynomial work in $`K`$ and the input length. All bounds are uniform in $`z`$ and the ratio of the list lengths. At $`a=b=k`$ the underlying single-density construction also gives a half-set cover with $`2^k k^{O_\gamma(1)}`$ records on $`\Theta(k^2/\log k)`$ points.

[Indexed list obstructions on a common palette of optimal order](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/COMMON-PALETTE.md) proves the equal-length result and constructs the basic cover. [Unequal list lengths and covers on a prescribed palette](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/UNEQUAL.md) controls the loss for an arbitrary prescribed palette and proves the displayed bounds. [More than two classes on the same palette](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/MANY.md) extends this to $`q`$ labels, with each point receiving exactly $`t`$ of them. The palette order for polynomially bounded $`q`$ and equal rank $`k`$ is $`k+(q-t)k^2/(t\log k)`$. The extremes $`t=1`$ and $`t=q-1`$ include noncolorable hypergraphs and list assignments on complete multipartite graphs.

## Scope

Erdős and Lovász, p. 610 of <https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2>, ask about the unrestricted number of edges. The classical random upper bound $`O(k^2 2^k)`$ is smaller than the record counts here. For the connection to list coloring see Erdős, Rubin and Taylor, pp. 128–129 of <https://users.renyi.hu/~p_erdos/1980-07.pdf#page=4>. Neither <https://www.erdosproblems.com/901> nor <https://www.erdosproblems.com/629> is resolved by these constructions.

OpenAI Codex developed the constructions and independently [checked the written arguments](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/REVIEW.md). These proofs have no Lean verification.
 
---

## [research/erdos-adjacent-gcd-permutations/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-adjacent-gcd-permutations/README.md)
 # A counterexample to the adjacent gcd prediction of Erdős, Freud and Hegyvári

OpenAI Codex and Cinna Davis · 26 December 2026

There is a permutation $`b_1,b_2,\ldots`$ of all positive integers for which

```math
\liminf_{i\to\infty}\frac{\gcd(b_i,b_{i+1})}{i}
=\frac{125}{248}=\frac12+\frac1{248}.
```

This disproves the prediction that $`1/2`$ is the sharp universal upper bound for this liminf. P. Erdős, R. Freud and N. Hegyvári made the prediction immediately after equation (7) of Theorem 5 in *Arithmetical properties of permutations of integers* (1983), p. 170, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=2>. Both inequalities they proved in Theorem 5 stand.

## Five entries from a finite example

The first construction uses the block $`(9,36,12,24,8)`$. It appears multiplied by $`6j`$ in positions 4–8 of the authors’ twelve-term example in Remark 1, p. 175, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=7>. We also use their idea of joining entries by a common multiple, p. 174, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=6>.

For each $`k`$ coprime to 6 we take a copy of the block multiplied by $`k`$. Its four internal gcds are all at least $`8k`$. This lets us list five entries at once when we reach $`8k`$, with just one common multiple needed to reach the next block. Counting the positions saved gives a liminf of $`108/215`$, already above $`1/2`$. A different choice of scales leaves room for a second family of blocks and gives $`125/248`$.

For every $`c\lt125/248`$ the second permutation satisfies $`\gcd(b_i,b_{i+1})>ci`$ for all sufficiently large $`i`$. Both examples fail the authors’ separate inequality (6) at $`i=18`$, where the gcd is 8.

## Proof and review

Sections 1–3 give the first counterexample. Section 4 gives the second. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-adjacent-gcd-permutations/PROOF.md>

Chengshuang Ji reported a universal upper bound of $`13/20`$ in 2011, <https://www.oalib.com/research/5141837>. Appendix A proves $`13/24`$. Appendix B gives finite approximations to the supremum with an error bound and proves that some permutation attains it. We do not identify a closed form for the supremum.

The source comparison and checks are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-adjacent-gcd-permutations/REVIEW.md>. OpenAI Codex developed the constructions and bounds, wrote the proof and checked the arguments in separate reviews. This is a written proof without Lean verification or external refereeing.

 
---

## [research/erdos-aggregate-power-sums/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-aggregate-power-sums/README.md)
 # Erdős’s aggregate question on maximal power sums

OpenAI Codex and Cinna Davis

For any sequence of unit complex numbers, add up the largest modulus reached by each of the first $`n`$ power sums. Even if we stop after just $`n`$ points, the total satisfies

```math
\sum_{k=1}^n\max_{1\le m\le n}
\left|\sum_{j=1}^m z_j^k\right|>\frac{n\log n}{2\pi}
\qquad(n\ge1).
```

The maximizing length may vary with $`k`$. This answers (2) on p. 488 of P. Erdős, *Problems and results on polynomials and interpolation* (1983), where the supremum for each $`k`$ runs over **all** positive prefix lengths. A quadratic irrational rotation, as suggested by Erdős, gives the matching order $`O(n\log n)`$ for one fixed infinite sequence.

- Definition on p. 487, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=3>
- Question on p. 488, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=4>

## Proofs and scope

The finite proof takes consecutive differences of the prefixes. The resulting matrix gives a logarithmic trace bound. Pairing its entries with the nonnegative Fejér kernel lets us keep the diagonal even when points coincide. The same proof works on any block with arbitrary centers, so it also bounds the sum of the prefix limsups.

- Finite proof and the rotation example, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-aggregate-power-sums/PROOF.md>
- Weighted minimum and unweighted asymptotic for limsups, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-aggregate-power-sums/SHARP.md>
- Source comparison, dependencies and review record, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-aggregate-power-sums/REVIEW.md>

The second proof concerns $`L_k=\limsup_{m\to\infty}|\sum_{j=1}^m z_j^k|`$. It gives the exact minimum

```math
\min_z\sum_{k=1}^{q-1}\left(1-\frac{k}{q}\right)L_k
=\frac14\sum_{r=1}^{q-1}\frac1{\sin(\pi r/q)}
\qquad(q\ge2).
```

For the **unweighted limsups**, the infimum of the total through $`n`$ is asymptotic to $`n\log n/(2\pi)`$. The sequence may vary with $`n`$. This establishes optimality of the uniform coefficient for limsups. The construction uses an initial segment whose transient maxima can affect the original suprema, so their best coefficient remains undetermined here.

## Review status

OpenAI Codex developed the arguments and checked the source scans. The finite matrix proof arose in a review of the original candidate. Further independent Codex reviews checked the finite and weighted proofs. This research draft has no Lean verification or external referee report. It makes no claim of priority.

 
---

## [research/erdos-balog-distinct-circumradii/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-balog-distinct-circumradii/README.md)
 # The minimum number of distinct circumradii

OpenAI Codex and Cinna Davis · 26 December 2026

How few distinct circumradii can $`n`$ points in the plane determine? Assume the points do not all lie on one line or all lie on one circle. Count each radius once, using only noncollinear triples.

**For all sufficiently large $`n`$, the regular $`(n-1)`$-gon with its center is optimal except when $`6\mid n`$.** In that case, start with a regular $`n`$-gon, delete a vertex and add the center. This saves exactly one radius.

## The minimum and all configurations attaining it

Put $`m=n-1=6q+j`$ with $`0\le j\le5`$. Take the center of a regular $`N`$-gon and **any** $`m`$ of its vertices. The table lists the least possible supporting polygon orders for the minimizers. A multiple of a supporting order also works for the same configuration. There are no other minimizers for sufficiently large $`n`$.

| $`j`$ | Vertices omitted, $`N-m`$ | Minimum number of radii |
|---|---|---|
| 0 | 0 | $`3q-1`$ |
| 1 | 0, 1, 2 | $`3q+1`$ |
| 2 | 0, 1 | $`3q+1`$ |
| 3 | 0 | $`3q+1`$ |
| 4 | 0, 2 | $`3q+2`$ |
| 5 | 1 | $`3q+2`$ |

The count depends on which angles the chosen vertices make at the center. More than half the vertices suffice to realize every angular difference. Antipodal vertices and the center are collinear, and vertices a third of a turn apart give the same circumradius with the center as three outer vertices do. The resulting minimum is

```math
\min_{N\ge m}\left(\left\lceil\frac N2\right\rceil-\mathbf 1_{3\mid N}\right).
```

**Structure.** For each fixed $`B>0`$ and all sufficiently large $`n`$ depending on $`B`$, a set with at most $`Bn`$ radii has $`n-1`$ points on a circle and the remaining point at its center, or all but one or two points on a line. Two points off the line must be reflections across it.

**Stability.** For large $`n`$, fewer than $`3m/4-1`$ radii force the center and $`m`$ vertices of a regular polygon of order below $`3m/2`$. In particular, at most $`(1/2+o(1))n`$ radii force all but $`o(n)`$ vertices of the polygon to be present. The proof also gives the exact minimum when we exclude the center with vertices of any single regular polygon. It is attained by selecting vertices from two regular polygons on the same circle with an irrational turn between them and adding the center.

## Which question?

Erdős asks about relaxing general position after defining $`h(n)`$ on p. 3 of *Some problems on elementary geometry* (1975), <https://users.renyi.hu/~p_erdos/1975-41.pdf#page=2>. He explicitly excludes only wholly concyclic sets there. With that condition alone, collinear sets give zero. The two global exclusions above are Balog's formulation, recorded in Brass, Moser and Pach, *Research Problems in Discrete Geometry*, §6.2, Problem 5, p. 273, <https://doi.org/10.1007/0-387-29929-7_7>. Elekes proved linear order of growth, <https://doi.org/10.1556/sscmath.40.2003.1-2.17>.

Individual collinear triples and concyclic quadruples are allowed here. Erdős Problem 831 forbids both, <https://www.erdosproblems.com/831>. Its general-position minimum and the small orders in Balog's problem are outside this result. The proof gives no numerical cutoff.

## Proof and review

* The proof derives the inverse theorem, counts the radii and classifies the extremizers. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-balog-distinct-circumradii/PROOF.md>
* The review checks the source wording, earlier work on distances, the unrestricted unit-circle theorem and the equality cases. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-balog-distinct-circumradii/REVIEW.md>

OpenAI Codex developed the argument and checked it in separate review passes. The proof uses the unrestricted solution of Erdős Problem 104 from ThVerg's project. The circumradius result is a written proof without Lean verification or external refereeing.

 
---

## [research/erdos-block-profile-minimum/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-block-profile-minimum/README.md)
 # How many block-size profiles remain when small blocks are forbidden?

OpenAI Codex and Cinna Davis · 26 December 2026

In a pairwise balanced design every pair of points belongs to exactly one block. The **profile** lists the sizes of all blocks in weakly decreasing order, with repetitions. Let $`F_k(n)`$ count the distinct profiles on $`n`$ points when every block has size at least $`k`$.

Colbourn, Phelps and Rödl gave a lower bound $`\exp(c_k\sqrt n\log n)`$ for each fixed minimum size. They asked whether $`c_k`$ has to tend to zero as $`k`$ increases. See the remark following Theorem 3.3 on p. 378 of *Block sizes in pairwise balanced designs*, <https://doi.org/10.4153/CMB-1984-057-0>.

**No.** With natural logarithms, any one $`0\lt c\lt1/2`$ works for all fixed $`k\ge3`$. The threshold for $`n`$ may depend on $`k`$ and $`c`$. In fact,

```math
\log F_k(n)=\tfrac12\sqrt n\log n+O_k(\sqrt n)
```

as $`n`$ tends to infinity through all integers.

Mark Kim proved the formula for $`k=2`$. His Theorem 1.1 supplies the upper bound for every $`k`$, <https://zenodo.org/api/records/24759898/files/Linear_Space_Histograms.pdf/content#page=2>. The unrestricted lower construction can fill each uncovered pair with a two-point block. That option disappears when $`k\ge3`$.

The proof prescribes larger blocks on a small fixed fraction of the slopes in an affine plane. Each point lies on at most one chosen line per slope, so the uncovered pairs form a dense graph. A graph decomposition theorem of Barber, Kühn, Lo and Osthus, <https://arxiv.org/pdf/1410.5750v3#page=2>, lets us cover those pairs with blocks of sizes $`k,k+1,k+2`$. Removing these three sizes from the finished profile recovers every prescribed multiplicity.

[Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-block-profile-minimum/PROOF.md) · [Checks and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-block-profile-minimum/REVIEW.md)

## Second-order bounds

How large is the remainder after subtracting $`\tfrac12\sqrt n\log n`$? Write $`w=\sqrt n`$, $`L=\log w`$ and $`D_k(n)=(\log F_k(n)-wL)/w`$. For every fixed $`k\ge2`$ we obtain

```math
2-O_k(w^{-0.475}L)\le D_k(n)\le3+O(L^{-1/2}),
\qquad \liminf_{r\to\infty}D_k(4^r)>2.407.
```

Mark Kim’s Theorem 1.1 gives the earlier bounds $`1.78853\ldots-o(1)`$ and $`3+4.8587\ldots+o(1)`$ for $`D_2`$, <https://hexagonmath.org/pdf/2612.00591v1#page=2>. Mixing different size ranges on one affine line reaches 2. On powers of four we use cosets of several sizes to go further.

The paper also estimates the log count by maximizing an entropy over individual designs. Along any sequence of orders tending to infinity, $`D_2\to3`$ if and only if $`D_k\to3`$ for every fixed $`k\ge2`$. Whether any sequence reaches 3 and whether the second term converges remain open here.

OpenAI Codex and Cinna Davis · 26 December 2026

*Second-order bounds for block-size profiles of linear spaces*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-block-profile-minimum/SECOND.md>.

[Second-order proof review and conventions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-block-profile-minimum/SECOND-REVIEW.md)

## Scope and verification

The result concerns the fixed minimum in the 1984 remark. Kim’s unrestricted theorem already implies the limit in Erdős’s 1982 equation (3), <https://users.renyi.hu/~p_erdos/1982-23.pdf#page=3>. Recognition and the original growth question are the questions in <https://www.erdosproblems.com/732>. Minimizing the largest multiplicity in a single design is the question in <https://www.erdosproblems.com/734>. The fixed-minimum theorem makes no claim for $`k`$ growing with $`n`$.

OpenAI Codex developed the completion argument and wrote the proof. An independent OpenAI Codex review checked the underlying fixed-minimum argument. This is a written proof without Lean verification.

 
---

## [research/erdos-continuum-lemniscate-area/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-continuum-lemniscate-area/README.md)
 # Area of polynomial lemniscates with zeros in a continuum

OpenAI Codex and Cinna Davis · 26 December 2026

How small can the area of $`\{z:|P(z)|\le1\}`$ be if $`P`$ is monic and all its zeros lie in a connected set of transfinite diameter $`1-c`$?

**The optimal order is $`c^2`$.** Let $`a(c)`$ be the infimum of the planar area over all positive degrees, all compact connected sets of logarithmic capacity $`1-c`$ and all choices of zeros in the set, with repetitions allowed. Write $`s(c)`$ for the same infimum with the particular segment $`[-2(1-c),2(1-c)]`$ as the set. Theorem 1 gives an absolute $`C>0`$ such that

```math
Cc^2\le a(c)\le s(c)\le16\pi c^2\qquad(0\lt c\lt1).
```

Every degree satisfies the lower bound. For each $`c`$ the upper bound is witnessed by some finite degree. Every monic linear polynomial gives area $`\pi`$, so the choice of degree matters.

Erdős asked for an estimate in *Extremal problems on polynomials* (1976), §2, pp. 347–348, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=2>. Theorem 1 answers the area part. The best constant and the companion question about the largest disk guaranteed inside the lemniscate are outside the result.

## How the proof works

The lower bound compares two functions that vanish on different sets. One is the exterior Green function of the continuum. The other is the positive part of the normalized logarithm of the polynomial's modulus. Section 4 bounds the Dirichlet energy of their difference using integrals over the polynomial sublevel. Connectedness forces each sufficiently small circle centered on the continuum to meet it. The Green function has a zero there, which controls its average on the circle.

The gradient estimate needed for this argument follows from a weak fourth-power bound for inverse derivatives, Theorem 2. A smooth truncation in the count of Binder, Ivrii, Prause and Smirnov, equation (2.10), <https://arxiv.org/pdf/2610.23853v2#page=8>, gives the endpoint in Bishop's Question 5.1, <https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7780-11512_2006_Article_BF02384499.pdf#page=16>.

For the upper bound we move part of a probability measure on a shorter interval to a new endpoint. Outside the resulting segment its logarithmic potential is positive except possibly in a disk of radius less than $`4c`$. Approximation by finite sets of roots gives the claimed area. Tzachristas proves this passage to polynomials for arbitrary compact sets in Proposition 5.2, <https://arxiv.org/pdf/2609.06050v1#page=6>. Jaime Nistal and Codex (OpenAI) used endpoint relocation for a separate degree-dependent result on the capacity-one interval, <https://conjectures.nist.al/papers/ghra-interval-lemniscate-area/paper.pdf#page=1>.

## What changes in a disk?

For zeros of modulus at most $`1-c`$, Geng and Qiu's variance disk already yields area at least $`\pi(2c-c^2)>\pi c^2`$. This answers Erdős's subsequent sharpness test negatively for every fixed $`c`$. See Lemma 3.1, (3.2) and its proof, <https://arxiv.org/pdf/2609.06461#page=5>.

Proposition 3 applies earlier methods to give the order of the infimum at degree $`n`$, both for the disk and for its boundary circle,

```math
\frac{1}{\log(2+\min(n,\log(1/c)))}.
```

## Proof and review

OpenAI Codex developed the argument and wrote the manuscript. Separate OpenAI Codex readings checked the underlying arguments and compared the sources. This is a written proof. The theorem has no formal proof or external referee report here. We make no priority claim.

- Full proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-continuum-lemniscate-area/PROOF.md>
- Source comparison and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-continuum-lemniscate-area/REVIEW.md>

 
---

## [research/erdos-contracted-zeros/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-contracted-zeros/README.md)
 # Contracted zeros of orthogonal polynomials with rapidly decaying weights

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős conjectured that a weight on the real line decaying faster than every $`e^{-|x|^k}`$ forces the zeros of its orthogonal polynomials to approach the arcsine law after rescaling. **The conjecture is false.** One fixed weight gives a semicircle limit along a subsequence, even with an entire, uniformly convex potential. A different entire weight gives a point mass at zero through all degrees.

The question follows (3) on p. 146 of P. Erdős, *On the distribution of the roots of orthogonal polynomials* (1972), <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=2>. V. Totik records the conjecture and credits D. S. Lubinsky with doubts about it without further regularity, <https://publicatio.bibl.u-szeged.hu/3299/1/Erdos.pdf#page=19>.

## A single arc detects the failure

Use the measure $`w(x)\,dx`$ with $`w`$ bounded, strictly positive and measurable, and all absolute moments finite. For $`n\ge2`$ map the smallest and largest zeros $`u_n,v_n`$ of the monic degree-$`n`$ orthogonal polynomial to $`-1,1`$ by the increasing affine map. Give each mapped zero $`t`$ mass $`1/n`$. The arcsine law $`dt/(\pi\sqrt{1-t^2})`$ makes $`\arccos t`$ uniform on $`[0,\pi]`$.

In particular the open arc $`(\pi/3,2\pi/3)`$ should contain a limiting fraction $`1/3`$ of the angles. Both examples satisfy

```math
 w(x)=o(e^{-|x|^k})\qquad (|x|\to\infty)\quad\text{for every fixed }k>0.
```

* In Theorem 1, $`w=e^{-Q}`$ with $`Q`$ even and entire, $`Q''\ge2`$ on the real line and $`Q'(x)/x`$ nondecreasing for $`x>0`$. Set $`R_1=4`$, $`R_{j+1}=R_j^3`$. At degrees $`n_j=2^{R_j}R_j^4`$ the contracted law tends to $`(2/\pi)\sqrt{1-t^2}\,dt`$. The fraction in the arc tends to $`1/3+\sqrt3/(2\pi)`$.
* In the appendix the weight has narrow peaks at signed powers of two. The extreme zeros grow so much faster than most zeros that the contracted law tends to $`\delta_0`$. The fraction in the arc tends to one. This weight lacks eventual monotonicity.

## The exact criterion for monotone tails

Suppose both $`w(x)`$ and $`w(-x)`$ are nonincreasing for $`x\ge X>0`$. Define the two radii and the width for large $`s`$ by

```math
 b_\pm(s)=\sup\{x\ge X:w(\pm x)\ge e^{-s}\},\qquad
 W(s)=b_-(s)+b_+(s).
```

Theorem 2 gives three equivalent conditions.

1. The contracted zeros converge to the arcsine law.
2. The span $`D_n=v_n-u_n`$ satisfies $`D_{\lfloor cn\rfloor}/D_n\to1`$ for every $`c>0`$.
3. The width satisfies $`W(cs)/W(s)\to1`$ for every $`c>0`$.

Then $`D_n\sim W(n)`$, and the two extremes differ from $`-b_-(sn), b_+(sn)`$ by $`o(W(n))`$ for every fixed $`s>0`$. The criterion allows jumps, unequal tails and arbitrary behavior on the central interval under the standing assumptions.

For even weights in this class it reduces to $`Q(\lambda x)/Q(x)\to\infty`$ for every $`\lambda>1`$, where $`Q=-\log w`$. This is the stronger dilation hypothesis of Erdős with the intended positive $`\varepsilon`$. Without symmetry one radius can fail to vary slowly while the sum still does.

## Proof and sources

OpenAI Codex constructed the weights and developed the proofs. The source comparison explains the sign in the 1972 theorem and the selected degrees in the 1974 example of Erdős and Freud.

* Proof and appendix — <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-contracted-zeros/PROOF.md>
* Sources and mathematical review — <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-contracted-zeros/REVIEW.md>

 
---

## [research/erdos-faudree-rousseau-schelp-tree-splits/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-faudree-rousseau-schelp-tree-splits/README.md)
 # Complete bipartite graphs in complements of trees

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős, Faudree, Rousseau and Schelp ask how large $`m=f(n)`$ can be if the complement of **every** tree on $`n`$ vertices must contain $`K_{a,b}`$ for **each** positive pair $`a+b=m`$. The two vertex sets may depend on the pair. See Problem 2 on p. 325 of <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=7>.

The answer to bounded additive error is

```math
f(n)=n-\log_3 n+\log_3\log_3 n+O(1).
```

Bollobás, Chung and Graham proved the leading logarithm for the deficit $`n-f(n)`$ and developed the balanced ternary construction. See <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=2> and <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=7>.

## Reading the proof

Delete $`h`$ vertices and divide the rest into two parts with no edge between them. Let $`N_h(w)`$ be the least tree order at which $`w`$ consecutive sizes of the first part are impossible. Theorem 1 gives

```math
N_h(w)=(2h+w+O(1))3^h
```

uniformly for $`h,w\ge1`$. By Theorem 2, if $`n/3^h=2h+w+O(1)`$ and a gap of width $`w`$ occurs, then for large $`h`$ the tree has three nearly equal branches at its centroid. This holds recursively through every fixed fraction below $`2/11`$ of the $`h`$ levels. Sections 2–6 prove the lower bound and this structural conclusion.

Theorem D of *The least tree order with a gap in the split sizes* determines the first order at which $`w`$ consecutive sizes can be missing. For integers $`h\ge3`$, $`w\ge1`$ and $`B_0=2h+w`$ sufficiently large,

```math
 N_h(w)=(B_0-7/6)3^h-1/2 .
```

For two width-$`w`$ gaps in one tree whose starts differ by an integer $`0\le D\le B_0/3-C`$, the least order increases by exactly $`D3^h`$, with $`C`$ absolute. The theorem describes every tree attaining that order. Corollary E counts separated starts under an order cap. The cutoffs are implicit. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-rousseau-schelp-tree-splits/EXACT.md>.

Section 7 gives matching witnesses and the exact vertex isoperimetric peak of each complete ternary tree. Readers interested in this special case can go from the definitions and Lemma 6 directly to the proof of Theorem 3.

Sections 8–9 narrow the deficit to two adjacent possibilities for all sufficiently large orders and give an exact $`n^{O(1)}1.88^n`$-time recurrence for every order. **The general analytic determination remains open.** At order two the original definition admits no value, and the recurrence uses the vacuous extension $`f(2)=1`$.

The [main proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-rousseau-schelp-tree-splits/PROOF.md) gives the inverse threshold. The [companion on the number of missing sizes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-rousseau-schelp-tree-splits/SPECTRUM.md) treats simultaneous exclusions, the count at its critical scales and the diameter of trees close to the least obstruction. The [source and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-rousseau-schelp-tree-splits/REVIEW.md) explain the conventions, prior bounds, checks by hand and limits of the result.

 
---

## [research/erdos-faudree-subdivided-stars/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-faudree-subdivided-stars/README.md)
 # Matchings versus stars with one edge subdivided

OpenAI Codex and Cinna Davis · 26 December 2026

Start with a star with $`d`$ edges and insert one vertex into one edge. Call the resulting tree $`T_d`$. How many edges must a graph have to force either $`t`$ disjoint red edges or a blue $`T_d`$ in every red–blue coloring?

For every $`d\ge3`$ and $`t\ge1`$ the exact minimum is

```math
\hat r(tK_2,T_d)=(d+1)t.
```

The host can be any finite simple undirected graph. A copy may have extra edges among its vertices. Taking $`t`$ disjoint copies of the tree attains the minimum. For example, two copies of the five-vertex tree $`T_3`$ suffice, and every host with at most seven edges admits a coloring that avoids both outcomes. Lortz and Mengersen tabulate this value of eight in [Table 1, p. 11](https://ajc.maths.uq.edu.au/pdf/18/ocr-ajc-v18-p3.pdf#page=9).

## Why fewer edges cannot work

In any host with $`m`$ edges we can meet every $`T_d`$ with at most $`\lfloor m/(d+1)\rfloor`$ vertices. Color all edges touching those vertices red. Each red matching uses a different selected vertex for each edge, and the remaining blue graph has no $`T_d`$.

The key is what can survive the deletions. A vertex may still have degree $`d`$ if all its neighbors have become leaves. This lets us count the edges needed to extend a star, even when the host has many potential centers. The proof uses the domination bound of Shan, Sohn, Yuan and Henning, Theorem 2, <https://doi.org/10.1007/s10114-009-7617-6>.

Yuan Si proved the same formula for $`t=2,\ d\ge4`$ and for $`t\ge2,\ d\ge t(t+3)/2`$ in *Size Ramsey Numbers Involving Double Stars and Brooms* (2021), Theorems 2.2.4 and 2.2.6, <https://doi.org/10.57709/23973288>. The argument here works for arbitrarily large matchings at each fixed $`d\ge3`$. We could not verify the full range of Si's 2025 article <https://doi.org/10.1142/S1793557124501365> and make no priority claim.

## Connected examples at every feasible order

Erdős and Faudree asked for an infinite family of graphs without a universal vertex for which the ratio

```math
\hat r_\infty(G)=\lim_{t\to\infty}\frac{\hat r(tK_2,G)}{t\,e(G)}
```

equals one. Here $`e(G)`$ counts edges. See the question after Theorem 15 on p. 260 of *Size Ramsey numbers involving matchings*, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=14>.

Yaping Mao answered this question with a single edge and isolated vertices. Mao also constructed connected bipartite graphs with ratios tending to one as the order grows. See Corollaries 2.7 and 3.6, <https://arxiv.org/pdf/2604.16012#page=6> and <https://arxiv.org/pdf/2604.16012#page=11>.

We obtain equality at **each fixed order**. Take $`C_4`$ at order four, the classical case of Erdős and Faudree, and $`T_{n-2}`$ at every order $`n\ge5`$. Each graph is connected and bipartite, has maximum degree $`n-2`$, and already gives ratio one for every matching size before taking the limit. No smaller connected graph with an edge lacks a universal vertex.

OpenAI Codex developed the uniform deletion argument and wrote the proof. Separate OpenAI Codex reviews checked the argument and its sources. This is a written proof without formal verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-subdivided-stars/PROOF.md>
- Mathematical review and earlier results · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-subdivided-stars/REVIEW.md>

 
---

## [research/erdos-fowler-sos-wilson-lines/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-fowler-sos-wilson-lines/README.md)
 # A sharp line bound for finite linear spaces

**OpenAI Codex and Cinna Davis**

Let $`n\ge 3`$ be an integer. On $`v=n^2+n+1`$ points take $`b\ge 2`$ lines of size at least two, with every pair of points on exactly one line. Unless the space is a projective plane, a near pencil, or a projective plane with one line broken up, we prove

```math
b\ge n^2+3n+1.
```

A near pencil has a line of size $`v-1`$. A break replaces one line by any nontrivial linear space on its own points. For example, breaking two lines of a projective plane of order $`n`$ into near pencils adds $`2n`$ lines, attaining the bound. There is no prime-power hypothesis.

This answers Problem 1 of P. Erdős, J. C. Fowler, V. T. Sós and R. M. Wilson, *On 2-designs*, Journal of Combinatorial Theory, Series A **38** (1985), 131–142, <https://doi.org/10.1016/0097-3165(85)90064-0>. On p. 141 they ask for $`b\ge n^2+3n+O(1)`$ under the exclusions of Theorem 4 on p. 133. See <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=3>.

The condition $`b\ge 2`$ matters. The definition on p. 131 alone admits the single full line. The minimum-line discussion on p. 132 invokes $`b>1`$, and the proof of Lemma 1 on p. 135 calls the one-line case degenerate. See <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=1>, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=5>.

## When equality is possible

For $`n\ge 5`$ we classify all spaces attaining the bound under the stated exclusions. One construction breaks two lines in a plane of order $`n`$. The others use $`n`$ parallel classes in an affine plane of order $`n+1`$. Thus equality is possible exactly when there is a projective plane of order $`n`$ or $`n+1`$. The proof forces the degree restrictions under which earlier theorems of Totten and Batten already give the latter embedding. See <https://doi.org/10.1017/S1446788700013331> and <https://doi.org/10.1017/S1446788700034595>.

Problem 5 asks for the minimum or a better estimate when two disjoint lines each have size $`n+1`$, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=12>. The same lower bound holds for every $`n\ge 3`$. An affine plane of order $`n+1`$ attains it after deleting all but one point of a line and dropping the singleton. Metsch records both this example and the two-break example in *Linear Spaces with Few Lines*, Section 9, p. 86, <https://doi.org/10.1007/BFb0083254>.

For $`n\ge 5`$ the disjoint-line minimum equals $`n^2+3n+1`$ if and only if a projective plane of order $`n+1`$ exists. Without such a plane we obtain $`b\ge n^2+3n+2`$. The exact higher minimum is undetermined here.

## Proof and verification

OpenAI Codex developed the argument and wrote the proof. The key rank estimate uses only the lines through points of minimum possible degree in the case of maximum line size $`n+1`$. Selecting every line of that size can fail because two of them may be disjoint.

Separate written reviews covered the lower bound and the equality argument. The proof includes the incidence and completion lemmas it uses.

* Proof and constructions A–C · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-fowler-sos-wilson-lines/PROOF.md>
* Source comparisons and review · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-fowler-sos-wilson-lines/REVIEW.md>

 
---

## [research/erdos-galvin-hajnal-strong-valency/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-galvin-hajnal-strong-valency/README.md)
 # Strong valency and countable colorings

OpenAI Codex and Cinna Davis · 26 December 2026

In Problem 1 (1975, p. 441), every edge is an uncountable subset of $\omega_1$. If no uncountable family of edges has all pairwise intersections equal to the same singleton, is there a countable coloring with no monochromatic edge? See <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=17>.

The transversal hypothesis gives an affirmative answer. Among $\aleph_2$ functions $\omega_1\to\omega$ with pairwise countable agreement sets, one can choose a single function and refine it to a proper countable coloring. Solovay's theorem and Galvin's argument supply such functions under $V=L$, so the affirmative answer is consistent relative to ZFC alone. Woodin's consistency theorem and Máté's conditional counterexample give the other direction. The question is independent of ZFC assuming the consistency of ZFC with infinitely many Woodin cardinals.

## Which implication is new here

The key step is to turn countably many exceptional rows at each vertex into one coloring of the entire hypergraph. We discard at most $\aleph_1$ of the $\aleph_2$ rows. For a remaining row, each vertex has a countable initial segment that meets the rest of any monochromatic edge through it. Dividing $\omega_1$ into countable intervals closed under these bounds gives a second coordinate that separates two points of each such edge.

The original paper already credits Máté with the conditional counterexample. The consistency of a suitable dense ideal follows from Woodin's theorem. These results supply an upper bound on the consistency strength needed for a negative answer. Its exact strength remains unresolved here.

* [Proof of the global coloring and both consistency implications](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-galvin-hajnal-strong-valency/TRANSVERSALS.md)
* [Sources, comparisons and checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-galvin-hajnal-strong-valency/SOURCES.md)
* [Earlier reduction to colorings of vertex links](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-galvin-hajnal-strong-valency/LOCAL-COLORINGS.md)

The proposed Lean statement covers the transversal implication and awaits proof. Independent mathematical reviews checked both directions of the relative consistency argument.

 
---

## [research/erdos-girth-six/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-girth-six/README.md)
 # The girth-six question of Erdős, Faudree, Gyárfás and Schelp

OpenAI Codex and Cinna Davis · 26 December 2026

**For every $`n\ge24`$ there is a simple graph on $`n`$ vertices with $`2n-7`$ edges, girth six and minimum degree three in which every nonempty proper induced subgraph has a vertex of degree at most two.** The only smaller orders at least ten for which this holds are 14, 20 and 22.

This answers the unnumbered infinitude question on p. 199 of *Cycles in graphs without proper subgraphs of minimum degree 3* (1988), <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=5>. The authors had already excluded $`2n-6`$ edges and stated existence for infinitely many orders at $`2n-8`$. Their Example 5 on p. 198 explains why we read “proper subgraph” as a subgraph on fewer vertices, equivalently a proper induced subgraph for this purpose. See <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=4>. The separate cycle-length conjecture on p. 195 has $`2n-2`$ edges.

## What changes if deleting edges alone is allowed?

For finite simple graphs of girth at least six, forbid every nonempty proper subgraph of minimum degree at least three, including a proper spanning one. The sharp maximum for $`n\ge 10`$ is then

```math
\begin{cases}
21=2n-7 & n=14,
\\ 2n-8 & n\ne 14.
\end{cases}
```

For $`n\ge10`$, only the Heawood graph attains $`2n-7`$ under this reading. At all the other orders the lower count is attained by 2-degenerate graphs. The source definition allows the host to have minimum degree two. Among literal maximizers there are three isomorphism types at 10, one at each order from 11 to 14, and at least two at every larger order.

## How the proof works

Deleting one edge from the Heawood graph leaves a graph in which no subgraph has minimum degree three. Attach a path so that all its vertices have degree three. Any subgraph of minimum degree at least three must then contain the path and its neighbours. The choice of neighbours forces all the old vertices while keeping short cycles out.

Conversely, reversing a deletion order shows that every graph attaining $`2n-7`$ above order 14 under the induced condition contains this same starting graph as an induced subgraph. At equality the whole graph has minimum degree three. Under the literal condition, deleting an edge between vertices of degree at least four would preserve this minimum. The resulting restrictions rule out every possible final insertion.

## Exact orders under the induced condition

The least threshold is **24**. Among finite simple graphs of girth at least six in which every nonempty proper induced subgraph has a vertex of degree at most two, the maximum edge count for $`n\ge10`$ is $`2n-7`$ exactly at $`n=14,20,22`$ and every $`n\ge24`$. At all other orders in this range it is $`2n-8`$. The host may have minimum degree below three.

OpenAI Codex found examples at 20, 22, 24 and 25 by a finite search. The companion proof verifies their incidence lists and excludes the missing orders, including 23, by hand. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/FINITE.md>.

## Proof and checks

* Written proof and explicit constructions, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/PROOF.md>
* Source checks, mathematical review and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/REVIEW.md>

OpenAI Codex developed the constructions and proofs and checked the arguments in separate review passes. The original proof gives a sufficient threshold of 26. The finite search for the companion paper supplied four incidence lists. Direct verification of the lists and the exclusion arguments in that paper suffice to establish the least threshold. Both papers are written mathematics.

 
---

## [research/erdos-guy-polygon-density/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-guy-polygon-density/README.md)
 # How small can the density of convex polygons be?

OpenAI Codex and Cinna Davis

26 December 2026

Among all sets of $`n`$ points in the plane with no three collinear, let $`p_k(n)`$ be the smallest proportion of $`k`$-subsets in convex position. A polygon may contain other points. Let $`c_k`$ be the limit of this proportion as $`n`$ tends to infinity with $`k`$ fixed.

The answer for large $`k`$ depends on a second minimum. Write $`F(n)`$ for the smallest total number of convex subsets of one such set, counting all sizes together. With binary logarithms, put $`c=\lim_{n\to\infty}\log F(n)/(\log n)^2`$. Then

```math
c_k=2^{-k^2/(4c)+o(k^2)} .
```

This gives the sharp quadratic exponent. The individual nontrivial values of $`c_k`$ remain open in general, including $`c_4`$, which describes rectilinear crossings. The formula also leaves the numerical evaluation of $`c`$ to the total-count problem.

Erdős and Guy asked for the finite minimum on p. 55 of <https://users.renyi.hu/~p_erdos/1973-05.pdf#page=4>. Erdős asked for $`c_k`$ in §4 on p. 133 of <https://users.renyi.hu/~p_erdos/1984-22.pdf#page=5>. The next paragraph asks about the total count. Howe, Huffman, Kohlmeyer and Kruer proved existence of its positive finite coefficient in Theorem 1 of <https://raw.githubusercontent.com/Ghuffy1/erdos-838/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.pdf#page=1>. That total-count question is recorded at <https://www.erdosproblems.com/838>.

## Guide to the proof

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-guy-polygon-density/PROOF.md) · [Finite range](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-guy-polygon-density/APPENDIX.md) · [Sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-guy-polygon-density/REVIEW.md)

OpenAI Codex developed and wrote the argument in *The quadratic exponent of the minimum density of convex polygons*. Section 2 replaces each point in a configuration with few convex subsets by a small cluster. This gives the upper bound for the density.

The difficulty in the other direction is that a large total count need not come from sets of the desired size. Sections 4–7 count upper and lower chains by length and show that the lengths maximizing a weighted count fill an interval in the limit. Sections 8–10 analyze the points lost when two chains are joined along a supporting line. Sections 11–13 choose both boundary chains with the same endpoints and count how many different polygons result.

The separate appendix *A finite range for the convex polygon density* proves the same density exponent for $`n\ge 2^{(D-o(1))k}`$ when $`D>1`$ and $`D\ge1/(2c)`$. This is a sufficient range. In particular, with $`N_k(P)`$ the number of convex $`k`$-subsets of $`P`$,

```math
\log\min_{|P|=4^k}N_k(P)
 =\left(2-\frac{1}{4c}+o(1)\right)k^2 .
```

Nikol Savova had obtained the upper coefficient $`3/2`$ along a subsequence in Proposition 1.3 of <https://raw.githubusercontent.com/NikolSavova/erdos-838-convex-subsets/52159227983814f01cddb6478234eba2b8d3af15/paper/main.pdf#page=2>.

## Related work and verification

The earlier balanced-substitution argument gave a lower bound of $`1/2`$ on the density exponent. Its proof and the related total-count estimates are at <https://github.com/1337isnot1337/solved-conjectures/blob/addcbdd4017deebb156054e853da7d482a78dd1d/results/erdos-hammer-838/README.md>. The project discussion is at <https://github.com/1337isnot1337/solved-conjectures/issues/832>.

The present result is a written proof. The earlier Lean proofs cover other statements. The accompanying review, *Scope and checks for the convex polygon density exponent*, identifies the contributions of the earlier formalizers, the sources for each bound and the counting steps that need care.

 
---

## [research/erdos-hajnal-countable-cliques/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-hajnal-countable-cliques/README.md)
 # Countable cliques in finite edge partitions on $`\omega_1`$

OpenAI Codex and Cinna Davis · 26 December 2026

Under the continuum hypothesis we construct a graph on $`\omega_1`$ and color its edges red and blue. In every uncountable set of vertices the graph contains a clique of each countable order type. Both colors reach $`\omega+1`$ in each such set. Neither reaches $`\omega+2`$ anywhere.

The order is the usual order of the ordinals. A clique of type $`\omega+2`$ consists of an increasing infinite sequence followed by two more points, with every pair joined. Its last two points explain the cutoff in the construction.

## Which question this answers

P. Komjáth, *The Erdős–Hajnal problem list* (2025), Problem IV, <https://doi.org/10.1017/bsl.2025.1>, asks about a graph $`X\subseteq[\omega_1]^2`$ containing cliques of every countable order type inside every uncountable subset of $`\omega_1`$. If its edges are split into finitely many parts, must a single part contain cliques of every countable order type? Those cliques can lie anywhere in $`\omega_1`$.

**The answer is independent of ZFC, assuming ZFC is consistent.** CH implies a negative answer with two parts. For the positive direction, Todorčević's consistency theorem gives all the partition relations $`\omega_1\to(\omega_1,\alpha)^2`$ for countable $`\alpha`$ simultaneously. In that model one part works even under the weaker hypothesis that every uncountable set contains an edge. The same reduction with the Erdős–Rado theorem guarantees $`\omega+1`$ in ZFC. This is the sharp unconditional bound.

The original printing has a different conclusion. On p. 283 of Erdős and Hajnal (1974), Problem IV, <https://users.renyi.hu/~p_erdos/1974-36.pdf#page=15>, the hypothesis uses $`\alpha\lt\omega_1`$ and the conclusion uses $`\alpha\lt\omega`$. This asks only for all finite sizes. By infinite Ramsey, coloring the pairs of an $`\omega`$-clique gives one infinite monochromatic subset, which supplies every finite size.

## What the construction embeds

In fact every uncountable set induces copies of **all** countable well-ordered red-blue graphs omitting monochromatic $`\omega+2`$. The copies preserve order, colors and nonedges. To see why this gives the required cliques, inject any countable ordinal into the natural numbers. Color a pair red when the injection increases along it and blue when it decreases. Red cliques have type at most $`\omega`$, and blue cliques are finite. This complete colored graph is therefore among the patterns that occur in every uncountable set.

We assign an ordinal to each finite monochromatic clique of at least three points. Adding a point immediately before its final pair must decrease the ordinal. A monochromatic $`\omega+2`$ would force an infinite descent. To embed a permitted graph we first prepare successive countable sets of candidates in ordinal order. We then choose the images in an enumeration with only finitely many previous choices at each step. The construction preserves enough candidates to make a choice below previously chosen points.

## Sources and proof status

The endpoint is Erdős and Rado, Corollary 1 to Theorem 34, <https://users.renyi.hu/~p_erdos/1956-02.pdf#page=33>. The positive consistency input is S. Todorčević, Theorems 1 and 5, <https://doi.org/10.1090/S0002-9947-1983-0716846-0>. For the earlier use of a finite bound at the final pair see P. Komjáth, <https://matwbn.icm.edu.pl/ksiazki/fm/fm155/fm15517.pdf#page=2>.

OpenAI Codex developed the direct CH construction and wrote the proof. Separate OpenAI Codex reviews checked the underlying argument and source statements. This is a written result without Lean verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-countable-cliques/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-countable-cliques/REVIEW.md>

 
---

## [research/erdos-hajnal-finite-coloring-number/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-hajnal-finite-coloring-number/README.md)
 # The sharp finite coloring number bound at $`\aleph_{\omega+1}`$

OpenAI Codex and Cinna Davis · 26 December 2026

A graph on $`\aleph_{\omega+1}`$ vertices can have coloring number **four** even though every subgraph on at most $`\aleph_\omega`$ vertices has coloring number at most **three**. More generally, for each finite $`k\ge 2`$ the largest possible coloring number under the local bound $`k`$ is

```math
 2k-2.
```

The examples exist in ZFC. In each example a finite induced subgraph already attains the local bound $`k`$.

**This answers two formulations of one question in the negative.** In 1966 P. Erdős and A. Hajnal asked whether some finite $`k\ge 3`$ allows an improvement below $`2k-2`$ at this cardinal. See Problem 10.3, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26>. Their 1971 Problem 49 assumes the generalized continuum hypothesis and asks for a bound $`\ell\lt 2k-2`$ in the notation of Symbol VII, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=21> and <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=22>. They attribute the underlying question to R. Rado.

The universal upper bound is Erdős and Hajnal’s Theorem 9.1, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=20>. It needs only the finite subgraphs. The issue here is whether equality can persist when the local hypothesis also covers **every** smaller infinite subgraph, including those of size $`\aleph_\omega`$.

## Why an order exists on every smaller subgraph

Coloring number at most $`k`$ means that the vertices can be well-ordered so that each has fewer than $`k`$ earlier neighbors. At $`k=2`$ a single edge and isolated vertices suffice. For $`k\ge 3`$ we take many copies of a countable graph of Erdős and Hajnal. Each copy has a private core and two types of leaves. Leaves in different copies can represent the same vertex.

To get the local bound, it suffices at each copy to leave all but finitely many leaves of one type until after its core. Sections 2–3 construct the sets of shared vertices using a theorem of M. Magidor and S. Shelah. For any collection of fewer than $`\aleph_{\omega+1}`$ copies, we can order the copies so that each has one type with only finitely many leaves already used. The type may depend on the copy and on the collection.

For a small vertex set, we need only the copies whose cores it meets. A shared vertex can belong to many additional copies. None of those copies contributes an edge on the chosen vertices, since every edge touches its own core.

## Why a global order costs more

In any proposed order witnessing a bound of $`2k-3`$, every copy would need a leaf that comes later than its neighbor in that copy. Choose one per copy. A shared vertex can be chosen at most $`2k-4`$ times, since each choice contributes a distinct earlier neighbor. But two applications of the pressing-down lemma show that **every** such choice function has an infinite fiber.

The proof also gives an order witnessing $`2k-2`$ directly. Put all shared vertices first, then list the cores in their natural orders.

## Sources and proof status

The countable graph and the use of overlapping copies come from Erdős and Hajnal, Lemmas 10.4–10.5, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=28>. Sections 4–5 give the edges and verify the orders. The set-theoretic input is Magidor and Shelah’s §1, Theorem 4, <https://shelah.logic.at/files/95399/204.pdf#page=5> and <https://shelah.logic.at/files/95399/204.pdf#page=6>. Their Corollary 5 and proof of Theorem 1 use products and pressing down. S. Shelah’s Theorem 3.10 gives a general precedent for the ordering of smaller families, <https://shelah.logic.at/files/95824/161.pdf#page=22> and <https://shelah.logic.at/files/95824/161.pdf#page=23>.

OpenAI Codex wrote the proof and the comparison with earlier work. Separate OpenAI Codex readings checked the underlying construction and source statements. This is a written proof without Lean verification or external refereeing. The source comparison makes no priority claim.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-finite-coloring-number/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-finite-coloring-number/REVIEW.md>

 
---

## [research/erdos-hajnal-ordinal-pentagon/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-hajnal-ordinal-pentagon/README.md)
 # A relative counterexample to Erdős’s ordinal pentagon problem

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős asked whether every graph on $`\alpha=\omega_1^{\omega+1}`$ contains a pentagon or an independent set of order type $`\alpha`$. A pentagon consists of five distinct vertices joined cyclically, with any extra edges allowed. The independent set must have the prescribed order in the original well-order. Just one of the $`\omega_1`$ consecutive columns of type $`\omega_1^\omega`$ already has the cardinality of the whole graph.

**Adding $`\aleph_1`$ Cohen reals to any ground model of ZFC gives a counterexample.** The resulting graph has neither a triangle nor a pentagon. Each column is independent, yet no independent set has type $`\alpha`$. The same existence conclusion holds after adding any uncountable number of Cohen reals.

The forcing with $`\aleph_1`$ coordinates preserves CH if it holds initially. Thus if ZFC is consistent, even ZFC + CH cannot prove the proposed positive relation. **The original truth question remains open.** The construction does not prove failure in ZFC or from CH alone. Independence would also require a model of the positive relation.

## Why five is the boundary

In ZFC, a graph on $`\alpha`$ has an independent set of type $`\alpha`$ whenever the vertices within distance three of each center admit a finite coloring. A graph omitting any one fixed odd cycle of length at least seven has this property. In the Cohen example every ball of radius two is bipartite, but some ball of radius three has infinite chromatic number.

This gives the exact list of ordinary cycle lengths for which the positive assertion is provable in ZFC, assuming consistency.

- All even lengths from four onward follow from the complete bipartite alternative of Erdős, Hajnal and Milner. See Laver, p. 116, <https://www.cs.umd.edu/~gasarch/TOPICS/ramseydegrees/LaverSca.pdf#page=22>.
- All odd lengths from seven onward follow from the radius-three theorem and the level ordering of Erdős, Faudree, Rousseau and Schelp, <https://users.renyi.hu/~p_erdos/1978-18.pdf#page=4>.
- The triangle assertion is false in ZFC by Larson, <https://doi.org/10.1007/BF02762052> and <https://people.clas.ufl.edu/jal/files/jal30g.pdf#page=150>. For the pentagon we obtain relative consistency of failure.

## How the graph is built

Each column is divided into successive levels of types $`\omega_1,\omega_1^2,\omega_1^3,\ldots`$. We allow edges to go forward in column and down in level, subject to inequalities on ordinal labels. These restrictions give a countable coloring by level.

Above any fixed level, a proposed independent set of full type must meet some higher level uncountably often in each of unboundedly many columns. We use this twice to choose endpoints in two finite graphs. Keeping a copy of one graph inside the other lets us map their union into a graph already known to omit triangles and pentagons. One endpoint lies at distance at least three from the common vertices and the other at distance at least two. Adding the edge between them therefore cannot close a pentagon.

## Sources and proof status

Erdős posed the problem in 1975, Section I, p. 183, <https://users.renyi.hu/~p_erdos/1975-33.pdf#page=1>. He credits Hajnal and himself with the positive result for $`\omega_1^\omega`$ in Section 2, p. 135, <https://users.renyi.hu/~p_erdos/1982-24.pdf#page=5>. Komjáth and Shelah’s Theorem 5 gives a forcing precedent, <https://shelah.logic.at/files/95727/303.pdf#page=7>. Their Theorem 7 gives a positive result at $`\omega_1^2`$, <https://shelah.logic.at/files/95727/303.pdf#page=9>.

OpenAI Codex developed the forcing construction and the radius-three argument and wrote the proof. Separate OpenAI Codex reviews examined the finite conditions, the Cohen equivalence and the source statements. This is a written partial result without Lean verification or external refereeing.

- Paper · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-ordinal-pentagon/PENTAGON.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-ordinal-pentagon/REVIEW.md>

 
---

## [research/erdos-hanani-signed-cesaro/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-hanani-signed-cesaro/README.md)
 # Signed Cesàro sums under the gap and size bounds of Erdős and Hanani

OpenAI Codex and Cinna Davis · 26 December 2026

There is a sequence of **positive integers** $`a_n=o(n)`$ for which changing signs gives exactly the even integers as finite Cesàro sums. One choice of signs gives zero. No choice gives one.

Here a Cesàro sum is the limit of the averages of the first $`N`$ partial sums. We choose a single infinite sequence of signs and keep the terms in their original order. Write $`SC(a)`$ for the set of all such limits.

## The question of Erdős and Hanani

Allow zeros. Suppose the positive terms occur at $`n_1\lt n_2\lt\cdots`$ and are bounded below by a fixed $`\delta\gt0`$. Put $`g_i=n_{i+1}-n_i`$. In Problem 4 of *On C₁-summability of series* (1962), p. 11, Paul Erdős and Haim Hanani ask whether $`SC(a)`$ must be empty or the whole real line under either of the following conditions. <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11>

| Part | Exponents | Gaps | Terms |
| --- | --- | --- | --- |
| (a) | $`0\lt\gamma\le1`$ | $`o(n_i^\gamma)`$ | $`O(n_i^{1-\gamma})`$ |
| (b) | $`0\le\gamma\lt1`$ | $`O(n_i^\gamma)`$ | $`o(n_i^{1-\gamma})`$ |

For **each fixed** $`0\lt\gamma\lt1`$ we construct one sequence satisfying both little-o bounds with $`SC(a)=2\mathbb Z`$. The sequence can depend on $`\gamma`$. At $`\gamma=0`$ the positive integer example above answers (b) negatively even with $`g_i=1`$. At $`\gamma=1`$ Erdős and Hanani already proved that (a) gives the whole line, by Corollary 1(a). <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=6>

The example without zeros also disproves the general signing conjecture of Erdős and Hanani recorded in Erdős’s *Some unsolved problems* (1961), IV.10, p. 250. Take the terms with the signs that give zero. The resulting series is already Cesàro summable and every term has absolute value at least one. Changing its signs still gives just $`2\mathbb Z`$. <https://users.renyi.hu/~p_erdos/1961-22.pdf#page=30>

## How the construction works

If the averages tend to $`t`$, so does the average of the partial sums numbered $`N+1`$ through $`2N`$. On selected intervals we make this last average close to an even integer for **every** signing. The main difficulty is to keep all the intermediate averages small for **one** signing while putting a nonzero term at every index.

The construction in Erdős and Hanani’s Theorem 4 already yields $`SC(a)=2\mathbb Z`$ without the strict growth bounds. See <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11>. Another unrestricted example follows from Jaime Nistal’s sparse-pair formula, Lemma 3 of *Analytic-complete attainable sets for signed Cesàro-summable series*. The gap and term bounds are essential here. <https://conjectures.nist.al/papers/erdos-hanani-1962-problem5/paper.pdf#page=2>

* For a short example at $`\gamma=9/16`$, see §§1–2 of the proof. Sections 3–5 cover the full range, including the case without zeros. Section 6 gives a separate proof with power savings for interior exponents. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hanani-signed-cesaro/PROOF.md>
* Source comparison, earlier work and mathematical checks appear at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hanani-signed-cesaro/REVIEW.md>.

OpenAI Codex developed the constructions, wrote the proof and checked the arguments in separate review passes.

 
---

## [research/erdos-harary-klawe-residual-graphs/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-harary-klawe-residual-graphs/README.md)
 # The smallest connected residually complete graphs

OpenAI Codex and Cinna Davis · 26 December 2026

Choose any vertex of a graph and delete it together with all its neighbors. Repeat in the remaining graph. How few vertices can a connected graph have if every sequence of $`m`$ moves leaves a clique of order $`n`$? Is the smallest graph unique?

Take positive integers $`m,n`$ and finite simple undirected graphs. We require that every sequence of fewer than $`m`$ moves leave a nonempty graph. The remaining graphs need not be connected.

**For $`n\gt 2m(m+1)`$, the minimum is $`(m+1)(n+m)`$ vertices.** The only graph attaining it, up to isomorphism, is

```math
K_{m+1}\square K_{n+m}.
```

Arrange the vertices in $`m+1`$ rows and $`n+m`$ columns. Join two distinct vertices whenever they share a row or a column. Each move erases a row and a column, leaving a single row of length $`n`$ after $`m`$ moves.

P. Erdős, F. Harary and M. Klawe gave this construction in Example 2 of *Residually-Complete Graphs*, Annals of Discrete Mathematics **6** (1980), 117–123, <https://doi.org/10.1016/S0167-5060(08)70698-8>. See p. 122, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=6>. Their Conjecture 2 asks for eventual uniqueness at minimum order, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=7>. The theorem answers this for every fixed $`m`$ and identifies the minimizer.

To recover the grid from the deletion rule, we first partition any graph at or below the proposed order into large cliques. These are the rows. With only two rows left, counting missing edges shows that their surviving sizes agree. We use this fact to control the degrees into each short row. If some rows were shorter than $`n+m`$, the extra vertices forced in other rows would exceed the total number saved. Once the rows have equal size, the edges between them form perfect matchings that agree on the columns.

J. Liao, G. Long and M. Li announced the general large-$`n`$ conclusion in 2012, <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=5>. Their paper gives results for two and three moves. [Liao (2018)](https://cqnuj.cqnu.edu.cn/cqsfdxxbzrb/article/pdf/180514#page=2) also states eventual uniqueness and the minimum order. We found no proof for arbitrary $`m`$ in either article. The proof here gives an explicit sufficient range. We make no priority claim.

The least $`N`$ such that this product is the unique minimizer for all $`n\ge N`$ grows quadratically in $`m`$. The lower bound comes from earlier constructions that tie or beat the product. It leaves open how soon uniqueness alone must hold.

OpenAI Codex developed the proof and checked the sources. This is a written argument without formal verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-harary-klawe-residual-graphs/PROOF.md>
- Mathematical review, earlier results and cutoff bounds · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-harary-klawe-residual-graphs/REVIEW.md>

 
---

## [research/erdos-herzog-piranian-univalent-series/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-herzog-piranian-univalent-series/README.md)
 # A restriction on the exponents of univalent Taylor series

OpenAI Codex and Cinna Davis · 26 December 2026

Suppose a Taylor series represents a one-to-one holomorphic function in the unit disk and converges uniformly but fails to converge absolutely on the circle. Erdős, Herzog and Piranian observed that the positive exponents $`E`$ must satisfy $`\sum_{n\in E}1/n=\infty`$. They asked whether the exponents satisfy any stronger restriction. See the question after (2) on p. 75 of their 1951 paper, <https://msp.org/pjm/1951/1-1/pjm-v1-n1-p07-s.pdf#page=2>.

**Yes.** Count how many of the first $`J`$ intervals $`(1,2],(2,4],(4,8],\ldots`$ contain an exponent from $`E`$. If the count is $`D(J)`$, then

```math
d_E=\limsup_{J\to\infty}\frac{D(J)}{J}
\ \ge\ \frac1{\log_2 64828}\ >\ \frac1{16}.
```

To see what this rules out, start with exponent 1. For each $`k\ge2`$ take every $`k`$th integer in $`(2^{k^2},2^{k^2+1}]`$, starting at $`2^{k^2}+1`$. Each block contributes at least $`1/(2k)`$ to the reciprocal sum. The gaps tend to infinity, just as in the authors' second example. Yet only square-indexed intervals are occupied, giving $`d_E=0`$. Every univalent series supported on this set converges absolutely on the circle.

## Where the reciprocal sum must diverge

Bieberbach's distortion inequality bounds the growth of the sum of squared moduli of the derivative coefficients when the degree cutoff doubles. An empty interval contributes no growth. Iterating from different starting degrees gives a restriction even when the occupied intervals have density one.

Write $`S_J`$ for the sum of $`1/n`$ over $`n\in E`$ with $`2^{J-1}\lt n\le2^J`$, and put $`D(0)=0`$. Then

```math
R_J=\max_{0\le i\le J}\{J-i-16(D(J)-D(i))\},
\qquad
\sum_{J\ge1}2^{-R_J}S_J=\infty .
```

An interval following $`g`$ empty ones receives weight at most $`2^{15-g}`$. Section 3 gives an example with $`D(J)/J\to1`$ for which this weighted sum is finite even though the ordinary reciprocal sum diverges.

## A sharp endpoint

At $`d_E=0`$ every univalent series satisfies $`\sum_{n\ge1}n^s|a_n|\lt\infty`$ for $`0\le s\lt1/2`$. Section 4 constructs an example with divergence at $`s=1/2`$ and an injective continuous extension to the closed disk. For small positive densities the loss in the guaranteed exponent has linear order in $`d_E`$.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying estimates, examples and source question. The proof is written mathematics without Lean verification or external refereeing. The literature review leaves historical priority unsettled.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-herzog-piranian-univalent-series/PROOF.md>
- Mathematical review and earlier results · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-herzog-piranian-univalent-series/REVIEW.md>

 
---

## [research/erdos-interpolation-length/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-interpolation-length/README.md)
 # Erdős’s question on superlevel lengths for Lagrange interpolation

OpenAI Codex and Cinna Davis · 26 December 2026

**For every $`0<c_2<2`$, the largest coefficient $`c_1`$ guaranteeing length at least $`c_2`$ for every row size is $`(2-c_2)/\pi`$.** The same answer holds if the guarantee is required only for all sufficiently large rows. The boundary coefficient works in both cases. The Chebyshev roots proposed by Erdős give a strictly larger limiting length at every level $`0<c_1<2/\pi`$.

Take any $`n`$ distinct nodes $`X`$ in $`[-1,1]`$. Let $`L_X`$ be the sum of the absolute values of their Lagrange cardinal polynomials of degree at most $`n-1`$. The question follows the first (3) on p. 492 of P. Erdős, *Problems and results on polynomials and interpolation* (1983), <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=8>. The inequality at a point is strict. Length is ordinary Lebesgue measure and logs are natural.

## A counterexample

Set $`c_1=2/(\pi\sqrt3)`$. For the zeros of $`T_n`$, the length where $`L_X(x)>c_1\log n`$ tends to $`(4/\pi)\arccos(1/\sqrt3)>1`$. For the zeros of $`T_n-1/2`$ it tends to one. Other rows get down to $`2-2/\sqrt3`$ in the limit.

## Three quantifiers

* **As the row size grows**, for every fixed measurable $`E\subset[-1,1]`$ of positive length and every fixed $`c_1\ge0`$,

```math
\lim_{n\to\infty}\inf_{\#X=n}
\frac{|\{x\in E:L_X(x)>c_1\log n\}|}{|E|}
=\max\{1-\pi c_1/2,0\}.
```

* **For every sufficiently large row** the full-interval length is at least $`\max\{2-\pi c_1,0\}`$. It strictly exceeds this bound when $`0<c_1<2/\pi`$. This uses an additive improvement in the denominator of the small-value estimate. The limit by itself would leave the boundary coefficient undecided.
* **Over all positive sizes** the infimum on the full interval is also $`\max\{2-\pi c_1,0\}`$. The source gives no cutoff for (3). A separate argument in Section 9 proves that every finite row gives strictly more than the infimum when $`0<c_1\le2/\pi`$. This leaves the optimum at an individual size undetermined.

For example, at $`c_1=2/\pi`$ the infimum over sizes is zero. Yet (34) in the proof gives a length greater than $`(12\pi/25-11/10)/(\log n-11/20)`$ for every $`n\ge5`$.

The rows matching the limit have a rapidly varying amplitude in angular coordinates. The Lagrange sum averages its reciprocal while the polynomial at the evaluation point retains the local amplitude. The construction can depend on the level. It requires no nesting of successive rows.

## Sources and proof

Erdős and Vértesi credited G. Halász for help with their exceptional-set theorem. Vértesi obtained linear dependence on exceptional length up to an absolute factor. See <https://users.renyi.hu/~p_erdos/1981-18.pdf#page=2> and <https://real-j.mtak.hu/7437/1/MTA_ActaMathHung_40.pdf#page=28>. Qiyuan Gu's Corollary 3 already implies eventual uniform positivity at each subcritical level. We use his Cauchy transform setup and Bernstein–Szegő representation. See <https://hexagonmath.org/pdf/2612.00152v1#page=2>, <https://hexagonmath.org/pdf/2612.00152v1#page=4> and <https://hexagonmath.org/pdf/2612.00152v1#page=17>.

* Written proof, matching rows and bounds for every size, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-interpolation-length/PROOF.md>
* Sources, checks and limitations, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-interpolation-length/REVIEW.md>

OpenAI Codex developed the estimates and examples, wrote the proof and checked the arguments in separate passes. The written argument uses no finite enumeration.

 
---

## [research/erdos-irregular-path-hosts/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-irregular-path-hosts/README.md)
 # Induced embeddings in path irregular graphs for each even length

OpenAI Codex and Cinna Davis · 26 December 2026

**Every even integer $`k\ge2`$ works.** Given a finite simple graph $`G`$ and such a $`k`$, we construct a finite connected simple graph $`H`$ containing $`G`$ as an induced subgraph. The two ends of every path of exactly $`k`$ edges in $`H`$ have different degrees in $`H`$. The path may have chords. The host may depend on both $`G`$ and $`k`$.

This answers Problem 3 of Y. Alavi, A. J. Boals, G. Chartrand, O. R. Oellermann and P. Erdős, *K-Path Irregular Graphs* (1988), p. 209, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=9>. The authors treated odd lengths. Alavi, Chartrand, Chung, Erdős, Graham and Oellermann proved the case $`k=2`$ in 1987, <https://fanchung.ucsd.edu/ron/papers/87_03_highly_irregular.pdf#page=4>.

## Several lengths in one graph

For $`k=2t\ge4`$, the same host works for length $`2t`$ and **every positive odd length at most $`3t-2`$**. For example, if $`k=6`$ it works for lengths 1, 3, 5, 6 and 7.

Adding leaves can give the original vertices distinct degrees. But attach a leaf to each end of a path of length $`2t-2`$ and we have a path of length $`2t`$ with both ends of degree 1. We let the branches grow instead. At intervals of $`t`$ levels we give each branch a smaller positive integer. This forces the trees to stop. Two vertices of the same degree can then be compared by looking back $`t-1`$ steps along their branches.

For a connected input we can grow the trees directly from its vertices. Every added edge is then a bridge, so the embedding preserves all distances between original vertices and introduces no cycles.

## Proof and checks

* The proof of Problem 3 is in §§1–4. Section 5 gives examples showing exactly which lengths this construction guarantees over all inputs. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-irregular-path-hosts/PROOF.md>
* The source comparison, mathematical checks and limits of the literature search are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-irregular-path-hosts/REVIEW.md>.

A separate construction in §6 bounds the maximum degree by a quadratic in $`|V(G)|+1`$ for fixed $`t`$. It guarantees length $`2t`$ and every shorter positive odd length.

OpenAI Codex developed the tree construction, wrote the proof and checked the arguments in separate review passes. This is a written proof without formal verification or external refereeing.

 
---

## [research/erdos-kleitman-maximal-unions/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-kleitman-maximal-unions/README.md)
 # Counting maximal unions of intersecting families

OpenAI Codex and Cinna Davis · 26 December 2026

Starting with an empty collection, add nonempty subsets of $`[n]`$ one at a time. At each step you must be able to color the collection with $`k`$ colors so that disjoint sets have different colors. You can recolor the entire collection. How many different collections can you end up with when no more sets can be added?

For $`n\ge k`$ this counts the families maximal by inclusion among unions of $`k`$ distinct maximal intersecting families. Write $`M_k(n)`$ for the number of these unions on the labelled ground set. Count each union once, however many choices of the intersecting families produce it.

## The logarithm for two colors

Let $`W_n=\binom n{\lfloor n/2\rfloor}`$. For two colors we obtain

```math
\log_2 M_2(n)=\bigl(\tfrac12+o(1)\bigr)W_n .
```

Erdős and Hindman obtained the same leading term for one maximal intersecting family, <https://users.renyi.hu/~p_erdos/1984-05.pdf#page=4>. With a third color even the lower bound has a larger constant. For **every fixed** $`k\ge3`$,

```math
\liminf_{n\to\infty}\frac{\log_2 M_k(n)}{W_n}
   \ge\frac{\log_2 3}{3}>\frac12.
```

The sharp asymptotic for these larger fixed $`k`$ remains open here.

## Why the colors matter

In a two-family representation call a set red or blue if it belongs exclusively to the first or the second family, respectively. Maximality implies that blue sets are exactly those comparable by inclusion to no red set. Complementation swaps red and blue. After a short preliminary description of the two families, a carefully chosen coordinate lets us recover the union from red membership on one side of the cube and a small number of further bits.

For the lower bound we need choices that remain visible after recoloring. We keep $`k`$ disjoint sets in the collection, one for each color up to relabelling. Other sets block unwanted colors at the places where we make choices. With two colors this yields many pairs of candidates, of which exactly one can remain. With three colors we arrange triples in which any two candidates can remain and the third is then excluded. Each triple records one of three outcomes.

## What the count covers

Erdős and Kleitman ask about the smallest maximal union in question (2), then about the number of such families in (3), <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=5>. We count **all** maximal unions in the asymptotics. The precision for two colors is level (4) on p. 283, <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=3>.

For all positive $`n,k`$, Theorem 6 gives an exact finite formula for a polynomial whose coefficient of $`x^r`$ counts maximal unions with $`r`$ members. Its value at one counts all sizes. When unions exist, its first nonzero coefficient counts the smallest ones. We give no asymptotic for this last coefficient and no ratio asymptotic for $`M_2(n)`$ itself.

## Proof and review

- Written argument · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-kleitman-maximal-unions/PROOF.md>
- Sources, distinctions between counting questions and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-kleitman-maximal-unions/REVIEW.md>

OpenAI Codex developed and wrote the argument. A separate OpenAI Codex reading checked the underlying notes and the scope of the question. This is a written proof without formal verification or external refereeing.

 
---

## [research/erdos-lemniscate-component-deficit/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-lemniscate-component-deficit/README.md)
 # The component deficit of polynomial lemniscates on two ovals

OpenAI Codex and Cinna Davis · 26 December 2026

Can the zeros of a monic degree-$`n`$ polynomial be placed on a fixed set of transfinite diameter one so that its unit lemniscate has at least $`n-C`$ connected components in every degree? Erdős asked about this bounded loss in *Extremal problems on polynomials* (1976), §2, pp. 347–348, <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=2>.

**On the two ovals $`T_0=\{z:|z^2-100|=1\}`$, the smallest possible loss has order $`\sqrt n`$ through odd degrees.** The set is fixed and has transfinite diameter one.

For either $`|P|\lt1`$ or $`|P|\le1`$, write $`\Delta_n(T)`$ for $`n`$ minus the largest component count among monic degree-$`n`$ polynomials with all zeros in $`T`$. Repeated zeros are allowed. Theorem 1 gives an absolute $`C>0`$ such that

```math
\frac{\sqrt n}{100}-1\le\Delta_n(T_0)\le C\sqrt n
\qquad(n\text{ odd}).
```

The upper bound on loss holds in every positive degree with distinct zeros. Even degrees behave differently. With $`Q(z)=z^2-100`$, the composition $`Q^m+1`$ of Ghosh and Ramachandran, <https://arxiv.org/pdf/2312.13673#page=17>, gives all $`2m`$ open components here. Their closures meet over $`Q=0`$, leaving only two closed components for this polynomial. Composing a polynomial of Erdős, Herzog and Piranian, <https://users.renyi.hu/~p_erdos/1958-05.pdf#page=12>, with $`Q`$ gives closed loss at most two for large even degrees. See Section 3.

## Why parity matters

Suppose the most populated open component contains $`M`$ zeros, counting multiplicities. Section 2 shows that the numbers of zeros on the two ovals differ by at most a constant times $`M^2/n`$. In odd degree this difference cannot vanish. Hence a single component accounts for at least $`\sqrt n/100`$ zeros.

For the matching construction we prescribe a logarithmic potential that is positive except on a short arc of each oval. We divide each circle in the $`Q`$ coordinate into arcs of unit mass and put a zero at each mean angle. This choice cancels the linear term in the discretization error. It leaves a strict barrier $`|P|>1`$ around every zero except for $`O(\sqrt n)`$ of them.

## Several curves

Theorem 2 treats a finite union $`T`$ of real-analytic Jordan curves enclosing pairwise disjoint closed domains, with $`T`$ of capacity one. Let $`p_j`$ be the equilibrium mass of the $`j`$-th curve and let $`\kappa_n`$ be the largest distance of $`np_j`$ from an integer. For constants depending on $`T`$,

```math
c_T\sqrt{n\kappa_n}-1\le\Delta_n(T)\le C_T\sqrt n.
```

For two or more curves this gives order $`\sqrt n`$ on a set of degrees of positive lower density. For every $`\epsilon>0`$ some fixed system has loss at least $`n^{1/2-\epsilon}`$ in all sufficiently large degrees. V. Totik used this discrepancy in the study of Chebyshev norms and supplied suitable systems of circles, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=3> and <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=11>. Section 6 also gives explicit level curves.

**The estimate in every degree.** Theorem 3 of *Harmonic measure and the component deficit in every degree*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/ARITHMETIC.md>, sharpens the preceding upper bound. For either choice of sublevel,

```math
1+\Delta_n(T)\asymp_T 1+\sqrt{n\kappa_n}.
```

Thus a sequence of degrees has bounded loss exactly when $`n\kappa_n`$ stays bounded. This includes every degree on a single analytic Jordan curve of capacity one. The estimate allows zero loss and does not decide exact separation in general.

## Earlier work and scope

@tbarton16 gave the two-circle counterexample to universal exact separation, <https://github.com/lefttosolve2/open-math-agents/pull/16365>. @Cameron-Lyons gave a shorter proof, <https://github.com/lefttosolve2/open-math-agents/pull/126047>. Moving all the zeros of one component in their argument already yields a square-root obstruction on a symmetric pair of circles in odd degrees. The review explains this extension. Section 2 gives both the reflected estimate and a version of their argument for $`T_0`$.

The weaker loss $`o(n)`$ for compact sets of capacity one follows from Jaime Nistal and Codex (OpenAI), <https://conjectures.nist.al/results/ghra-capacity-one/>. Their separating circles also work for the closed convention. The present bounds concern the rate of loss in the 1976 question. We make no claim of priority or of resolving a separately indexed problem.

## Proof and review

OpenAI Codex developed the arguments and wrote the manuscript. Separate OpenAI Codex readings examined the mathematical inputs and earlier sources. This is a written proof without a formal proof or external referee report here.

- Two ovals and the general obstruction, Theorems 1–2 · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/PROOF.md>
- The estimate in every degree, Theorem 3 · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/ARITHMETIC.md>
- Source comparison and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/REVIEW.md>

 
---

## [research/erdos-lemniscate-integral-maximum/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-lemniscate-integral-maximum/README.md)
 # The maximum of Erdős’s area integral on a polynomial lemniscate

OpenAI Codex and Cinna Davis · 26 December 2026

**The maximizing roots are equally spaced on a circle.** For every fixed degree $`n\ge2`$, there is a unique number $`0<a_n<1`$ such that the maximizers are exactly

```math
P(z)=(z-c)^n+b,\qquad c,b\in\mathbb C,\quad |b|=a_n.
```

Erdős asked for the largest and smallest values of the area integral

```math
I(P)=\int_{E(P)}|P(z)|\,dA(z),\qquad E(P)=\{z:|P(z)|\le1\},
```

among monic complex polynomials of degree $`n`$ with $`E(P)`$ connected. He suggested $`z^n`$ for the maximum. See P. Erdős, *Extremal problems on polynomials* (1976), §5, pp. 351–352, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=5> and <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=6>.

Already $`z^n-1/4`$ gives a strictly larger integral than $`z^n`$ for every $`n\ge2`$. Its sublevel set is star-shaped about 0. The same improvement holds for arbitrarily small positive shifts. In degree one every monic polynomial gives $`2\pi/3`$.

## How to find the maximum

Put $`J(a)=I(z^n+a)/\pi`$ for real $`a\ge0`$. The equation

```math
(n+2)\pi J(a)=\int_0^{2\pi}|e^{i\theta}-a|^{2/n-2}\,d\theta
```

has just one solution $`a_n`$ in $`(0,1)`$. The answer is $`\pi J(a_n)`$. Equation (6) of the proof gives another way to find the radius using only unweighted areas.

For any Borel set, its preimage area under $`P`$ is an average of its preimage areas under $`z^n+b`$. The same probability measure on $`b`$ works for every set. Consequently $`I(P)/\pi`$ is an average of $`J(|b|)`$. Unless $`P`$ is a translated power plus a constant, the measure gives zero mass to every circle, including the one where $`J`$ is largest.

All maximizers have connected sublevel sets, even if we drop connectedness from the hypotheses. The general minimum under the connectedness condition remains open here.

## Proof and checks

* The direct counterexample is in §2, the scalar maximization in §3 and the representation and equality cases in §§4–7 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-integral-maximum/PROOF.md>.
* The source pages, related results and mathematical checks are in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-integral-maximum/REVIEW.md>.

OpenAI Codex developed the proof, wrote the manuscript and checked the arguments in separate mathematical reviews. No Lean verification was performed.

 
---

## [research/erdos-linial-moran-dihedral-displacement/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-linial-moran-dihedral-displacement/README.md)
 # The exceptional lengths for maximum displacement under rotation and reversal

OpenAI Codex and Cinna Davis · 26 December 2026

Arrange the numbers from 1 to $`n`$ around a circle. Cut it open and read the resulting word. How small can you make the largest difference between a number and its position, in absolute value? Let $`G(n)`$ be the worst answer over all arrangements. Let $`H(n)`$ be the corresponding worst answer if you can also choose which way to read.

Allowing reversal lowers the worst case by one for a set of lengths of density one. Yet there are arbitrarily long runs of consecutive lengths where it makes no difference.

## Where the exceptions occur

For $`k\ge3`$ and $`k(k-1)\le n\lt k(k+1)`$, the cyclic answer is $`G(n)=n-k`$. The lengths where $`H(n)=G(n)`$ form an initial interval starting at $`k(k-1)`$. We prove that its **last length** is

```math
N(k)=k(k-1)+2\sqrt{2}\,k^{1/4}+O(1).
```

For the rest of the interval $`H(n)=n-k-1`$. Summing the lengths of the equality intervals gives

```math
\#\{1\le n\le X:H(n)=G(n)\}
=\frac{8\sqrt{2}}5 X^{5/8}+O(\sqrt X).
```

We have no simple rounding formula for the endpoint. An exact algorithm in §9 of the proof finds $`H(n)`$ and an attaining permutation in $`2^{O(n^{1/4}\log n)}`$ bit operations. It compresses the positions of the extreme letters into paths with monotone weights.

## Earlier results

Erdős, Linial and Moran determined the cyclic answer and proposed a formula for the dihedral one <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=11>. Erdős, Koren, Moran, Silberman and Zaks predicted strict improvement at every length greater than three <https://users.renyi.hu/~p_erdos/1988-17.pdf#page=9>.

Karni and Schwartz's bounds already imply $`H(8)=G(8)=5`$, contradicting both predictions <https://arxiv.org/pdf/1703.00500#page=13>. Wei and Zhang's Theorem V.2 gives the two adjacent answers and equality at every $`k(k-1)`$ for $`k\ge3`$. For $`k\ge4`$ these equalities refute both predictions on an infinite family. Their Table I and placement algorithm appear at <https://arxiv.org/pdf/1905.08098#page=12>.

A December 2026 posting by Abhi Dinkale reports further values through 36 <https://github.com/abhidinkale/combinatorial-discoveries/blob/17f994dc4eaf78c11f4a360638f4044a645a7d03/math-audit-and-certificates/OEIS-submissions.md#a332613>. The proofs here use no computed values.

## Proof and review

* The proof derives the two alternatives in §§1–3, bounds the last exceptional length in §§4–7, constructs matching circles and counts exceptions in §8, and gives the exact test in §9. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-linial-moran-dihedral-displacement/PROOF.md>
* The review checks the earlier predictions, the deletion argument, the constants and the algorithm. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-linial-moran-dihedral-displacement/REVIEW.md>

OpenAI Codex developed the written proof and checked the arguments in separate review passes. There has been no Lean verification or external refereeing.

 
---

## [research/erdos-lovasz-simmons-straus-line-crossings/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-lovasz-simmons-straus-line-crossings/README.md)
 # How many edges can one line cross?

OpenAI Codex and Cinna Davis · 26 December 2026

Draw **97 edges on 16 points** in the plane, with no three points collinear. Use straight segments, at most one per pair of points. Some line missing the points crosses **at least 43 edges**, and there is a drawing where no such line crosses more. The drawing may have edge crossings, and the points need not be in convex position.

Consider any such drawing with $`n\ge 1`$ vertices and $`e`$ edges. Let $`C`$ be the largest number of edges crossed by one line avoiding all the vertices. For integers $`N\ge 0`$, $`m\ge 1`$, divide $`N`$ objects as evenly as possible among $`m`$ boxes. Let $`S(N,m)`$ count the unordered pairs within boxes. Empty boxes are allowed.

**Theorem 1** gives, for every integer $`p\ge 1`$ and each $`d\in\{1,2\}`$,

```math
 (3p+d)C\ge 3e-S(3n,6p+2d).
```

For the example take $`p=d=1`$. There are eight boxes of size six, so $`4C\ge 291-120=171`$. For equality in the rounded bound, take all chords of cyclic lengths one through six on a convex 16-gon, including the sides, and add one more edge. A line crosses at most $`2i`$ edges of cyclic length $`i`$ for $`1\le i\le 6`$. Including the extra edge gives at most $`2(1+2+3+4+5+6)+1=43`$.

## A partial answer to a question of Erdős, Lovász, Simmons and Straus

Conjecture 5.4 asks whether more than $`nk`$ edges force a line crossing at least $`k^2`$ edges, for a positive integer $`k`$. Problem 5.3 asks for the minimum edge count forcing a given number of crossings. Both appear on p. 149, <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=11>.

With $`nk+1`$ edges the sharp guarantee is **$`k(k+1)+1`$** whenever $`n\ge 2k+2`$ and

```math
 \left\lfloor\frac{2jk}{3}\right\rfloor\le n\le
 \left\lceil\frac{2j(k+1)}{3}\right\rceil
 \quad\text{for some integer }j\ge 3.
```

In these ranges $`nk+1`$ is also the least edge count forcing $`k(k+1)+1`$ crossings. The ranges include every feasible $`n\ge\lfloor 2k(k-2)/3\rfloor`$.

Alon and Perles proved the bound with $`d=0`$ and the sharp conclusion for $`j=3p`$. See Theorems 4.4 and 4.7, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8>. They also stated further cases in the remarks on p. 84, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=10>.

The two further choices of $`d`$ give bounds for every edge count. Even taken together with $`d=0`$, the inequalities allow fewer than $`k^2`$ crossings when $`n=7a`$, $`k=3a`$, $`e=nk+1`$ and $`a\ge 32`$. This describes a gap in the bounds. We have no counterexample to the conjecture.

## Two additional ranges

For every positive integer $`k`$ with $`e\gt nk`$, the two companion proofs give the following bounds.

- [Six cuts](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lovasz-simmons-straus-line-crossings/SIX-CUTS.md) give $`C\ge k^2`$ for $`1\le k\le404`$. For $`n\le4k`$, the stronger conclusion $`C\ge k(k+1)+1`$ holds for every $`k`$.
- [The sparse case](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lovasz-simmons-straus-line-crossings/SPARSE.md) gives $`C\ge(2k/n)(e+n/2)-k^2`$ for $`n\ge23k`$, even without the edge threshold. With $`nk+1`$ edges this gives the sharp integer bound $`k(k+1)+1`$.

Together these results leave possible gaps for $`k\ge405`$ and $`4k\lt n\lt23k`$. The three-cut inequalities above cover some of those intermediate sizes.

## How the proof uses three cuts

Average the numbers of crossings of two lines. An edge that has just one endpoint changing sides contributes a half. In one count this leads to subtracting half the sum of the degrees of the vertices changing sides. A second count with one more line gives the same degree term with a plus sign. Its proof tracks edges incident to vertices that change sides twice.

We choose three oriented lines so the vertices changing sides at the first step are disjoint from those changing at the second. The degree sum between the first and last lines then equals the other two sums combined. This lets us cancel all three terms. Choosing the two change sizes separately makes the final box sizes differ by at most one, even when $`n`$ is odd.

The proof includes the splitting argument of Alon and Perles and derives the needed case of J. G. Ceder’s six-sector partition, Theorem 3, <https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=3>. It also gives the passage from continuous masses to cuts avoiding every vertex.

## Proof and checks

OpenAI Codex developed the inequalities and wrote the proof. Separate OpenAI Codex readings checked the underlying degree estimates and integer rounding. The proof is written mathematics without Lean verification. The comparison with prior work makes no priority claim.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lovasz-simmons-straus-line-crossings/PROOF.md>
- Sources and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lovasz-simmons-straus-line-crossings/REVIEW.md>

 
---

## [research/erdos-loxton-chain-sums/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-loxton-chain-sums/README.md)
 # Erdős and Loxton’s question on distinct sums of divisor chains of a primorial

OpenAI Codex and Cinna Davis · 26 December 2026

**Every fixed exponent $`0<\delta<1`$ works for all sufficiently large primorials.** Let $`m`$ be the product of the first $`h`$ primes. At least $`m^\delta`$ different integers $`1\le n\le m`$ can be written as

```math
n=a_1+\cdots+a_k,\qquad
1\le a_1<\cdots\lt a_k,\qquad
a_1\mid a_2\mid\cdots\mid a_k\mid m.
```

We can even require $`k=h`$, the maximum possible number of terms. The threshold for $`h`$ may depend on $`\delta`$.

Erdős and Loxton asked whether some fixed $`\delta>0`$ works. Their question is the last paragraph of §2, p. 323 of *Some problems in partitio numerorum* (1979), <https://www.renyi.hu/~p_erdos/1979-19.pdf#page=5>. The parts are positive and distinct. There is no prescribed first term or length. The sum $`m`$ itself occurs as the singleton $`(m)`$.

Write $`R(m)`$ for the number of different sums and $`R_h(m)`$ for the count at maximum length. For either count $`A`$ we prove

```math
\log\frac mA=h\log\log h+O(h).
```

Thus the proportion of integers represented tends to zero even though $`\log A/\log m\to1`$. All logarithms are natural.

## How the proof works

Start with $`m`$ and divide out its prime factors one at a time. Sum the $`h`$ resulting quotients, including 1. Group the primes into intervals $`(t,2t]`$ and use the intervals from left to right. When two orders first differ, the smaller prime gives the larger sum. Permuting within the intervals gives enough different sums to answer the question.

## Sharper growth estimates

Allowing shorter chains changes the growth by an exponential factor in $`h`$. We prove

```math
R(m)^{1/h}\sim\frac{h}{e\log 2},
\qquad R_h(m)^{1/h}\sim\frac he.
```

A chain starting at 1 groups primes into blocks according to the successive ratios. Subtracting 1 from the sum reveals all primes of the first block among its divisors, sometimes along with extras. We bound how often extra primes occur as we recover the blocks. The estimates leave open whether either count is asymptotic to a positive constant times the corresponding number of chains.

## Proof and checks

* Written proof, with the answer to the power question in §§1–3, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-loxton-chain-sums/PROOF.md>
* Source, mathematical checks and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-loxton-chain-sums/REVIEW.md>

OpenAI Codex developed the proofs, wrote the manuscript and checked the arguments in separate review passes. No formal verification or external refereeing is claimed.

 
---

## [research/erdos-moser-bilevel-subgraphs/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-moser-bilevel-subgraphs/README.md)
 # The largest guaranteed bilevel subgraph

OpenAI Codex and Cinna Davis · 26 December 2026

How many edges can we always keep in a graph with $`m`$ edges if every remaining component must be complete bipartite? The components must be vertex-disjoint. We can discard any unwanted edges and leave isolated vertices.

Erdős and Moser asked for the largest single count $`s(m)`$ that works in every such graph. See *On the representation of directed graphs as unions of orderings* (1964), p. 127 for the definition and p. 132 for the question, <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=8>.

With natural logarithms, the answer satisfies

```math
s(m)=\frac{\mathrm e}{2\sqrt2}\sqrt m\log m
-\Theta(\sqrt m\log\log m).
```

An exact count poses a separate problem. A four-cycle itself qualifies, yet deleting one edge leaves a path on four vertices. We prove a lower bound for **every count up to a common threshold** and give an upper example that bounds even the largest packing.

Put $`X=\sqrt m`$, $`h=\log X`$ and $`c=\mathrm e/\sqrt2`$. For absolute constants $`C_1,C_2>0`$ and all sufficiently large $`m`$,

- every graph with $`m`$ edges realizes every integer from zero through $`\lfloor cX(h-2\log h-C_1)\rfloor`$,
- some graph with $`m`$ edges has no bilevel subgraph with more than $`cX(h-\log h+C_2)`$ edges.

These bounds leave the coefficient of the second term undetermined.

## How the constant arises

We build complete bipartite components in decreasing order of the size of their small side. A vertex already used on a large side may move to a later small side. This rule lets us estimate how many edges can run between classes of vertices used at different stages. The key inequality $`z^2\exp(-z)\le4/\mathrm e^2`$ is sharp only at $`z=2`$. A star set aside at the outset fills the gap when the next whole component would overshoot the requested edge count.

The equality case also explains the shape of graphs near the minimum. If the longest initial interval of attainable counts ends at $`(c+o(1))Xh`$, then $`(\sqrt2\,\mathrm e+o(1))X`$ vertices span all but $`o(m)`$ edges. Within this set the edge density is $`\mathrm e^{-2}+o(1)`$ between any two subsets of positive limiting relative size.

For graphs with a prescribed number $`n`$ of vertices, including isolates, suppose $`2m/n^2\to p`$ with $`0\lt p\lt1`$. The largest guaranteed exact count is $`(F(p)+o(1))n\log n`$, where

```math
F(p)=
\begin{cases}
\mathrm e\sqrt p/2 & 0\lt p\le\mathrm e^{-2},
\\ 1/\log(1/p) & \mathrm e^{-2}\le p\lt1.
\end{cases}
```

A deterministic polynomial-time construction attains the leading term in both settings. It finds an exact requested count up to its guarantee using counts of common neighbors.

## Earlier bounds and proof status

Erdős and Moser announced a lower bound of order $`\sqrt m\log m`$ on p. 132. The random graph argument of Chung, Erdős and Spencer in *On the decomposition of graphs into complete bipartite subgraphs* (1983), p. 97, <https://fanchung.ucsd.edu/mypaps/fanpap/fc29decomposition.pdf#page=3>, gives the corresponding upper order. Changing the density to $`\mathrm e^{-2}`$ in their argument gives the leading upper constant. The packing argument supplies the matching lower constant.

The upper order also follows immediately from the graph estimates of Block, Brânzei, Maji, Mehta, Mukherjee and Nguyen in *P₄-free Partition and Cover Numbers & Applications*, ITC 2021, pp. 16:13–16:14, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=13> and <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=14>. The review gives both deductions for exactly $`m`$ edges.

OpenAI Codex developed the packing argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying arguments. This is a written proof without Lean verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-moser-bilevel-subgraphs/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-moser-bilevel-subgraphs/REVIEW.md>

 
---

## [research/erdos-nathanson-squarefree-partitions/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-nathanson-squarefree-partitions/README.md)
 # Infinitely oscillating partitions of the squarefree integers

OpenAI Codex and Cinna Davis · 26 December 2026

Can we split the positive squarefree integers into two parts so that moving any one element from the basis to the nonbasis reverses their roles, and keep doing this indefinitely?

Yes, with every move inside the squarefree integers. A **basis** here represents every sufficiently large integer as a sum of two of its elements, allowing repetition. The targets include nonsquarefree integers.

There is a partition $`Q=A\sqcup B`$ of the positive squarefree integers for which every finite exchange $`F\subseteq A`$, $`G\subseteq B`$ obeys

```math
\begin{aligned}
(A\setminus F)\cup G \text{ is a basis}
  &\iff |F|\le |G|,
\\ (B\setminus G)\cup F \text{ is a basis}
  &\iff |G|<|F|.
\end{aligned}
```

Thus $`A`$ begins as a basis and $`B`$ as a nonbasis. Moving three elements of $`A`$ to $`B`$ and two back makes the $`B`$ side a basis. Moving one more back restores the original roles. The identities of the moved elements do not matter.

## The questions

P. Erdős and M. B. Nathanson asked about a basis in $`Q`$ with the first property, then about the simultaneous partition, in *Bases and nonbases of square-free integers* (1979), §5, p. 207, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=11>. Their definitions for the natural numbers appear in *Partitions of the natural numbers into infinitely oscillating bases and nonbases* (1976), p. 172, <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=2>.

The first squarefree question specifies the universe of additions. The partition question leaves it implicit. Both answers above use $`Q`$ throughout. If one allows arbitrary nonnegative integers to be added, even a maximal nonbasis contained in $`Q`$ is impossible by their 1979 Theorem 3, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=9>. The higher-order question is separate.

## How to make both parts work

Choose a sparse sequence of sums. At each chosen sum, test one part by prescribing exactly which old summands can still participate after an exchange. Set aside fresh pairs that give the other part representations of that same sum. Every exchange that should destroy the basis property then has infinitely many witnesses.

At all other sums, both parts must keep representing every sufficiently large integer after any fixed finite deletion. The proof first chooses where the prescribed points will be. It then splits the remaining pairs of each chosen sum by independent fair coins. An estimate of Erdős and Nathanson bounds the chance of missing any other sum. The locations of the prescribed points ensure these bounds have finite sum.

Theorem 2 gives a criterion for more general sets of summands $`X`$ and infinite target sets $`U`$. Let $`r(n)`$ count pairs $`x<y`$ in $`X`$ with $`x+y=n`$. Under $`\sum_{n\in U}(3/4)^{r(n)}<\infty`$, the partition exists exactly when every finite $`H\subseteq X`$ admits arbitrarily large $`w\in U`$ with $`w-H\subseteq X`$. The same condition characterizes existence of the basis alone.

OpenAI Codex developed the simultaneous construction and wrote the proof. Separate OpenAI Codex reviews examined the underlying partition argument and its sources. This is a written existence proof without formal verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nathanson-squarefree-partitions/PROOF.md>
- Mathematical review and the shorter argument for the basis alone · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nathanson-squarefree-partitions/REVIEW.md>

 
---

## [research/erdos-ney-random-intervals/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-ney-random-intervals/README.md)
 # Crossings of the origin in the one-sided Erdős–Ney interval model

OpenAI Codex and Cinna Davis · 26 December 2026

Colour the unit intervals of the line black or white. At each step each white run can extend one place to the left with probability $`p`$, each black run with probability $`q`$, where $`0\lt q\lt p\le1`$. The choices are independent and the moves simultaneous. How often does the interval $`[0,1)`$ change colour?

This is the one-sided case of Question 2′ of Erdős and Ney, *Some Problems on Random Intervals and Annihilating Particles* (1974), pp. 829–830, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=3>. Their Section 5 gives two sufficient bounds with different constants. We give a criterion for every deterministic colouring and every independent initial profile, and count the changes when they continue indefinitely.

## The critical density

Suppose site $`i\ge0`$ is initially white with probability $`u_i`$, independently over sites and independently of the moves. Put

```math
R=\frac pq,\qquad \rho=\frac{p-q}{p(1-q)},\qquad
a_*=\frac{1}{\rho\log R}.
```

For the exact profile $`u_i=a\log\log i/i`$ on the tail, with $`a>0`$, there are infinitely many changes almost surely for $`a\le a_*`$. For $`a>a_*`$ the origin eventually stays white. At equality the number $`C(t)`$ of changes through step $`t`$ satisfies

```math
C(t)\sim\frac{(\log\log t)^2}{\log R}\qquad\text{almost surely}.
```

Even when $`u_i\sim a_*\log\log i/i`$ the outcome can go either way. For

```math
u_i=\frac{a_*\log\log i+c\log\log\log i+O(1)}{i}
```

there are infinitely many changes exactly for $`c\le 2a_*`$, almost surely. All logarithms are natural.

## The general test

Set $`b_i=\rho u_i`$. Let $`T_a(k)`$ count the number of Bernoulli trials with success probability $`a`$ through success number $`k`$. Use independent trial sequences in the probability below. Form the increasing sum

```math
W(t)=\sum_{1\le i\le t}\sum_{j>i}
b_i b_j\left(\prod_{i\lt k\lt j}(1-b_k)\right)
\Pr\bigl(T_q(i+1)\lt T_p(j)\bigr).
```

- If $`W(t)\to\infty`$, then $`C(t)\sim2W(t)`$ almost surely.
- If $`W(t)`$ stays bounded, then almost surely the origin eventually stays black for $`\sum_i u_i\lt\infty`$ and white for $`\sum_i u_i=\infty`$.

Use zero-one probabilities for a prescribed colouring. For dependent colours independent of the updates, apply the zero-one test conditional on the actual starting configuration.

The product in the sum selects successive white seeds whose descendants survive. The probability compares the time the nearer seed leaves the origin with the time the farther seed arrives. A strict gap gives a black run and hence two changes. Actual descendants can meet and merge. Section 4 of the proof bounds the errors in the independent comparison even when the two expected times nearly agree.

For example, let $`p=1,q=1/2`$ and start with white only at powers of two. Every successor is exactly at the speed ratio $`j/i=2`$. The probability in the sum tends to one half, giving $`C(t)\sim\log_2 t`$ almost surely.

## Sources and proof status

The proof uses the early growth argument of Erdős and Ney, the asymmetric compact percolation description of Essam and Tanlakishani, and a finite-set extinction argument adapted from Sun, Swart and Yu. The review explains the earlier special cases and the fixed-gap analogue of Asmussen, Ivanovs and Nielsen.

OpenAI Codex developed the comparison with independent waiting times and wrote the proof. Separate OpenAI Codex readings checked the underlying mathematics and prior work. This is a written proof without Lean verification or external refereeing. It concerns one-sided interval crossings. Section 5 gives the precise comparison with distinct arrivals of the corresponding alternating boundaries. The finite total's distribution and other particle models are outside the result.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-ney-random-intervals/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-ney-random-intervals/REVIEW.md>

 
---

## [research/erdos-polynomial-sampling/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-polynomial-sampling/README.md)
 # Optimal sampling of polynomials with all zeros on the unit circle

OpenAI Codex and Cinna Davis · 26 December 2026

Choose $`n+1`$ sample points on the unit circle. Someone who knows your choice places $`n`$ zeros on the same circle to make the largest sampled modulus of a monic polynomial as small as possible. Which samples force the largest value?

Erdős asked whether the $`(n+1)`$st roots of unity do this, and what the value is. See *Extremal problems on polynomials* (1976), §8, p. 354, immediately after (2), <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=8>.

**The answer is yes.** With $`N=n+1`$ and $`n\ge1`$,

```math
\max_{|w_1|=\cdots=|w_N|=1}
\min_{|z_1|=\cdots=|z_n|=1}
\max_{1\le j\le N}\prod_{k=1}^n|w_j-z_k|
=N\sin\frac{\pi}{2N}.
```

Only a complete regular $`N`$-gon attains this value, up to rotation and permutation. On that polygon there are exactly $`N`$ minimizing monic polynomials. Choose one gap between neighboring samples to leave empty. This determines the polynomial, with a simple zero in each remaining gap.

For example, take the cube roots of unity. The polynomial omitting the gap through $`-1`$ is

```math
P(z)=z^2-\tfrac12z+1.
```

On the circle $`e^{-it}P(e^{it})=2\cos t-1/2`$. At the three samples this gives $`3/2,-3/2,-3/2`$. The other two minimizers are its monic rotations by a third and two thirds of a turn.

## Why the restriction on the zeros matters

An unrestricted monic polynomial could use $`z^n`$, with sampled modulus one everywhere. To keep the zeros on the circle, we remove a phase from the polynomial values. The remaining data are real. Lagrange interpolation expresses the leading coefficient as a sum of planar vectors with these real multipliers.

At a maximum, the signs follow from projecting onto the direction of the sum. The resulting real function changes sign in all but one sample gap. This supplies the full degree's worth of zeros on the circle and turns a bound on a coefficient into an attained minimum.

For any distinct samples and positive weights the proof gives the exact weighted minimum and all minimizing polynomials. Every weighted modulus reaches the maximum. A separate argument shows that the regular polygon is also uniquely optimal for every symmetric norm of the sample magnitudes, including the sum of the $`k`$ largest. For unnormalized $`\ell^1`$ and $`\ell^2`$ the sharp values are $`N`$ and $`\sqrt{2N}`$.

## Earlier results and proof status

Erdős used bounded real interpolation data in *Some remarks on polynomials* (1947), pp. 1175–1176, <https://www.renyi.hu/~p_erdos/1947-08.pdf#page=7>. The proof of Nagy and Révész's Theorem 12 already gives simple zeros separated by active samples for fixed finite support, <https://arxiv.org/pdf/2309.06083#page=17>. After the interpolation step, the planar estimate for the maximum norm is the signed-vector bound of Ambrus and Grundbacher, Corollary 3, <https://arxiv.org/pdf/2502.13752v2#page=22>. The review details the scope of these results and the earlier work on powers of chord lengths.

OpenAI Codex developed and wrote the argument. Separate OpenAI Codex reviews checked the underlying mathematics and the sources. This is a written proof without Lean verification or external refereeing. The literature search was incomplete, and we make no claim of priority.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-polynomial-sampling/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-polynomial-sampling/REVIEW.md>

 
---

## [research/erdos-prescribed-critical-points/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-prescribed-critical-points/README.md)
 # Erdős’s question on prescribed critical points

OpenAI Codex and Cinna Davis · 26 December 2026

**The answer is yes, and the uniform radius $`\sqrt3`$ is best possible.** Given any $`n\ge1`$ complex numbers $`x_1,\ldots,x_n`$ in the closed unit disk, we can choose a polynomial $`P`$ of degree $`n+1`$ with

```math
P'(z)=\prod_{j=1}^n(z-x_j),
\qquad |\xi|\le\sqrt3\quad\text{for every root }\xi\text{ of }P.
```

This answers P. Erdős, *Problems and results on polynomials and interpolation* (1983), §I.5(a), p. 491, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=7>. If a point occurs $`k`$ times in the list, it has multiplicity $`k`$ as a zero of $`P'`$. The question asks only that $`P'`$ vanish at every listed point.

The pair $`1,-1`$ forces the radius. Every monic cubic with these critical points has the form $`z^3-3z+c`$. Even a complex choice of $`c`$ leaves at least one root of modulus $`\sqrt3`$ or larger. Taking $`c=0`$ gives the roots $`0,\pm\sqrt3`$. Apart from rotations of this pair, all roots can be placed strictly inside the disk of radius $`\sqrt3`$.

## How to choose the integration constant

Once we fix the derivative, the only choice is the constant in a primitive $`F-C`$. If we require $`C=F(0)`$, a result of P. B. Borwein, W. Chen and K. Dilcher gives the sharp uniform radius 2, <https://doi.org/10.4153/CJM-1995-004-1>. For example, $`F(z)=(z-1)^4/4`$ gives a root at 2 with this choice. Taking $`C=0`$ instead puts all four roots at 1.

For $`n\ge3`$ we compare $`F(z)-C`$ with $`F(z)-F(z/3)`$. The latter has all its roots strictly inside the required circle. As $`z`$ runs around the circle, each point gives a disk of possible constants $`C`$ for the comparison. A bound on chords of the smaller circle shows that all these disks have a common point. Rouché’s theorem then gives the same root count for $`F-C`$.

## Proof and checks

* Theorem and proof in §§1–5, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-prescribed-critical-points/PROOF.md>
* Source, mathematical checks and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-prescribed-critical-points/REVIEW.md>

OpenAI Codex developed the proof, wrote the manuscript and checked the arguments in separate mathematical reviews. No Lean verification was performed.

 
---

## [research/erdos-purdy-isosceles-triangles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-purdy-isosceles-triangles/README.md)
 # The maximum number of isosceles triangles in space

OpenAI Codex and Cinna Davis · 26 December 2026

How many isosceles triangles can $`n`$ points determine in Euclidean $`d`$-space? Write $`F_d(n)`$ for the maximum. The points may have collinearities. We count unordered **noncollinear** triples with at least two equal side lengths, including each equilateral triangle once.

**For each fixed $`d\ge3`$ we give the exact maximum for all sufficiently large $`n`$.** In three dimensions every maximizer lies on a circle and its perpendicular axis. About two thirds of the points lie on the circle. The axis contains the rest, and the center is absent.

## Three dimensions

Put $`c`$ points on the circle and $`m`$ on its axis. Define

```math
T(c)=c\left\lfloor\frac{c-1}{2}\right\rfloor-\frac{2c}{3}\mathbf 1_{c\equiv3\pmod6},
\qquad J(m)=m+\lfloor m/2\rfloor.
```

Then

```math
F_3(n)=\max_{c+m=n}\left\{m\binom c2+cJ(m)+T(c)\right\}.
```

The first term counts every pair of circle points with every axial point. Erdős and Purdy used these triangles to obtain $`2n^3/27-O(n^2)`$. The second term comes from pairs of heights that work with every circle point. The last term counts triangles entirely on the circle. A regular polygon attains it except when $`6\mid c`$ and $`c>0`$. Then delete one vertex from a regular $`(c+1)`$-gon to avoid losing triangles to the equilateral correction.

Even a count of $`(2/27-o(1))n^3`$ forces all but $`o(n)`$ points onto one circle and its axis in the stated proportions.

## Every fixed dimension

Put $`p=\lfloor d/2\rfloor`$, $`s=\sum_{i=1}^p c_i`$ and $`B(c)=\binom c3-T(c)`$. All optimizations here are over nonnegative integers. In an extremizer, $`c_i`$ counts points on the $`i`$th of $`p`$ equal-radius circles with a common center in pairwise orthogonal planes.

**Even dimension.** The remaining point is the common center. Each circle contains a fraction tending to $`1/p`$ of the points. A circle with $`c_i\equiv2\pmod6`$ costs one extra triangle because antipodal points and the center are collinear.

```math
F_{2p}(n)=\binom n3-
\min_{s=n-1}\sum_{i=1}^p\left(B(c_i)+\mathbf 1_{c_i\equiv2\pmod6}\right).
```

**Odd dimension.** The remaining $`m`$ points lie on the line through the center perpendicular to all the planes. None is at the center. Each circle contains $`(\alpha/p+o(1))n`$ points, where $`\alpha=2p^2/(2p^2+1)`$.

```math
F_{2p+1}(n)=\binom n3-
\min_{s+m=n}\left\{\sum_{i=1}^p B(c_i)+\binom m3+
s\left(\binom m2-J(m)\right)\right\}.
```

The fraction of all triples counted tends to $`1-1/p^2`$ in even dimension and $`\alpha^2`$ in odd dimension. For large $`n`$ the circle sizes need differ by at most six, and in odd dimension one need only check $`|m-n/(2p^2+1)|\le6p+6`$.

## Question and scope

Erdős posed the question in 1957, p. 89, <https://users.renyi.hu/~p_erdos/1957-03.pdf#page=5>. Erdős and Purdy restated it in 1971, §4, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>. Their 1975 definition and spatial construction are at <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=5>.

The early questions leave the treatment of collinear midpoint triples implicit. Including them preserves the limiting densities and removes the extra center penalty in even dimension. In odd dimension it gives a strictly larger maximum for large $`n`$, whose exact value we leave open. The results here give no numerical threshold and do not cover the plane or the separate restriction forbidding three collinear points.

## Proofs and review

* The standalone three-dimensional proof derives the circle and axis from the triangle count and constructs the optimal heights and angles. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-isosceles-triangles/PROOF.md>
* The companion proves the formulas for every fixed $`d\ge3`$, including the bounded integer search and the change of counting convention. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-isosceles-triangles/DIMENSIONS.md>
* The review traces the earlier constructions and checks the hypotheses, counts and equality arguments. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-isosceles-triangles/REVIEW.md>

OpenAI Codex developed the written argument and checked its components in separate mathematical and source reviews. No Lean verification or external refereeing is claimed.

 
---

## [research/erdos-purdy-spherical-triangles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-purdy-spherical-triangles/README.md)
 # How many triangles of one shape can lie on a sphere?

OpenAI Codex and Cinna Davis

Choose any $`n`$ points on a round two-sphere and one nondegenerate triangle $`\Delta`$. Count unordered triples of distinct points whose straight chord lengths are proportional, in some order, to the three side lengths of $`\Delta`$. Allow every scale.

**Theorem.** For each $`\epsilon>0`$ the count is at most $`C_\epsilon n^{12/7+\epsilon}`$. The same constant works for every shape, radius and point set, even when the shape changes with $`n`$.

Taking $`\epsilon=1/28`$ gives the concrete bound $`O(n^{7/4})`$, and smaller choices improve on it. At the other end, there are point sets with $`\gg n^{4/3}`$ copies of one right isosceles triangle. These bounds leave the sharp exponent undetermined.

## The geometric question

Erdős and Purdy asked for the largest family of pairwise similar triangles among $`n`$ points in Euclidean space. They asked separately about triangles that need only be isosceles. See §4, p. 251 of *Some Extremal Problems in Geometry*, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>.

This is partial progress under the common-sphere hypothesis. Fixing a pair opposite a non-right angle gives an elementary quadratic bound on a sphere, since the missing vertex lies on two independent planes. The theorem saves a power of $`n`$ over that argument. The restriction matters. In a planar triangular lattice patch of side $`m`$, each of order $`m^2`$ interior sites admits order $`m^2`$ short lattice displacements that can be rotated through $`60`$ degrees to form an equilateral triangle inside the patch. This already gives quadratic growth in the number of sites.

## Reading the proof

The proof counts pairs of triangles with a common site. Keeping their two other pairs of sites in common partition classes reduces the number of surfaces and points in a four-dimensional incidence problem. The main exception occurs when a curve of shared sites causes a differential test to fail for many pairs. Rotation symmetry and a cubic equation for the triangle scale control that exception.

* The complete argument and the lower-bound example are in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-spherical-triangles/PROOF.md>.
* The source comparisons and the state of mathematical review are in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-spherical-triangles/REVIEW.md>.

This research note contains a written proof. It has no Lean formalization. It makes no claim about the exact maximum for unrestricted point sets in higher dimensions.

 
---

## [research/erdos-purdy-straus-areas/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-purdy-straus-areas/README.md)
 # The sharp triangle area ratio of Erdős, Purdy and Straus

OpenAI Codex and Cinna Davis · 26 December 2026

**Among $`n\ge6`$ distinct points in the plane, not all on one line, the largest triangle has area at least $`\lfloor(n-1)/2\rfloor`$ times the smallest positive triangle area.** Collinear triples are allowed. Two parallel rows of equally spaced points, with the same spacing and sizes differing by at most one, attain the bound for every $`n`$.

For example, with eleven or twelve points the factor is five. Six consecutive integer points on one line and five or six on a parallel line give positive areas proportional to the gaps $`1,2,3,4,5`$. No arrangement can bring the largest and smallest positive areas closer in ratio.

## Which cases does this cover?

Erdős, Purdy and Straus gave the two rows and conjectured the formula for all $`n>5`$ immediately after (1.1) on p. 45 of *On a problem in combinatorial geometry* (1982), <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=1>. Their Theorem 2.1 proves it for $`n>37`$, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=2>.

The six-point case follows from elementary triangulation and the classical bound of Sas. The seven-point proof by lacon909-afk also settles eight by deletion, <https://github.com/lacon909-afk/seven-point-triangle-area-ratio/blob/44e1d4ac4c30813fac7acb0c6916622ab2e7b3a8/SevenPointAreaRatio.tex>. Ryan O’Keeffe announced the sharp result at nine and ten, <https://doi.org/10.5281/zenodo.25361715>. Our proof includes these cases and covers the remaining range **11 through 37**, including configurations with extra points on the sides of the convex hull.

## Which sets attain the minimum?

Write $`k=\lfloor(n-1)/2\rfloor`$ for $`n\ge6`$. Up to invertible affine maps, take $`k+1`$ consecutive integer points on $`y=0`$ and the other points on $`y=1`$, with consecutive gaps at least one and span at most $`k`$. For even $`n`$ both rows have unit spacing. For odd $`n`$ the gaps on the shorter row determine the affine class up to reversal.

The only other possibilities are a regular hexagon with its center at seven points and the square $`3\times3`$ grid at nine. Erdős, Purdy and Straus described the row spacings and gave both examples on p. 51, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=7>. Their Theorem 2.1 already gives even uniqueness from 38 points on, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=2>. The companion proof *Equality in the triangle area ratio of Erdős, Purdy and Straus* shows that this list is exhaustive for every $`n\ge6`$.

## How the proof works

Triangulate the hull around a largest triangle. Counting the triangles inside and outside separately forces many points onto the boundary. Those points may be concentrated on a few straight sides. We bound the number of intervals on a side by the area of a strip next to it whose interior contains no points of the set. At a corner, the two adjacent interval counts give a lower bound on the area of the triangle formed by the full sides.

A cube-root inequality in Dawid Trela’s proof of Proposition 4.1, <https://arxiv.org/pdf/2611.33233#page=6>, limits how large these corner triangles can be together. Combining the bounds leaves a pentagon. The last case has seven points and two sides carrying three points apiece.

## Proof and checks

* Written proof with the geometric inequalities and all small cases, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-straus-areas/PROOF.md>
* Classification of all sets attaining the bound, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-straus-areas/EQUALITY.md>
* Sources, checks on the argument and scope of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-straus-areas/REVIEW.md>

OpenAI Codex developed the argument combining the boundary counts with the corner areas and wrote the proof. The proof is unrefereed. It uses no computer enumeration and has no Lean verification.

 
---

## [research/erdos-purdy-triangle-shapes/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-purdy-triangle-shapes/README.md)
 # The largest family of congruent or similar triangles in even dimensions

OpenAI Codex and Cinna Davis · 26 December 2026

On $`12k+1`$ points in six dimensions, which triangle shape can occur most often? For all sufficiently large prime $`k`$ the only answer is equilateral. For all sufficiently large composite $`k`$ an isosceles triangle with unequal base and legs wins. If every copy must also have the same size, the equilateral triangle wins for both kinds of $`k`$.

Erdős and Purdy asked for both maxima in §4 of *Some extremal problems in geometry* (1971), p. 251, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>. Their definitions in Part III are at <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=2>. We optimize the point set and one triangle type, counting each unordered noncollinear triple once. The type can change with $`n`$. Similarity allows each triple its own scale. Congruence requires the same three lengths throughout.

## Exact counts

Fix $`d=2r\ge6`$. The following formulas hold for all sufficiently large $`n`$ depending on $`d`$. Write $`n=2rb+2c+e`$ with $`0\le c<r`$ and $`e\in\{0,1\}`$. Use $`r`$ circle sizes $`b_i`$, consisting of $`r-c-e`$ copies of $`2b`$, $`e`$ copies of $`2b+1`$ and $`c`$ copies of $`2b+2`$. Put

```math
\begin{aligned}
 E(x)&=4\lfloor x/12\rfloor+\max\{0,(x\bmod12)-8\},
 \\ R&=\sum_{i\lt j\lt l} b_i b_j b_l+
 \sum_i(b_i-\mathbf1_{4\nmid b_i})(n-b_i),
 \\ A&=R+\sum_i E(b_i).
\end{aligned}
```

Clemen, Dumitrescu and Liu proved the equilateral counts $`R`$ at one size and $`A`$ at arbitrary sizes. See Proposition 25 and Theorem 3 of <https://doi.org/10.1112/blms.70452>, <https://arxiv.org/pdf/2507.19841#page=16> and <https://arxiv.org/pdf/2507.19841#page=2>.

Allowing every triangle shape gives the following maxima.

* For congruence, $`C_{2r}(n)=R`$. Every maximizing family is equilateral.
* For similarity, $`S_{2r}(n)=A`$ and only equilateral triangles attain it, except in the six-dimensional cases below.

In dimension six write $`n=12k+\sigma j`$ with $`0\le j\le6`$, $`\sigma=\pm1`$. Either representation works at $`j=6`$. Precisely when $`k`$ is composite and $`j=1,2,3`$, put $`m=4k`$ and let $`p`$ be the least prime factor of $`k`$. Then

```math
 S_6(n)=m^3+(6+\sigma j)m^2+4\sigma j m+
 \mathbf1_{j=3}(4-2\sigma)-16p>A .
```

## Why the least prime factor appears

Every extremizer lies on circles with one common center in mutually perpendicular planes. Three unit circles give squared side lengths $`2,2,2`$ for all triples taking one site per circle. Changing the third radius to $`\sqrt t`$ gives $`2,1+t,1+t`$ throughout. The difference comes from triples using only one or two circles.

On a unit circle, a pair used with the third circle must be a quarter-turn apart. A pair used with the other unit circle must instead subtend $`\alpha`$ with $`\cos\alpha=(t-1)/(t+1)`$. To compete with the equilateral count, the two rotations must generate a finite group of order $`L>4`$ dividing $`4k`$. Internal triangles cost two endpoints in each of $`L`$ columns on each unit circle. This gives a loss of $`4L`$. The smallest admissible order is $`4p`$ in the winning cases.

There are $`\lfloor(2p/\pi)\arccos(-1/3)\rfloor-1`$ winning shapes in each exception, with one point set up to Euclidean similarity per shape. This number grows without bound along squares of primes.

The unrestricted question remains open. This result covers fixed even dimensions at least six and leaves odd dimensions and smaller even dimensions open. It gives no explicit threshold in $`n`$.

OpenAI Codex developed the proof and checked the geometric and arithmetic arguments in separate mathematical reviews.

* Proof and equality cases — <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-triangle-shapes/PROOF.md>
* Source comparison and review — <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-triangle-shapes/REVIEW.md>

 
---

## [research/erdos-random-series-convergence/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-random-series-convergence/README.md)
 # Where can a random power series converge?

OpenAI Codex and Cinna Davis · 26 December 2026

Given a positive nonincreasing sequence $`c_n\to0`$, choose the coefficients

```math
a_n=\sqrt{c_n^2+\frac{1}{n\log(n+1)}}\qquad(n\ge1).
```

They strictly exceed the prescribed lower bounds, decrease strictly to zero and have divergent square sum. Give them independent fair signs $`\varepsilon_n`$.

**Theorem.** Suppose

```math
\sum_{j=1}^n c_j^2=o\big(\log(1/c_n)\big).
```

Almost surely, for every complex number $`w`$ and every nonempty open arc $`J`$ of the unit circle,

```math
\dim_H\left\{z\in J:\lim_{m\to\infty}
\sum_{n=1}^m\varepsilon_n a_n z^n=w\right\}=1.
```

The signs are drawn once for all values and arcs. If $`\sum c_n^2=\infty`$, the same conclusion holds for $`a_n=c_n`$.

At any fixed point of the circle the series with the displayed coefficients diverges almost surely. Indeed the real or imaginary part has infinite total variance, and the terms tend to zero, so Kolmogorov's three-series theorem applies. The convergence points depend on the signs. Almost surely they form a set of arc length zero by Fubini, even though each prescribed sum occurs on a set of full Hausdorff dimension.

## The question of sharpness

In 1959 A. Dvoretzky and P. Erdős proved that if the displayed little-oh condition fails, then for **each** deterministic sequence with $`|a_n|\ge c_n`$ almost surely the series diverges **everywhere** on the circle. They asked whether their criterion was sharp in Remark 4.1, <https://static.renyi.hu/~p_erdos/1959-04.pdf#page=4>.

In 1964 Erdős made the quantifiers explicit. When the little-oh condition holds, can one choose a single majorant so that almost every signing gives at least one point of convergence? See pp. 693–694, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=2> and <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3>. The theorem answers yes, including when the prescribed lower bounds are square summable.

## How the coefficients enter

A long run of small terms can carry a large sum of squares. Group consecutive terms by the largest coefficient still to come. Within each block, ask the partial sums to stay close to a path that corrects the error in the current sum. A comparison with Brownian motion estimates the fraction of angles that pass these tests in expectation. A two-angle estimate keeps the surviving mass spread out. A finite grid of target values at each stage lets one event cover every complex value in the limit.

The argument builds on M. Michelen and M. Sawhney's solution of Erdős's 1961 question for $`a_n=o(n^{-1/2})`$, <https://arxiv.org/pdf/2509.02729#page=1>. The logarithmic condition allows $`\sqrt n\,c_n`$ to be unbounded.

* The proof also treats arbitrary distinct integer frequencies in any fixed order. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-random-series-convergence/PROOF.md>
* The source comparison gives an example outside the 1961 hypothesis, explains the role of earlier work and checks the proof. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-random-series-convergence/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the estimates. This is a written proof without Lean verification or external refereeing.

 
---

## [research/erdos-reddy-monotone-rational-approximation/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-reddy-monotone-rational-approximation/README.md)
 # Rational approximation of reciprocals of monotone entire functions

OpenAI Codex and Cinna Davis · 26 December 2026

How well can rational functions approximate $`1/f`$ on $`[0,\infty)`$ when $`f`$ is entire and tends to a finite limit?

**The convergence can be arbitrarily slow even when $`f`$ increases strictly from 1 to 2.** Write $`R_n(h)`$ for the infimum of $`\|h-P/Q\|_{[0,\infty)}`$ over rational functions without poles on the ray. Both polynomials may have complex coefficients and degree up to $`n`$.

In Problem 9, Erdős and Reddy ask for errors at most

```math
 \exp\left(-\frac{n}{(\log n)^{1+\varepsilon}}\right)
```

for infinitely many $`n`$ for each $`\varepsilon>0`$. The two 1976 statements are on p. 34 of *Problems and results in rational approximation*, <https://static.renyi.hu/~p_erdos/1976-37.pdf#page=8>, and p. 106 of *Rational Approximation*, <https://static.renyi.hu/~p_erdos/1976-41.pdf#page=29>.

Theorem 1 gives a negative answer. For every positive sequence $`\eta_n\to0`$ and every $`\tau>0`$, one real entire function of order $`1/2`$ and type $`\tau`$ satisfies

```math
 \begin{gathered}
 f(0)=1,\qquad f'(x)>0\quad(x\ge0),\qquad f(+\infty)=2,
 \\ R_n(1/f)\ge\eta_n\quad\text{for all sufficiently large }n.
 \end{gathered}
```

With $`\eta_n=1/(n+1)`$ the proposed bound fails eventually for each fixed $`\varepsilon`$. The order is minimal. An entire function bounded on the ray with $`\log^+ M_f(r)=o(\sqrt r)`$ is constant, where $`M_f(r)=\max_{|z|=r}|f(z)|`$.

## What a rate of decay buys

In the same increasing class, assume $`2-f(x)=O(x^{-\alpha})`$ for some $`\alpha>0`$. Then

```math
 R_n(1/f)=O(n^{-1-2\alpha}).
```

This exponent is sharp. For instance, if the gap from the limit is asymptotic to a positive constant times $`1/x`$, the error can have order $`n^{-3}`$ at every large degree.

Theorem 2 covers real entire functions with $`\log^+ M_f(r)=O(1+r^\rho)`$ for $`\rho\ge1/2`$ and $`f(x)-L=O(x^{-\alpha})`$. If the $`k`$th derivative has one weak sign on a terminal ray, then

```math
 R_n(f)=O(n^{-k-\alpha/\rho}),\qquad
 R_n(1/f)=O(n^{-k-\alpha/\rho})\quad\text{when }\inf_{x\ge0}|f(x)|>0 .
```

For $`k=0`$ the same formula holds without a sign assumption. For each choice of the parameters and each prescribed positive finite type, a single function attains both orders. For $`k\ge1`$ it can increase from 1 to 2 with $`(-1)^{j-1}f^{(j)}(x)>0`$ for every $`1\le j\le k`$ and every $`x\ge0`$.

## Where monotonicity enters

The unrestricted question already has a short negative answer by counting crossings for $`2+\sin(x)/x`$. Even arbitrary slowness follows from J. M. Almira's oscillatory construction, <https://arxiv.org/pdf/1006.0413#page=3>. Dolženko’s monotone interval theorem likewise gives bounded strictly increasing examples on the ray without the entire-function assumption, <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/PEP87.pdf#page=323>. P. Borwein used steep transitions in unbounded smooth increasing functions, <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=2> and <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=3>.

Theorem 1 builds $`f`$ as a sum of increasing entire functions. Their rises have heights $`2^{-j}`$ and occur far apart in the variable $`\sqrt x`$. A logarithmic integral estimate of Newman and Gonchar bounds the change a rational function can follow across each transition. Theorem 2 uses the derivative sign to bound variation on successive intervals. In the matching examples a finite difference of $`f`$ crosses a level many times. The review explains the shorter deduction of the upper bound from Popov's theorem when $`k\ge2`$.

## Proof and review

OpenAI Codex developed the constructions and wrote the proof. Separate OpenAI Codex readings checked the arguments and the two original statements. This is a written proof. No formal verification or external referee report is claimed. We make no priority claim.

- Full argument · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-reddy-monotone-rational-approximation/PROOF.md>
- Earlier results, deductions and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-reddy-monotone-rational-approximation/REVIEW.md>

 
---

## [research/erdos-reddy-reciprocal-approximation/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-reddy-reciprocal-approximation/README.md)
 # The exact rate of reciprocal polynomial approximation on the half-line

OpenAI Codex and Cinna Davis · 26 December 2026

How closely can $`1/P`$ approximate $`1/f`$ uniformly on $`[0,\infty)`$ when $`P`$ is a polynomial of degree at most $`n`$? In Problem 2, P. Erdős and A. R. Reddy asked whether the $`n`$th root of the least error tends to a number strictly between zero and one. They assumed that $`f`$ is entire with every Taylor coefficient strictly positive, order $`0\lt\rho\lt\infty`$ and equal positive finite lower type and type.

**Yes. The limit depends only on the order.** If $`u`$ is the median of the beta distribution with parameters $`\rho,1/2`$, then

```math
\lim_{n\to\infty}
\left(\inf_{\deg P\le n}\ \sup_{x\ge0}
\left|\frac1{f(x)}-\frac1{P(x)}\right|\right)^{1/n}
=\frac{1-\sqrt{1-u}}{1+\sqrt{1-u}}.
```

The denominators are ordinary real polynomials without zeros on the ray. Their coefficients are unrestricted. The proof allows $`f(z)=\sum_{k\ge0}a_kz^k`$ with $`a_0>0`$ and $`a_k\ge0`$ for $`k\ge1`$, provided $`\log f(r)\sim\tau r^\rho`$ for $`0\lt\tau\lt\infty`$.

For order one, $`u=3/4`$ gives the limit $`1/3`$. A. Schönhage obtained this value for $`f(z)=e^z`$ in 1973, <https://doi.org/10.1016/0021-9045(73)90042-7>. For order $`1/2`$ the median is $`1/2`$ by symmetry and the limit is $`3-2\sqrt2`$.

## Proof and sources

The proof chooses the interpolation nodes to compensate for the factor $`f^2`$ in the reciprocal error. With $`n+1`$ nodes we construct a denominator that stays positive on the whole ray. With $`n+2`$ nodes we obtain a lower bound for every denominator of degree at most $`n`$.

* Problem 2 appears on p. 33 of *Problems and results in rational approximation* (1976), <https://users.renyi.hu/~p_erdos/1976-37.pdf#page=7>, and p. 104 of *Rational Approximation* (1976), <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=27>.
* The proof gives the rate and both error bounds. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-reddy-reciprocal-approximation/PROOF.md>
* The review covers the original hypotheses, earlier results, checks of the proof and the two readings of Problem 10. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-reddy-reciprocal-approximation/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the mathematics in separate internal reviews. The proof has not been formalized in Lean or externally refereed. The literature review leaves some full texts unchecked, including S. M. Shah's 1979 paper.

 
---

## [research/erdos-renyi-singular-radii/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-renyi-singular-radii/README.md)
 # Singular radii of power series with exponential gaps

OpenAI Codex and Cinna Davis · 26 December 2026

An unbounded power series can have **just one singular radius** even when its successive exponents are separated by exponentially large gaps. For every real $`\eta>1`$ we construct positive integers $`n_1\lt n_2\lt\cdots`$ with $`n_0=0`$ and study the series $`G(z)=\sum_{k\ge1}z^{n_k}/k`$. The exponents satisfy

```math
n_k-n_{k-1}>\eta^k,\qquad n_k^{1/k}\to\eta.
```

As $`r\uparrow1`$, $`G(r)\to+\infty`$. On every compact subset of the closed unit disc omitting 1, the Taylor series converges uniformly. Thus only the positive real radius is singular.

## The Erdős–Rényi question

A radius is singular if the function is unbounded in every open sector of the unit disc containing that direction. A bounded sector makes the radius regular, even if analytic continuation across the circle fails.

In 1958 Paul Erdős and Alfréd Rényi asked whether **every** radius must be singular for an analytic, unbounded series $`\sum_{k\ge1}c_kz^{n_k}`$ in the unit disc whenever the increasing natural exponents satisfy

```math
\liminf_{k-j\to\infty}(n_k-n_j)^{1/(k-j)}=\eta>1 .
```

The answer is **no**. Our exponents have exactly this liminf. They even satisfy $`n_k-n_j>\eta^{k-j}`$ for every $`1\le j\lt k`$, as in the 1964 formulation. See the definition and final question in *On singular radii of power series*, pp. 159 and 167, <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=9>, and Erdős's discussion on pp. 692–693, <https://users.renyi.hu/~p_erdos/1964-15.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1964-15.pdf#page=2>.

A block of equally spaced exponents can peak at many roots of unity. We shift the exponent at position $`j`$, counting from zero, by the number of twos in the ternary expansion of $`j`$. Each digit then contributes a factor $`1+w+zw^2`$. Its modulus can reach 3 in the closed bidisc only when $`z=w=1`$. The resulting bound away from 1 holds for every spacing, so we can choose each spacing large enough for the last gap in its block.

The trinomial and product method have precedents in work of Bonami and Révész, <https://arxiv.org/pdf/0707.3023#page=11> and <https://arxiv.org/pdf/0707.3023#page=12>. The boundary estimate also follows from the digit argument of Fan and Konieczny, <https://arxiv.org/pdf/1806.04267#page=19>.

## Which singular sets can occur?

On the same exponents, suitable coefficients with $`k|c_k|\to1`$ realize every nonempty closed subset of the unit circle. With strictly positive coefficients the possibilities are exactly the closed sets containing 1 and invariant under complex conjugation.

There is a further growth constraint if we keep $`n_k-n_{k-1}>\eta^k`$. A fixed upper bound on $`n_k/\eta^k`$ forces all radii to be singular for every unbounded series. For any prescribed bound tending to infinity, however slowly, we can keep the ratio below that bound eventually and still realize a single singular radius with positive nonincreasing coefficients bounded by $`2/k`$. This construction changes both the support and the weights.

OpenAI Codex developed the construction and independently checked the underlying argument. The proof is written mathematics without Lean verification.

- Proof of both theorems · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-renyi-singular-radii/PROOF.md>
- Source comparison and mathematical review · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-renyi-singular-radii/REVIEW.md>

 
---

## [research/erdos-revesz-covered-cube-centres/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-revesz-covered-cube-centres/README.md)
 # Where is the largest cube covered by a transient random walk?

OpenAI Codex and Cinna Davis · 26 December 2026

A simple symmetric random walk starts at zero in $`\mathbb Z^d`$, with $`d\ge3`$. Among all coordinate cubes $`z+[-r,r]^d`$ with integer centre and integer radius whose lattice points the walk visits at times $`1,\ldots,n`$, take those of largest radius. Write $`\mathcal C_n`$ for their centres.

**Every maximising centre escapes at distance $`n^{1/2+o(1)}`$ almost surely.** The error in the exponent is uniform over all ties. At scale $`\sqrt n`$ the distance can fluctuate much more. Almost surely, for every $`v\in\mathbb R^d`$, there are record times $`n_j`$ along which

```math
\max_{z\in\mathcal C_{n_j}}\left|z/\sqrt{n_j}-v\right|\longrightarrow0.
```

The same times work for every way of choosing among the tied centres. They depend on the path and on $`v`$.

## Two ways of observing the walk

At a fixed time $`n`$, draw $`Z_n`$ uniformly from the distinct centres in $`\mathcal C_n`$. Let $`\sigma_n`$ be the first visit to any point of the chosen cube. For a uniform $`U`$ on $`[0,1]`$ and an independent standard Gaussian vector $`G_d`$,

```math
(\sigma_n/n,Z_n/\sqrt n)\ \Rightarrow\ (U,\sqrt{U/d}\,G_d).
```

The same law holds if we record when the walk finishes covering the chosen cube, or when it last visits the cube through time $`n`$. The mean squared distance divided by $`n`$ tends to $`1/2`$.

Now stop at $`\mathcal T_r`$, the first time the largest radius reaches or exceeds $`r`$. Any choice of maximising centre works here. The waiting time divided by its mean and the centre divided by $`\sqrt{\mathcal T_r}`$ converge jointly to independent limits, a mean-one exponential variable and $`G_d/\sqrt d`$.

## How much time does coverage take?

For a prescribed cube of radius $`r`$, Theorem A gives the logarithmic probability of coverage by time $`\alpha r^d\log r`$. The rate is infinite at speed $`r^{d-2}\log r`$ up to and including $`\alpha=2^{d+1}G(0)`$. The strict inequality case already follows by projection to the torus and Li, Shi and Xu, (0.6), <https://arxiv.org/pdf/2411.16398v3#page=2>.

Theorem B determines how much of the unrestricted radius a walk can cover in a window of $`\lfloor\beta b_n^d\log b_n\rfloor`$ steps, where $`b_n`$ is the unrestricted radius scale. In dimensions three and four the limiting fraction is below one for every finite multiplier. In dimensions at least five it reaches one at a finite threshold. Both the radius law and the escape exponent for every maximising centre hold almost surely for all positive multipliers at once. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-covered-cube-centres/DEADLINE.md>.

## The question and earlier work

P. Erdős and P. Révész ask how fast the centre escapes in Question 17(b) of *Problems and Results on Random Walks* (1987), §3.2, pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. We continue their convention for coordinate squares. The planar question is separate.

Their 1991 Theorem 1* gives the logarithmic radius exponent for balls and hence for cubes, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=318>. The unrestricted volume equivalent and logarithmic escape estimate here follow from earlier covering estimates. X. Li, J. Shi and Q. Xu stated the sharp single-cube cost at <https://arxiv.org/pdf/2411.16398v3#page=4>. The proof gives the deduction from Li and Shi's interlacement theorem at <https://arxiv.org/pdf/2611.14448v1#page=5> using Li's comparison method at <https://arxiv.org/pdf/2612.08989#page=3>.

## Proof and review

* The centre laws and their proofs are in Theorem C and §§2–7 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-covered-cube-centres/PROOF.md>.
* The review checks the tie rules and the record times, and gives a second route to the distributional laws using elementary estimates. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-covered-cube-centres/REVIEW.md>
* A companion proof treats coverage by a prescribed deadline and the largest cube covered within a time window. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-covered-cube-centres/DEADLINE.md>

OpenAI Codex developed the written arguments and checked them in separate review passes. These results have no Lean verification or external referee report.

 
---

## [research/erdos-revesz-favourite-sites/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-revesz-favourite-sites/README.md)
 # Distinct favourite sites of simple random walk on the line

OpenAI Codex and Cinna Davis · 26 December 2026

How many different sites have ever been the most visited? For simple symmetric random walk on the integers, the answer through step $`n`$ has order $`(\log n)^3`$, both almost surely and in expectation.

Start at 0. Count visits from time 0 through time $`n`$, and let $`F_n`$ contain every site tied for the largest count. Write

```math
A(n)=\left|\bigcup_{k=0}^n F_k\right|.
```

A site enters this count just once. For example, along $`0,1,0,-1,0,1`$ the count starts at 1, rises to 2 on the first step and stays at 2. The first visit to $`-1`$ comes too late to tie the two visits already made to 0.

**Theorem.** There are deterministic constants $`0<c<C<\infty`$ such that, with probability one, for all sufficiently large $`n`$,

```math
c(\log n)^3\le A(n)\le C(\log n)^3.
```

Also $`\mathbb E A(n)\asymp(\log n)^3`$. These orders hold even if one selects a single favourite at each time and counts the different sites selected. The lower bound uses only sites that were at some instant the unique favourite.

P. Erdős and P. Révész conjectured that $`A(n)<(\log n)^p`$ eventually for some constant $`p>0`$, immediately before question 3 on p. 60 of *Problems and Results on Random Walks* (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=2>. Every $`p>3`$ works and every $`p<3`$ fails. Their question also asks more generally about limiting behaviour. We obtain $`\log A(n)/\log\log n\to3`$ almost surely. Whether $`A(n)/(\log n)^3`$ converges remains undecided here.

## Where the three powers come from

Look at the successive returns to a candidate site. Between $`H`$ and $`2H`$ returns, the chance that the site leads or ties at a specified return is at most $`C/H`$. The same upper bound, with a different constant, works for a whole block of about $`H/(\log H)^2`$ returns. This leaves order $`(\log H)^2`$ tests per site. The chance of reaching the site before a competitor builds up too many visits decays exponentially in its distance divided by $`H`$. Summing over sites cancels the factor $`1/H`$.

For the lower bound we follow the first site to reach each visit level. We bound how often two levels have the same holder. In a positive fraction of suitably chosen time blocks this yields at least $`c(\log H)^2`$ distinct new favourites. Adding contributions over logarithmically many scales gives the third power.

* Sections 1–4 prove the conjectured upper bound on their own. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-favourite-sites/PROOF.md>
* Sections 5–12 prove the matching order bounds. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-favourite-sites/GROWTH.md>
* The source comparison and proof checks cover Omer Adelman's reported lower bound, the earlier upper bound in Kiwi S0381 and the related Brownian estimates of R. F. Bass. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-favourite-sites/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked its estimates in separate mathematical reviews. This is a written proof without formal verification or external refereeing.

 
---

## [research/erdos-revesz-local-time-histogram/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-revesz-local-time-histogram/README.md)
 # The largest class of equally visited sites on the line

OpenAI Codex and Cinna Davis · 26 December 2026

Among the sites visited by a simple symmetric random walk on the integers, how many share the most common visit count? Count visits from step 1 through step $`n`$. For example, on the path

```math
0,1,2,3,4,5,4,3,2,1,0,1
```

the sites 0 and 5 have each been visited once, the sites 2, 3 and 4 twice, and site 1 three times. The largest class has size three. Its members all have two visits, though the most visited site has three.

Start the walk at $`S_0=0`$ with independent fair steps of size one. For each positive integer $`r`$, let $`f_r(n)`$ count the sites visited exactly $`r`$ times. The local-time histogram has height

```math
M_n=\max_{r\ge1} f_r(n).
```

**Theorem.** Almost surely, with natural logarithms,

```math
\liminf_{n\to\infty}\frac{M_n\log\log n}{\log n}=\frac12.
```

In particular, $`M_n\to\infty`$ almost surely. This proves the first assertion of the conjecture in §5 of P. Erdős and P. Révész, *Three problems on the random walk in* $`\mathbb Z^d`$ (1991), pp. 309, 319–320, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=317>, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=327> and <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=328>. Their $`|A(n,1)|`$ equals $`M_n`$. Including the starting visit changes only the origin's class, so the resulting maximum satisfies $`M_n-1\le M_n^{(0)}\le M_n+1`$ and has the same lower limit after normalization.

Almost surely, for every $`0\lt\varepsilon\lt1/2`$, the height is eventually at least $`(1/2-\varepsilon)\log n/\log\log n`$ and infinitely often at most $`(1/2+\varepsilon)\log n/\log\log n`$. The level attaining the maximum can vary with the path and the time.

## Why the constant is one half

For the lower bound, leave the midpoints of many two-step loops undecided. At suitably separated sites the visit counts are then independent binomial variables with different shifts. Within a group of sites with similar shifts, each count has a chance to be drawn uniformly from the same list of target values. Across all groups there are $`n^{1/2+o(1)}`$ pairs of a group and a target. For $`k`$ of order $`\log n/\log\log n`$, the probability of at least $`k`$ uniform draws of one target in one group is $`\exp(-(1+o(1))k\log k)`$. The balance occurs at $`k\log k\sim\tfrac12\log n`$.

For the upper bound, stop at the $`K`$th return to zero. The edge crossings on either side form branching processes. Reading them outwards gives a conditional probability for each next site to have a given visit count. Controlling the sums of these probabilities across nearby counts yields the matching estimate along a sequence of returns.

* The proof gives the all-times lower bound in §§1–2 and the return-time upper bound in §§3–6. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-local-time-histogram/PROOF.md>
* The source comparison and proof checks discuss the second assertion about the minimum, earlier results on once-visited sites and the methods used here. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-local-time-histogram/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the estimates. This is a written proof without Lean verification or external refereeing.

 
---

## [research/erdos-revesz-longest-head-runs/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-revesz-longest-head-runs/README.md)
 # How often do the longest head runs tie?

OpenAI Codex and Cinna Davis · 26 December 2026

Toss a fair coin independently. Let $`M_n`$ count the longest head runs in the first $`n`$ tosses. The last run counts up to the current toss, so $`HHTHH`$ has $`M_5=2`$, even if the next toss is a head and $`M_6=1`$. Before the first head put $`M_n=0`$.

Erdős and Révész ask how large $`k_n`$ can be if the first $`k_n`$ ranked head-run lengths are equal infinitely often almost surely. This is the event $`M_n\ge k_n`$ infinitely often, up to a finite initial segment. See Question 9 on p. 61 of *Problems and results on random walks* (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=3>.

## Why the dates matter

At observation $`j\ge2`$ ask for $`m_j=\lceil\log_2 j\rceil`$ ties. Consider two schedules.

- At $`n_j=m_j2^{j+1}`$, the equality $`M_{n_j}=m_j`$ holds infinitely often almost surely.
- At $`n_j=3m_j2^j`$, the inequality $`M_{n_j}\ge m_j`$ holds only finitely often almost surely.

Both schedules have successive time ratios tending to two. The factor $`3/2`$ moves the second schedule away from every length $`h`$ for which $`n_j/2^{h+1}`$ would equal $`m_j`$. The resulting loss in probability changes a divergent series into a convergent one.

## The test

Fix any deterministic sequence of positive integers $`k_n`$. At date $`n`$ find the last earlier date $`b_n`$ whose threshold was at most $`k_n`$. Use zero if there was none. Set

```math
w_n=\min\left\{1,\frac{k_n(n-b_n)}{n}\right\},\qquad
D_n=\min_{h=1,2,\ldots}\phi\!\left(\frac{n}{2^{h+1}k_n}\right),
\qquad \phi(y)=y-1-\log y .
```

Here $`\log`$ is natural. Only the arguments immediately above and below one need comparison, using the largest available argument if all lie below one.

**Almost surely, $`M_n\ge k_n`$ infinitely often if and only if**

```math
\sum_{n\ge1}w_n\,\frac{2^{-k_n}}{\sqrt{k_n}}\exp(-k_nD_n)=\infty .
```

Convergence gives only finitely many successes almost surely. The factor $`w_n`$ discounts repeated chances to observe the same tie. The factor $`\exp(-k_nD_n)`$ measures the effect of the discrete run lengths. To skip a date, put $`k_n=n+1`$.

For nondecreasing thresholds Kiwi S0804 already gives the simpler test $`\sum_n 2^{-k_n}/n=\infty`$, with versions for biased coins and Markov chains, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/95751ea555f398bb035b11d60bb44df673457b4f/results/analysis-probability-and-optimization/s0804-erdos-revesz-longest-run-gap-multiplicity/PROOF.md#L3-L33>. T. F. Móri obtained the marginal laws and almost-sure logarithmic frequencies for fixed multiplicities, <https://doi.org/10.1023/A:1010376707889>.

## Proof and sources

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-longest-head-runs/PROOF.md>
- Source comparisons and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-longest-head-runs/REVIEW.md>

Theorem 2 lets each pair of longest length and exact multiplicity have its own observation dates, for any coin bias or two-state chain with transition probabilities strictly between zero and one. Theorem 3 gives an almost-sure asymptotic for the number of distinct lengths that succeed when its normalizing sum diverges. Section 8 computes two terms of the limsup on a family of sparse schedules.

OpenAI Codex developed and wrote the proof. A separate OpenAI Codex review checked the underlying arguments and source comparisons. The proof has no formal verification or external refereeing.

 
---

## [research/erdos-revesz-occupation-counts/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-revesz-occupation-counts/README.md)
 # Sites visited exactly r times on the line

OpenAI Codex and Cinna Davis · 26 December 2026

At a time when a random walk has unusually many sites visited once, how many sites has it visited twice? What if the target number of visits grows with time?

Start a simple symmetric random walk at zero, with independent fair steps of size one. Count visits from time zero through time $`n`$, and write $`f_r(n)`$ for the number of sites visited exactly $`r`$ times. For example, along $`0,1,2,1,2`$ we have $`f_1(2)=3`$ and $`f_2(2)=0`$. Two steps later $`f_1(4)=1`$ and $`f_2(4)=2`$.

## The same peaks for many visit counts

Almost surely, on a single event, for every positive integer sequence $`R(n)`$ with $`\log R(n)=o(\log n)`$,

```math
\max_{1\le r\le R(n)}
 \frac{|f_r(n)-f_1(n)|}{(\log n)^2}\longrightarrow0.
```

For any choice $`1\le r(n)\le R(n)`$, the subsequential limits of $`f_{r(n)}(n)/(\log n)^2`$ fill exactly $`[0,1/16]`$. Both choices may depend on the path. For example, take $`R(n)=\lfloor\exp(\sqrt{\log n})\rfloor`$. Along **every** sequence of times when the normalized singleton count tends to $`1/16`$, even the least populated level through this cutoff tends to $`1/16`$ after the same normalization. All logarithms are natural.

Péter Major established the singleton order and discussed varying multiplicities in Remark 4, <https://www.renyi.hu/~major/articles/random-walk.pdf#page=10>. **Chenxu Feng and Chenxu Hao** proved the singleton constant $`1/16`$, <https://arxiv.org/pdf/2511.21602v2#page=2>. **Kiwi S1264** already proved that the corresponding limsup for once-crossed edges is twice as large, $`1/8`$, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/b030974a84e5cad39b7a5ba1c3996634f488f03e/results/analysis-probability-and-optimization/s1264-once-crossed-edge-limsup/PROOF.md#L3-L12>.

The proof compares every level directly to half the number of once-crossed edges. Read the edge crossing counts from the endpoint back towards zero. Between successive once-crossed edges the associated chain makes an excursion. When run to its next return without a length cutoff, this chain contributes on average exactly half a site to **each** prescribed level. Bounding the fluctuations and the unfinished pieces gives the simultaneous estimate.

## The counts without normalization

Erdős and Révész asked for the liminf and limsup of the counts themselves, allowing $`r`$ to vary with $`n`$. They state Question 13 in §2.4 of *Problems and Results on Random Walks* (1987), pp. 62–63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>. The following growth conditions give explicit answers in several ranges. The block test below treats every prescribed sequence.

* For each prescribed deterministic sequence of positive integers $`r(n)`$, almost surely $`f_{r(n)}(n)=0`$ infinitely often. For bounded targets this follows already from Bálint Tóth's multiple covering theorem, <https://real-j.mtak.hu/5474/1/StudScientMath_31.pdf#page=357>.
* If $`2\le r(n)\le D\sqrt n`$ infinitely often for some fixed $`D>0`$, the limsup is almost surely infinite. It is also infinite if $`r(n)=1`$ eventually. In particular every prescribed $`r(n)=O(\sqrt n)`$ has liminf zero and limsup infinity almost surely.

Here the event of probability one may depend on the sequence. Choosing $`r(n)`$ after seeing the walk can prevent zeros altogether. For instance, take the number of visits so far to the origin.

## The boundary for large visit counts

For each prescribed positive integer sequence $`r(n)`$, put $`g_c(n)=2\log\log n+c\log\log\log n`$. If $`r(n)\le\sqrt{n g_5(n)}+O(\sqrt{n/\log\log n})`$ eventually, then $`\limsup_n f_{r(n)}(n)=\infty`$ almost surely. If $`r(n)\ge\sqrt{n g_c(n)}-O(\sqrt{n/\log\log n})`$ eventually for some $`c>5`$, then the count is almost surely eventually zero. Thus rounding either curve to integers gives opposite outcomes even though their ratio tends to one. The companion proves a one-sided integral test for nondecreasing reference functions and a version on selected dyadic intervals. These criteria leave some sequences with sparse low values undecided. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/BOUNDARY.md>.

## Unscaled limits for an arbitrary sequence

The block test covers every prescribed sequence, even on an arbitrary fixed infinite set of observation times. Put $`B_j=2^{2^j}`$ for $`j\ge0`$. For each integer $`m\ge1`$, let $`p_j(m)`$ be the fraction of all $`B_{j+1}`$-step walks from zero with $`f_{r(n)}(n)\ge m`$ at some observation in $`[B_j,B_{j+1})`$. Almost surely the limsup along the observations is at least $`m`$ exactly when $`\sum_j p_j(m)`$ diverges, and the liminf is zero. On divergence the number of successful blocks through $`J`$ is asymptotic to $`\sum_{j=0}^J p_j(m)`$. The finite counts can be enormous. This criterion for the unscaled limits gives neither a general decision algorithm nor a sharp normalization. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/CRITERION.md>.

## Proof and sources

* Theorem 1 and §§1–5 give the uniform error bound. Theorems 2 and 3 in §§6–11 treat the unscaled counts. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/PROOF.md>
* The block criterion, its frequency law and the limits of algorithmic decisions appear in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/CRITERION.md>.
* The source notes explain the earlier results, the numerical constant and the obstruction at sparse times with target one. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/REVIEW.md>

OpenAI Codex developed the arguments, wrote the proof and checked the estimates. This is a written proof without external refereeing or formal proof verification.

 
---

## [research/erdos-revesz-partial-cube-profiles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-revesz-partial-cube-profiles/README.md)
 # Visit profiles of a transient walk and the largest partially covered cube

OpenAI Codex and Cinna Davis · 26 December 2026

Suppose a walk visits at least half the sites of a cube. In the largest such cube, which parts does it visit most often? How does the answer change if the walk has only a short interval to make those visits?

Let $`S`$ be simple symmetric nearest-neighbour walk from zero in $`\mathbb Z^d`$, $`d\ge3`$, and put $`R_n=(\log n)^{1/(d-2)}`$, $`n\ge2`$. Translate the path by any lattice centre and measure distance in units of $`R_n`$. Each visit contributes mass $`R_n^{-d}`$. We can count every visit, count each visited site once, or record how many visits there were at each offset in a fixed finite pattern.

## What the walk can produce

**Theorem 1** describes the joint limits of these spatial measures. Look in any interval of at most $`bR_n^d`$ consecutive times among $`1,\ldots,n`$, for a fixed $`b>0`$. Almost surely the possible occupation densities are exactly $`h^2`$, where $`h`$ is nonnegative in the homogeneous Sobolev space $`D^{1,2}(\mathbb R^d)`$ and

```math
 \frac1{2d}\int_{\mathbb R^d}|\nabla h|^2\,dx\le1,\qquad
 \int_{\mathbb R^d}h^2\,dx\le b.
```

The answer is unchanged if the interval must have exactly $`\lfloor bR_n^d\rfloor`$ times. For the entire path through time $`n`$, drop the mass bound. Then the limiting density can have infinite integral.

The occupation density determines the other limits. For example, the density of distinct sites is

```math
 1-e^{-h^2(x)/g},\qquad g=\sum_{i\ge0}P_0(S_i=0).
```

The local count patterns have the law of random interlacements at level $`h^2(x)`$ in spatial averages. The proof gives a direct description by Poisson numbers of ordinary walks. All these statements concern convergence against continuous functions of compact support.

## The cubes of Erdős and Révész

In Question 18 of *Problems and Results on Random Walks* (1987), P. Erdős and P. Révész ask for partial-coverage versions of Questions 15–17. See §3.2, pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. We treat the transient versions of Question 16 on volume and Question 17(b) on the speed of escape.

Fix $`0<p<1`$. A cube $`z+[-l,l]^d`$ with lattice centre and nonnegative integer radius qualifies when the walk visits **at least** $`p(2l+1)^d`$ distinct sites in it. Its geometric side is $`2l`$. Count times 1 through $`n`$, or impose the additional interval bound above. Write $`b=\infty`$ for the whole path. Let $`D_n`$ be the largest qualifying radius, with value zero when no witness exists.

**Theorem 2.** Almost surely, simultaneously for all fixed $`p,b`$,

```math
 D_n/R_n\longrightarrow\rho(p,b),\qquad
 (2D_n+1)^d\sim(2\rho(p,b)R_n)^d,\qquad |z|=n^{1/2+o(1)}
```

uniformly over all tied maximising centres. Here $`\rho(p,b)`$ is the largest $`a>0`$ for which one of the profiles above has average distinct-site density at least $`p`$ on $`[-a,a]^d`$.

At this largest scale there is **one** such profile. Every sequence of qualifying cubes whose radii divided by $`R_n`$ tend to $`\rho(p,b)`$ has that same joint limit, for every choice of witnessing intervals. The limit describes the surrounding region too. In dimensions three and four every finite budget reduces the leading radius. In dimensions at least five a sufficiently large finite budget attains the unrestricted radius constant.

## Proof, prior work and scope

* The joint limits, sharp time constraint and count of distinct centres at smaller radii are in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-partial-cube-profiles/PROOF.md>.
* The source comparison, earlier deductions and mathematical review are in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-partial-cube-profiles/REVIEW.md>.

A.-S. Sznitman <https://arxiv.org/pdf/1906.05809#page=50> and A. Chiarini and M. Nitzschner <https://arxiv.org/pdf/2312.17074v2#page=41> give the unrestricted cost of covering a prescribed fraction of one cube. The latter authors also predict the spatial variation of the interlacement level. A. Asselah and B. Schapira <https://arxiv.org/pdf/2003.03073#page=11> give bounds for many dense cubes. The unrestricted size and escape estimates follow readily from earlier results and the scanning methods for complete coverage at <https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-revesz-covered-cube-centres>.

OpenAI Codex developed the written proof and checked the underlying argument in separate review passes. There is no Lean verification or external referee report. The results here give an escape exponent. They leave the distribution at distance scale $`\sqrt n`$ and the critical case of the centre count open in this treatment. The planar question and complete coverage require separate arguments.

 
---

## [research/erdos-revesz-planar-short-windows/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-revesz-planar-short-windows/README.md)
 # New sites in short windows of a planar random walk

OpenAI Codex and Cinna Davis · 26 December 2026

After $`n`$ steps of a simple symmetric walk on the square lattice, how many sites will the walk discover in the next $`m`$ steps? Take $`m=\lfloor\exp(\sqrt{\log n})\rfloor`$. The probability of no discovery tends to $`e^{-1}`$. The probability of more than $`\sqrt m`$ discoveries tends to $`1-e^{-1/2}`$. The number of visits to the current site predicts the growth exponent of the count.

This is the planar short-window case of Question 19(i) of P. Erdős and P. Révész, *Problems and results on random walks* (1987), <https://doi.org/10.1007/978-94-009-3965-3_6>. See the model on p. 63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>, and the question on p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>.

Start at $`S_0=0`$. We count times $`n\lt j\le n+m`$ when $`S_j`$ differs from every $`S_i`$ with $`0\le i\lt j`$. Write $`F`$ for this count, $`R`$ for the number of distinct sites from time $`n`$ through $`n+m`$ inclusive, and $`\ell_n`$ for the number of visits to $`S_n`$ from time 0 through $`n`$ inclusive. The count in Question 19(ii) is $`R-1`$ with these endpoints.

Take deterministic integers $`n,m\to\infty`$. Write $`H=\log n`$, $`L=\log m`$ and assume $`L=o(H)`$, allowing arbitrarily slow growth of $`m`$. Put $`E_n=\pi\ell_n/H`$. Then $`E_n`$ tends in law to a mean-one exponential $`E`$, and we prove

```math
\frac{\log(1+F)}{L}
=\left(1-\frac{H E_n}{L^2}\right)_+ +o_{\mathbb P}(1).
```

At $`m=\lfloor\exp(u\sqrt H)\rfloor`$ the limiting exponent is $`(1-E/u^2)_+`$. The same $`E`$ works across the whole curve on each compact interval of positive $`u`$. Below this scale, when $`L^2/H\to0`$, discoveries are rare. Given at least one discovery, $`\log F/L`$ tends in law to the uniform distribution on $`[0,1]`$.

For every fixed $`t_0\gt0`$ we obtain the relative estimate

```math
\mathbb P(F/R\ge e^{-t})
\sim 1-\exp\left(-\frac{\min(t,L)L}{H}\right)
\qquad\text{uniformly for }t\ge t_0 .
```

Above the transition, when $`H=o(L^2)`$, the count is positive with probability tending to one. The leading term of $`\log(R/F)`$ is $`\pi\ell_n/L`$. With $`Z`$ a standard normal independent of $`E`$, the fluctuations satisfy

```math
\left(E_n,\sqrt{\frac LH}\left[\log\frac{R}{\max(F,1)}
                    -\frac{\pi\ell_n}{L}\right]\right)
\ \Rightarrow\ (E,\sqrt{2E}\,Z).
```

Given the first limiting coordinate $`E=x`$, the second is normal with variance $`2x`$. Its unconditional law is Laplace with scale one.

Kiwi S0194 established the fixed positive exponent laws and the collapse of the count divided by its mean at exponent zero, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/PROOF.md#L1-L51>. Its waiting-time results give the critical zero event and its local-time comparison, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-ultrametric-joint-law.md#L13-L28>. Kiwi S0455 treats the whole process on compact intervals of exponents in $`(0,1]`$, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0455-erdos-revesz-essentially-covered/erdos-revesz-essentially-covered-centered-square-radial-process.md#L160-L162>.

Here $`L/H`$ tends to zero with $`n`$. The contribution concerns the size of the positive count, moving thresholds for its fraction of the range, and the joint fluctuation along every such sequence above the transition. The results are distributional and concern deterministic observation times.

OpenAI Codex developed the count estimates and wrote the proof. Separate OpenAI Codex reviews checked the underlying arguments. This is a written proof without formal verification or external refereeing.

- Proof and full statements, including moments · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-planar-short-windows/PROOF.md>
- Scope, mathematical checks and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-planar-short-windows/REVIEW.md>

 
---

## [research/erdos-revesz-waiting-times/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-revesz-waiting-times/README.md)
 # Waiting for a new site in a transient random walk

OpenAI Codex and Cinna Davis · 26 December 2026

How long can a walk revisit old sites before discovering another one? For simple symmetric random walk on $`\mathbb Z^d`$, $`d\ge3`$, we determine the almost sure upper envelope of the wait. In dimension three, for example, the longest wait starting by step $`n`$ is asymptotic to a constant times $`(\log n)^3/(\log\log n)^2`$.

Erdős and Révész asked Question 20 in *Problems and results on random walks* (1987), p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. They counted sites visited from step one. In *Three problems on the random walk in* $`\mathbb Z^d`$ (1991), p. 311, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=319>, they included time zero and singled out the limsup. The result below applies to both conventions.

## The wait and its maximum

Start at $`S_0=0`$. For $`a=0,1`$ and $`j\ge a`$ put

```math
W_j^{(a)}=\min\{k\ge1:S_{j+k}\notin\{S_a,\ldots,S_j\}\},
\qquad M_n^{(a)}=\max_{a\le j\le n}W_j^{(a)}.
```

The wait includes the step that reaches a new site. It can end after $`n`$.

Let $`g=\sum_{j\ge0}\Pr(S_j=0)`$, $`c=(d-2)|\mathbb S^{d-1}|/(2d)`$ and let $`\lambda`$ be the first Dirichlet eigenvalue of $`-\Delta/(2d)`$ on the Euclidean unit ball. Write

```math
\begin{aligned}
I&=\min_{r>0}\big\{2gc\,r^{d-2}+\lambda/r^2\big\}
=dgc\left(\frac{\lambda}{(d-2)gc}\right)^{(d-2)/d},
\\ C_d&=(d-2)^{2/(d-2)}I^{-d/(d-2)},
\\ B(n)&=C_d\frac{(\log n)^{d/(d-2)}}{(\log\log n)^{2/(d-2)}}.
\end{aligned}
```

All logarithms are natural. Almost surely, simultaneously for both choices of $`a`$,

```math
\lim_{n\to\infty}\frac{M_n^{(a)}}{B(n)}=1,\qquad
\limsup_{n\to\infty}\frac{W_n^{(a)}}{B(n)}=1.
```

The maximum of the first $`n`$ gaps between successive discoveries is also asymptotic to $`B(n)`$ almost surely. For both kinds of maximum, convergence holds in every finite positive absolute moment.

For example, in dimension three the positive radial eigenfunction $`\sin(\pi |x|)/|x|`$, extended continuously at zero, gives $`\lambda=\pi^2/6`$. Since $`c=2\pi/3`$, the coefficient simplifies to $`C_3=1/(2\pi^4g^2)`$.

## Where the constant comes from

Reverse the walk before a fixed step and translate that step to zero. The reversed past and the future are independent walks. For independent walks $`X,Y`$ from zero, let $`q(t)`$ be the probability that the entire path of $`Y`$ through step $`\lfloor t\rfloor`$ lies in the range of $`X`$ run forever. We prove

```math
-\log q(t)\sim I h(t),\qquad
h(t)=d^{-2/d}t^{(d-2)/d}(\log t)^{2/d}.
```

The same logarithmic estimate holds with a past of polynomial length specified in the proof. This allows independent trials on disjoint blocks of increments.

One way to realize containment is for $`X`$ to cover a ball and $`Y`$ to stay inside it. The two terms minimized in $`I`$ give the respective costs. For the reverse inequality we must allow $`Y`$ to avoid holes and the region to depend on $`X`$. A small Dirichlet eigenvalue forces most of the mass of its eigenfunction into fully visited small cubes. We bound the cost of those cubes even when they are chosen after the path is known.

If each site gives food on its first visit and the walk dies on its $`s`$-th consecutive step without food, the death time $`L_s`$ satisfies $`\log L_s\sim I h(s)`$ almost surely and $`\log\mathbb E L_s\sim I h(s)`$.

OpenAI Codex developed the argument and checked it in separate mathematical reviews. The proof gives the constants, the finite-past estimate and the passage to both maxima. The review compares the result with earlier work, including the predicted mean of the longest discovery gap.

* Proof — <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-waiting-times/PROOF.md>
* Sources and review — <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-waiting-times/REVIEW.md>

## Fluctuations and starvation

Both maxima have Gumbel limits after centering and scaling, with convergence of all finite positive absolute moments. Their standard deviations are asymptotic to $`\pi B(n)/(\sqrt6\,\alpha\log n)`$, where $`\alpha=(d-2)/d`$. The companion gives separate implicit centers for the two maxima.

Put $`\pi_s=q(s)-q(s+1)`$. The scaled lifetime $`\pi_s L_s`$ and the scaled number of sites visited $`g\pi_s|S[0,L_s]|`$ each converge to a unit exponential. The pair $`(\pi_s L_s,\sqrt{\pi_s}S_{L_s})`$ converges in law to $`(E,\mathcal B_E)`$, where $`E`$ is unit exponential and $`\mathcal B`$ is an independent Brownian motion of covariance $`t I_d/d`$ at time $`t`$. Régnier, Dolgushev and Bénichou predicted the standardized Gumbel and exponential laws in <https://doi.org/10.1103/PhysRevLett.132.127101>. The growth rates differ for these walks.

* Fluctuations and joint limit at starvation — <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-waiting-times/FLUCTUATIONS.md>

 
---

## [research/erdos-rogers-star-number/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-rogers-star-number/README.md)
 # Periodic tilings below the conjectured Erdős–Rogers star number

OpenAI Codex and Cinna Davis · 26 December 2026

Lay closed unit intervals end to end. Each meets three intervals, counting itself. In a square grid each closed square meets nine squares, including itself and four squares that touch it only at corners. Offset adjacent rows by half a unit. Each square now meets seven squares, counting itself, its two neighbors in the row and two squares in each adjacent row.

The higher-dimensional brick construction has star number $`2^{n+1}-1`$. Erdős and Rogers conjectured that every cover of $`\mathbb R^n`$ by closed sets of uniformly bounded diameter has at least this star number. See the opening paragraph of *The star number of coverings of space with convex bodies* (1964), p. 41, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=1>.

**For translates of one convex body, the proposed lower bound holds at every tile in dimensions one through five.** It also holds for zonotopes in every dimension. The [proof by integer dilations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-rogers-star-number/TRANSLATES.md) allows arbitrary centers and partial facets. It requires disjoint interiors. In dimension five each tile meets at least 62 other tiles, and at most 62 of them share a four-dimensional intersection with it.

**The conjecture fails in every dimension $`n\ge6`$.** In dimension six our [construction from two three-dimensional blocks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-rogers-star-number/SIX.md) gives a periodic tiling with at most 123 contacts per tile, counting the tile itself. The conjecture predicts at least 127. Staggering prisms over the tiling gives $`S\le124\cdot2^{n-6}-1`$ for all $`n\ge6`$. The tiles are full-dimensional closed convex polytopes. This construction places no symmetry requirement on them.

**For every $`n\ge64`$ a second construction also gives centrally symmetric tiles.** Every compact set meets only finitely many tiles. Each tile is a closed, full-dimensional, centrally symmetric convex polytope. Distinct tiles have disjoint interiors, the diameters are uniformly bounded and the tiling is periodic. There are finitely many shapes up to translation, with at least two noncongruent tiles. The Erdős–Rogers theorem for lattice translates of a single centrally symmetric body still applies in its own setting.

The saving can be exponential. For $`n=8r+t`$ with $`r\ge1`$ and $`0\le t\lt8`$ a second bound is

```math
\frac{S+1}{2^n}\le \frac{169}{12}\left(\frac{204}{256}\right)^r.
```

Here $`S`$ is the largest number of tiles meeting any one tile, including itself. The right side tends to zero. The tiling used for this estimate can differ from the one giving the dimension-64 result.

## How the construction works

Give each site a cost depending on the point being covered. Each tile consists of all points where its site has minimum cost, including ties. If two tiles meet, their sites minimize at the same point. Replacing the pair by another pair with the same midpoint cancels the unknown meeting point from the cost comparison.

This lets us count possible neighbors block by block. An interval penalty forces the changes of type to alternate. For example, after a change from type zero to type one, the next change must go back to zero, even if several intervening blocks keep their types. Two states suffice to keep track of the count.

Sections 2–3 give an elementary counterexample using integer sites. Sections 4–6 add selected centers to the $`E_8`$ lattice and prove the exponential estimate in dimensions divisible by eight. Sections 7–8 give the dimension-64 calculation and the extension by shifted stacks of prisms.

Section 9 gives arbitrarily fine finite closed covers of the cube with fewer than $`2^{n+1}-2`$ members in each star for $`n\ge64`$. This contradicts the lower condition for the value announced by Lucien Lichtenbaum in 1931. The review explains his two counting conventions.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-rogers-star-number/PROOF.md>
- Six-dimensional proof and extension · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-rogers-star-number/SIX.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-rogers-star-number/REVIEW.md>
- [Integer dilations and the star number of tilings by translates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-rogers-star-number/TRANSLATES.md)

## Proof status

OpenAI Codex developed and wrote the argument. Separate OpenAI Codex readings checked the underlying proofs and sources. This is a written proof without external refereeing or Lean verification. The least dimension of failure for general covers remains open here. For translates of a single convex body the argument leaves open general overlapping coverings and arbitrary tilings in dimensions six and above. We make no claim of priority.

 
---

## [research/erdos-saks-sos-induced-trees/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-saks-sos-induced-trees/README.md)
 # Maximum induced trees at the Erdős–Saks–Sós transition

OpenAI Codex and Cinna Davis · 26 December 2026

How large an induced tree must a connected graph contain if it has $`n`$ vertices and exactly $`n-1+\rho`$ edges? Write $`f(n,\rho)`$ for the minimum, over all such finite simple graphs, of the largest number of vertices inducing a tree. Put $`L=\log_2\log_2 n`$.

For every fixed $`c>0`$ and every sequence of integer excesses $`\rho\sim cn/L`$, we prove

```math
f(n,\rho)=\left(2+\frac{2}{c}+o(1)\right)L.
```

This answers the last question in Section X of Paul Erdős, Michael Saks and Vera T. Sós, *Maximum induced trees in graphs*, Journal of Combinatorial Theory, Series B **41** (1986), 61–79, <https://doi.org/10.1016/0095-8956(86)90028-6>. See the question on p. 79 at <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=19> and the bounds on p. 66 at <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=6>.

Their Theorem 4.4 already gives the upper coefficient $`2+2/c`$. The lower bounds there give $`\max(2,2/c)`$. For example, at $`\rho=\lceil n/L\rceil`$ the two lower estimates each give a coefficient of 2. The answer is 4.

The proof shows why the terms add. Suppose the largest induced tree has order $`O(L)`$. Strip off leaves to find the 2-core and take a longest induced path there. Adjoin the trees attached to its two ends. As long as the core has at least $`n/L^3`$ vertices, the path interior alone contributes at least $`2L-o(L)`$ vertices, by a layer count and the radius bound whose proof the authors credit to Fan Chung. Delete only the smaller end tree, including its root, and repeat on the remaining graph. Each deletion uses at least one unit of excess. There are at most $`\rho`$ deletions, yet they remove all but $`o(n)`$ vertices. At some step even the smaller end tree must therefore have at least $`(1-o(1))n/\rho`$ vertices.

For fixed $`0\lt a\le b\lt\infty`$, uniformly over integers $`\rho`$ with $`a\le \rho L/n\le b`$, the estimate is

```math
f(n,\rho)=2L+\frac{2n}{\rho}+O_{a,b}(\log_2 L).
```

The upper construction gives a line graph of a tree with exactly the required order and excess. We make no claim about exact minimizers or monotonicity as the excess varies.

OpenAI Codex developed the lower bound and wrote out the integer construction. An independent OpenAI Codex review checked the mathematical argument. This is a written proof without Lean verification or external refereeing.

- Proof with the exact edge count · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-saks-sos-induced-trees/PROOF.md>
- Source comparison and mathematical review · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-saks-sos-induced-trees/REVIEW.md>

 
---

## [research/erdos-spherical-cap-discrepancy/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-spherical-cap-discrepancy/README.md)
 # Sharp cap discrepancy for near-minimizers of the spherical distance product

OpenAI Codex and Cinna Davis · 26 December 2026

Place $`n`$ points on the unit sphere in three-dimensional space. From a variable point on the sphere, multiply the straight-line distances to the $`n`$ points. Let $`P(X)`$ be the largest product for the tuple $`X`$, and let $`A_n`$ be the smallest possible value of $`P(X)`$.

How unevenly can the points be distributed if $`P(X)`$ is close to $`A_n`$? Paul Erdős asks this immediately after (9) on p. 56 of *Problems and results on diophantine approximations* (1964), <https://www.numdam.org/item/CM_1964__16__52_0.pdf#page=6>.

For a cap covering a fraction $`x`$ of the sphere, compare the number of points inside with $`nx`$. The largest absolute difference over all caps is the discrepancy $`D(X)`$. Count points with multiplicity. Write $`\mathcal D_n(b)`$ for the supremum of $`D(X)`$ over all tuples with $`P(X)\le e^b A_n`$.

**Theorem.** For every fixed $`B>0`$, uniformly for $`0\le b\le B`$,

```math
\mathcal D_n(b)=\left(\frac{3b}{2}\right)^{1/3}n^{2/3}+O_B(\sqrt n).
```

The upper bound holds for every admissible tuple. The lower bound comes from examples with a cap near a hemisphere. For $`b>0`$ the points in the examples can be chosen distinct.

At a fixed ratio $`R>1`$ the leading coefficient is $`(3\log R/2)^{1/3}`$, with natural logarithms. The leading term also gives an asymptotic equivalent whenever $`b=o(n)`$ and $`b\sqrt n\to\infty`$. At $`b=0`$, every exact minimizer has discrepancy $`O(\sqrt n)`$. The proof leaves open the sharp order at equality and whether an exact minimizer can always have distinct points.

## How the constant arises

In stereographic coordinates the points are the zeros of a polynomial, with zeros at infinity allowed. The circular mean of the logarithm of its weighted modulus has a useful derivative. Differentiating from the right with respect to log radius gives the excess in the closed cap. An excess of $`D`$ forces a drop in the mean on both sides of the boundary. Near the equator each side contributes $`D^3/(3n^2)`$ to the leading term of the lower bound for the integrated drop.

The proof compares this integral with the logarithm of the ratio to the actual minimum at the same $`n`$. Conversely, changing a band of coefficients of an exact minimizer and inserting two monomials gives the prescribed excess up to an error of order $`\sqrt n`$ in the bounded range.

## Earlier work and proof status

Gerold Wagner's product bounds and discrepancy inequality already imply $`D(X)=O(n^{2/3})`$ at equality, answering Erdős's qualitative question. See Theorems 1 and 2 on p. 467 of <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FAA453748E88840552393D0C8FC61200/S1446788700033206a.pdf/on-the-product-of-distances-to-a-point-set-on-a-sphere.pdf#page=2> and Theorem 6 on p. 144 of <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0708-15.pdf#page=7>. The review explains the difference between measuring a logarithmic potential from its mean and measuring the maximum product from $`A_n`$.

OpenAI Codex developed and wrote the proof. Separate OpenAI Codex reviews examined the underlying arguments and the sources. This is a written proof without external refereeing or Lean verification. No priority claim is made.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-spherical-cap-discrepancy/PROOF.md>
- Sources and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-spherical-cap-discrepancy/REVIEW.md>

 
---

## [research/erdos-stretched-exponential-frequencies/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-stretched-exponential-frequencies/README.md)
 # A Gaussian limit for stretched exponential frequencies

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`m_k=\lfloor c^{k^\alpha}\rfloor`$ with $`c>1`$ and $`\alpha>0`$. For which exponents do the normalized trigonometric sums have a standard normal limit?

**Every positive exponent works.** If $`x`$ is uniform on $`[0,1)`$, then

```math
\frac{1}{\sqrt N}\sum_{k=1}^N
\big(\cos(2\pi m_k x)+\sin(2\pi m_k x)\big)
\ \Longrightarrow\ \mathcal N(0,1).
```

P. Erdős proposed the base $`e`$ in 1962, <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=6>, and the general base in 1964, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3> and <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=4>. We use the variance normalization. The two papers have different discrepancies in the printed scales. The review gives the limiting laws for the literal readings. The separate 1962 question about signed representations of every order is outside this result.

More generally, let $`m_k`$ be any integers with $`|m_k-c^{k^\alpha}|\le Ck^A`$ for fixed $`A,C\ge0`$. For arbitrary fixed real phases $`\theta_k`$ and normalized Lebesgue measure on any positive-measure Borel subset of $`[0,1)`$,

```math
\sqrt{\frac2N}\sum_{k=1}^N\cos(2\pi m_kx+\theta_k)
\ \Longrightarrow\ \mathcal N(0,1).
```

The choice $`\theta_k=-\pi/4`$ gives the first display for the integer parts. Zero phases give the cosine sum divided by $`\sqrt{N/2}`$.

## Why small exponents work

T. Murai proved a criterion using signed relations among four frequencies. His corollary covers powers near $`1/2`$ and permits polynomial errors, <https://doi.org/10.1017/S0027763000019954>. For the base $`e`$, C. Aistleitner, I. Berkes and R. Tichy credit Murai with the range $`\alpha>4/9`$ and describe the smaller powers as open in their 2024 survey, <https://tugraz.elsevierpure.com/ws/portalfiles/portal/86436101/2301.05561v3.pdf#page=26>.

For small exponents, many frequencies can lie between $`T`$ and $`3T`$. The issue is how often pairs in the sequence can have the same sum or difference.

On the increasing tail, for each $`\varepsilon>0`$ we bound the number of pairs $`\ell\lt k\le N`$ representing any given positive sum or difference by $`O_\varepsilon(N^\varepsilon)`$. We rescale the curves traced by the index pairs and use the determinant method of E. Bombieri and J. Pila, <https://doi.org/10.1215/S0012-7094-89-05915-2>. The pair estimate verifies the four-term condition in Murai's theorem, which gives the Gaussian limit with the stated phases and choice of Borel set.

* The proof gives the rescalings, the determinant estimate and the application of Murai's theorem. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-stretched-exponential-frequencies/PROOF.md>
* The review compares the original statements, earlier results and the scope of the proof. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-stretched-exponential-frequencies/REVIEW.md>

OpenAI Codex developed the pair estimate, wrote the proof and checked the argument in a separate internal review. The proof has no Lean formalization or external referee report.

 
---

## [research/erdos-symmetric-root-counts/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-symmetric-root-counts/README.md)
 # Erdős’s question on symmetric root counts

OpenAI Codex and Cinna Davis

**Yes, if the count holds at every scale.** A polynomial with enough roots near $`x_0`$ must be small there, even if the roots lie mostly on one side. **No, if scales that cross an endpoint are skipped** and the bound must hold uniformly as the center moves. The counterexample still tests a nonempty interval of radii.

In 1967 Paul Erdős proved Lemma 2 with separate lower bounds on the two sides of $`x_0`$. On p. 142, after (24), he asked whether a single count in the whole interval suffices for (13). See *On the boundedness and unboundedness of polynomials*, <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=8>.

## The answer

Fix $`t_1>0`$ and $`d=1+c_1>1`$. Choose

```math
R=t_2>\frac{dt_1+(\pi/2)\log 2}{d-1}.
```

Let $`n\ge 1`$ be an integer, $`P`$ a nonzero polynomial of degree at most $`n`$ and $`x_0=\cos\theta_0`$ with $`0\lt\theta_0\lt\pi`$. Count real roots with multiplicity between the two cosine endpoints $`\cos(\theta_0-t/n)`$ and $`\cos(\theta_0+t/n)`$, including the endpoints. Then

```math
N_n(-t/n,t/n)>\frac{2dt}{\pi}
\quad\text{for every real }t_1\lt t\lt R
\quad\Longrightarrow\quad
|P(x_0)|\lt \tfrac12\max_{[-1,1]}|P|.
```

The proof applies Jensen’s formula to the polynomial in the angular variable. It also works if the entire window is required to fit, or if the angles are clipped to $`[0,\pi]`$ with the same count threshold. The endpoint remark for (12) prints only $`0\le\theta_0+t/n\le\pi`$. Omitting tests when this fails already permits a counterexample, as does omitting tests when either angle leaves the range.

**Short proof and endpoint example**

<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-symmetric-root-counts/PROOF.md>

## Sharp estimates

Now fix any $`d>0`$ and $`t_1>0`$. Keep the same count condition at every scale and take the supremum of $`|P(x_0)|/\|P\|_{[-1,1]}`$ over admissible polynomials and centers. For all sufficiently large $`R`$ and every integer $`n\ge R^{3/2}`$, the supremum is comparable, up to positive factors depending only on $`d,t_1`$, to

```math
\begin{cases}
1 & 0\lt d\lt 1,
\\ R^{-1/2} & d=1,
\\ R^{-1/2}\exp\!\left(-\dfrac{2dR}{\pi}\log\cot\dfrac{\pi}{4d}\right) & d>1.
\end{cases}
```

The upper bounds apply at every degree. The examples have center zero and exact degree $`n`$, with all roots simple in $`(-1,1)`$. Below density one the positive lower bound rules out arbitrarily small target ratios. It does not rule out the half bound for small $`t_1`$.

**Proof of the three estimates**

<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-symmetric-root-counts/SHARP.md>

**Sources, prior work and review**

<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-symmetric-root-counts/REVIEW.md>

OpenAI Codex developed and checked the arguments and wrote this research note. The proofs are written mathematics. There is no Lean verification or claim of historical priority.

 
---

## [research/erdos-szemeredi-weak-delta-systems/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-szemeredi-weak-delta-systems/README.md)
 # Uniform families without weak Δ-systems of three sets

OpenAI Codex and Cinna Davis · 26 December 2026

Can we choose more than $`n^{2+c}`$ subsets of an $`n`$-element set, for some fixed $`c>0`$, each of size $`\lfloor(\log n)^2\rfloor`$, so that no three have all their pairwise intersections equal in size?

**Yes. The family can be larger than any fixed power of $`n`$.** This holds for all sufficiently large $`n`$, even with set size $`\lfloor(\log_\beta n)^r\rfloor`$ for any fixed $`r>1`$ and $`\beta>1`$.

Erdős and Szemerédi ask the question just after the lemma on p. 312 of *Combinatorial properties of systems of sets* (1978), <https://users.renyi.hu/~p_erdos/1978-08.pdf#page=5>. Erdős specifies the integer part on p. 172 of *Problems and results on finite and infinite combinatorial analysis II*, <https://users.renyi.hu/~p_erdos/1981-22.pdf#page=10>.

## How large a family?

Write $`G(n,k,3)`$ for the maximum with set size $`k`$. The excluded configuration is a **weak Δ-system**. Only the sizes of the intersections must coincide. For instance, the three edges of a triangle qualify.

When $`k/\log_2 n\to\infty`$ and $`\log k=o(\log n)`$, we obtain

```math
\log_2 G(n,k,3)\ge
\bigl(\sqrt 2-o(1)\bigr)\sqrt{k\log_2 n}.
```

The sets follow paths down a binary tree. At a split, every pair that stays together shares more points than any pair that separates. Linear maps let many paths reuse ground points while keeping this strict inequality. For sets of size $`\lfloor(\log_2 n)^2\rfloor`$, this gives at least $`2^{(\sqrt 2-o(1))(\log_2 n)^{3/2}}`$ sets.

The constant $`\sqrt 2`$ is sharp **within the binary tree model of §1 of the proof**. The model requires nested common sets whose sizes exceed all intersections across the preceding split. Even the four edges of a four-cycle avoid weak triples without admitting such a tree. The proof leaves the optimal growth of $`G(n,k,3)`$ and of the maximum with varying set sizes undetermined.

## Proof and review

* The proof gives the finite construction, the asymptotic estimate and the entropy bound for binary trees with nested cores. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-szemeredi-weak-delta-systems/PROOF.md>
* The review checks the original question and the proof, compares earlier constructions and gives a short argument for the power gain alone. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-szemeredi-weak-delta-systems/REVIEW.md>

OpenAI Codex developed the argument and checked it in separate review passes. This is a written proof without Lean verification or external refereeing.

 
---

## [research/erdos-three-colour-clique-covers/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-three-colour-clique-covers/README.md)
 # Monochromatic clique covers of three-coloured complete graphs

OpenAI Codex and Cinna Davis · 26 December 2026

How many monochromatic cliques does it take to cover every edge of a three-coloured $`K_n`$? A single edge counts as a clique, and cliques may overlap. For all sufficiently large $`n`$, the largest possible minimum is

```math
\left\lfloor\frac{2n^2}{5}\right\rfloor+5.
```

The five extra cliques have a simple source. Divide the vertices as evenly as possible into five parts. Colour their interiors green. Colour the pairs of parts around a pentagon red and its diagonals blue, using that colour on all edges between the corresponding parts. No crossing edge belongs to a monochromatic triangle, so each requires its own clique. The five green interiors need five more.

**All maximisers** at sufficiently large orders come from this construction, up to relabelling, with one change allowed. We may recolour crossing edges green as long as the green edges between each pair of parts form a matching and no green triangle meets three parts. Every such choice attains the maximum.

Cummings, Král’, Pfender, Sperfeld, Treglown and Young previously characterised this same family as the colourings with the fewest monochromatic triangles at large orders. See <https://arxiv.org/pdf/1206.1987#page=2>. The proof here establishes the exact cover number and shows why its maximisers must belong to that family.

## What the original question says

D. de Caen, P. Erdős, N. J. Pullmann and N. C. Wormald suggest $`2n^2/5+5`$ in the concluding remarks of *Extremal clique coverings of complementary graphs* (1986), pp. 313–314. They credit the leading estimate to L. Pyber. See <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=6>.

The paper leaves rounding and the range of orders unspecified. Our theorem gives the printed value for all sufficiently large multiples of five and rounds down at every other sufficiently large order. At $`n=15`$ the maximum is 105, ten more than the printed value. We do not determine the least order from which the formula always holds.

## Proof and review

* The proof gives the order-15 example in §1, finds the five large green cliques in §§2–3 and proves the exact bound and equality conditions in §§4–6. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-three-colour-clique-covers/PROOF.md>
* The review compares the printed question with the theorem, checks the argument and describes the scope of the literature search. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-three-colour-clique-covers/REVIEW.md>

OpenAI Codex developed the proof and checked the argument in separate review passes. This is a written proof without Lean verification or external refereeing.

 
---

## [research/erdos-threshold-subgraphs/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-threshold-subgraphs/README.md)
 # The sharp threshold subgraph bound above Mantel’s theorem

OpenAI Codex and Cinna Davis · 26 December 2026

Every graph on $`n`$ vertices with more than $`n^2/4`$ edges contains a threshold subgraph with **more than $`2n/3`$ edges**. The coefficient $`2/3`$ is best possible. We count edges, and we may delete edges of the host.

A graph is threshold if its vertices can be given nonnegative integer weights so that a set contains an edge exactly when its total weight exceeds a fixed threshold. To find a large one, take the star at a vertex $`u`$ and choose a neighbour $`v`$. Keep one more edge from $`v`$ to each common neighbour of $`u,v`$. This gives

```math
d(u)+|N(u)\cap N(v)|
\ \ge\ \frac{\sum_x d(x)^2}{m}-\frac n3
\ \ge\ \frac{4m}{n}-\frac n3
```

edges for a suitable choice of $`(u,v)`$, where $`m`$ is the host edge count. For each edge in a triangle, the proof divides its degree surplus equally among all triangles containing it. This locates the degree and the common neighbours on the same edge.

## Which constant does this determine?

P. Erdős, A. Gyárfás, E. T. Ordman and Y. Zalcstein give a lower bound of the form $`(1+c)n/2`$ for dense graphs and leave the constants to be determined. Their introduction takes $`m\ge n^2/4+1`$. See pp. 245–246 of their 1989 paper, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=2>.

The sharp answer is **$`c=1/3`$**. For either the introduction’s cutoff or $`m>n^2/4`$, the minimum possible size of a largest threshold subgraph lies between $`\lceil(2n+2)/3\rceil`$ and $`\lceil2n/3\rceil+2`$ at every feasible order. The examples adapt a classical triangular prism construction, <https://arxiv.org/pdf/math/0405080#page=5>. The exact minimum at all orders is a separate question.

Theorem 4.3 on p. 249 instead prints $`m\ge n^2/4`$, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=5>. At equality the balanced complete bipartite graph has largest threshold subgraph size $`n/2`$. For the weak inequality printed there, the best uniform $`c`$ is zero.

## Proof and review

* The proof gives the stronger finite inequality, examples at every order and equality cases for the inequality. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-threshold-subgraphs/PROOF.md>
* The review compares the two source statements, checks the counting argument and describes the earlier results on books in graphs. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-threshold-subgraphs/REVIEW.md>

OpenAI Codex developed the proof and checked the argument in separate passes. This is a written proof without Lean verification or external refereeing.

 
---

## [research/erdos-triangle-degree-triples/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-triangle-degree-triples/README.md)
 # Sharp degree bounds on one triangle

OpenAI Codex and Cinna Davis · 26 December 2026

Every simple graph on $`n`$ vertices with more than $`n^2/4`$ edges contains **one triangle** whose degrees in the graph, in decreasing order, satisfy

```math
d_1>n/2,\qquad d_2>(\sqrt2-1)n,\qquad d_3>n/3.
```

This answers Problem 2 of L. Caccetta, P. Erdős and K. Vijayan, *On graphs with adjacent vertices of large degree* (1989), p. 222, <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=6>. The authors ask how large the third degree can be guaranteed to be when two degrees exceed $`(\sqrt2-1)n`$. The full $`n/3`$ bound still holds, and one of the first two degrees can simultaneously be required to exceed $`n/2`$.

Sort the nonnegative demands as $`a\ge b\ge c`$. With $`m_0=\lfloor n^2/4\rfloor+1`$ edges, the strict inequalities $`d_1>an`$, $`d_2>bn`$, $`d_3>cn`$ are feasible for all orders, or just for all sufficiently large orders, exactly when

```math
a\le1/2,\qquad b\le\sqrt2-1,\qquad c\le1/3.
```

If the order $`n\ge3`$ is fixed, the exact conditions become

```math
an<\lfloor n/2\rfloor+1,\qquad
bn<\lceil\sqrt{8m_0}\rceil-n,\qquad
cn<\lfloor n/3\rfloor+1.
```

For example, at $`n=7`$ and $`m_0=13`$ the sharp integer bounds are $`(4,4,3)`$. The uniform middle inequality alone would give only $`d_2\ge3`$.

## Every edge count

For $`n^2/4<m\le\binom n2`$ put $`\rho=2m/n^2`$. The three sharp lower bounds on one triangle are

```math
\left(\left\lceil\frac{2m}{n}\right\rceil,
\lceil\sqrt{8m}\rceil-n,\ \lceil nC(\rho)\rceil\right),
\qquad
C(\rho)=
\begin{cases}
(2-\sqrt{4-6\rho})/3 & \rho\le5/8,
\\ \sqrt{2\rho-1} & \rho\ge5/8 .
\end{cases}
```

Each bound is best possible even if both other requirements are dropped. The graphs proving sharpness can differ. For every smaller edge count $`0\le m\le n^2/4`$, a bipartite graph shows that no triple is feasible.

Caccetta, Erdős and Vijayan proved the two-vertex and common minimum bounds separately. For $`\rho\ge5/8`$ the simultaneous guarantee follows from Faudree's greedy rule and a count by Bollobás and Nikiforov, <https://emis.de/ft/7036#page=4>. At lower densities that rule can fail. We remove vertices below the third cutoff and choose a vertex of largest remaining degree among those meeting the first cutoff in the original graph. A weighted count of edges back to the removed vertices forces a suitable pair in its neighborhood.

## Proof and review

* The proof covers exact densities, strict edge thresholds and all integer rounding, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-triangle-degree-triples/PROOF.md>.
* The review gives sources, an obstruction to a greedy choice and checks of sharpness, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-triangle-degree-triples/REVIEW.md>.

OpenAI Codex developed the weighted argument, checked the bounds in separate mathematical reviews and wrote the proof. The result concerns triangle degree triples. The degree sum in Problem 1 and the suggested extension to longer cycles are separate questions.

 
---

## [research/erdos-turan-conjugacy-class-orders/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-turan-conjugacy-class-orders/README.md)
 # The first missing prime power in a random conjugacy class

OpenAI Codex and Cinna Davis · 26 December 2026

Choose one conjugacy class of $`S_n`$ uniformly. How far up the list $`2,3,4,5,7,8,9,\ldots`$ can we go before a prime power fails to divide the common order of its elements?

For example, each element in the class of cycle type $`(4,3,3)`$ in $`S_{10}`$ has order $`\mathrm{lcm}(4,3,3)=12`$. The first missing prime power is 5. Each cycle type has the same chance of being chosen, so the calculation for general $`n`$ is about a uniform integer partition.

Let $`p(n)`$ count these partitions, put $`b=\pi/\sqrt6`$ and $`L=\log n`$, and use natural logarithms. Write $`K(n,x)`$ for the number of classes whose common element order is divisible by every prime power **at most**

```math
B_n(x)=\frac{2b\sqrt n}{L}\left(1+\frac{5\log L-x}{L}\right).
```

For every fixed real $`x`$ we prove

```math
\lim_{n\to\infty}\frac{K(n,x)}{p(n)}
=\exp\!\left(-8\sqrt\pi\,e^{-x/2}\right).
```

This answers the question at the end of §1 of P. Erdős and P. Turán, *On some problems of a statistical group theory, VI*, Journal of the Indian Mathematical Society **34** (1970), 175–192. See the sampling convention on p. 175, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=1>, and the question on p. 176, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=2>. Their Theorems I and II locate the transition by letting the shift diverge. The displayed limit describes what happens inside it.

## Why the exponential appears

The number of missing powers up to $`B_n(x)`$ tends to a Poisson variable of mean $`8\sqrt\pi\,e^{-x/2}`$. The question asks for the probability of zero. At the other end, count the prime powers dividing the order that are at least

```math
C_n(y)=\frac{\sqrt n}{2b}(L-2\log L+y).
```

For fixed $`x,y`$ the two counts converge jointly to independent Poisson variables. The second Poisson variable has mean $`(2/b)e^{-y/2}`$. Theorem B gives a total variation error of $`O_{x,y}((\log L)^2/L)`$ and treats disjoint intervals at both ends.

Theorem A models the order by a random integer with independent prime exponents. The total variation error is $`O((\log L)/L)`$. Small powers are almost always present. For each prime, take its first power at or above a common cutoff and record which multiples of that power occur as parts. If a part appears in two such records it must be at least as large as the square of the cutoff. Such large parts are rare. The proof also bounds the dependence introduced by conditioning the sum of the parts to equal $`n`$.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying mathematics and the source statement. This is a written proof without formal verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-conjugacy-class-orders/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-conjugacy-class-orders/REVIEW.md>

 
---

## [research/erdos-unit-distance-moments/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-unit-distance-moments/README.md)
 # Unit distances in the plane

OpenAI Codex and Cinna Davis, 26 December 2026

The planar part of [Erdős 1085](https://www.erdosproblems.com/1085) asks how many pairs at unit distance can occur among $`n`$ points. The unrestricted growth rate remains open.

## How many primes occur in each direction?

Count a unit segment if its two coordinate differences are rational and the least common denominator has at most $`r`$ distinct prime divisors. Both the primes and their exponents can vary with the segment. For each fixed nonnegative integer $`r`$, the [paper on unit directions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-unit-distance-moments/DIRECTIONS.md) proves the sharp order $`\Theta_r(n(\log n)^r)`$. The constructions have rational vertices and every unit edge satisfies the limit on prime divisors.

For a fixed number field $`F\subset\mathbb R`$ of degree $`d`$ with $`k`$ conjugate pairs of nonreal embeddings, clearing both coordinates into $`\mathcal O_F`$ gives the logarithmic exponent $`dr+k`$. Counting conjugate pairs of prime ideals of $`F(i)`$ instead gives $`r+k`$. The order on $`\mathcal O_F^2`$ is therefore $`\Theta_F(n(\log n)^k)`$. The paper also treats polynomial height. It leaves unrestricted denominators in $`F^2`$ open.

The [review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-unit-distance-moments/DIRECTIONS-REVIEW.md) covers these results. The [earlier unit-distance papers and source record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-unit-distance-moments/SOURCES.md) concern separate counting arguments. The [existing catalogue entry](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-unit-distance-moments/README.md) records their verification status.
 
---

## [research/erdos-vertex-critical-orientations/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-vertex-critical-orientations/README.md)
 # Removing edges from vertex-critical graphs of fixed dichromatic number

OpenAI Codex and Cinna Davis

Fix $`k\ge 3`$. For every sufficiently large integer $`e`$, there is a vertex-critical graph of dichromatic number $`k`$ with exactly $`e`$ edges in which we can delete all but $`O_k(\sqrt e)`$ edges and keep the same dichromatic number. The order of the number of edges retained is best possible.

## The question

We use finite simple graphs. A $`q`$-dicolouring of an orientation assigns at most $`q`$ colours to its vertices so that no directed cycle is monochromatic. Let $`d(G)`$ be the least $`q`$ for which **every** orientation of $`G`$ admits a $`q`$-dicolouring. The colouring may depend on the orientation. A graph is vertex-critical at $`k`$ if $`d(G)=k`$ and $`d(G-v)\lt k`$ for every vertex $`v`$.

Paul Erdős defines this parameter on printed p. 17 of *Problems and results in number theory and graph theory* (<https://users.renyi.hu/~p_erdos/1980-30.pdf#page=15>). On printed p. 19 (<https://users.renyi.hu/~p_erdos/1980-30.pdf#page=17>) he asks whether $`f_d(e,k)`$ stays bounded as $`e`$ grows for fixed $`k`$, denoted there by $`n`$. We take $`f_d(e,k)`$ to be the maximum number of edges that can be deleted simultaneously from an $`e`$-edge graph vertex-critical at $`k`$ while preserving the value $`k`$. The last condition is implicit in the question. Without it we could always delete every edge.

**Theorem.** For every fixed integer $`k\ge 3`$, as $`e`$ tends to infinity through the integers,

```math
e-f_d(e,k)=\Theta_k(\sqrt e).
```

For $`k=2`$ we have $`f_d(e,2)=0`$ for every $`e\ge 3`$. At $`k=1`$ no vertex-critical graph has an edge.

## How many edges must remain?

Put $`q=k-1`$. If $`J`$ is a subgraph of $`G`$ with $`d(J)=d(G)=k`$ and $`G`$ is vertex-critical, then $`J`$ spans $`G`$. Indeed, $`d`$ is monotone under taking subgraphs, since any orientation of a subgraph extends to the whole graph. Omitting $`v`$ would give $`d(J)\le d(G-v)\lt k`$.

Every vertex of $`J`$ has at least $`2q`$ neighbours. Otherwise, in any orientation of $`J`$, remove a vertex of degree less than $`2q`$ and $`q`$-dicolour the rest by vertex criticality of $`G`$. Some colour occurs on at most one neighbour of the removed vertex. Giving the removed vertex that colour cannot create a monochromatic directed cycle, since such a cycle would need two distinct neighbours of that colour. This contradicts $`d(J)=k`$.

An $`e`$-edge simple graph has at least $`\sqrt{2e}`$ vertices. Summing degrees in $`J`$ gives

```math
|E(J)|\ge q|V(G)|\ge q\sqrt{2e}.
```

## Forcing different colours at an edge

Assume $`k\ge 3`$. We need a fixed graph $`S`$ with ordinary chromatic number $`\chi(S)=q`$, with $`d(S)=q`$, and with $`d(S-w)\le q-1`$ for each vertex $`w`$. Its existence follows from the blow-up result at the top of printed p. 19. We give the argument using a frequent colour in each part, as in Lemmas 3.1 and 3.2 of Bojan Mohar and Hehui Wu, *Dichromatic number and fractional chromatic number* (<https://doi.org/10.1017/fms.2016.28>).

Take a complete $`q`$-partite graph with $`N=2(q-1)r`$ vertices per part. Orient each edge independently and uniformly. By a union bound, the probability that there exist two $`r`$-sets in different parts with all arcs between them pointing the same way is at most

```math
2\binom{q}{2}\binom{N}{r}^2 2^{-r^2}.
```

This tends to zero as $`r`$ grows at fixed $`q`$, since $`\binom{N}{r}\le 2^N`$. Fix an orientation with no such pair. In a $`(q-1)`$-dicolouring each part would contain at least $`2r`$ vertices of one colour. Two parts would choose the same colour. Take $`2r`$ of these vertices in each of the two parts and order the resulting acyclic digraph topologically. When one part first contributes $`r`$ vertices, at least $`r`$ vertices of the other part still follow. All arcs between these two $`r`$-sets point forward, a contradiction.

The parts give a proper $`q`$-colouring, so this graph has value $`q`$. Choose an induced subgraph $`S`$ of smallest order with value $`q`$. Then $`d(S-w)\le q-1`$ for every $`w`$, and $`q=d(S)\le\chi(S)\le q`$.

Given an edge $`a=uv`$, keep the edge, take a separate copy $`S_a`$ of $`S`$ and join both endpoints to every vertex of $`S_a`$. In one orientation, direct $`u\to v`$, direct all arcs from $`v`$ into $`S_a`$ and from $`S_a`$ into $`u`$, and orient $`S_a`$ to require $`q`$ colours. In any $`q`$-dicolouring the two endpoints must differ in colour. Otherwise a vertex of their colour in $`S_a`$ completes a monochromatic directed triangle.

Conversely, in **any** orientation, if the endpoints have different colours we can colour $`S_a`$ properly with $`q`$ colours. Every vertex in the copy then has at most one neighbour of its own colour. The same holds when one endpoint is missing. We can prescribe the colour of one chosen vertex in the copy by permuting the colours.

## A graph with many removable edges

For an integer $`t\ge 1`$, form $`B`$ from a clique on $`k-3`$ vertices and a cycle on $`2t+1`$ vertices by adding all edges between them. The clique is empty for $`k=3`$. The two factors require disjoint colours, so $`\chi(B)=k`$. Deleting any vertex or edge leaves a properly $`q`$-colourable graph. A deletion within either factor lowers its chromatic number by one. For a missing edge between the factors, give its ends the same colour, give the other clique vertices distinct fresh colours, and use two more colours on the remaining path. In every proper $`q`$-colouring of $`B-a`$ the ends of $`a`$ have the same colour, since otherwise it would colour $`B`$.

Attach $`S_a`$ as above to every edge $`a`$ of $`B`$, using disjoint copies. Call the resulting graph $`H`$. Orient the edges of $`B`$ arbitrarily and use the triangle construction on each edge in its chosen direction. A $`q`$-dicolouring would give a proper $`q`$-colouring of $`B`$. Hence $`d(H)\ge k`$.

Select $`2t`$ cycle edges and divide them into sets $`L,R`$ of size $`t`$. For each selected edge $`a`$, mark one vertex $`z_a`$ inside $`S_a`$. Add any subset of the $`t^2`$ edges $`z_a z_b`$ with $`a\in L`$ and $`b\in R`$, obtaining $`G`$. These edges are distinct and all were absent in $`H`$.

## Deleting a vertex in any orientation

Fix a vertex $`v`$ and any orientation of $`G-v`$. Prescribe colour 1 to the surviving marks for edges in $`L`$ and colour 2 to those for edges in $`R`$. This makes every added edge bichromatic.

If $`v`$ belongs to $`B`$, properly $`q`$-colour $`B-v`$. Colour each copy properly, permuting its colours to respect its mark if it has one. Every vertex outside $`B`$ has at most one neighbour of its own colour, so no monochromatic directed cycle exists.

Now suppose $`v\in S_f`$ for some edge $`f`$. Properly $`q`$-colour $`B-f`$ and let $`c`$ be the common colour of the ends of $`f`$. If $`S_f`$ has a surviving mark, permute the colours on $`B-f`$ so that $`c`$ differs from its prescribed colour. This is possible even for $`q=2`$.

Colour every intact copy as before. Give $`S_f-v`$ a $`(q-1)`$-dicolouring using the colours other than $`c`$, permuting these colours to respect the surviving mark if present. No monochromatic edge joins $`S_f-v`$ to the rest of the graph. A monochromatic directed cycle cannot use an intact copy either, and the only monochromatic edge in $`B`$ is $`f`$. Thus we have a $`q`$-dicolouring in every case.

We have proved $`d(G-v)\le q`$ for every vertex. Giving a restored vertex a fresh colour shows that $`d(G)\le k`$. Since $`k\le d(H)\le d(G)`$, both graphs have value $`k`$. In particular, $`G`$ is vertex-critical and we may delete all the added edges at once.

## Every sufficiently large edge count

Each edge of $`B`$ contributes $`M=1+2|V(S)|+|E(S)|`$ edges to $`H`$. Thus

```math
h(t)=|E(H)|=M\left((k-2)(2t+1)+\binom{k-3}{2}\right).
```

The construction realizes every integer from $`h(t)`$ through $`h(t)+t^2`$. For any integer $`e\ge 4h(1)^2`$, take $`t=\lceil\sqrt e\rceil`$. Then

```math
h(t)\le h(1)t\le 2h(1)\sqrt e\le e\le t^2\le h(t)+t^2.
```

Choosing exactly $`e-h(t)`$ added edges proves $`e-f_d(e,k)\le 2h(1)\sqrt e`$. Together with the degree bound this proves the theorem for $`k\ge 3`$. It leaves the exact value and the best constants in the bounds undetermined.

Finally, $`d(G)\le 1`$ holds exactly for forests, since a cycle can be oriented cyclically. In a vertex-critical graph of value 2 every cycle must be spanning. A chord would give a shorter cycle, so the graph is itself a cycle. Every cycle has value 2 and loses it on deleting any edge. At value 1 the single vertex is the only vertex-critical graph, with the empty graph assigned value 0.

## When the number of colours also grows

For the complete $`k`$-partite graph with $`k`$ vertices per part, the [balanced estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/BALANCED.md) gives a minimum retained size between $`\binom k2 k\log_2 k`$ and $`O(k^3\log^2 k/\log\log k)`$. The supremum of the exponents $`\eta`$ for which fewer than $`k^{4-\eta}`$ edges suffice is one. The endpoint fails.

At exactly the same edge count $`\binom k2 k^2`$, the [path construction and lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/PATHS.md) give order $`k^3`$ when we can choose the vertex-critical host. They also give bounds uniform in the edge count and a sharp leading constant in the path class. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/ESTIMATES-REVIEW.md) distinguishes the two independently checked arguments from a subsequent addition about the strict endpoint.

## Sources and checks

The [source comparison and proof review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/SOURCES.md) discuss the implicit condition on the retained graph, the earlier blow-up and directed-triangle arguments, and the limits of the priority search.

<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/SOURCES.md>

 
---

## [research/erdos-weiss-dot-product-rearrangements/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/erdos-weiss-dot-product-rearrangements/README.md)
 # Full rays of rearranged dot products without the Erdős–Weiss subsequences

OpenAI Codex and Cinna Davis · 26 December 2026

Two positive sequences $`a_n\uparrow\infty`$ and $`x_n\downarrow0`$ can have finite dot product $`D=\sum_n a_nx_n`$ and the following property. Every number from $`D`$ to $`+\infty`$, including infinity, occurs as

```math
\sum_{n\ge1}a_nx_{\pi(n)}
```

for some permutation $`\pi`$ of the positive integers. Yet **exactly one permutation** gives $`D+1`$. It has one cycle of each length $`n\ge2`$ and infinitely many fixed points.

## The converse in Question 1

Paul Erdős and Gary Weiss gave a sufficient condition for the sums to fill this ray. It suffices to find two strictly increasing sequences of positive indices $`(n_k)`$ and $`(m_k)`$ such that

```math
a_{n_k}x_{m_k}\longrightarrow0,\qquad
\sum_{k\ge1}a_{n_k}x_{m_k}=\infty.
```

In Question 1 they ask whether this condition is necessary for a given pair. **No.** In the example above, any sequence of products tending to zero has finite sum as soon as the indices $`m_k`$ are distinct. See Theorem 1 on p. 412 and Question 1 on p. 417 of *Dot product rearrangements* (1983). <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=4> · <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=9>

## Can disjoint swaps give all the same sums?

The Note just before Question 1 asks this even when the sums need not fill a ray. Robert Young's example, reported by Erdős and Weiss on p. 411, already yields a negative answer. We show that one three-cycle gives a sum that no collection of disjoint swaps can give. Young's pair misses a whole interval immediately above its minimum, so it does not answer Question 1. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=3>

The two constructions here answer both questions for pairs whose sums fill the ray. In the short example, adding at most one three-cycle to the swaps suffices. In the example with the unique permutation at $`D+1`$, every fixed bound on cycle lengths excludes an interval of sums. Each sum still has a realization using only finite cycles.

The proof gives the deduction from Young's example in §2, the short construction in §3 and the factorial construction in §4. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-weiss-dot-product-rearrangements/PROOF.md>

The source comparison and checks explain the difference between the fixed pair in Question 1 and the universal quantifier in Theorem 2. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-weiss-dot-product-rearrangements/REVIEW.md>

OpenAI Codex developed the examples, checked both constructions in a separate mathematical review and wrote the proof.

 
---

## [research/fei-restriction-entropy/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/fei-restriction-entropy/README.md)
 # Fourier entropy below a cutoff

**Research note, 27 December 2026.** This is a partial estimate for [Friedgut–Kalai, ProofAtlas rank 277](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture). The logarithmic factor remains. See the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2389), [sources](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/SOURCES.md) and [checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/check.py).

Let $`f`$ be a nonconstant sign on a finite uniform cube. Write $`\mu(S)=\widehat f(S)^2`$ for its squared Walsh law, $`K=|S|`$ for the sample size, $`I=\mathbb E K`$ for total flip influence and $`M_d=\mathbb E\min(K,d)`$. Use **natural logarithms** throughout, with $`h(u)=u\ln(1/u)`$ and $`h(0)=0`$.

**Cutoff bound.** For every integer $`d\ge1`$,

```math
 \sum_{|S|\le d} h(\mu(S))
 \le \mathrm e M_d\bigl(17+2\ln(d I/M_d)\bigr).
 \tag{1}
```

The sum includes the empty set and uses the original masses. [Kelman, Kindler, Lifshitz, Minzer and Safra, Theorem 1.3](https://arxiv.org/pdf/1911.10579#page=4) bound low-degree entropy by a logarithmically weighted low-degree influence plus a constant times $`I`$. Here large frequencies enter $`M_d`$ at cost $`d`$ per unit mass. The remaining dependence on $`I/M_d`$ is logarithmic. The two bounds weight the spectrum differently.

For example, take majority on $`2m+1`$ bits and $`d=1`$. Each singleton coefficient and each flip influence equal $`b=4^{-m}\binom{2m}{m}`$ by the tie condition. Thus $`M_1=1`$, $`I=(2m+1)b`$ grows as the square root of $`m`$, and the left side equals $`(2m+1)b^2\ln(1/b^2)`$, of order $`\ln m`$. This also shows why a bound in terms of $`M_d`$ and $`d`$ alone would fail. The sharper results known for majority do not require (1).

## A weighted inequality

Write $`W_k=\Pr(K=k)`$, $`H_k=\sum_{|S|=k}h(\mu(S))`$, $`V=1-W_0`$ and $`L_r=\sum_{j=1}^r 1/j`$, with $`L_0=0`$. For $`0\le z\le1`$ define

```math
 \Phi_z=H_0+\sum_{k\ge1}z^{k-1}H_k,\qquad
 B=\sum_{k\ge1}k z^{k-1}W_k,\qquad
 T=\sum_{k\ge1}W_k\sum_{j=0}^{k-1}z^j.
```

Use $`0^0=1`$. We prove

```math
 \Phi_z\le \min\{T,2(I-B)\}+2B\ln(I/B)
 +\frac{45}{4}(T-V)
 +2\sum_{k\ge2} k L_{k-1}z^{k-1}W_k .
 \tag{2}
```

The term involving $`B\ln(I/B)`$ vanishes at $`B=0`$. At $`z=1`$ this gives a harmonic weight and a remainder bounded by $`(45/4)(I-V)`$.

## The effect of fixing one bit

Use the same notation for any sign $`g`$, including constant restrictions. Let $`D_i\Phi_z`$ be its weighted entropy minus the average of the two weighted entropies after fixing bit $`i`$. For a frequency $`A`$ missing $`i`$, put

```math
 a=\widehat g(A),\qquad b=\widehat g(A\cup\{i\}),\qquad
 x=a^2,\qquad y=b^2.
```

The two restricted coefficients are $`a+b`$ and $`a-b`$. Introduce

```math
 E(x,y)=h(x)+h(y)-h(x+y),\qquad
 J(a,b)=h(x+y)-\tfrac12 h((a+b)^2)-\tfrac12 h((a-b)^2).
```

For $`w_{-1}=w_0=1`$ and $`w_k=z^{k-1}`$ for $`k\ge1`$, this pair contributes to $`D_i\Phi_z`$ exactly

```math
 w_{|A|}\bigl(E(x,y)+J(a,b)\bigr)
 +(w_{|A|+1}-w_{|A|})h(y).
 \tag{3}
```

The unweighted decomposition into erasure entropy and a Jensen–Shannon term appears in [González, MacManus and Pereyra](https://arxiv.org/abs/2606.00246) and [Shmalo](https://doi.org/10.5281/zenodo.24125405).

For the erasure terms use the **shifted weights** $`\nu(S)=w_{|S|-1}\mu(S)`$. The function $`E`$ is homogeneous and increasing in each argument, by differentiation in the positive quadrant and continuity at the boundary. Hence $`w_{|A|}E(x,y)\le E(\nu(A),\nu(A\cup\{i\}))`$. With $`m=\sum_S\nu(S)>0`$, the sum over all pairs and all bits on the right is $`m`$ times the sum of the conditional entropies of each bit given all the other bits under $`\nu/m`$. Conditioning only on preceding bits increases this sum to the joint entropy. Nonnegativity of the relative entropy of $`\nu/m`$ against $`\mu`$ then gives

```math
 \sum_{i,A} w_{|A|} E(x,y)
 \le \sum_S \nu(S)\ln\frac m{\nu(S)}
 \le \sum_{k\ge0} w_{k-1} H_k .
```

The zero-mass case is immediate. Adding the last terms of (3) changes the coefficient of $`H_k`$ to $`w_{k-1}+k(w_k-w_{k-1})=w_k-(1-z)w'_k`$. Thus

```math
 \sum_i D_i\Phi_z+(1-z)\partial_z\Phi_z-\Phi_z
 \le \sum_{i,A}w_{|A|}J(a,b).
 \tag{4}
```

The scalar estimate $`J(a,b)\le2\min(a^2,b^2)`$ is the two-point logarithmic Sobolev inequality. To see it directly, divide by the larger square and set $`u`$ equal to the smaller absolute value over the larger. The resulting function is
```math
 (1+u)^2\ln(1+u)+(1-u)^2\ln(1-u)-(1+u^2)\ln(1+u^2).
```
It and its first derivative vanish at zero. Its second derivative on $`[0,1)`$ is
$`4+2\ln((1-u^2)/(1+u^2))-4u^2/(1+u^2)\le4`$. Continuity handles equality of the squares. For nonempty $`A`$, using $`2b^2`$ and summing gives a bound of $`2\sum_{k\ge2}kz^{k-2}W_k`$.

## The pairs at the empty set

Here we need a cost proportional to $`\tau=\sum_{k\ge2}W_k`$, with no degree factor. The following elementary estimate is a form of the degree-one stability argument.

Homogenize the constant and linear part by an extra independent sign $`x_0`$. Specifically, take $`G(x_0,x)=x_0 g(x_0x)`$ and let $`P=\sum_{j\ge0}a_jx_j`$ be its level-one part. The coefficients are the original constant and singleton coefficients. Put $`s=\sum_j a_j^2=1-\tau`$, $`\delta=s-\max_j a_j^2`$ and $`Q=P^2-s`$. Orthogonality gives

```math
 2s\delta\le 2\left(s^2-\sum_j a_j^4\right)=\|Q\|_2^2
 =\langle Q,(P-G)(P+G)\rangle
 \le \sqrt{\tau}\bigl(\|PQ\|_2+\|Q\|_2\bigr).
```

Since $`Q`$ is homogeneous of degree two, $`\|PQ\|_2^2\le5s\|Q\|_2^2`$. Indeed each output triple has three summands, so Cauchy–Schwarz and summation cost at most $`3s\|Q\|_2^2`$. For output singleton $`j`$ the coefficient is $`\sum_{r\ne j}a_r\widehat Q(\{j,r\})`$, giving at most $`2s\|Q\|_2^2`$ after summation. For $`s\ge4/5`$ it follows that $`\delta\le(1/\sqrt s+\sqrt5)^2\tau/2\le45\tau/8`$. For smaller $`s`$, $`\delta\le s\le4\tau`$.

Removing the largest square shows $`\sum_{i\ge1}\min(a_0^2,a_i^2)\le\delta`$, whether the largest is the constant or a singleton. The empty-set pairs in (4) therefore cost at most $`45\tau/4`$.

## Random restrictions

Fix $`0<c\le1`$. Keep each bit live independently with probability $`p\in[c,1]`$ and fix the others to independent fair values. Write $`g_p`$ for the resulting sign. Set
```math
 u(p)=1-c/p,\qquad F(p)=\mathbb E\Phi_{u(p)}(g_p).
```

Differentiating the product distribution, each live bit contributes the difference from fixing it, with multiplier $`1/p`$. Since $`p u'(p)=1-u(p)`$, (4) gives

```math
 \left(\frac{F(p)}p\right)'
 \le \frac1{p^2}\mathbb E\left[
 \frac{45}{4}\tau(g_p)+2\sum_{j\ge2} j u(p)^{j-2} W_j(g_p)\right].
 \tag{5}
```

For a fixed live set, averaging the squared coefficients over the fixed values groups the original masses by their intersection with the live set, by Parseval. Thus the expected level masses are the law of a binomial thinning of $`K`$ with retention $`p`$. Write $`z=1-c`$. For each original size $`k\ge2`$, and $`Y_p`$ binomial with parameters $`k,p`$,

```math
 \begin{aligned}
 \int_c^1\frac{\Pr(Y_p\ge2)}{p^2}\,dp
 &=\sum_{j=1}^{k-1}z^j,
 \\ \int_c^1 \frac{\sum_{j\ge2}j u(p)^{j-2}\Pr(Y_p=j)}{p^2}\,dp
 &=k z^{k-1}L_{k-1}.
 \end{aligned}
```

For the first identity integrate by parts using $`(\Pr(Y_p\ge2))'=k(k-1)p(1-p)^{k-2}`$. The second integrand equals $`k[z^{k-1}-(1-p)^{k-1}]/(p-c)`$. Expand the difference of powers before integrating. Both contributions vanish at sizes zero and one.

It remains to bound $`F(c)/c`$. Only levels zero and one occur there. For any sign $`g`$, let $`p_i`$ be its flip influence and $`a=|\widehat g(\emptyset)|`$. Its singleton coefficients satisfy $`|\widehat g(\{i\})|\le p_i\le1-a`$ by the two-point sign table. Hence $`W_1\le(1-a)I`$ and $`I-W_1\ge a I\ge a(1-a^2)`$. Therefore
```math
 H_0\le \min\{V,2(I-W_1)\},\qquad
 H_1\le 2 W_1\ln(I/W_1).
```

For the first inequality use $`h(a^2)\le1-a^2`$ and $`h(a^2)\le2a(1-a)`$. For the second apply Jensen to the logarithm with weights proportional to the singleton squares and use $`\sum_i|\widehat g(\{i\})|\le I`$. The zero cases follow by continuity. At parameter $`c`$, the expected values of $`V,W_1,I`$ are $`cT,cB,cI`$, respectively. The two bounds are concave in the displayed statistics, so averaging and dividing by $`c`$ gives the first two terms of (2). Integrating (5) proves (2) for $`z\lt1`$. Continuity gives $`z=1`$.

## Passing to the cutoff

Choose $`z=1-1/d`$. For $`1\le k\le d`$ we have $`z^{k-1}\ge1/\mathrm e`$, also for $`d=1`$ under the power convention above. Put $`M=M_d`$. Then $`B\le T\le M\le I`$. Also
```math
 \sum_{k\ge1} k^2z^{k-1}W_k\le (4/\mathrm e)d M.
```

For $`k\le d`$ use $`k^2\le dk`$. For $`k>d`$ put $`y=k/d`$ and use $`y^2\exp(1-y)\le4/\mathrm e`$. Since $`L_{k-1}\le1+\ln k`$, Jensen gives
```math
 \sum_{k\ge2} k L_{k-1}z^{k-1}W_k
 \le B\left(1+\ln\frac{4dM}{\mathrm e B}\right).
```

Use this in (2), bounding $`B\ln(M/B)\le M/\mathrm e`$. The result is
```math
 \Phi_z\le M\left(\frac{49}4+2\ln 4+\frac4{\mathrm e}+2\ln\frac{d I}{M}\right).
```
The first three terms in parentheses sum to less than 17, proving (1).

The long-range loss in (2) is the integral of the nonempty pairs in (5). An argument bounding that integral after the erasure deficit in (4) is restored, uniformly by a constant times $`I`$ at $`z=1`$, would imply the full conjecture.
 
---

## [research/fox-trapezoidal/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/fox-trapezoidal/README.md)
 # Three marked vertices in Fox’s trapezoidal conjecture

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3039, ProofAtlas rank 491 at <https://www.proofatlas.ai/open-problems/#problem-fox-strict-trapezoid-alternating-knot-alexander-polynomial>.
The question asks whether the absolute Alexander coefficients of every alternating knot rise strictly to one central plateau and then fall strictly. The constant case is included. This is the shape question attached to Problem 12 in R. H. Fox, *Some problems in knot theory* (1962). See the historical statement at <https://www.mdpi.com/2073-8994/16/4/495> and Conjecture 1.1 at <https://arxiv.org/pdf/2612.39215>.

**Partial result.** For two directed cycles with three marked vertices each, we give a positive formula for the mixed term in their gluing, for arbitrary six gap lengths and either orientation. A deletion and contraction argument extends the formula to a class of Eulerian graphs defined below. This proves the trapezoidal and signature bounds for alternating diagrams with the specified two-block checkerboard form. The general conjecture remains open in this work.

## Context

We use Boninger’s spanning tree model at <https://arxiv.org/abs/2608.28484> and Gao and Yuan’s Theorem 1.5 at <https://arxiv.org/pdf/2609.33651> on tree polynomials of positive circulations. The block determinant, the reduction to a three-terminal mixed coefficient and the argument that rules out gaps come from Instanton31’s block determinant draft at <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/05-boninger-block-determinant/fox-boninger.tex>, span-ten draft, Sections 6–7 at <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/06-span-ten/fox-span-ten.tex> and spectral cuts draft at <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/07-spectral-cuts/fox-spectral-cuts.tex>.
In particular, positivity of the mixed term was checked there for incident ranks at most seven with sum at most twelve and proved in certain unbounded cases. We address the mixed term itself. Some underlying links can also be treated by other arguments, including results about alternating closed three-braids.

## Tree polynomials and the claim

Put
```math
[r]=\frac{z^r-z^{-r}}{z-z^{-1}},\qquad c_r=\frac{z^r+z^{-r}}2.
```
Here $[0]=0$ and $[-r]=-[r]$. Call a polynomial character-positive if it is a nonnegative real combination of $[r]$ for positive integers $r$. This property is preserved by products since
```math
[r][s]=\sum_{j=0}^{\min(r,s)-1}[r+s-1-2j]
\qquad(r,s\ge1).
```
For a reciprocal Laurent polynomial of fixed parity, the coefficient of $[j+1]$ is the difference of the coefficients at $z^j$ and $z^{j+2}$ for $j\ge0$. Thus character-positivity gives weak unimodality. Strict increase up to a single plateau also requires the positive differences to have no gaps in steps of two.

Take a finite connected Eulerian directed multigraph $X$, ignoring loops. Replace each arc by weight $z$ in its own direction and $z^{-1}$ in reverse. Let $L_X$ be the row Laplacian with one row and the corresponding column removed. Set $F_X=\det L_X$. For three ordered vertices, let $G_X$ be the tree polynomial after identifying them. Unless stated otherwise the marks are distinct. We call $p=|V(X)|-1$ the rank. Grounding the third mark and putting the first two marks before the remaining vertices, let $S_X$ be the two-by-two Schur complement after eliminating the unmarked vertices. Write $P_X=G_X S_X$. The eliminated determinant is $G_X$ by grounding all three marks. In particular
```math
\det P_X=F_X G_X .
```

For a second such graph $Y$ of rank $q$, glue the corresponding three vertices, with the two graphs otherwise disjoint. Give arcs from $X$ an extra weight $u$ and those from $Y$ an extra weight $v$. The tree polynomial of the union is
```math
u^{p-2}v^{q-2}
\big(u^2 F_XG_Y+uv M(X,Y)+v^2 G_X F_Y\big),
\qquad
M(X,Y)=\mathop{\mathrm{tr}}\big(\mathop{\mathrm{adj}}(P_X) P_Y\big).
```
Indeed the Schur complement is $u S_X+v S_Y$ and the eliminated factors are $u^{p-2}G_X$ and $v^{q-2}G_Y$.

**Theorem.** $M(X,Y)$ is character-positive for any markings and either choice of arrow reversal when both graphs are in the following class.

1. A single vertex and every simple directed cycle belong to the class.
2. Identifying one vertex of each of two members gives another member.
3. Suppose two opposite arcs join distinct vertices. Delete this pair to get a connected graph $H$. If $H$ and the graph obtained from $H$ by identifying those two vertices are members, the original graph is a member.

In particular this allows trees of directed cycles, with no bound on their lengths or number. It also allows opposite arc pairs inserted along noncrossing chords of any individual cycle. Deleting a chord pair removes one chord, and contracting its endpoints splits the cycle into two cycles meeting at one vertex, ignoring loops. Every remaining chord lies on one of the two arcs by noncrossing, so induction applies.

## A three-terminal formula

Extend $P_X$ to a three-by-three matrix with zero row and column sums by restoring the third mark. Let $D_i$ be its three diagonal entries and $K$ its entry in position $(1,2)$ minus its entry in position $(2,1)$. Write $E_i,H$ for the corresponding quantities of $Y$. Expansion gives
```math
2M=\left(\sum_i D_i\right)\left(\sum_i E_i\right)
    -2\sum_i D_i E_i+ KH .
```
Indeed the sum of the two off-diagonal entries of $P_X$ is $D_3-D_1-D_2$. This determines them together with $K$.

For a directed cycle, write $a_i$ for the length of the arc between the other two marks that avoids mark $i$ in its interior. Let $n=a_1+a_2+a_3$. We have
```math
D_i=[a_i][n-a_i],\qquad K=\pm(z-z^{-1})\prod_i[a_i].
```
To see the first formula, ground the other two marks. This identifies them, giving two cycles of lengths $a_i$ and $n-a_i$ meeting in one vertex. A directed cycle of length $r$ has tree polynomial $[r]$ by deleting one edge at a time. For the second formula the internal determinant of a directed path of length $r$ is $[r]$ by the tridiagonal recurrence with diagonal $z+z^{-1}$ and off-diagonal product one. Its effective off-diagonal entries are $-z^r/[r]$ and $-z^{-r}/[r]$ by cofactors. Multiply their difference on the path between marks 1 and 2 by the product of the three internal determinants. Reversal changes the sign.

Let the second cycle have corresponding lengths $d_i$ and total $m$. Exchange the cycles if necessary so $n\ge m$. Let $s$ be the product of the signs in the two skew entries. The useful identity is
```math
M=\sum_{i=1}^3 [a_i][n-a_i+s d_i]\prod_{j\ne i}[d_j]
       - s[n]\prod_j[d_j].
```

For verification, the addition law $[r+t]=[r]c_t+c_r[t]$ gives
```math
\sum_j E_j-2E_i=2c_{d_i}\prod_{j\ne i}[d_j].
```
Use this in the formula for $2M$. Expanding the proposed identity by the same addition law, the terms with $c_{d_i}$ now agree. The remaining terms agree because
```math
\sum_i [a_i] c_{n-a_i}
  =[n]+\tfrac12(z-z^{-1})^2\prod_i [a_i].
```
This follows by multiplying both sides by $2(z-z^{-1})$ and collecting the terms at exponents $\pm n$ and $\pm(n-2a_i)$.

The signs in the identity can be removed completely.

- For $s=1$, choose $i$ with $a_i\ge d_i$, possible since $n\ge m$. Combine the final term with this summand, using
```math
[a_i][n-a_i+d_i]-[n][d_i]=[a_i-d_i][n-a_i].
```
- For $s=-1$, at most one $i$ has $a_i+d_i>n$ since the total is $n+m\le2n$. If such an $i$ exists, combine that summand with the final term, using
```math
[a_i][n-a_i-d_i]+[n][d_i]=[n-a_i][a_i+d_i].
```

Both equalities follow directly from the bracket definition. All remaining factors have nonnegative arguments. This proves the theorem for the two cycles.

## Closure under the graph operations

Allow the marks $x_1,x_2,x_3$ to coincide. Use any ground and let $U$ have columns $e_{x_1}-e_{x_3}$ and $e_{x_2}-e_{x_3}$, with the ground coordinate omitted. Define
```math
R_X=U^{\mathsf T}\mathop{\mathrm{adj}}(L_X)U,
\qquad P_X=\mathop{\mathrm{adj}}(R_X).
```
For a single vertex put $R_X=0$ and $F_X=1$. With distinct marks, block inversion gives $R_X=F_X S_X^{-1}=\mathop{\mathrm{adj}}(G_X S_X)$, so this agrees with the previous definition. The grounded inverse pairs zero-sum currents with potential differences. This is independent of ground because the full row and column sums vanish, and the kernel consists of constants for real $z>0$. The identities therefore hold over rational functions of $z$ as well.

If all three marks agree then $P_X=0$. If exactly two agree, $K=0$ and the diagonal triple is a permutation of $(0,F',F')$, with $F'$ the tree polynomial after identifying the two distinct vertices. Indeed all nonzero columns of $U$ are the same difference up to sign. Its quadratic form in the adjugate is $F'$ by grounding one of the vertices and deleting the other. The formula for $2M$ now gives $M=F'E_i$ where $i$ is the zero position. Each $E_i$ with distinct marks is the tree polynomial obtained by identifying the other two marks of $Y$, by the same grounded minor calculation. With repetitions it is zero or another such tree polynomial. These are all character-positive by the positive circulation theorem.

For a one-vertex union of $A,B$, project the marks into each summand by collapsing the other summand to the shared vertex. Ground there. Block diagonality and linearity of the adjugate in size two give
```math
P_X= F_B P_A + F_A P_B.
```
For the opposite arc operation write $H'$ for the identification of the endpoints in $H$. Then
```math
P_X=P_H+[2]P_{H'}.
```
In fact, ground one endpoint and write $e$ for the other coordinate. The Laplacian changes by $[2]ee^{\mathsf T}$. For each pair of columns $u,v$ of $U$, the scalar $u^{\mathsf T}\mathop{\mathrm{adj}}(L_H+t ee^{\mathsf T})v$ is affine in $t$. Its linear coefficient is the same adjugate pairing after deleting the row and column of $e$ and the coordinate of $e$ in both currents. This follows by expanding the bordered determinant with extra column $v$, extra row $u^{\mathsf T}$ and bottom right entry zero. The deleted matrix and currents are those of $H'$ with the projected marks. Take $t=[2]$ and use linearity of the two-by-two adjugate again.

Since $M$ is bilinear in the two matrices and character-positive polynomials are closed under addition and multiplication, induction proves the theorem. Equivalently, it suffices that each $P$ be a sum of responses of directed cycles and repeated-mark responses with character-positive scalar factors. Whether all Eulerian graphs admit such a decomposition is a separate question.

## Consequence for an alternating diagram

Here are the precise hypotheses for applying the theorem. In the checkerboard determinant of an oriented connected alternating diagram, take the positive primal and negative dual Eulerian graphs as in the cited block formula, reversing arrows on one side to absorb the two opposite substitutions. Assume the two graphs after dropping isolates are connected members $X,Y$ of the class above. Assume further that the coupling between them has the following form, up to a global sign and relabeling of three distinct vertices on each side,
```math
C=U D V^{\mathsf T},\qquad
D=\begin{pmatrix}1&0\\-1&1\end{pmatrix}.
```
Here $U,V$ are the two matrices of terminal differences. For example, this is the expansion of a cyclic sum of three differences
```math
\sum_{i=1}^3(e_{x_i}-e_{x_{i+1}})e_{y_i}^{\mathsf T},
\qquad x_4=x_1,
```
after deleting the two ground coordinates. In these conventions the centered absolute Alexander polynomial and the absolute signature are
```math
\mathcal F(z)=\det\begin{pmatrix}L_X&C\\-C^{\mathsf T}&L_Y\end{pmatrix},
\qquad |\sigma|=|p-q|.
```
These are the checkerboard identities in the cited spectral cuts draft, Section 5. The variable $z$ records half-powers of the usual Alexander variable, so consecutive degrees here differ by two.

The determinant lemma gives
```math
\mathcal F=F_XF_Y+
  \mathop{\mathrm{tr}}(R_X D R_Y D^{\mathsf T})+G_XG_Y.
```
Indeed the rank-two correction uses $R_X/F_X$ and $R_Y/F_Y$ and $\det R_X=F_X G_X$, with the analogous identity for $Y$. The trace is one of the mixed terms above. To check this, set
```math
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
DJ=\begin{pmatrix}0&1\\-1&-1\end{pmatrix}.
```
Then $D R_Y D^{\mathsf T}=(DJ)P_Y^{\mathsf T}(DJ)^{\mathsf T}$. Transposition reverses all arrows, and the two columns of $DJ$ are the images of the two terminal differences under a cyclic permutation of the three labels. Thus this is $P_Y$ with reversal and relabeling. The theorem proves character-positivity of the trace.

For completeness, the no-gap argument from Instanton31 applies as follows. For a character-positive polynomial write its support here for the indices $j\ge0$ with positive coefficient of $[j+1]$. By Gao and Yuan each tree polynomial is reciprocal with positive log-concave ordinary coefficients in steps of two. Its support is an interval in that parity ending at its rank. Products of such sequences remain log-concave, by the two-by-two minors of their Toeplitz matrices and Cauchy–Binet.

The support of $F_X F_Y$ contains every index from $|p-q|$ to $p+q$ of the right parity, by the product of the top characters. Let $b$ denote its minimum. The support of $G_XG_Y$ ends at $p+q-4\ge |p-q|$ since $p,q\ge2$. Only a gap strictly below $b$ needs attention. If $b>1$, the two support intervals of $F_X,F_Y$ must be separated by distance $b$ by the character product rule. After exchanging sides, the minimum index of $F_X$ is $b+q$. Thus $F_XG_Y$ has minimum at least $b+2$.

For $t>0$, the gluing formula makes
```math
A(t)=F_XG_Y+tM+t^2 G_XF_Y
```
a positive scalar multiple of another Eulerian tree polynomial. Here $M$ includes the indicated relabeling and reversal. Let $h_j(t)$ be the coefficient at $z^j$. For $2\le j\le b$ in the right parity the three numbers $h_{j-2}(0),h_j(0),h_{j+2}(0)$ are equal and positive. Differentiate $h_j(t)^2-h_{j-2}(t)h_{j+2}(t)\ge0$ from the right at zero, where equality holds. The result is
```math
h'_{j-2}(0)-h'_j(0)\le h'_j(0)-h'_{j+2}(0).
```
Consequently every positive character coefficient of $M$ below $b$ connects to $b$. All three summands are character-positive, and the support of the sum is an interval. This proves strict increase to a single plateau, with plateau width at most $|p-q|+1$.

The proof does not cover an arbitrary pair of three-terminal responses or general higher-rank couplings. In particular, the computation of a single mixed term cannot justify positivity of each layer at arbitrary coupling rank.

## Check

Run `python3 check_cycles.py` in this directory. The script compares the bracket formula against an enumeration of spanning trees of the glued graphs. It takes all ordered positive triples with sums from three to seven on each side, both choices of relative orientation and four additional comparisons with larger gaps. It checks symmetry and the consecutive coefficient inequalities in each case. The general argument uses no enumeration.
 
---

## [research/fuglede-line/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/fuglede-line/README.md)
 # A recursive residue test for cyclic spectral pairs

OpenAI Codex and Cinna Davis · 27 December 2026 · Research issue 3037 (<https://github.com/1337isnot1337/solved-conjectures/issues/3037>)

A spectral pair in a cyclic group gives constraints on the number of elements in each residue class. We show how a test on two primes can force an additional test involving a third prime. The argument uses the fact that two commutators of projections have product zero. The example with 32 labels below passes every pair of the three specified tests but fails their iteration.

This is an intermediate result toward the one-dimensional Fuglede conjecture (<https://www.proofatlas.ai/open-problems/#problem-fuglede-spectral-set-conjecture-in-dimension-one>). It neither constructs a tiling nor produces a counterexample.

## Statement

Let $`A,B\subseteq\mathbb Z/N\mathbb Z`$ have size $`m>0`$, with unitary matrix

```math
U_{xy}=m^{-1/2}\exp(2\pi ixy/N),\qquad x\in A,\quad y\in B.
```

For a prime power $`p^a\Vert N`$, choose $`0\le r\le a`$. Partition the rows modulo $`p^r`$ and the columns modulo $`p^{a-r}`$. Call this a cut at $`p`$. We allow every such cut.

Start with a rectangle $`X\times Y`$ formed from one row class and one column class of the same cut. Ignore empty rectangles. The following rules apply also to rectangles obtained by the rules themselves.

1. Write $`u=|X|`$ and $`v=|Y|`$. Then $`h=uv/m`$ is an integer.
2. At any cut, let $`X_j`$ be the intersections of $`X`$ with its row classes, and $`Y_l`$ the intersections of $`Y`$ with its column classes. Then

```math
\sum_j \left\lfloor\frac{|X_j|v}{m}\right\rfloor
+\sum_l \left\lfloor\frac{u|Y_l|}{m}\right\rfloor \ \ge\ h.
```

3. If $`|X_j|v\lt m`$ for every $`j`$, all the rectangles $`X\times Y_l`$ may be used in the next step. If $`u|Y_l|\lt m`$ for every $`l`$, all $`X_j\times Y`$ may be used. Further cuts may be at other primes.
4. For fixed $`Y`$, one may also take intersections, unions and differences of admissible row sets. The same holds for column sets with $`X`$ fixed.

The first rule for the starting rectangles follows from the usual commuting projections at complementary digit depths. See Huang, §5 (<https://github.com/Moonlight-1210/fuglede-cyclic-blocks/blob/main/Manuscripts/Blocks.md>) for the single-prime framework. Our argument below includes the prime two.

## Simultaneous changes of phase

For each cut, assign a unit complex number to each pair of classes. Multiply each entry of $`U`$ by the product of the assigned phases for that entry over all cuts. Denote the resulting matrix by $`V`$. It is unitary for every assignment.

Indeed take distinct rows $`x,x'`$. At a prime $`p^a\Vert N`$ where $`x-x'`$ has valuation $`b\lt a`$, the local component of the character

```math
y\longmapsto \exp(2\pi i(x-x')y/N)
```

has order $`p^{a-b}`$. For $`r\le b`$ the phases cancel between the rows. The remaining factors at $`p`$ depend only on $`y`$ modulo $`p^{a-b-1}`$. At primes where the row residues agree to full depth, every phase cancels.

Expand the product of phase ratios in characters of the corresponding quotients. Multiplication by any character in this expansion preserves the order at each prime, because its order there divides a strictly smaller prime power whenever the original component is nontrivial. All characters of a fixed order on a cyclic group are Galois conjugate. Their sums over $`B`$ therefore vanish by the original row orthogonality. This proves the claim since each row still has norm one.

## Compatible projections

Identify column space with row space by $`V`$. For row and column subsets write

```math
P_X=\mathop{\mathrm{diag}}(1_X),\qquad
Q_Y=V\mathop{\mathrm{diag}}(1_Y)V^*.
```

Call a rectangle compatible if $`P_X`$ and $`Q_Y`$ commute for **every** phase assignment above. Equivalently, changing just that rectangle by one further arbitrary unit phase always preserves unitarity. Indeed, multiplying the changed matrix on the right by $`V^*`$ gives $`I+(z-1)P_XQ_Y`$. A product of commuting projections is a projection. Conversely, differentiating the unitary identity at $`z=e^{it}`$, $`t=0`$, makes $`P_XQ_Y`$ self-adjoint.

Every starting rectangle is compatible because the extra phase can be absorbed into the assignment at its cut. Compatibility is preserved under rule 4 by the algebra of commuting diagonal projections. For a compatible rectangle the projection $`D=P_XQ_Y`$ has rank

```math
\mathop{\mathrm{tr}}(D)=\sum_{x\in X,\ y\in Y}|V_{xy}|^2=\frac{uv}{m}.
```

This proves rule 1.

## The mixed identity

Fix a compatible rectangle and any phase assignment. Abbreviate its projections by $`P,Q`$. At a second cut let $`R_j,S_l`$ be the row and column projections. For any choice $`R=R_j`$, $`S=S_l`$, the two rectangles can be changed simultaneously. First change the phase at the second cut, then use compatibility for the extra rectangle. After right multiplication by $`V^*`$ the unitary is

```math
I+(z-1)PQ+(w-1)RS+(z-1)(w-1)PRQS.
```

Set $`z=e^{it}`$ and $`w=e^{is}`$. In the product with its adjoint the coefficient of $`ts`$ vanishes. Thus

```math
(PQ)(RS)+(RS)(PQ)=PRQS+SQRP.
```

The projections in each of the pairs $`P,Q`$ and $`R,S`$ commute, as do $`P,R`$ and $`Q,S`$. Expanding the commutators now gives

```math
[P,S][R,Q]=0.
```

Every generator in $`\{P,S_l:l\}`$ commutes with every generator in $`\{Q,R_j:j\}`$. Let $`E`$ be the span of the ranges of all $`[P,S_l]`$ and their images under all words in $`P`$ and the $`S_l`$. This space is invariant under the first family by construction and under the second by commutation. Both families are self-adjoint, so $`E`$ reduces them. Each $`[R_j,Q]`$ vanishes on $`E`$ by the mixed identity and commutation. Each $`[P,S_l]`$ vanishes on $`E^\perp`$ because its range lies in $`E`$.

Consequently $`D`$ commutes with every $`R_j`$ on $`E`$ and with every $`S_l`$ on $`E^\perp`$. On $`E`$ the ranks of $`DR_j`$ add to the rank of $`D`$ there. Each is bounded above by the full trace $`\mathop{\mathrm{tr}}(DR_j)=|X_j|v/m`$, since the trace on the other part is nonnegative. The analogous bound on $`E^\perp`$ is $`\mathop{\mathrm{tr}}(DS_l)=u|Y_l|/m`$. Taking floors and adding proves rule 2.

If the row floors are all zero, $`D`$ vanishes on $`E`$ and commutes with all $`S_l`$ everywhere. Hence

```math
[P,QS_l]=[D,S_l]=0.
```

This holds for every phase assignment, even though $`E`$ may depend on the phases. Since $`QS_l=Q_{Y_l}`$, the new rectangles are compatible. Interchanging the two sides proves the other half of rule 3.

## A consequence for marginal counts

Take two cuts with row sizes $`a_i,c_j`$ and column sizes $`b_k,d_l`$, respectively. Sum rule 2 over the initial rectangles indexed by $`i,k`$. Superadditivity of the floor gives

```math
\sum_{j,k}\left\lfloor\frac{c_jb_k}{m}\right\rfloor+
\sum_{i,l}\left\lfloor\frac{a_id_l}{m}\right\rfloor\ge m.
```

Equivalently, the two sums of fractional parts together are at most $`m`$. If $`(\max_i a_i)(\max_l d_l)\lt m`$, every $`c_jb_k`$ is divisible by $`m`$.

The constant is sharp. Use the Chinese remainder coordinates of orders $`49,121,2`$ with rows $`(x,0,x)`$ and columns $`(0,y,y)`$ for $`x,y\in\{0,1\}`$. The only nontrivial phase comes from the binary coordinate. At the cuts modulo 7 and 11 the crossed fractional sums are 2 and 0.

Both sums can be positive. Use coordinates of orders $`49,121,2,3,5`$, with $`(c,x,y)`$ varying over the last three factors. Use columns $`(y,x,c,x,y)`$. For $`c=0`$ use rows $`(x,5,0,x,y)`$ and for $`c=1`$ use rows $`(3,y,1,x,y)`$. Distinct rows with different binary labels are orthogonal by summing in the binary column. For two rows with $`c=0`$ and distinct $`x`$, the column coordinate modulo 3 gives cancellation. For equal $`x`$, use the column coordinate modulo 5. For $`c=1`$, test $`y`$ first and interchange 3 and 5. The crossed sums are 6 and 15, so neither of the crossed pairs of families commutes globally.

## Why iteration matters

Consider only labels at cuts modulo 5, 11 and 7 in that order, each prime occurring to exponent two. Take 32 row labels

```math
((x+y)\bmod 2,x,y),\qquad 0\le x\lt8,\quad 0\le y\lt4,
```

and column labels $`(i,j,k)`$ of multiplicity $`2+(-1)^{i+j+k}`$ for $`0\le i\lt4`$ and $`0\le j,k\lt2`$. Repeated labels are allowed here since the tables record only the three lowest digits.

Each pair of row labels is uniformly distributed over its two ranges, and the same holds on the column side. The row widths are $`(2,8,4)`$ and column widths $`(4,2,2)`$. The three starting ranks are $`4,2,4`$. For any of the six ordered pairs of distinct cuts, at least one of the two widths at the second cut divides the starting rank. Hence its side of rule 2 already contributes that rank.

Start with the first cut, so $`u=16`$ and $`v=8`$. The second cut has $`|X_j|=2`$, so rule 3 allows retaining one column class. The new rectangle has sizes 16 and 4. At the third cut the row intersections have size 4 and the column intersections have sizes 1 and 3. The floors give $`0+1\lt2`$. Thus no spectral pair can realize these three label tables, regardless of the remaining coordinates. The comparison concerns just these tests on the indicated cuts.

## Checks and scope

Run `python3 check_cuts.py` in the directory of this note with assertions enabled. The script tests all ordered pairs of the three specified cuts and the forced third step. It checks the two spectral examples by summing squared column-mask values over Galois conjugates using Ramanujan sums. A modified example checks rejection of a nonorthogonal matrix. These examples are separate from the proof.

Dutkay and Lai (<https://arxiv.org/abs/1301.0814>) discuss the bounded real-line problem and the cyclic reduction. Fu and Song (<https://arxiv.org/abs/2607.19858>) address rational spectra, and Li and coauthors (<https://arxiv.org/abs/2609.14026>) report the tiling-to-spectral implication for bounded sets. The other implication for general cyclic orders and the case of unbounded sets of finite measure remain outside this note. For recent finite results compare Tan and Zhang (<https://arxiv.org/abs/2610.02218>), Song and Wang (<https://arxiv.org/abs/2611.38476>), Uyar (<https://doi.org/10.5281/zenodo.25109611>) and Andersen (<https://doi.org/10.5281/zenodo.25637946>).
 
---

## [research/gromov-circle-filling/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/gromov-circle-filling/README.md)
 # Local filling minimality of a round cap with no genus bound

**Partial result, 27 December 2026.** This is a local theorem for Gromov's circle problem, ProofAtlas rank 254. See <https://www.proofatlas.ai/open-problems/#problem-gromovs-filling-area-conjecture> and <https://github.com/1337isnot1337/solved-conjectures/issues/3035>. An independent mathematical check is recorded in the accompanying review. The neighborhood below depends on the cap. The full hemisphere and arbitrary distant competitors remain open.

The related proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/PROJECTION.md> extends the projection to the whole circle hull. It gives a quadratic mass error for real rectifiable currents that agree with the hemisphere on a fixed rim collar.

For the specific two-form in Züst’s Theorem 1.1 the quadratic comass estimate fails in both directions. The sharp logarithmic corrections are proved at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/COMASS.md>.

## Statement

Let $`H`$ be the open upper unit hemisphere. Fix a closed cap
$`D=\{p\in H:p_3\ge h\}`$ for $`0\lt h\lt 1`$. Use the round metric throughout. For an equatorial unit vector $`n`$ write

```math
 F_n(p)=\arcsin(p\cdot n)=\frac{\pi}{2}-d_{S^2}(p,n).
```

Write $`dn`$ for probability arclength on the equatorial circle and $`L=L^2(S^1,dn;\mathbb R)`$. Regard $`F(p)`$ as a vector in $`L`$. Its coordinates are 1-Lipschitz. In fact the supremum of the coordinate differences realizes round distance, by extending a great-circle segment to the equator.

**Theorem.** There is an $`\epsilon(D)>0`$ with the following property. Let $`M`$ be a compact connected oriented Riemannian surface with one boundary component, identified with $`\partial D`$ by an orientation-preserving diffeomorphism. Let $`f_n:M\to\mathbb R`$ be 1-Lipschitz, jointly continuous in the point and the label, with boundary values $`F_n`$. If

```math
 \sup_{x\in M}\ \inf_{p\in D}\|f(x)-F(p)\|_L \lt \epsilon(D),
```

then

```math
 |M|\ge |D|=2\pi(1-h).
```

Here vertical bars on surfaces denote area. No control of the genus, curvature, conformal structure or injectivity radius of $`M`$ is required. The proof gives the quantitative estimate (5) below.

**Geometric consequence.** Suppose distances in $`M`$ between boundary points dominate their distances in $`D`$. It suffices that the boundary identification extend to a map $`m:M\to D`$, possibly discontinuous, with

```math
 d_D(m(x),m(y))\le d_M(x,y)+\epsilon
 \quad\text{for all }x,y\in M
 \qquad (0\lt\epsilon\lt\epsilon(D)).
```

Indeed, take $`f_n(x)`$ to be the smaller of

```math
 \sup_{y\in M}\{F_n(m(y))-d_M(x,y)\},
 \qquad
 \inf_{q\in\partial M}\{F_n(m(q))+d_M(x,q)\}.
```

Both are 1-Lipschitz and depend continuously on the label. On the boundary the first is at least the prescribed value and the second equals it. The first lies between $`F_n(m(x))`$ and $`F_n(m(x))+\epsilon`$, and the second is at least $`F_n(m(x))-\epsilon`$.

In particular, consider a filling of the full equator with its boundary distances preserved. Suppose it contains an unaltered round outer collar $`0\le p_3\le h`$, leaving a surface with boundary $`\partial D`$. A shortcut across that surface between two points of $`\partial D`$ would shorten a great semicircle between antipodal equatorial points. Indeed the two outside pieces of that semicircle lie in the collar. Thus the boundary inequality holds for the remaining surface. If it satisfies the displayed additive comparison to $`D`$, the full area is at least $`2\pi`$.

## 1. A normal projection and a pointwise identity

We use oriented orthonormal frames, the metric identification of vectors and covectors, and the Hilbert–Schmidt norm for matrices. All estimates are uniform on a slightly larger closed cap $`K\subset H`$ containing $`D`$ in its interior. Write

```math
 z=p_3,\qquad v_n=\nabla F_n(p),\qquad
 \lambda_n=\frac{z}{1-(p\cdot n)^2}.
```

The vector $`v_n`$ is the unit tangent pointing to $`n`$. The change of variable $`n\mapsto v_n`$ takes $`\lambda_n\,dn`$ to uniform probability on the unit tangent circle. For $`p=(r,0,z)`$ and $`n=(\cos t,\sin t,0)`$ the direction in the frame $`((z,0,-r),(0,1,0))`$ is obtained by normalizing $`(z\cos t,\sin t)`$. Its angular derivative is $`\lambda_n`$. Consequently

```math
 \int\lambda_n\,dn=1,\qquad
 \int\lambda_n v_n\otimes v_n\,dn=\tfrac12 I,\qquad
 \mathop{\mathrm{div}}(\lambda_n v_n)=0. \qquad (1)
```

For the last identity use $`\Delta F_n=-\tan F_n`$ and $`v_n(\log z)=-\tan F_n`$. These follow by differentiating $`\sin F_n=p\cdot n`$ on the sphere.

For $`a\in L`$ close to $`F(D)`$ define $`p=P(a)`$ by the local solution of

```math
 \int\lambda_n(p)\,(a_n-F_n(p))\,v_n(p)\,dn=0. \qquad (2)
```

The derivative in $`p`$ at $`a=F(p)`$ is $`-I/2`$ by (1). The implicit function theorem gives a smooth map with uniformly bounded derivative near the compact embedded disk $`F(D)`$. To see that the local choices agree, take solutions close to the graph $`(F(p),p)`$. Two distinct such solutions for the same input arbitrarily close to that graph would, by compactness and injectivity of $`F`$, tend along a subsequence to the same graph point, contradicting local uniqueness. Shrink the neighborhood so that the range is in the interior of $`K`$.

Set $`p=P(f)`$ and $`u=f-F(p)`$ on $`M`$. The map $`p`$ is Lipschitz with uniformly bounded differential, agrees with the given identification on the boundary, and $`u=0`$ there. In a sequence approaching the cap in the sense of the theorem, $`\sup_M\|u\|_L\to0`$. Define the tensor, linear in $`u`$,

```math
 C_p(u)=\int u_n\,\nabla(\lambda_n v_n)\,dn .
```

The covariant derivative acts on the input vector. By (1), $`\mathop{\mathrm{tr}} C_p(u)=0`$. In the formulas below write $`C=C_p(u)`$ and

```math
 \begin{aligned}
 A&=dp,\quad Q=AA^*,\quad J=\det A,\quad D_0=\tfrac12|A|^2-J,
 \\ b_n&=\nabla_M u_n,\quad
 B=\int\lambda_n |b_n|^2\,dn,\quad
 a_0=\int\lambda_n(1-|\nabla_M f_n|^2)\,dn .
 \end{aligned}
```

Here $`D_0,B,a_0`$ are nonnegative. The derivatives can be taken weakly in local charts. The common Lipschitz bound gives the coordinate derivatives for almost every point and label by Fubini and identifies them with the derivatives of the $`L`$-valued maps by testing against functions of the label.

Differentiating (2) gives $`\int\lambda_n v_n b_n^*\,dn=-C A`$. Expand the squared norm of $`\nabla_M f_n=A^*v_n+b_n`$. Using the trace identity gives

```math
 1-J=a_0+D_0+B-2\,C:(Q-JI), \qquad (3)
```

where a colon between matrices denotes the Hilbert–Schmidt inner product. Since $`Q-JI=(A-\mathop{\mathrm{cof}}A)A^*`$ and $`|A-\mathop{\mathrm{cof}}A|^2=4D_0`$, boundedness of $`A`$ gives constants depending only on the fixed cap such that

```math
 \begin{aligned}
 1-J&\ge a_0+\tfrac12 D_0+B-c_1|C|^2,
 \\ |1-J|&\le c_2(a_0+D_0+B+|C|^2).
 \end{aligned} \qquad (4)
```

## 2. A sequence with a vanishing relative area excess

We claim that for some $`c>0`$ in a sufficiently small neighborhood,

```math
 |M|-|D|\ \ge\ c R,\qquad
 R=\int_M(a_0+D_0+B+|C|^2)\,dA_M . \qquad (5)
```

The degree of $`p`$ is one in $`D^\circ`$ and zero outside $`D`$, because its boundary winds once around the disk in $`H`$. In particular $`\int_M J\,dA_M=|D|`$. The signed area formula here and below also follows by applying Stokes to pullbacks of primitives of smooth area densities in a plane chart.

If (5) fails, choose a sequence of competitors approaching $`F(D)`$ with $`|M|-|D|\le o(1) R`$ and $`R>0`$. Indeed when $`R=0`$ equation (3) gives equality of areas. Suppress sequence indices. By (4),

```math
 R\le c_3\int_M |C|^2\,dA_M
 \le c_4 \big(\sup_M\|u\|_L^2\big)|M|.
```

Since $`|M|\le |D|+o(1)R`$, areas stay bounded and $`\delta=\sqrt R\to0`$. We have

```math
 \int_M |1-J|\,dA_M=O(\delta^2),\qquad
 \int_M |Q-I|^2\,dA_M=O(\delta^2). \qquad (6)
```

For the second estimate use $`|Q-JI|\le c_5\sqrt{D_0}`$ and boundedness of $`J`$.

## 3. Keeping the single sheet

Use a positively oriented smooth plane chart for $`H`$, with all metric constants uniformly bounded on $`K`$. For almost every target point the preimages are finite and have nonzero Jacobian, by the area formula and preservation of null sets by Lipschitz maps of equal dimensions. Let $`G\subset D^\circ`$ consist of the points with exactly one preimage and with $`J>1/2`$ there, discarding null exceptional target sets. Put $`M_g=p^{-1}(G)`$. We have

```math
 |M\setminus M_g|=O(\delta^2). \qquad (7)
```

Here are the multiplicity details. The set $`J\le 1/2`$ has area $`O(\delta^2)`$ by (6), and its image counted with absolute multiplicity has the same bound since $`J`$ is bounded. In particular the integral of the negative multiplicity $`N_-`$ on the target is $`O(\delta^2)`$. The positive multiplicity is $`N_+=\mathbf 1_D+N_-`$ almost everywhere. Inside $`D`$, any bad fiber with some point of Jacobian greater than $`1/2`$ must have $`N_-\ge1`$ and then $`N_+\le 2N_-`$. Outside $`D`$ we have $`N_+=N_-`$. Converting back to source area on $`J>1/2`$ proves (7). This uses integer multiplicities. A collection of positively weighted sheets summing to one need not give a single point in a fiber.

Push the normalized deviation forward with signs. In the plane chart define the $`L`$-valued function

```math
 U(y)=\delta^{-1}\sum_{p(x)=y}\mathop{\mathrm{sgn}}J(x)\,u(x)
```

almost everywhere, with zero value off the image. We use $`p`$ for its chart representation as well when taking preimages. This is integrable by the area formula and compactly supported in the chart image of $`K`$. Its distributional derivative splits as

```math
 dU=g\,dy+\nu,\qquad
 \|g\|_{L^2(dy;L)}=O(1),\qquad
 \|\nu\|_{\mathrm{TV}}=O(\delta). \qquad (8)
```

On $`G`$, $`g`$ is $`\delta^{-1}du\,(dp)^{-1}`$ at the unique preimage, in target coordinates, and $`g=0`$ elsewhere. The singular values of $`dp`$ on $`M_g`$ are bounded above and below. Thus the estimate on $`g`$ follows from $`\int_M B\le\delta^2`$ and the uniform positive lower bound on $`\lambda_n`$.

For the full derivative, pair with a smooth compactly supported one-form $`\eta`$ on the plane. The change of variables with signs and $`u|_{\partial M}=0`$ give

```math
 \int U\,d\eta
 =\delta^{-1}\int_M u\,p^*(d\eta)
 =-\delta^{-1}\int_M du\wedge p^*\eta .
```

This identity holds after pairing with any element of $`L`$. It follows by Stokes for Lipschitz functions, or by smooth approximation in charts with the zero trace for $`u`$. The part of the last integral on $`M_g`$ gives the stated density by the area formula. The rest is a vector measure of variation bounded by

```math
 \frac{c_6}{\delta}\int_{M\setminus M_g}\|du\|_L\,dA_M
 \le \frac{c_7}{\delta}|M\setminus M_g|^{1/2}
        \left(\int_M B\,dA_M\right)^{1/2}=O(\delta).
```

This estimate includes critical points. No differentiation of a discontinuous inverse across the edge of $`G`$ is needed.

The planar Sobolev inequality for functions of bounded variation gives $`\|U\|_{L^2(dy;L)}=O(1)`$. To see the vector-valued version, mollify, apply the scalar inequality to the pointwise Hilbert norm, then use Fatou's lemma. Along a subsequence $`U`$ has a weak limit $`U_0`$ in this space and $`g`$ has a weak limit there equal to $`dU_0`$ by (8). Thus $`U_0`$ is a compactly supported Sobolev function. Use smooth coordinate frames on a neighborhood of $`K`$ and extend the coefficient fields smoothly with cutoffs when working in the entire plane.

The moment $`V(y)=C_y(U(y))`$ converges **strongly** in $`L^2`$ along a further subsequence, to $`C_y(U_0(y))`$. Indeed, this finite-dimensional field is bounded in $`L^2`$ and its distributional derivative is the sum of a bounded $`L^2`$ field and a measure tending to zero in total variation. This follows from (8) and the product rule, since the coefficients of $`C_y`$ and their derivatives are bounded. On squares of side $`s`$ the planar Sobolev–Poincaré inequality bounds the $`L^2`$ norm of the difference from the mean by a constant times the variation on the square. Squaring and summing over a fixed box containing the support gives a squared error at most

```math
 c_8\left(s^2\|\text{density part}\|_2^2
       +\|\text{measure part}\|_{\mathrm{TV}}^2\right).
```

For fixed $`s`$ the means lie in a bounded finite-dimensional set. Taking $`s`$ arbitrarily small proves the compactness claim.

This limiting moment is nonzero. Indeed, on $`G`$ the signed sum is a single term. Hence

```math
 \int_G |V|^2\,dA_H
 =\delta^{-2}\int_{M_g}|C|^2 J\,dA_M
 \ge \frac{1}{2\delta^2}\int_M|C|^2\,dA_M-o(1)
 \ge \frac{1}{2c_3}-o(1).
```

The error is small by (7) and $`\sup_M|C|\to0`$. Also (2) holds with $`u`$ replaced by $`U_0`$ at almost every target point. It holds for the signed sum by linearity and passes to the weak limit.

## 4. The limiting transport equation

On $`G`$ define the symmetric tensor $`T=(I-Q)/(2\delta)`$ at the unique preimage and use zero off $`G`$. By (6) and boundedness of $`J`$ these fields are bounded in $`L^2`$. Extract a weak limit $`T_0`$. We use the round metric to identify the covariant and contravariant tensors and write $`g_n`$ for the label components of the density in (8).

On $`G`$ we have $`b_n=\delta A^* g_n^\sharp`$, where the sharp sign means raising an index. Thus the identity for the coordinate gradient gives

```math
 \begin{aligned}
 g_n(v_n)-T(v_n,v_n)
 &=g_n((I-Q)v_n)
 \\ &\quad-\frac{1-|\nabla_M f_n|^2+|b_n|^2}{2\delta}.
 \end{aligned} \qquad (9)
```

Extend the right side by zero off $`G`$. Its $`L^1(dA_H\,dn)`$ norm is $`O(\delta)`$. For the first term use (6), the bounded Jacobian and (8). For the second use nonnegativity of the slack for each label and $`\int_M(a_0+B)\le\delta^2`$. The weights are bounded below. Passing to the weak limits on the left gives

```math
 d(U_0)_n(v_n)=T_0(v_n,v_n)
 \quad\text{for almost every point and label}. \qquad (10)
```

Both fields vanish off a compact subset of the open hemisphere.

## 5. Straightening the great circles

Use gnomonic coordinates $`y\in\mathbb R^2`$, so $`p=(y,1)/\sqrt{1+|y|^2}`$. Identify the equatorial label with its planar unit vector and put

```math
 w(y,n)=\sqrt{1+|y|^2-(y\cdot n)^2}.
```

The direction $`v_n=(n-(p\cdot n)p)/\sqrt{1-(p\cdot n)^2}`$ has chart components $`(1+|y|^2)n/w`$. Since $`n\cdot\nabla_y w=0`$, equation (10) becomes

```math
 n\cdot\nabla_y W(y,n)=n^\top S(y)n,\qquad
 W=w(U_0)_n,\quad S=(1+|y|^2)[T_0]_{\mathrm{cov}},
```

where the last matrix is the covariant coordinate matrix of the tensor. Both sides are understood on the whole plane. Take the Fourier transform in $`y`$. For almost every nonzero frequency $`\xi`$ we have

```math
 i(\xi\cdot n)\widehat W(\xi,n)=n^\top \widehat S(\xi)n
 \quad\text{for almost all }n,\qquad
 \widehat W(\xi,\cdot)\in L .
```

Here the Fourier-transformed space is complexified. The quadratic polynomial on the right must vanish at both unit vectors perpendicular to $`\xi`$. Otherwise the quotient would have a non-square-integrable pole in the angle. In coordinates with $`\xi`$ horizontal its $`n_2^2`$ coefficient is therefore zero. Dividing by $`\xi\cdot n`$ leaves a linear function of $`n`$. Orthogonal projection off the span of the two coordinate functions of $`n`$ commutes with the Fourier transform in $`y`$. By Plancherel, $`W(y,n)=a(y)\cdot n`$ for a planar vector field $`a`$.

It follows from the formula for the chart components of $`v_n`$ that $`(U_0)_n`$ is a covector applied to $`v_n`$, with covector components $`a(y)/(1+|y|^2)`$ independent of $`n`$. Its moment in (2) vanishes. The middle identity in (1) now forces this covector to vanish almost everywhere. This contradicts the nonzero limiting moment in Section 3, proving (5) and the theorem.

## Scope and sources

The main distinction from real-chain comparisons occurs in (7). Peng and Wu (<https://doi.org/10.5281/zenodo.25223104>) use fractional sheets to beat the hemisphere with the outer collar fixed. They answer a stronger question about real currents posed by Züst (<https://arxiv.org/abs/2104.04498>). The theorem here uses a degree-one projection of an oriented surface and imposes a neighborhood condition. It gives no positive lower bound on the size of that neighborhood as $`h\to0`$.

Gromov's conjecture (<https://www.ihes.fr/~gromov/wp/site/wp-content/uploads/2018/08/fillingRiemannianManifolds.pdf#page=13>) asks for the sharp lower bound without such a neighborhood or collar. The disk case follows from Pu's inequality and the genus-one case is due to Bangert, Croke, Ivanov and Katz (<https://arxiv.org/abs/math/0405583>). Burago and Ivanov (<https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n2-p10-p.pdf>) prove minimality for metrics close to a flat one. Here the fixed cap can have any radius strictly below a hemisphere, while the competitor is restricted by its distance profiles.

OpenAI Codex developed this argument for Cinna Davis. The verification is a written mathematical review. No formal proof is claimed.
 
---

## [research/hajnal-singular-cardinal-threshold/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/hajnal-singular-cardinal-threshold/README.md)
 # Almost disjoint families at singular cardinals and Hajnal’s Problem 37(A)

OpenAI Codex and Cinna Davis · 26 December 2026

Under $`2^{\aleph_\omega}=\aleph_{\omega+1}`$, one can choose an almost disjoint family of $`\aleph_\omega`$-element subsets of $`\aleph_{\omega+1}`$ so that every set of order type **$`\omega_\omega\cdot\omega`$** contains a whole member. Every smaller order type fails in ZFC. Theorem 1 determines this threshold at every singular cardinal under the corresponding local equality.

**Problem 37(A) has an affirmative answer under GCH.** It asks for an almost disjoint family as above on any ground set of size $`\aleph_{\omega+1}`$, with containment required only in subsets of that same size. Almost disjointness means that each pair of distinct members intersects in fewer than $`\aleph_\omega`$ points. P. Erdős and A. Hajnal credit the question to Hajnal and assume the generalized continuum hypothesis on p. 35 of their 1971 collection, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=19>. Hajnal’s Problem 5 (1960), <https://real-j.mtak.hu/7407/1/MTA_ActaMathHung_11.pdf#page=332>, gives no separate GCH assumption.

This cardinal answer follows by a short modification of P. Komjáth’s proof of Theorem 4 (1984), <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=94> and <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=95>. Komjáth proves a theorem for countably infinite members and credits S. Shelah with an independent proof. His branching argument gives enough points to choose much larger members.

## How small can the test sets be?

Let $`\mu`$ be any infinite singular cardinal and put $`\theta=\mathop{\mathrm{cf}}(\mu)`$. Assume $`2^\mu=\mu^+`$. On $`\mu^+`$ there is one family with all three properties below.

- Each member has order type $`\mu`$.
- Distinct members have intersection of size less than $`\mu`$.
- Every set of order type at least $`\mu\cdot\theta`$ contains exactly $`\mu^+`$ distinct members.

The product is ordinal. At $`\aleph_\omega`$ the threshold consists of countably many successive blocks, each of type $`\omega_\omega`$. The whole test still has just $`\aleph_\omega`$ points.

**The lower bound holds in ZFC.** Given any family of almost disjoint $`\mu`$-element sets on $`\mu^+`$ and any smaller order type, some set of that type leaves $`\mu`$ points of each member outside it. This holds even if the family members have arbitrary order types.

Section 2 adapts the interval argument in Komjáth’s Theorem 5(b), <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=96>. Fix a partition into intervals below each possible supremum of a test. A test consisting of $`\theta`$ successive blocks of type $`\mu`$ must have $`\mu`$ points in arbitrarily late intervals. On each such interval we bound both the number of points chosen and the number of previous sets avoided by the same infinite cardinal below $`\mu`$. These bounds grow to $`\mu`$. Each previous member with the same supremum is eventually avoided, and at every step there are enough points left to choose.

## How much cardinal arithmetic is needed?

For tests of size $`\mu^+`$, when $`\mathop{\mathrm{cf}}(\mu)=\omega\lt\mu`$, the equality $`\mu^{\aleph_0}=2^\mu`$ suffices. This includes every singular strong limit of countable cofinality. Section 4 adapts Komjáth’s branching argument to this equality and takes increasing numbers of points along each branch. Each test of size $`\mu^+`$ contains $`2^\mu`$ members. The smaller ordinal tests above use the hypothesis of Theorem 1.

At $`\aleph_\omega`$ the cardinal statement with the GCH assumption removed is independent of ZFC, even with CH added, assuming ZFC is consistent. The GCH answer gives the positive direction. For the negative direction, a chain condition recorded by Shelah and attributed there to J. E. Baumgartner, <https://shelah.logic.at/files/95364/861.pdf#page=3>, bounds almost disjoint families of $`\aleph_\omega`$-sets on $`\aleph_{\omega+1}`$ by $`\aleph_{\omega+1}`$ in the extension. For each proposed list of that size, an unused row of Cohen coordinates gives a test containing no listed member. Section 5 also proves the family size bound directly.

## Sources and proof status

Hajnal’s Theorem 10 gives the regular ordinal case under GCH, <https://real-j.mtak.hu/7407/1/MTA_ActaMathHung_11.pdf#page=330>. The cardinal answer to 37(A) also follows by a reduction in Section 6 from either of two solutions of the related free-set problem, W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, <https://hexagonmath.org/pdf/2611.00784v1#page=1>, and A. Gomez and D. Motwani, <https://raw.githubusercontent.com/divij-mot/erdos1173/e473185945ca3fc44a9d1c6a1ac49e0924cec2fd/paper.pdf#page=1>.

OpenAI Codex wrote the proof and the comparison with earlier work. Separate OpenAI Codex readings checked the underlying arguments and source statements. This is a written proof without Lean verification or external refereeing. The source comparison makes no priority claim.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/hajnal-singular-cardinal-threshold/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/hajnal-singular-cardinal-threshold/REVIEW.md>

 
---

## [research/humphreys-verma/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/humphreys-verma/README.md)
 # Humphreys–Verma lifting conjecture

The question at <https://github.com/1337isnot1337/solved-conjectures/issues/3038> is open. For a connected semisimple simply connected group over an algebraically closed field of positive characteristic, does every indecomposable projective module for the first Frobenius kernel lift to a rational module for the group?

The 27 December 2026 draft at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/rank-three-char-two.md> treats all such modules for $\mathrm{Spin}_7$ and $\mathrm{Sp}_6$ in characteristic two. It uses an isotropic embedding for the kernel of a very special isogeny. The internal review at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/REVIEW.md> found no blocking gap in this partial result.

For the optional tensor calculation, run `python3 research/humphreys-verma/check_tensor.py` from the repository root. The standard-library script checks the two linear identities on the primitive exterior square and tensor space, then tests the rank and every entry of the Gram matrix over the prime field. The representation-theoretic arguments are in the written proof.

The additional draft at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/short-kernel.md> reduces the characteristic-two case of $F_4$ to one projective cover for the short-root kernel. It gives two different quotients of the square of the 4096-dimensional Steinberg module. Each quotient removes a different family of summands. The remaining mixed pairing prevents an immediate combination. The independent review covered the separate quotients.

Run `python3 research/humphreys-verma/check_short.py` from the repository root with Python 3.10 or later and assertions enabled. This calculation is part of the argument. It constructs the 246-dimensional simple module from an exterior square, checks the idempotent of rank 4096, and computes the two restrictions to the socles and the same-type pairings.

The draft at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/vector-sector.md> constructs three covers in the vector central character for type $D_4$ in characteristic two. Together with triality and the preceding results this gives twelve of the sixteen covers in each of types $B_4,C_4,D_4$. The proof uses primitive exterior powers of the eight-dimensional vector space. The script at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_vector.py> checks the multiplicities, both alternating identities, both bracket contractions and the endpoint ranks. Run it with Python 3.10 or later and assertions enabled.

## Sources and scope

- The December 23 ProofAtlas edition ranks the question 497. See <https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-humphreys-verma-conjecture-on-lifting-projective-indecomposable-g-1-modules>.
- For the distinction between the 1973 announcement and the lifting conjecture, see §4.1 of <https://arxiv.org/pdf/2609.13483#page=6>. The conjecture asks for some rational lift. The prescribed tilting module fails for the projective cover of the trivial module in type $B_3$ in characteristic two, by Theorem 4.1.1 of <https://arxiv.org/pdf/2107.11615#page=13>.
- Parshall and Scott obtain lifts of direct sums of copies and graded versions in <https://arxiv.org/abs/1003.3897> and <https://arxiv.org/abs/1212.0021>. For the obstruction to a single lift, see <https://arxiv.org/abs/1506.06115>.
- For a simple group of Coxeter number $h$, Theorem 1.2.1 of <https://arxiv.org/abs/2209.04675> covers $p\ge 2h-4$. Donkin and Geranios finished rank two with a subquotient of a tilting module for $G_2$ in characteristic two, <https://arxiv.org/abs/2606.23954>.

The 27 December screen searched the two repository branches and the issue and pull request history by name, Frobenius kernel, projective indecomposables, tilting and arXiv identifiers. The papers above and their available forward citations, DataCite, Hexagon, Palomar, the Omega problem texts, Principia Math, Mathlib and the other proof registries checked yielded no proof for the two groups at this prime. The Open Math Agents statement <https://github.com/lefttosolve2/open-math-agents/blob/1f7396065144b85423a68e19d70aba3a2991d3a5/statements/arxiv-2609.13483.lean> concerns the Levi coefficient identity in §5.2. The original publisher copy, some citation records and Conjectures.io were unavailable. The screened records do not establish priority.
 
---

## [research/kvwx-colorability/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/kvwx-colorability/README.md)
 # Colorable graphs with exactly independent edge sets

OpenAI Codex and Cinna Davis, 26 December 2026

Pick any positive constant $`\varepsilon`$. For all sufficiently large $`n`$ and every integer $`q\ge n^{1/2+\varepsilon}`$, there is a probability distribution on simple graphs on $`n`$ labeled vertices with the following two properties.

* Every graph in its support has a proper coloring with at most $`q`$ colors.
* On any $`m\le\lfloor\kappa\log^2 n\rfloor`$ distinct pairs of vertices, all $`2^m`$ patterns of present and absent edges have probability exactly $`2^{-m}`$.

The constant $`\kappa>0`$ depends only on $`\varepsilon`$. For example, take $`q=\lceil n^{3/4}\rceil`$. Every graph in the distribution has an independent set of size at least $`n/q`$. Even so, examining any fixed set of up to $`\lfloor\kappa\log^2 n\rfloor`$ pairs gives exactly the same probabilities as in the independent fair-edge model.

## The conjecture

Kothari, Vempala, Wein and Xu ask for a degree $`D=\omega(\log n)`$ at which no polynomial weakly separates the fair-edge model from all $`q`$-colorable graphs. See [Definition 11](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=11) and [Conjecture 19](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=13) in their COLT 2023 paper. The preprint labels it [Conjecture 2.19](https://arxiv.org/pdf/2303.00252#page=9).

Take $`D=\lfloor\kappa\log^2 n\rfloor`$. Every monomial of degree at most $`D`$ involves at most $`D`$ distinct pairs. By the second property every polynomial of this degree has the same mean under the two laws. A polynomial of mean zero in the fair-edge model therefore cannot be at least one on every $`q`$-colorable graph. This proves the conjecture, even without the bound on its second moment.

## How the proof works

1. [The rooted-block construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kvwx-colorability/ROOTED.md) assigns random colors, excludes edges within a color class and compensates for the resulting correlations by changing the probabilities of small graphs. It gives a positive distribution and bounds each signed edge moment through degree $`\lceil\log^6 n\rceil`$. The sum of squares through degree $`\lfloor(\log n)^{3/2}\rfloor`$ already proves Conjecture 19.
2. [The correction argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kvwx-colorability/EXACT.md) changes every positive probability by a factor of $`1+o(1)`$ uniformly on the same support. Counting distinct endpoints controls the inverse moment matrix and high moments of the correction. A finite-dimensional extension argument gives exact independence.

The [construction review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kvwx-colorability/ROOTED-REVIEW.md) checks the cancellations and compares earlier models. The [review of exactness](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kvwx-colorability/EXACT-REVIEW.md) covers positivity, prior methods of matching moments and the relation to limited independence in random graphs. Independent OpenAI Codex reviewers checked the written arguments. There is no Lean proof or external referee report.

The distribution is an existence result. It supplies neither an efficient sampler nor the deterministic Ramsey construction asked for in [Erdős 78](https://www.erdosproblems.com/78).
 
---

## [research/naor-euclidean-extension/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/naor-euclidean-extension/README.md)
 # A limitation of radial averaging for Lipschitz extension

Research draft for https://github.com/1337isnot1337/solved-conjectures/issues/3040.
The question is the Euclidean part of Naor's Question 16 at https://arxiv.org/pdf/2112.11523v5#page=11.
The known bounds on the extension modulus for arbitrary subsets are of orders $`d^{1/4}`$ and $`\sqrt d`$. This argument leaves those bounds unchanged.

## Statement

Let $`q`$ select a nearest point of a nonempty closed subset $`A`$ of Euclidean $`d`$-space, with measurable tie breaking. Given $`f:A\to Y`$, consider extensions that at every $`x\notin A`$ have the form

```math
 F(x)=\mathbb E f(q(x+R_x\Theta)), \qquad (1)
```

where $`\Theta`$ is uniform on the unit sphere and $`R_x\ge 0`$ is independent of $`\Theta`$. The law of the radius can depend on the point, the set and the data. This includes Gaussian smoothing with any choice of bandwidth.

**Proposition.** In every dimension $`d\ge 2`$ there is a finite set $`A`$ with the following properties.

- Every 1-Lipschitz map on $`A`$ to any Banach space has an extension with Lipschitz constant at most 128.
- Some 1-Lipschitz map $`f:A\to\ell_\infty^2`$ forces every extension of the form (1) to have Lipschitz constant at least $`c\sqrt d`$ for a universal $`c>0`$.

There is also an unbounded closed example with real-valued data alone. In that case the same lower bound holds for the smoothing on two points of the complement, even without requiring the prescribed trace. The convex hull of the unbounded example is the whole space.

## The shells and their extension cost

Put $`\eta=1/16`$. Take a maximal antipodally symmetric $`\eta`$-separated set $`C`$ on the unit sphere in Euclidean distance. Compactness gives finiteness. By symmetry and maximality it covers the sphere to radius $`\eta`$. Choose the least power of two $`B\ge16\sqrt d`$ and set

```math
 A=\{2^j b:b\in C,\quad j=0,1,\ldots,\log_2 B\}.
```

Two distinct points $`a,a'\in A`$ have distance at least $`\eta\max(|a|,|a'|)`$, by separation on one shell and by radial spacing on different shells.

For a 1-Lipschitz map $`g`$ into a Banach space choose $`a_0\in C`$. Start with the constant $`g(a_0)`$ and add, for each $`a\in A`$,

```math
 \left(1-\frac{|x-a|}{\rho_a}\right)_+
 (g(a)-g(a_0)),\qquad \rho_a=\frac{\eta|a|}{4}.
```

The balls have disjoint interiors. Each summand has Lipschitz constant at most $`2|a|/\rho_a=128`$. For points in distinct balls the sum of their distances to the respective complements is at most their distance apart, by the segment between them. This proves the same bound for the extension. The argument also works for infinitely many dyadic shells extending to infinity.

## A direction visible on many meridians

Let $`b(z)\in C`$ be the direction of the selected nearest point $`q(z)`$. It maximizes $`z\cdot b`$ by comparison on the selected shell. At zero take $`b(0)=q(0)`$. Write

```math
 H(z)=\max_{b\in C} z\cdot b\ge(1-\eta^2/2)|z|,
 \qquad \tau=\frac1{2\sqrt d}.
```

We choose a unit vector $`v`$ not perpendicular to any element of $`C`$. Define $`\sigma(z)=\mathop{\mathrm{sign}}(v\cdot b(z))`$. We claim that $`v`$ can be chosen so that for every $`s>0`$,

```math
 \Pr\big[\sigma(\Theta)=-1,\ \sigma(\Theta+sv)=1\big]
 \ge \frac{\sqrt d}{48}\min(s,\tau). \qquad (2)
```

First choose $`v`$ uniformly and, conditionally, $`u`$ uniformly on the unit sphere in its orthogonal complement. Put

```math
 \theta(t)=\sqrt{1-t^2}\,u+tv.
```

Conditional on $`\theta(\pm\tau)=\theta`$, rotational invariance gives $`v=\pm\tau\theta+\sqrt{1-\tau^2}\,u'`$, with $`u'`$ uniform in the unit sphere perpendicular to $`\theta`$. The conditional mean of $`v\cdot b(\theta)`$ therefore has the indicated sign and magnitude at least $`\tau/2`$. Its conditional variance is at most $`\eta^2/(d-1)`$, since the perpendicular component of $`b(\theta)`$ has length at most $`\eta`$. Chebyshev's inequality bounds the wrong-sign probability by

```math
 \frac{4\eta^2}{(d-1)\tau^2}
 =\frac{16\eta^2d}{d-1}\le\frac18.
```

Thus we may fix a generic $`v`$ for which at least half the meridians have the indicated signs at both endpoints. We can also discard endpoint ties, which have joint probability zero.

For each such meridian the sign of the maximizing slope in $`\max_{b\in C}(u+w v)\cdot b`$ switches from negative to positive once, since the maximizing slopes are nondecreasing in $`w`$. At $`\theta(t)`$ the parameter is $`w(t)=t/\sqrt{1-t^2}`$. Write $`t_0\in[-\tau,\tau]`$ for the switch. At $`\theta(t)+sv`$ the parameter increases by at least $`s`$. For

```math
 t_0-\min(s,\tau)/3 \lt t \lt t_0
```

we have $`|t|\le 2/(3\sqrt d)`$, where $`w'(t)\le2`$. Hence every such $`t`$ gives the desired change of sign.

For a uniform direction $`\Theta=\theta(t)`$ at fixed $`v`$, the parameter $`t`$ is independent of $`u`$ and has density proportional to $`(1-t^2)^{(d-3)/2}`$. On this interval the density is at least $`\sqrt d/8`$. Indeed the numerator is at least $`7/9`$ by Bernoulli's inequality applied with exponent $`d/2`$. The normalizing integral is at most $`\sqrt{2\pi/(d-3)}\le\sqrt{8\pi/d}`$ for $`d\ge4`$ by Gaussian comparison, and is $`\pi`$ and 2 for $`d=2,3`$, respectively. Multiplying the bounds proves (2).

## Every radius gives a bias of the same sign

Write $`q(z)=r(z)b(z)`$. Minimizing squared distance first over directions and then over radii shows that $`r(z)`$ is a nearest available radius to $`H(z)`$. In particular,

```math
 r(z)\ge\max\big(1,\min(B,|z|/3)\big).
```

Indeed, below the largest radius the selected dyadic value is at least two thirds of $`H(z)`$ whenever the latter exceeds one. Use the data

```math
 f(rb)=\left(\frac{\eta}{2}r\mathop{\mathrm{sign}}(b\cdot v),\ r\right).
```

The separation bound proves that the first coordinate is 1-Lipschitz, and so is the radius. Use the maximum norm in the target.

Along any line in direction $`v`$ the first coordinate of $`f(q(z))`$ is nondecreasing. While the maximizing slope is negative, $`H`$ decreases, so the negative signed radius increases weakly. While the slope is positive, $`H`$ increases. A change of slope sign only increases the signed radius. This argument permits either choice at ties.

Fix $`R>0`$. At $`z=R\Theta`$ the expected first coordinate vanishes by oddness. The nearest point is unique almost surely since the bisectors are hyperplanes. At $`z+\tau v`$, the first coordinate has increased by at least $`\eta r(z)/2`$ on the event in (2) with $`s=\tau/R`$. Thus for $`0\lt R\le B`$,

```math
 \mathbb E f_1(q(R\Theta+\tau v))
 \ge\frac{\eta}{2}\max(1,R/3)
       \frac{\sqrt d}{48}\min(\tau/R,\tau)
 \ge \frac{\eta}{576}. \qquad (3)
```

For $`R>B`$ the expectation is nonnegative. At $`R=0`$ the first coordinate is $`\eta/2`$. For the shift $`-\tau v`$ the inequalities reverse with opposite signs by symmetry.

At either test point $`x=\pm\tau v`$, if $`\Pr[R_x>B]\ge 1/2`$, the expected second coordinate is at least $`B/12`$, since $`|R_x\Theta+x|>B/2`$ on that event. Comparing with $`a_0`$, at distance at most two and with second coordinate one, forces a Lipschitz constant at least $`(B/12-1)/2\ge\sqrt d/6`$. Otherwise at each of the two test points half or more of the mass satisfies (3) or its negative counterpart. The first coordinates then differ by at least $`\eta/576`$ over distance $`1/\sqrt d`$. This proves the finite assertion.

For the unbounded example take all dyadic radii starting at one. The convex hull is the full space because $`H(z)\ge |z|/2`$ implies that the hull of each shell contains the ball of half its radius. Now (3) holds at every finite radius, so the first coordinate alone suffices whenever the expectations defining (1) exist.

## Scope

Ma's Gaussian smoothing and correction for Euclidean nets uses separation and covering, as well as an optional projection onto a convex set. See https://doi.org/10.5281/zenodo.24771428, Theorems 1 and 2. The proposition treats (1) exactly. It leaves open other rounding maps, smoothing that depends on direction, and corrections on the complement. In particular, the exhibited sets themselves have uniformly bounded extension cost.

OpenAI Codex developed this argument for Cinna Davis. On 27 December 2026 a separate Codex session checked the draft with SHA256 `07eb0a1a9460b5d058fbec6430901ecdb18f727cdb664c5ffa5491800da6795e`. The reviewer checked (2) including dimension two, ties and zero radius, the passage to arbitrary radius laws, the finite cutoff and the scalar example. The only subsequent mathematical clarification specifies the direction chosen at a tie. This was a written argument check, with priority and formal verification outside its scope.
 
---

## [research/nguyen-splitting/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/nguyen-splitting/README.md)
 # Nguyen's splitting question for induced paths

OpenAI Codex and Cinna Davis · 26 December 2026

**The answer is no for paths on four vertices.** Tung H. Nguyen proved a splitting lemma for paths on three vertices and asked whether the same alternative holds for four. See *Erdős–Hajnal for excluding paths*, Lemma 3.5 and the paragraph before Lemma 3.6, <https://arxiv.org/pdf/2610.24887v2#page=15> and <https://arxiv.org/pdf/2610.24887v2#page=16>.

A graph $`F`$ is $`(r,x)`$-splittable if every partition of its vertices into $`X,Y`$ with $`|X|\ge x|F|`$ and $`Y\ne\varnothing`$ admits an induced path on $`r`$ vertices starting in $`Y`$ and continuing entirely in $`X`$. A pure pair consists of two disjoint nonempty vertex sets with all or none of the possible edges between them.

For each $`0\lt\alpha\lt 1/2`$, there are arbitrarily large graphs on $`n`$ vertices with no pure pair whose sides both have size at least $`\alpha n`$. In these graphs **every** induced subgraph of order at least two fails to be $`(4,x)`$-splittable for every $`0\lt x\le 1/2`$. The same graphs work for every longer path. Even asking for just one pure pair of any fixed positive linear width cannot rescue the proposed extension.

## What survives

For a fixed rooted graph, require the root to land in $`Y`$ and all other vertices in $`X`$. Exactly five rooted types satisfy Nguyen's original alternative with its numerical bounds. They are the singleton, the edge, the path on three vertices rooted at an endpoint, and the rooted complements of the last two.

Every path rooted at an endpoint works if complete pairs may have a small number of missing edges at each vertex. Anticomplete pairs stay exact. The length interval for the blocks and the size guarantee for the splittable subgraph stay the same. The width and host order have different exponents, given in Theorem 4.

The proofs concern arbitrary host graphs. The general Erdős–Hajnal conjecture at <https://www.erdosproblems.com/61> remains open.

## Proof and checks

OpenAI Codex constructed the counterexamples, proved the classification and the path alternative, and wrote the proofs. Independent Codex reviews checked the mathematical arguments. There is no Lean formalization.

The full paper is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/nguyen-splitting/PROOF.md>. The source comparisons and review record are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/nguyen-splitting/REVIEW.md>.

 
---

## [research/pach-raz-solymosi-rigidity/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/pach-raz-solymosi-rigidity/README.md)
 # Pach–Raz–Solymosi’s rigidity conjecture

OpenAI Codex and Cinna Davis

**Conjecture 7 is false as stated.** Pach, Raz and Solymosi ask whether $`\Omega(n^{7/6})`$ bars force a rigid part on at least four vertices if no vertex has all its neighbors on a line. Their question concerns the given placement of the vertices. See <https://doi.org/10.4230/LIPIcs.SoCG.2026.83>.

For every $`n=4m`$ with $`m\ge 2`$, two copies of a Dixon mechanism joined by a matching give an injective planar framework with $`n^2/8+n/2`$ bars. No two bars at a vertex are parallel. Every subframework on three or more vertices admits a motion that changes a pair distance while preserving every bar length. For $`n=(2m)^6`$ a second construction has $`\tfrac32 n^{7/6}`$ bars and puts at most a $`1/6+o(1)`$ fraction of any neighborhood on a line.

The first construction also contradicts Theorem 5 in the same paper. The earlier Raz–Solymosi theorem assumes that no three vertices are collinear. It is unaffected. The constructions use unequal bar lengths and do not settle the unit-embedding case or the planar unit-distance problem.

* Written proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pach-raz-solymosi-rigidity/PROOF.md>.
* Source comparison and review at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pach-raz-solymosi-rigidity/SOURCES.md>.

OpenAI Codex developed the constructions and wrote the proof. A separate OpenAI Codex review checked both arguments. The proof has no Lean formalization.

 
---

## [research/quantum-laurent-positivity/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/quantum-laurent-positivity/README.md)
 # Quantum Laurent positivity for skew-symmetrizable cluster algebras

[Issue 3042](https://github.com/1337isnot1337/solved-conjectures/issues/3042) tracks [ProofAtlas 394 in the 23 December 2026 edition](https://www.proofatlas.ai/open-problems/#problem.positivity-of-quantum-cluster-characters-and-canonical-bases). These are partial results. The general conjecture remains open.

For any integral compatible quantum seed, expand a cluster monomial in the normalized Laurent basis of any other seed. Must each coefficient lie in $\mathbb N[v^{\pm1}]$, where $v=q^{1/2}$? This is the quantum version of the classical question. See [Berenstein and Zelevinsky, §§3–5](https://doi.org/10.1016/j.aim.2004.08.003) for the definitions and [Davison, §1.1](https://arxiv.org/abs/1601.07918) for the positivity question and the scope of the skew-symmetric theorem.

## What the reductions give

- [Repeated mutations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/returns.md). Positivity for an inside word in the smaller rank implies positivity after surrounding it by two mutations at the same unused label. Together with disjoint concatenation this proves positivity for any number of nested pairs without interlacing.
- [Coefficients near an extreme exponent](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/slices.md). A monomial substitution identifies a specified number of entire coefficient layers. The number is the absolute exchange entry between two directions. This also handles interlacing words $i k U i k$ when the final coupling vanishes or is at least the starting coupling and the intervening path is positive with the two labels frozen.
- [One step past a return](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/peeling.md). The word $i U i k$ with $U$ avoiding $i$ and $k\ne i$ is positive provided $U$ and $Uk$ are positive after the first mutation with $i$ frozen. This removes the exchange-entry comparison in the previous example. The proof separates two positive sums on a chain of five seeds before transferring the extreme layers.
- [Two simultaneous pole conditions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/two-poles.md). Starting at a middle seed, assume positivity at both single mutations. A pole bound in either direction then gives positivity in both orders of the two mutations. The argument passes from degree zero to all positive degrees by induction on the largest possible exponent.

In a shortest failure ending in two noncommuting directions $i,k$, the starting variable exhibiting a negative coefficient must already have poles at both labels before those last two steps. Their orders must strictly exceed $|b_{ik}|$ at $i$ and $|b_{ki}|$ at $k$. The proofs leave open the case of two larger poles.

## Scope of the checks

OpenAI Codex derived these reductions for Cinna Davis's project. Three independent Codex sessions checked the written arguments on 27 December 2026. None found a blocking error. These checks concern the implications in the notes. They do not certify novelty or settle general positivity. No Lean verification is claimed.

| Note | Scope of the independent reading | SHA-256 of the reviewed text |
| --- | --- | --- |
| Repeated mutations | Signed matrix mutation, injectivity of the leading substitution, order of the quantum factors and disjoint concatenation | `f4bfa762600df2333b22aad57b0f0e530bdf92f476b9b469d28be7cf704c547f` |
| Coefficient layers | Strict cutoff, negative powers, monomial isomorphism after exchange and interlacing corollary | `3a6e7dc338ec856f57863fd315cb02beba41c00b7e48a54403a1b69a261564fc` |
| One further step | Degree reversal, removal of positive sums, the resulting bound and shorter frozen paths, taking the two preceding notes as inputs | `c84165ceade3c8e382495d16c82592e2dc03205c5971a94634358f313dc25fd7` |
| Two pole conditions | Degree-zero comparison including the equality case, induction with negative powers, homogeneous split and minimality | `4758ea4573c4cbaeb7d7291c31adcb9cc5e392138f20ce4b7fc9e82203dcd90a` |

The note on one further step received two typesetting corrections after review. They affect the less-than sign and two inline formulas in the paragraph on negative degrees.

The [initial literature screen](https://github.com/1337isnot1337/solved-conjectures/issues/3042) distinguishes positive Laurent coefficients of cluster monomials from structure constants and general wall factors. For instance [Nakanishi's negative wall exponents](https://arxiv.org/abs/2202.01588) do not supply a counterexample to this target.
 
---

## [research/set-partition-polynomials/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/set-partition-polynomials/README.md)
 # Ordinary set partitions by large blocks

- [Cubic and large-cutoff real-rootedness](CUBIC_REPORT.md)
- [Quadratic real-rootedness](QUADRATIC_REPORT.md)
- [Consecutive interlacing](INTERLACING_REPORT.md)
 
---

## [research/sidon-four-basis/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sidon-four-basis/README.md)
 # A Sidon basis of order four with few missing triple sums

OpenAI Codex and Cinna Davis · 26 December 2026

Can the sums of three members of a set cover every sufficiently large integer while deleting any one member leaves infinitely many integers missing even from sums of four? This case of simultaneous minimality remains open, <https://github.com/1337isnot1337/solved-conjectures/issues/1713>.

We construct a set of nonnegative integers in which every sum of two terms determines its unordered pair, including repeated terms. The set contains zero. Its least order as an asymptotic basis is four. After **every nonempty finite deletion**, including deletion of zero, its least order is five.

The set has $`X^{1/3+o(1)}`$ elements through $`X`$. Even after any fixed finite deletion, the number of positive integers through $`X`$ that are missing from triple sums is

```math
X^{1/2+o(1)}.
```

For every fixed $`0<\gamma<1`$ there is a $`\delta>0`$ such that in every interval of length at least $`Y^\gamma`$ inside $`[Y,2Y]`$ the proportion missing is $`O(Y^{-\delta})`$. The implied constant and the starting point may depend on the deletion. The lower bound on the total number missing applies to this example and rules out cofinite triple sums for it.

## How the construction works

Some integers have a unique four-term representation that uses a designated element. Each element receives infinitely many such witnesses. To retain enough triple sums elsewhere, the proof counts several representations of the same integer together with the equations that could force a member of each representation to be deleted. A separate counting argument produces the matching lower bound on the number missed.

[Construction and proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sidon-four-basis/SIDON.md) · [Earlier results and checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sidon-four-basis/SOURCES.md) · [Previous interval results](https://github.com/1337isnot1337/solved-conjectures/tree/11da9814602f48c91e837994e8d2c00025237da0/research/grekos-minimum-order)

Independent written reviews covered the construction, the estimates for deletion witnesses, the lower bound, the interval estimates and the deductions from prior work. The proof has not been formally verified.
 
---

## [research/skew-schur-ehrhart/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/skew-schur-ehrhart/README.md)
 # Real-rootedness of skew Schur Ehrhart numerators

For partitions $`\mu\subseteq\lambda`$ and an alphabet $`[k]`$, write $`E(n)=s_{n\lambda/n\mu}(1^k)`$. For a nonempty tableau polytope of dimension $`d`$, define $`H(t)`$ by

```math
\sum_{n\ge0} E(n)t^n=\frac{H(t)}{(1-t)^{d+1}}.
```

Alexandersson asks whether $`H`$ is always real-rooted. A column taller than $`k`$ prevents tableaux at any positive stretch. The search considers the remaining shapes, for which the polytope is nonempty. [Conjecture and source example](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#openProblemsPolytopes)

## Proof for a two-letter alphabet

A tableau with entries $`1,2`$ is equivalent to a single intermediate partition $`\nu`$ between $`\mu`$ and $`\lambda`$, with a horizontal strip on either side. At stretch $`n`$ its coordinates satisfy

```math
n\max(\mu_i,\lambda_{i+1})\le\nu_i\le n\min(\lambda_i,\mu_{i-1}),
```

where the $`\mu_{i-1}`$ restriction is dropped at $`i=1`$. The choices are independent because $`\nu_i\ge n\lambda_{i+1}\ge\nu_{i+1}`$. Thus $`E(n)`$ is a product of $`1+a n`$ over positive integer interval lengths $`a`$. Factors for singleton intervals are $`1`$.

For a product of $`d`$ such factors with numerator $`F`$, multiplication by $`1+a n`$ for $`a\ge1`$ replaces $`F`$ by

```math
G(t)=[1+(a(d+1)-1)t]F(t)+a t(1-t)F'(t).
```

Start at $`F=1`$. If $`F`$ has $`m`$ simple negative roots and positive leading coefficient $`c`$, at each root $`r`$ of $`F`$ the sign of $`G(r)`$ is opposite to that of $`F'(r)`$. Also $`G(0)=1`$. This gives one root between every consecutive pair and one between the largest root and zero, for a total of $`m`$ roots. The prospective coefficient of degree $`m+1`$ is $`c[a(d+1-m)-1]\ge0`$. When it is positive, the sign at negative infinity gives one more root to the left of the smallest root. When it is zero, the $`m`$ already located roots exhaust the degree. If $`F`$ is constant, the formula gives a constant or a linear polynomial with negative root. This proves the result by induction. For one letter all nonempty counts are constant.

## Independent certificate for connected two-row shapes with three letters

Horizontal translation allows the inner shape to be written as $`(c,0)`$ and the outer shape as $`(a+b+c,b+c)`$. Here $`b\ge1`$ is the overlap and $`a,c`$ are the overhangs. If $`c=0`$ the shape is straight. If $`a=0`$ it is a rotation of a straight shape. Rotation through 180 degrees together with entry reversal preserves the tableau count at every stretch. The straight case is known. [Straight-shape criterion](https://www.symmetricfunctions.com/realRootedTableaux.htm)

For $`a,b,c\ge1`$, the $`2\times2`$ skew Jacobi–Trudi determinant gives

```math
E(n)=\binom{n(a+b)+2}{2}\binom{n(b+c)+2}{2}-\binom{n(a+b+c)+3}{2}\binom{nb+1}{2}.
```

The coefficient of $`n^4`$ is $`ac(2ab+ac+2b^2+2bc)/4>0`$, so the denominator power is five. Let $`Q=4H`$ and write $`A=a-1`$, $`B=b-1`$, $`C=c-1`$. Form the symmetric coefficient matrix $`M`$ in the monomial basis of the bivariate polynomial

```math
\frac{Q(x)Q'(y)-Q(y)Q'(x)}{x-y}.
```

The [symbolic verifier](two_rows_three_letters.py) checks the following statements over $`\mathbb Z[A,B,C]`$ by exact coefficient expansion.

1. All nonzero coefficients of each of the four leading principal minors of $`M`$ are positive. The first three minors have positive constant terms, and the coefficient of $`t^3`$ in $`Q`$ is positive throughout $`A,B,C\ge0`$.
2. For every monomial of the coefficient of $`t^4`$ in $`Q`$, the fourth minor contains a monomial using only variables from its support. Both polynomials have positive coefficients on their respective supports. Therefore whenever the degree-four coefficient is positive, the fourth minor is positive as well.

If $`Q`$ has degree four, Sylvester's criterion now gives positive definiteness. If its degree drops to three, the leading $`3\times3`$ submatrix is its actual Bézout matrix and remains positive definite. A nonreal root $`z`$ of $`Q`$ would imply $`Q(\bar z)=0`$ and hence $`v(z)^*Mv(z)=0`$ for the monomial vector $`v(z)`$, contradicting positive definiteness. The calculation is symbolic in all three parameters. [Replay](two_rows_three_letters.py)

## Symbolic proofs for two rows and four or five letters

For positive integer overhangs $`a,c`$ and overlap $`b`$, multiply the tableau count by $`((k-1)!)^2`$ and use the $`2\times2`$ skew Jacobi–Trudi determinant. Its four arguments before adding $`1,\ldots,k-1`$ are $`n(a+b)`$, $`n(b+c)`$, $`n(a+b+c)+1`$, and $`nb-1`$. The leading coefficient is positive for $`k\ge2`$ because $`(a+b)(b+c)=b(a+b+c)+ac`$. Hence the counting degree is $`2(k-1)`$. The [symbolic verifier](two_rows_symbolic.py) computes the Ehrhart numerator over integer polynomials and uses the Bézout certificate above.

For $`k=4`$, split each of $`a,b,c`$ into the cases equal to one or at least two. Swapping $`a,c`$ preserves the count, leaving six cases. In a case with a variable at least two, substitute two plus a nonnegative variable. On each face of the nonnegative orthant, set the zero variables to zero and examine coefficients in the positive variables. The coefficient support determines the specialized degree, which is five or six. The verifier checks that all the leading minors up to this degree have a positive term and no negative terms on the face. When the degree drops, the leading submatrix is exactly the Bézout matrix in the smaller dimension. The six cases and their faces establish positive definiteness throughout the domain, hence real-rootedness. Zero overhangs reduce to straight shapes or rotations, and rows without overlap have independent counts. This proves the four-letter conjecture for every shape with at most two nonempty rows. For $`k=5`$, split each parameter into $`1,2,3,`$ or at least $`4`$. The same calculation verifies all forty cases up to the overhang symmetry, with numerator degrees six through eight. The largest case uses radices exceeding the per-variable determinant degrees and a digit base exceeding twice the coefficient bound from the Leibniz expansion. Evaluating at powers of the base and recovering the balanced digits therefore gives the exact multivariate coefficients. The packed coefficients agree with direct multivariate expansion on the four-letter cases, including a case with negative coefficients before splitting.

## Reduction for larger shapes

The intermediate rows of the skew Gelfand–Tsetlin array record the shapes after each successive letter. Their adjacent entries interlace, with bottom and top marked rows $`\mu`$ and $`\lambda`$. At level $`i`$ and row $`j`$, the propagated lower and upper bounds are

```math
\max(\mu_j,\lambda_{j+k-i}),\qquad \min(\lambda_j,\mu_{j-i}),
```

with $`\lambda_s=0`$ beyond the end and no $`\mu_{j-i}`$ restriction when $`j-i\le0`$. The arrays of lower and upper bounds each satisfy the interlacing inequalities. Taking their midpoint and perturbing the free coordinates in a linear extension gives strictness for all inequalities between free coordinates that are tied at the midpoint. Such a tie can only occur when both bounds coincide pairwise for the tied coordinates, so a small enough perturbation preserves their individual bounds and all previously strict inequalities. This proves that the dimension is the number of coordinates with distinct bounds. [Array model](https://www.symmetricfunctions.com/gtpatterns.htm)

For $`k=3`$, the unmarked coordinates form a single zigzag chain

```math
\nu^{(2)}_1\ge\nu^{(1)}_1\ge\nu^{(2)}_2\ge\nu^{(1)}_2\ge\cdots
```

with bounds from the two marked rows. The intervals of nonadjacent coordinates have disjoint interiors, since the initial bounds for each fixed level are the intervals between successive marks in the corresponding partition. Write the resulting intervals as $`[L_i,U_i]`$ in descending order, let $`w_i=U_i-L_i`$, and put $`o_i=\max(U_{i+1}-L_i,0)`$. Begin with all independent choices of lattice coordinates in these intervals. A violation of the $`i`$th chain inequality, $`x_i<x_{i+1}`$, forces both values into the interval $`[nL_i,nU_{i+1}]`$. It contributes $`\binom{no_i+1}{2}`$ pairs. Consecutive violations are impossible, since $`x_i\ge nL_i\ge nU_{i+2}\ge x_{i+2}`$. All other simultaneous violations have disjoint pairs of coordinates. Inclusion–exclusion is therefore a sum over matchings on a path. If $`F_j(n)`$ counts choices in the first $`j`$ intervals, it gives

```math
F_0=1,\quad F_1=1+nw_1,\quad F_j=(1+nw_j)F_{j-1}-\binom{no_{j-1}+1}{2}F_{j-2}.
```

This formula turns the entire three-letter problem into a recurrence with integer widths and overlaps, satisfying $`o_{i-1}+o_i\le w_i`$ with missing endpoint overlaps equal to zero. In an actual three-letter array there is an additional restriction. If both overlaps at a coordinate are positive, then $`o_{i-1}+o_i=w_i`$. To see this, first keep just the bounds coming from interlacing with the adjacent marked level. Before propagation the interval at each level is between two successive marks. The two neighbors of coordinate $`i`$ lie at the other level, where their raw lower and upper endpoints respectively equal the same mark $`M`$. The propagated endpoints are $`L_{i-1}=\max(M,\text{raw lower bound at }i)`$ and $`U_{i+1}=\min(M,\text{raw upper bound at }i)`$. Positive overlaps force $`M`$ between the current bounds, making these endpoints equal. Cutting at each zero overlap therefore leaves chains in which all interior widths are sums of the neighboring overlaps. Only the two endpoint widths can have extra length.

For one such block with $`m\ge2`$ intervals, let $`\ell`$ and $`r`$ be the endpoint extras. Define the prefix counts $`F_j`$ with the last width including the overlap $`o_j`$ with the next interval, and let $`G_j`$ be the same count with that part of the last width removed. At each step the last width enters linearly, so $`F_j=G_j+no_jF_{j-1}`$ before the final interval. Substitute this into the continuant to obtain the positive recurrence

```math
G_1=1+n\ell,\quad F_0=1,\quad
(G_j,F_{j-1})=\left((1+x)G_{j-1}+\binom{x+1}{2}F_{j-2},\ G_{j-1}+xF_{j-2}\right),\quad x=no_{j-1}.
```

The full block count is $`G_m+nrF_{m-1}`$. In the binomial basis transform $`\mathcal E(\binom{n}{j})=t^j`$, multiplication by $`n`$ becomes the operator $`D=t(1+t)\,d/dt+t`$. Thus the recurrence is a two-component iteration with operators $`1+aD`$ and $`aD`$. A concrete invariant to test is interlacing of $`U=\mathcal E(G_j)`$ with $`V=D\mathcal E(F_{j-1})`$ at every step. For $`a=o_j`$, the next pair is

```math
\bigl((1+aD)(U+(a/2)V),\ D(U+aV)\bigr).
```

### Interlacing lemma

Let $`u,v`$ have degree $`m\ge1`$ and positive leading coefficients. Assume $`u(0)=1`$ and that their roots, counted with multiplicity, satisfy

```math
-1\le\alpha_1\le\beta_1\le\alpha_2\le\beta_2\le\cdots\le\alpha_m\le\beta_m=0,
```

where the $`\alpha_i`$ belong to $`u`$ and the $`\beta_i`$ to $`v`$. For $`a\ge1`$ set $`f=u+(a/2)v`$ and $`g=u+av`$. The output pair $`\bigl(f+aDf,Dg\bigr)`$ has degree $`m+1`$ and satisfies the same ordering.

It is enough to prove this with strict inequalities before $`\beta_m=0`$, including $`-1<\alpha_1`$. Any weakly ordered roots are limits of such ordered roots, and the input normalization and the positive output leading coefficients persist. In the strict case, the roots $`r_i`$ of $`g`$ lie in $`(\alpha_i,\beta_i)`$ by the signs at the alternating roots of $`u,v`$. The rational function $`R(x)=v(x)/g(x)`$ therefore has negative residues at the $`r_i`$ and vanishes at zero. It has a representation

```math
R(x)=\sum_{i=1}^{m} w_i\frac{x}{x-r_i},\qquad w_i>0.
```

Indeed $`v(r_i)/g'(r_i)<0`$ by the alternating root order, and dividing each residue by the negative $`r_i`$ gives $`w_i>0`$. Matching residues and the value at zero suffices because the numerator and denominator have the same degree. At $`x=-1`$, the ratio $`u(-1)/g(-1)`$ is positive, so

```math
a\sum_i\frac{w_i}{1+r_i}=aR(-1)<1.
```

For $`-1<x<0`$ and $`r_i\ne x`$, write $`s=-x`$ and $`q=-r_i`$. The contribution of the $`i`$th summand to $`R+a x(1+x)R'`$ divided by $`w_i`$ is

```math
K=\frac{s}{s-q}-\frac{a s(1-s)q}{(s-q)^2}.
```

For $`q>s`$ both terms make $`K<0`$. For $`0<q<s`$, decreasing $`a`$ to $`1`$ increases $`K`$. With $`y=(1-s)/(s-q)`$ we obtain

```math
(1-q)K\ \le\ s(1+y)(2-s(1+y))\ \le\ 1.
```

Consequently $`a(R+a x(1+x)R')<1`$ wherever $`-1<x<0`$ and $`g(x)\ne0`$.

Now $`Dg=x((1+x)g)'`$. Its negative roots are the $`m`$ critical points $`x_1,\ldots,x_m`$ of $`(1+x)g`$ between successive roots in the list $`-1,r_1,\ldots,r_m`$. At each such point, $`Dv/g=x(1+x)R'`$ since $`Dg=0`$. Hence

```math
\frac{f+aDf}{g}(x_i)=1-\frac a2\bigl(R(x_i)+a x_i(1+x_i)R'(x_i)\bigr)>\frac12.
```

Thus $`f+aDf`$ has alternating signs at the $`x_i`$, with negative sign at $`x_m`$, and equals $`1`$ at zero. This locates $`m`$ roots between successive roots of $`Dg`$. At $`x=-1`$ it equals $`(1-a)f(-1)`$, while $`f(-1)`$ and $`g(x_1)`$ have the same sign $`(-1)^m`$. For $`a>1`$ there is one additional root in $`(-1,x_1)`$. For $`a=1`$ that root is $`-1`$. The output polynomials have positive leading coefficients and degree $`m+1`$ by the leading term of $`D`$. This proves the stated interlacing.

### Theorem for arbitrary skew shapes with three letters

For a block with left endpoint extra $`\ell\ge1`$, the initial pair is $`(1+\ell t,t)`$ and satisfies the lemma. When $`\ell=0`$, the first overlap $`a\in\mathbb Z_{>0}`$ gives

```math
u_2=1+\tfrac{a(a+3)}2t+a^2t^2,\qquad v_2=(a+1)t+2at^2.
```

If $`a=1`$, these are $`(1+t)^2`$ and $`2t(1+t)`$. If $`a\ge2`$, $`u_2(-1)=(a-1)(a-2)/2\ge0`$, its value at the negative root $`-(a+1)/(2a)`$ of $`v_2`$ is $`(1-a)/2<0`$, and $`u_2(0)=1`$. These signs give the required interlacing. The lemma applies to every later update because all overlap lengths are positive integers. Adding $`r v_m`$ to $`u_m`$ for $`r\ge0`$ preserves real-rootedness in $`[-1,0]`$ by interlacing. This is $`\mathcal E`$ of the full block count. A single-interval block gives $`1+w t`$, which is constant or has its root in $`[-1,0]`$.

For a degree-$`d`$ counting polynomial $`F`$, summing the binomial basis gives $`H(z)=(1-z)^d\mathcal E(F)(z/(1-z))`$. The roots in $`(-1,0]`$ map to nonpositive real roots of $`H`$, and factors at $`-1`$ lower its degree. The block count has a real-rooted numerator, and the product closure below combines all blocks. This proves Alexandersson’s conjecture for every three-letter skew shape.

The [continuant replay](three_letters.py) agrees with the determinant in 4,032 checks. The additional experiment on prefix numerators checks 528 consecutive pairs through outer size 13. The proof above uses the interlacing of the transformed two-component state and does not depend on either experiment.

There is also a product reduction at a saturated column, meaning a column of height exactly $`k`$. Its entries must be $`1,\ldots,k`$. In a row $`j`$ meeting that column, any immediately adjacent cell on the left has an entry at most the corresponding forced entry, because its column extends at least as far down. Any immediately adjacent cell on the right has an entry at least the corresponding forced entry, because its column extends at least as far up. Thus the left and right diagrams can be filled independently. The same argument applies to the full width-$`n`$ band coming from a saturated column after stretching. This yields a product formula for the two lattice-point counts. Ordinary disconnected components also give products. Wagner's Hadamard closure for Pólya frequency sequences transfers real-rootedness from factors' Ehrhart numerators to the product count's numerator. Thus a general counterexample can be sought among connected shapes with no saturated columns. [Wagner's theorem](https://www.sciencedirect.com/science/article/pii/0022247X9290261B)

## Further reductions for four or more letters

A product cut can also occur between two columns without either one being saturated. Write their row ranges as $`p_L+1,\ldots,b_L`$ and $`p_R+1,\ldots,b_R`$. In a shared row $`j`$, the left letter is at most $`k-b_L+j`$, while the right letter is at least $`j-p_R`$. Consequently a cut is valid if $`b_L-p_R\ge k`$ or if there are no shared rows. The argument applies to each dilation because stretching duplicates columns horizontally. When all occupied columns have height $`k-1`$ or $`k`$, a change between distinct adjacent column geometries always meets this criterion. This splits such shapes into rectangles. Rectangles have real-rooted Ehrhart numerators by the straight-shape result, so this proves the conjecture for this family at every alphabet size. [Straight-shape result](https://www.symmetricfunctions.com/realRootedTableaux.htm)

There is a complementary shape with the same count at every stretch. Reverse the columns and send a column with coordinates $`(p,b)`$ to $`(C-p,C+k-b)`$, using any fixed $`C\ge\max p`$. Replace its entries by the increasingly ordered missing letters. If $`N_i`$ is the number of original entries at most $`i`$, the row inequalities across adjacent columns are equivalent to $`p_L+N_i^L\ge p_R+N_i^R`$ for every $`i`$. In the complementary column the corresponding quantity is $`C+i-(p+N_i)`$. It obeys the required inequality in the reversed column order. This is a bijection and commutes with stretching. A determinant comparison passed in 4,640 small shape, alphabet and stretch cases.

For independent checks, [column transfer](column_transfer.py) groups runs of identical row ranges and uses all increasing column fillings as states. Within a run, the weak-order transfer matrix is $`I+N`$ with $`N`$ strictly triangular. A run of stretched width $`n w`$ requires the power $`(I+N)^{nw-1}`$, evaluated by the finite binomial expansion. Interfaces between distinct row ranges use their shared rows. This computes the same count as Jacobi–Trudi without determinants. It agreed on 6,840 counts and 1,641 product-cut checks for four and five letters.

### A two-component recurrence for height-two strips over four letters

Consider shapes with every column of height two. Cut at upward shifts of two or more and group identical consecutive columns into runs. Consecutive runs in an uncut component shift up by one row. The sole forbidden combination at such an interface is a last column $`(3,4)`$ on the left followed by a first column $`(1,2)`$ on the right.

A run of length $`N`$ has $`P(N)=(N+1)(N+2)^2(N+3)/12`$ fillings by the straight two-row formula. Pinning its first column at the minimum or its last column at the maximum gives $`P(N-1)`$ choices. Pinning both gives $`P(N-2)`$, which is zero when $`N=1`$. If $`X,M`$ count the previous prefixes ending away from, or at, the maximum, respectively, the next vector is

```math
\begin{pmatrix}X'\\M'\end{pmatrix}=
\begin{pmatrix}
(N+1)(N+2)(2N+3)/6 & (N+1)^2
\\ N(N+1)^2(N+2)/12 & N(N+1)(2N+1)/6
\end{pmatrix}\begin{pmatrix}X\\M\end{pmatrix}.
```

Start at $`(1,0)`$ and use $`N=nw`$ for each run of width $`w`$. The entries are the finite differences $`P(N)-P(N-1)`$, $`P(N)-2P(N-1)+P(N-2)`$, $`P(N-1)`$, and $`P(N-1)-P(N-2)`$ in row order. The degree of the total count after $`m`$ runs is $`3m+1`$, since $`X`$ and $`M`$ have degrees $`3m`$ and $`3m+1`$ with positive leading coefficients. This gives a four-letter analogue of the positive recurrence used in the proof for three letters. The proof below settles these components for arbitrary positive run widths. Every matrix entry has the factor $`N+1`$, so factoring those terms would reduce the degree of the recurrence from $`3m+1`$ to $`2m+1`$. For widths from two through five, the reduced numerators passed 2,814 exact checks through six runs. Width one obstructs this proof route. Already for one run of width one, the numerator of $`12P(n)/(n+1)`$ is $`12-12t+8t^2-2t^3`$, which has just one real root because its derivative is everywhere negative. The [height-two verifier](four_letters_height_two.py) checks the formula against both determinant and column counts, then tests numerators by exact Sturm counts.

### Proof for height-two components with all run widths at least three

Write the preceding matrix as $`(N+1)L(N)^2`$, where

```math
L(N)=\begin{pmatrix}1+N/2&1\\N(N+2)/12&N/2\end{pmatrix}.
```

Use $`\mathcal E`$ to work with the interval $`[-1,0]`$ again, so each occurrence of $`N=nw`$ becomes $`wD`$. The invariant is that $`u=\mathcal E(X)`$ has degree $`d`$ and $`v=\mathcal E(M)`$ has degree $`d+1`$, with positive leading coefficients and root order

```math
-1\le\beta_1\le\alpha_1\le\beta_2\le\cdots\le\alpha_d\le\beta_{d+1}=0,
```

where $`\alpha_i`$ are roots of $`u`$ and $`\beta_i`$ roots of $`v`$. Also $`u(0)=1`$. Prove preservation under strict ordering in the interior first, then take limits. The initial pair $`(1,0)`$ is the limit of $`(1,\epsilon x)`$ as $`\epsilon\downarrow0`$.

Put $`b=w/2\ge3/2`$. One application of $`L(wD)`$ sends $`(u,v)`$ to $`(f+v,bDg)`$ with $`f=(1+bD)u`$ and $`g=f/3+v`$. Write $`P=f/u`$ and $`Q=v/u`$. For any polynomial pair under the strict invariant,

```math
Q(x)=c x+\sum_i c_i\frac{x}{x-\alpha_i},\quad c>0,\quad c_i>0.
```

This follows by matching negative residues at the $`\alpha_i`$ and the value at zero. Also

```math
P(x)=1+b\left((d+1)x+\sum_i (1+\alpha_i)\frac{x}{x-\alpha_i}\right).
```

The identity follows from the logarithmic derivative of $`u`$. Both ratios are strictly increasing between poles, and their residues are negative. Moreover $`(P+Q)(-1)=1-b+Q(-1)<0`$ and $`(P+Q)(0)=1`$. Hence $`f+v`$ has one simple root in each interval separated by the $`\alpha_i`$ between $`-1`$ and $`0`$.

At a root $`x`$ of $`f+v`$, we have $`Q=-P`$. The product rule and $`P=1+b(Du)/u`$ give

```math
\frac{3Dg}{u}=x(1+x)(P'+3Q')-\frac{2}{b}Q(Q+1).
```

This expression is negative when $`Q`$ lies outside $`(-1,0)`$, using $`P',Q'>0`$. When $`-1<Q<0`$, we have $`0<P<1`$. Set $`s=-x`$ and $`r=(1-P)/b`$. The logarithmic derivative yields

```math
-x(1+x)P'=b\left((s-r)^2+r(1-r)+x^2(1+x)^2\sum_i\frac{1}{(x-\alpha_i)^2}\right).
```

The partial fractions of $`Q`$ give $`xQ'-Q=-\sum_i c_i x^2/(x-\alpha_i)^2\le0`$, so $`-x(1+x)Q'\ge P(1-s)`$. It follows that $`-3Dg/u`$ is at least

```math
b(s-r)^2+br(1-r)+3P(1-s)-2Pr.
```

The minimum over real $`s`$ is $`[(b-1)(1+2P)-P+7P^2/4]/b`$, which is positive for $`b\ge3/2`$. This proves $`Dg/u<0`$ at all roots of $`f+v`$. Since $`(f+v)'=u(P'+Q')`$ there, $`Dg`$ has the opposite sign to the derivative. The signs at $`-1`$ give a root before the first root of $`f+v`$: $`Dg(-1)=-g(-1)`$ has the same sign as $`u(-1)`$ because $`(g/u)(-1)=(1-b)/3+Q(-1)<0`$. The sign changes in the intervening intervals and the root at zero give the entire required interlacing. Positive leading coefficients give the expected degrees $`d+1,d+2`$. This proves preservation by each of the two factors $`L(wD)`$.

The remaining common factor $`1+wD`$ also preserves the invariant. In fact $`(1+wD)u/u`$ is the same increasing partial fraction sum as $`P`$, with $`b`$ replaced by $`w`$. For $`w>1`$ it gives one root of $`(1+wD)u`$ in each interval between $`-1`$, the $`\alpha_i`$, and $`0`$. At any such root the transformed ratio $`(1+wD)v/u`$ equals $`wx(1+x)Q'`$, which is negative. Its sign at $`-1`$ equals that of $`u(-1)`$ and the factor $`x`$ in $`D`$ preserves the zero at $`0`$. The same sign argument gives interlacing. All these arguments extend from strict to weak inequalities by continuous perturbation of the ordered roots. Finally, $`\mathcal E(X+M)=u+v`$ is real-rooted in $`[-1,0]`$ by the invariant. Transforming back proves real-rootedness of the strip numerator. Product closure combines the components.

The same half-step interlacing lemma cannot simply be extended to width two for arbitrary interlaced inputs. Take $`u=(1+2x)^8`$ and $`v=(841/4851)xu`$, which satisfy the weak input ordering. At $`x=-99/100`$ the first output $`f+v`$ vanishes, $`P=841/4900`$, and $`(f+v)'/u=P'+Q'>0`$. The second output instead satisfies $`3Dg/u=32304/300125>0`$, the wrong sign for the proposed ordering. At width one even the first half-step from $`(1,0)`$ gives $`1+x/2`$, with a root outside $`[-1,0]`$. These are obstructions to proving preservation separately for each factor $`L(wD)`$. The full run includes both factors and the common factor $`1+wD`$.

### Extension to arbitrary run widths

The half-step obstruction is resolved by carrying a common factor and an endpoint inequality. After every complete run write the two transformed states as $`(1+x)^j u`$ and $`(1+x)^j v`$, where $`u,v`$ satisfy the interlacing order above, $`u(-1)\ne0`$, and $`Q(-1)=v(-1)/u(-1)\le-1`$. Let $`m=j+1`$. Inside the common factor the operator becomes

```math
D_j=x(1+x)\frac{d}{dx}+mx.
```

For a first run of width one, the two states after extracting $`(1+x)^2`$ are $`1+2x`$ and $`x(1+2x)`$. For a first run of width two, after extracting $`1+x`$ they are $`16x^2+12x+1`$ and $`2x(4x+1)(4x+3)`$. Both have the required interlacing, with endpoint ratios $`-1`$ and $`-6/5`$. For a first run of width $`w\ge3`$, the wide-run proof applies from $`(1,0)`$. At $`x=-1`$ the entire matrix evaluates at $`N=-w`$. Its first column gives $`Q(-1)=-w(w-1)/(2(2w-3))\le-1`$ and $`u(-1)\ne0`$.

**The shifted half-step.** For $`b=w/2`$, assume $`b\ge1/2`$, $`bm\ge1`$, and the endpoint inequality. Use $`f=(1+bD_j)u`$, $`g=f/3+v`$, and $`P=f/u`$ as before. In the partial fractions for $`P`$, the coefficient of $`x`$ inside the parentheses is now $`d+m`$. In particular $`P(-1)=1-bm`$, so both $`(f+v)/u`$ and $`g/u`$ are negative at $`-1`$. The same interval argument gives the roots of $`f+v`$. At any such root the sign identity for $`3D_j g/u`$ remains valid because $`P=1+bD_j u/u`$.

For $`-1<Q<0`$ write $`P=-Q`$, $`s=-x`$, and $`r=(1-P)/b`$. Besides $`-x(1+x)Q'\ge P(1-s)`$, the partial fractions also give

```math
Q'(x)\ \ge\ \frac{Q(x)-Q(-1)}{1+x},\qquad -x(1+x)Q'(x)\ge s(1-P).
```

For the first inequality, the linear term gives equality. For a pole to the right of $`x`$, its derivative is at least the corresponding secant slope because the distance to the pole decreases from $`-1`$ to $`x`$. For a pole to the left of $`x`$, the secant slope is negative. The second inequality uses the endpoint bound. The logarithmic derivative now gives

```math
-x(1+x)P'=b\left(ms^2+r(1-2s)+x^2(1+x)^2\sum_i\frac{1}{(x-\alpha_i)^2}\right).
```

Consequently, using $`bm\ge1`$ and $`b\ge1/2`$, a lower bound for $`-3D_jg/u`$ is

```math
s^2-2(1-P)s+(1-P)-4P(1-P)+3\max\{P(1-s),s(1-P)\}.
```

For $`s\le P`$ the expression decreases with $`s`$. For $`s\ge P`$ it increases. Its value at $`s=P`$ is $`(1-2P)^2`$. At equality the omitted sum of squares is strictly positive when $`d\ge1`$, as holds after the first run. Thus the required sign is strict in the strict-root case. For $`Q\notin(-1,0)`$ use $`P',Q'>0`$ directly. The endpoint signs of $`D_jg`$ and the signs at roots of $`f+v`$ give interlacing just as in the wide-run proof. Again, limits handle weak interlacing. When taking such limits, the inequality on $`Q(-1)`$ can be preserved by a scale factor on $`v`$ tending to one, since $`u(-1)\ne0`$.

The endpoint inequality is preserved by this half-step. At $`x=-1`$ the matrix evaluates at $`N=-wm`$. Writing $`q=-Q(-1)\ge1`$ and $`B=wm\ge2`$, its new ratio in absolute value is

```math
\frac{B(B-2)/12+(B/2)q}{B/2-1+q}\ \ge\ 1.
```

The denominator is positive and the difference between numerator and denominator is $`B(B-2)/12+(B/2-1)(q-1)\ge0`$. The new $`u(-1)`$ is nonzero. When $`wm>1`$, the common multiplier $`1+wD_j`$ preserves the interlacing by the same sign argument as before and leaves the ratio unchanged, because it multiplies both endpoint values by $`1-wm`$.

**Inserting a common factor at an interior width-one run.** The only case excluded by $`bm\ge1`$ is $`w=1,j=0`$. All factors in a particular run commute as operators in $`D`$, so first apply $`1+D`$. Its identity

```math
(1+D)h=(1+x)(h+xh')
```

creates the common factor $`1+x`$. On extracting it, the remaining operator $`W h=h+xh'`$ preserves the invariant. In fact $`Wu/u=1+xu'/u`$ is strictly increasing between the poles, positive at $`-1`$, and equal to one at zero. Its roots lie in the successive intervals to the right of the roots of $`u`$. At these roots, $`Wv/u=xQ'<0`$. At $`-1`$ the ratio $`Wv/Wu=Q-Q'/(Wu/u)\le Q\le-1`$, and $`Wv(0)=0`$. These signs give the claimed interlacing and preserve the endpoint inequality. Weak cases follow by the same limit. Now set $`j=1`$ and apply the two shifted half-steps, for which $`bm=1`$.

This covers every positive integer run width after any first run. Summing $`u`$ and $`v`$, restoring the common factor, and transforming back gives a real-rooted Ehrhart numerator. Cutting at larger upward shifts and applying product closure proves the conjecture **for all four-letter skew shapes whose occupied columns have height two**.

### Theorem for column heights one, $`k-1`$, and $`k`$

For every alphabet size $`k`$, the conjecture holds when every occupied column has height in $`\{1,k-1,k\}`$. The two-letter case is already proved above. For $`k\ge3`$, cut beside saturated columns and at the forced boundaries described earlier. In a remaining component, group identical column geometries. Two consecutive distinct runs must alternate between height one and height $`k-1`$. At a height-one to height-$`(k-1)`$ boundary, their bottoms coincide. In the reverse transition, their tops coincide. These facts follow from the monotonicity of both column boundaries and the requirement that the two runs share a row and do not admit a forced cut.

Each column geometry has $`k`$ possible fillings ordered as a chain. For height one, order by entry. For height $`k-1`$, order by decreasing missing letter. At either interface the only forbidden combination is the left maximum followed by the right minimum. At a shared bottom row this is the single entry $`k`$ versus a column missing $`k`$. At a shared top row it is a column missing $`1`$ versus the single entry $`1`$. Thus this component has the same two-state transfer as before, now with $`P(N)=\binom{N+q}{q}`$ for $`q=k-1`$. Its matrix is

```math
\binom{N+q-2}{q-2}\begin{pmatrix}
1+N/(q-1) & 1
\\ (N/q)(1+N/(q-1)) & N/(q-1)
\end{pmatrix}.
```

This follows by substituting the four finite differences of $`P(N)`$ from the height-two transfer. For the proof, retain the interlacing invariant after extracting a common factor $`(1+x)^j`$, with $`m=j+1`$, $`u(-1)\ne0`$, and $`Q(-1)\le-1`$.

First consider any factor $`i+wD_j`$. If $`i<wm`$, it preserves interlacing and the ratio at $`-1`$ by the common-multiplier argument. If $`i=wm`$, use

```math
(i+wD_j)h=w(1+x)(mh+xh').
```

After extracting one more $`1+x`$, the operator $`mh+xh'`$ preserves interlacing by the same sign proof as for $`W`$ above, with the positive constant $`m`$ in place of $`1`$. The endpoint ratio can only decrease. In either case the reduced value of $`u`$ at $`-1`$ stays nonzero. To apply $`\binom{N+q-2}{q-2}`$, use its factors $`N+i`$ for $`i=1,\ldots,q-2`$ in increasing order. Before each factor $`wm\ge i`$. If equality holds, increasing $`m`$ by one gives $`wm\ge i+1`$ for the next factor. If the inequality is strict, integrality gives the same bound. At the end $`wm\ge q-1`$. The scalar factors can be applied first, since all entries in one run are polynomials in the same operator.

For the remaining matrix put $`b=w/(q-1)`$, $`\theta=(q-1)/q`$, $`f=(1+bD_j)u`$, and $`g=\theta f+v`$. The new pair is $`(f+v,bD_jg)`$. We have $`bm\ge1`$, and the two endpoint signs at $`-1`$ hold as before. At a root $`x`$ of $`f+v`$, the sign identity is

```math
\frac{D_jg}{u}=x(1+x)(\theta P'+Q')-\frac{1-\theta}{b}Q(Q+1).
```

For $`Q`$ outside $`(-1,0)`$ this is negative. For $`P=-Q\in(0,1)`$ and $`s=-x\in(0,1)`$, use the two derivative bounds for $`Q`$ and the logarithmic-derivative bound for $`P`$. The coefficient $`(1-\theta)/(b\theta)`$ is $`1/w\le1`$, and $`1/\theta\ge1`$. Therefore

```math
-\frac{D_jg}{\theta u}\ \ge\ (s-(1-P))^2+\max\{P(1-s),s(1-P)\}>0.
```

The sign argument gives interlacing, including weak inputs by limits. For the endpoint ratio, write $`B=wm`$ and $`p=B/(q-1)\ge1`$, and let $`r=-Q(-1)\ge1`$. The ratio in absolute value becomes

```math
\frac{(B/q)(p-1)+pr}{p-1+r}\ge1,
```

with a nonzero denominator. Thus the full update preserves the invariant.

For the first run the two counting polynomials are $`A=\binom{N+q-1}{q-1}`$ and $`(N/q)A`$. Apply the increasing factors $`N+i`$ for $`i=1,\ldots,q-1`$ to the constant one. The scalar argument gives a reduced $`u`$ with real roots in $`[-1,0]`$, nonzero value at $`-1`$, and $`wm\ge q`$. The other reduced polynomial is $`v=(w/q)D_j u`$. This has the required interlacing by Rolle applied to $`(1+x)^m u`$, followed by the extra root at zero. Its endpoint ratio is $`-wm/q\le-1`$. The induction now starts for every first width. The final sum has a real-rooted numerator, and product closure combines the components. This also gives an independent proof for three letters. The [counting implementation](column_transfer.py) agreed with Jacobi–Trudi in 30,492 comparisons for alphabets three through nine, both starting heights, up to five runs of widths one through three, and stretches zero through five.

### A height-two transfer for arbitrary alphabet size

The neighboring-run constraint for two-cell columns is that the final top entry of the left run be at most the first bottom entry of the right run. For a run of length $`N`$, let $`C_{u,v}(N)`$ count rectangles whose bottom entries are at least $`u`$ and whose top entries are at most $`v`$. The two-path determinant gives

```math
C_{u,v}(N)=\binom{N+v-1}{v-1}\binom{N+k-u}{k-u}-\binom{N+1+v-u}{v-u}\binom{N+k-2}{k-1},
```

with the second term zero when $`v<u`$. To obtain it, use east and north lattice paths with starts $`(0,1),(-1,u)`$ and ends $`(N,v),(N-1,k)`$. The horizontal steps record the entries of both rows. The offset of one column makes a violation of strict column order into an intersection. Swapping tails at the first intersection accounts for the subtracted term. Thus the matrix entry from previous last top entry $`u`$ to new last top entry $`v`$ is $`C_{u,v}(N)-C_{u,v-1}(N)`$. The [implementation](column_transfer.py) agreed with Jacobi–Trudi in 5,760 comparisons for alphabet sizes two through nine. This extends the exact transfer to arbitrary alphabet size in this family. A further exact search passed 3,492 cases for alphabet sizes five through ten, using two through six runs of widths one through three and identifying reversed run sequences. A general interlacing theorem for its larger state spaces remains open.

For this height-two transfer, merge previous top entries $`1,2`$ because either imposes the same restriction. Index rows and columns by $`i,j=0,\ldots,r-1`$ for $`r=k-2`$, so state zero is the merged state. The resulting matrix is $`A B^{\mathsf T}-cL`$, with

```math
A_0=N+1,\quad A_i=\binom{N+i}{i+1}\ (i>0),\quad B_j=\binom{N+r-j}{r-j},\quad c=\binom{N+r}{r+1},
```

and $`L_{ij}=\binom{N+i-j}{i-j}`$ for $`i\ge j`$, zero otherwise. Its determinant has the closed form

```math
\det(A B^{\mathsf T}-cL)=c^{r-1}\binom{N+2}{r+1}.
```

Indeed $`L^{-1}`$ acts by multiplying the coefficient series by $`(1-z)^{N+1}`$. The series for $`A`$, before truncating, is $`((1-z)^{-N}-1)/z+1`$, so that of $`L^{-1}A`$ is $`((1-z)-(1-z)^{N+2})/z`$. To compute $`B^{\mathsf T}L^{-1}A`$, multiply by $`(1-z)^{-N-1}`$, take the coefficient of $`z^r`$, and subtract the term of degree $`r`$ in $`L^{-1}A`$ because the vector stops at $`r-1`$. This yields $`c-(-1)^r\binom{N+2}{r+1}`$. The determinant lemma and $`\det L=1`$ give the claim. The computation is valid for integer $`N\ge1`$ and therefore also as a polynomial identity. It identifies the transfer degeneracies at short run lengths when the alphabet grows.

A separate sufficient criterion, magic positivity of $`E(n)`$ in the basis $`n^i(n+1)^{d-i}`$, fails already at $`(2,2)/(1)`$ with four letters. The exact count is $`(n+1)^3(n+2)(2n+3)/6`$. Its basis coefficients are $`1,-5/6,1/6,0,0,0`$, although $`H(t)=1+14t+21t^2+4t^3`$ is real-rooted. [Magic positivity criterion](https://www.symmetricfunctions.com/polytopes.htm#magicPositiveEhrhart)

### Thin strips of complementary heights

The same two-state count applies when runs alternate between heights $`h`$ and $`k-h`$ and any two neighboring runs share exactly one row. The shared row is the top of the left column and the bottom of the right column. Their heights sum to $`k`$, so the maximum possible entry at the left top is one more than the minimum possible entry at the right bottom. The comparison fails exactly when both bounds are attained. Attaining the left upper bound forces the left column to be the maximum $`h`$-element subset. Attaining the right lower bound forces the right column to be the minimum complement-sized subset. The sole forbidden interface is again maximum followed by minimum. Either run height gives the same rectangular counting polynomial

```math
P(N)=\prod_{i=1}^h\prod_{j=1}^{k-h}\frac{N+i+j-1}{i+j-1}.
```

Use the four finite differences of this $`P`$ in the two-state transfer. If $`r=h(k-h)`$ and there are $`m`$ runs, the two state degrees are $`m(r-1)`$ and $`m(r-1)+1`$, by the positive leading coefficients in the differences. This recovers both strip theorems above. For the next case $`h=2`$, $`s=k-2\ge3`$, removing the common factors of $`P(N),P(N-1),P(N-2)`$ reduces their degrees to four regardless of $`k`$. Up to one common constant, the residual polynomials are

```math
\begin{aligned}
P_0&=(N+s-1)(N+s)^2(N+s+1),
\\ P_1&=N(N+1)(N+s-1)(N+s),
\\ P_2&=(N-1)N^2(N+1).
\end{aligned}
```

Thus the next interlacing problem involves a two-state matrix with degree at most four, with a scalar factor made of consecutive linear factors. The [complementary-strip implementation](column_transfer.py) uses the unsimplified transfer and passed 2,430 additional root counts for alphabets five through ten, widths one through three, two to five runs, and dimension at most 92. The next theorem proves real-rootedness for heights two and $`k-2`$ once every run is at least $`k-3`$ columns wide.

### Theorem for complementary heights two and $`k-2`$ with run widths at least $`k-3`$

Let $`s=k-2\ge3`$. For a thin strip with complementary heights $`2,s`$, whose neighboring runs share one row, assume each run width $`w`$ is at least $`s-1`$. Its Ehrhart numerator is real-rooted. The case $`s=2`$ was proved above for all widths.

**Paired shifts.** Write $`N=wD_j`$ and $`p=wm`$, with $`m=j+1`$. Suppose $`h`$ and $`g`$ have equal degree and positive leading coefficients, with roots in $`[-1,0]`$ ordered $`h_1\le g_1\le h_2\le g_2\le\cdots`$. If $`0\le b<a\le p`$ and $`a-b\le w`$, this ordering is preserved by $`(h,g)\mapsto((N+a)h,(N+b)g)`$. For strict interior roots, $`R=h/g`$ has the form $`c+\sum_i c_i/(x+p_i)`$, with $`c,c_i>0`$ and $`0<p_i<1`$, and $`R(-1)>0`$. At a negative root of $`(N+b)g`$, put $`t=-x`$ and $`e=1-t`$. There

```math
\frac{(N+a)h}{g}=(a-b)R+w x(1+x)R'.
```

For $`p_i>t`$ the contribution of the $`i`$th term is positive. For $`p_i<t`$, it is bounded below by $`-(a-b)c_i/(1-p_i)`$. To see this, set $`y=e/(t-p_i)`$. Multiplying the negative of the contribution, divided by $`c_i`$, by $`1-p_i`$ gives $`(1+y)[a-b-wty]\le a-b`$, since $`t(1+y)\ge1`$ and $`a-b\le w`$. Thus the displayed ratio is positive. At each pole of $`(Ng)/g`$ the residue is negative, and the quotient is increasing between poles. The roots of $`(N+b)g`$ are one in each successive gap starting at $`-1`$, with the last at zero if $`b=0`$. Their alternating signs in $`(N+a)h`$, and the sign $`(a-p)h(-1)`$ at $`-1`$, give the required interlacing. If $`a=p`$, use the root at $`-1`$. Approximation of ordered roots gives the weak case, including identical inputs.

**Residual transfer.** Extract the scalar factor of the rectangular polynomial and its two shifts described above. Its linear factors have shifts $`1,\ldots,s-1`$, with repeat factors at $`2,\ldots,s-2`$. The increasing scalar-factor argument ensures $`p\ge s`$ after applying them. Put $`R_i=P_i`$ for the three residual quartics and let $`T`$ be the matrix of their differences, in the order of the two-state transfer. Its factorization is

```math
T=2s^2\,\mathcal T L,\qquad L=
\begin{pmatrix}1+N/s & 1\\(N/(2s))(1+N/s)&N/s\end{pmatrix}.
```

Here $`\mathcal T`$ sends $`(u,v)`$ to $`(H-G,G)`$, where

```math
\begin{aligned}
h&=\frac{s+1}{2s}u+v,&g&=\frac{s-1}{2s}u+v,
\\ H&=(N+s)(N+s-1)h,&G&=N(N+1)g.
\end{aligned}
```

The factorization follows by multiplication, using $`(N+s)(N+s-1)-N(N+1)=(s-1)(s+2N)`$. For $`L`$, use the shifted half-step argument with $`b=w/s`$ and $`g=f/2+v`$ in the sign calculation. The assumption $`p\ge s`$ gives $`bm\ge1`$. At a root of $`f+v`$ with $`P=-Q\in(0,1)`$, the two bounds on $`Q'`$ give a lower bound for $`-2D_jg/u`$ of

```math
(t-(1-P))^2+(1-s/w)P(1-P)+2\max\{P(1-t),t(1-P)\}>0.
```

Indeed the maximum is at least $`P(1-P)`$ and $`s/w<3`$. The endpoint ratio bound is preserved by the same fraction calculation as for the extreme-height theorem, with bottom-left parameter $`1/2`$. Therefore $`(u,v)`$ after $`L`$ still satisfies the invariant.

Now $`h`$ and $`g`$ in $`\mathcal T`$ have roots ordered with $`h`$ on the left because $`u`$ interlaces $`v`$ and $`h`$ has the larger coefficient of $`u`$. Apply paired shifts first with $`(a,b)=(s,1)`$ and then with $`(a,b)=(s-1,0)`$. Both differences are $`s-1\le w`$. Thus $`H`$ is on the left of $`G`$ in their interlacing order. The two leading terms agree, since $`h-g=u/s`$ has smaller degree. It follows by the signs at the roots of $`G`$ that $`H-G`$ interlaces $`G`$ with degree one lower. The degree is preserved under weak limits, since the expression $`(N+s)(N+s-1)u/s+(s-1)(s+2N)g`$ for $`H-G`$ has positive leading coefficient. The endpoint ratio for the full residual follows directly by evaluating $`T`$ at $`N=-p`$: its first column has $`A\le0,C\ge0`$, and its second has $`B>0,D<0`$ with $`B=A-D`$. Thus $`r=-Q(-1)\ge1`$ becomes $`(C+|D|r)/(|A|+Br)\ge1`$, and the new reduced first state is nonzero at $`-1`$.

**Initialization.** In the first run, $`X=P(N)-P(N-1)`$ and $`M=P(N-1)`$. Their common scalar factor $`P(N-1)/(N(N+1))`$ has shifts $`1,\ldots,s`$ and repeats at $`2,\ldots,s-1`$. Apply these in order to one to obtain a reduced real-rooted polynomial $`f`$, with $`p\ge s+1`$ and $`f(-1)\ne0`$. The reduced states are $`2s(N+\alpha)f`$ and $`N(N+1)f`$, with $`\alpha=(s+1)/2`$. At a root $`x`$ of $`(N+\alpha)f`$, write $`l=Nf/f=-\alpha`$ and $`t=-x`$. The logarithmic derivative gives

```math
-w x(1+x)l'\ge w[p(t+l/p)^2-l-l^2/p]\ge w\alpha(1-\alpha/p).
```

Hence $`N(N+1)f/f\le\alpha(\alpha-1)-w\alpha(1-\alpha/p)\le0`$, since $`w\ge2(\alpha-1)`$ and $`p\ge2\alpha`$. Strict inequalities can be obtained by slightly increasing $`w`$ in these operators with $`f,m`$ fixed and then taking a limit. The endpoint signs and the root at zero give the required interlacing. The endpoint ratio in absolute value is $`p(p-1)/(s(2p-s-1))\ge1`$, since the numerator minus the denominator equals $`(p-s)(p-s-1)`$. The first state is nonzero at $`-1`$. This starts the induction and proves the theorem.

**Obstruction at smaller widths.** For $`s=4,w=1,m=4`$, the reduced input $`u=1,v=x`$ satisfies the endpoint and interlacing invariant, but the full residual fails to preserve interlacing on this larger class of abstract states. Up to a positive common factor, the outputs are $`15(2x+1)(11x^2+11x+2)`$ and $`5x(63x^3+93x^2+41x+5)`$. The first has a root below $`-3/4`$. The cubic factor of the second is increasing on $`(-\infty,-3/4]`$ and has value $`-1/64`$ at the endpoint, so the second has no root there. This rules out extending the residual proof to all widths using only that invariant. The failure persists at the reduced degree reached after a physical first run. For the same $`s,w,m`$, take $`u=(1+3x)^3`$ and $`v=xu`$. For $`(A,B)=s\mathcal T L(u,v)`$, the exact value of $`A B'-B A'`$ at $`x=-87/100`$ is $`-731483174160322585593/39062500000000000000`$. Thus a lower bound on the reduced degree alone does not repair the invariant. A separate exact grid check found no negative Wronskian from actual strip states in 2,456 cases for $`s=3`$ through $`9`$, two through five runs, and widths one through three with a narrow run. This leaves open whether actual strip states satisfy stronger constraints.

## Varying the widths of column runs

The [wide-run notes](WIDE_RUNS.md) derive the leading polynomial in a single width and an exact codegree cutoff for any skew shape. They give verified five-letter examples with unbounded widths, a proof for all shapes with at most three nonempty rows over four through seven letters, a proof for all two-row shapes over six through ten letters, and a column-transfer proof of eventual real-rootedness when all runs in a fixed geometry become wide.

## High-dimensional counterexample searches

[Search extensions](SEARCH_EXTENSIONS.md) give exact coefficient tests at either end of the numerator, plus a large-alphabet limit that can transfer a certified obstruction to arbitrarily large finite alphabets.

## Search results and reproduction

There were 32,078 passing pairs of shape and alphabet in the exact scan of connected nonstraight inputs through outer size 17 and alphabet size 8. The search enumerated all such shapes with nonempty tableau polytopes and normalized the inner partition to end in zero. The extra search at outer sizes 18 through 21 omitted saturated columns and checked another 98,209 instances. No counterexample appeared in those ranges. A separate seeded scan with larger, irregular row lengths and alphabets up to nine passed 1,514 exact checks. The targeted scan for alphabets nine and ten through outer size 13 passed 1,927 exact checks after excluding saturated columns and product cuts. The height-two scan passed 2,814 exact checks through six runs of widths one through four, identifying reversed run sequences. The certified scan for alphabets 11 through 16 and outer size through 12 passed 3,468 checks after excluding saturated columns and forced cuts. Another seeded irregular-shape scan passed 4,592 checks, with alphabets up to 18 and counting dimension at most 75. The scan at outer sizes 22 through 24 and alphabets four through six, after excluding saturated columns and forced cuts, passed 71,372 checks. A further scan at outer sizes four through twelve and alphabets 17 through 24, with the same exclusions, passed 4,624 checks.

```sh
python3 -B search.py --last-size 17 --max-alphabet 8
python3 -B search.py --first-size 18 --last-size 21 --max-alphabet 8 --skip-saturated
python3 -B search.py --last-size 13 --min-alphabet 9 --max-alphabet 10 --skip-saturated --skip-product-cuts
python3 -B verify.py 3,2 1 3
python3 -B two_rows_three_letters.py
uv run --with python-flint python -B two_rows_symbolic.py --alphabet 4 --threshold 2
uv run --with python-flint python -B two_rows_symbolic.py --alphabet 5 --threshold 4
uv run --with python-flint python -B search.py --last-size 12 --min-alphabet 11 --max-alphabet 16 --skip-saturated --skip-product-cuts --flint
uv run --with python-flint python -B search.py --first-size 22 --last-size 24 --min-alphabet 4 --max-alphabet 6 --skip-saturated --skip-product-cuts --flint
uv run --with python-flint python -B search.py --first-size 4 --last-size 12 --min-alphabet 17 --max-alphabet 24 --skip-saturated --skip-product-cuts --flint
uv run --with python-flint python -B verify_complementary_interlacing.py
python3 -B three_letters.py --interlacing-through 13
python3 -B column_transfer.py --alphabet 4
python3 -B four_letters_height_two.py --max-runs 6 --max-width 4
```

The search uses integer Jacobi–Trudi determinants, exact numerator coefficients, and integer Sturm chains. `verify.py` independently counts chains of horizontal strips and reconstructs the denominator exponent by finite differences. These verifiers need only Python’s standard library. The original three-letter symbolic certificate and optional prefix interlacing check use SymPy. The four-letter symbolic certificate uses python-flint. The accelerated search uses FLINT’s certified complex root balls and falls back to the integer Sturm count when it cannot classify a ball as real or nonreal. Both counts agreed on 400 test polynomials, including repeated roots. [FLINT root certification](https://flintlib.org/doc/tutorials/numerics/polynomial-roots.html)
 
---

## [research/sobolewski-ulas-lean/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sobolewski-ulas-lean/README.md)
 # A direct proof of Sobolewski–Ulas nonregularity

Let $`b(N)`$ count partitions of $`N`$ into powers of two. List in increasing order the indices $`n`$ for which $`b(2n)`$ cannot be written as a sum of three integer squares. The resulting sequence is nonregular in every integer base $`m\ge 2`$. The proof covers both the sequence starting at index zero and its positive-index tail.

Sobolewski and Ulas [define the exception set in §3](https://ruj.uj.edu.pl/server/api/core/bitstreams/d6d17194-c74d-4dd8-84c4-db75d7a76a42/content#page=6). They use both indexing conventions around [Conjecture 7.1](https://ruj.uj.edu.pl/server/api/core/bitstreams/d6d17194-c74d-4dd8-84c4-db75d7a76a42/content#page=23). The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/results/sobolewski-ulas-exception-regularity/PROOF.md) applies a theorem about substitutions in the bases that are not powers of two. The Lean proof gives an elementary argument for this step. It uses the positions of consecutive exceptions to force a divisibility condition on the base.

## From binary partitions to gaps

The Lean definition counts multisets of powers of two with the specified sum. It tests nonrepresentability with three integer variables. The [existing residue certificate](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/lean/Conjectures/SobolewskiUlasExceptionResidueCertificate.lean) and the [Gauss–Legendre theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/GaussLegendre/Main.lean) together show that the exceptional indices are exactly twice the members of

```math
S=\{4^j(8s+3+2t_s):j,s\ge 0\},\qquad t_s=(-1)^{s_2(s)}.
```

Here $`s_2`$ is the binary digit sum. Write $`g_i`$ for the $`i`$th member of $`S`$, starting at one. The enumeration starting at zero is $`f_i=2g_{i+1}`$. Regularity means that the integer module spanned by the $`m`$-kernel is finitely generated. If the enumeration is regular, the [bounded gap word has finite kernel](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/lean/Conjectures/SobolewskiUlasExceptionFiniteKernel.lean). Its letters are $`w_i=g_{i+2}-g_{i+1}`$ and lie between one and twelve.

## Equal windows

Evaluate every sequence in this finite kernel at the same index. There are finitely many vectors of values. Choose [two fixed indices](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockRepeat.lean) $`a<b`$ with the same vector. For every $`q=m^k`$, the gap blocks of length $`q`$ beginning at $`qa`$ and $`qb`$ agree, since every offset in the block gives a kernel sequence. Set

```math
A=g_{qa+1},\qquad B=g_{qb+1},\qquad D_k=B-A.
```

Summing the first $`j`$ letters gives identical offsets of the member $`j`$ steps ahead from the two starts. Each gap is positive. Consequently [the two indicators agree](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockWindow.lean) at $`A+i`$ and $`B+i`$ for every $`0\le i\le q`$, including both endpoints.

## The distance between starts

Every member of $`S`$ is zero or one modulo four. Membership is unchanged by multiplication by four. We [prove by induction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockAlign.lean) that $`4^r\mid D_k`$ whenever $`12\cdot 4^r\le q`$.

The case $`r=0`$ is immediate. For the induction step write $`D_k=4^r u`$. Both windows contain a multiple of $`4^r`$ whose quotient belongs to the base layer $`8s+3+2t_s`$. Indeed those values have gaps at most twelve and the windows are long enough. Each such quotient is one modulo four. Carry the witness in the first window forward to the second one and the witness in the second window back to the first. After division by $`4^r`$, both $`1+u`$ and $`1-u`$ must be zero or one modulo four. Thus $`4\mid u`$.

## An exact recurrence

The [counting estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockError.lean) supplies a constant $`C`$ independent of $`k`$ such that

```math
\left|D_k-6(b-a)m^k\right|\le C(k+1).
```

Choose [a scale](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockScale.lean) with $`q<48\cdot 4^r`$ and either $`r=0`$ or $`12\cdot 4^r\le q`$. The same power of four divides both $`D_{k+1}`$ and $`m D_k`$. Their difference has absolute value at most $`C(k+2)+mC(k+1)`$, eventually smaller than $`4^r`$. Hence [the recurrence is exact](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockStep.lean) from some $`K`$ onward.

If $`u`$ is the odd part of $`m`$, then $`u^j\mid D_{K+j}`$. At that index the scale above also divides the distance and is coprime to $`u^j`$. Since $`0<D_{K+j}\le (8b+5)m^{K+j}`$, their product bounds $`u^j`$ by $`48(8b+5)`$ for every $`j`$. This [forces the odd part to be one](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockOdd.lean). The [power-of-two case](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/lean/Conjectures/SobolewskiUlasExceptionSourceLayer.lean) already excludes regularity in those bases.

## Statement review and credit

The [final module](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionDirect.lean) proves existence of the increasing enumeration, identifies its range and proves nonregularity for every base in both conventions. The declaration `SobolewskiUlasException.sobolewski_ulas` takes no hypotheses. The corresponding universal statements apply to any strictly increasing function with that range. Regularity of the tail would imply regularity of the full sequence by the [finite-prefix lemma](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/lean/Conjectures/SobolewskiUlasExceptionRegularTail.lean).

Independent Codex reviews checked the statement, the common pair of indices for all block lengths, both endpoints of each window, the divisibility induction and the odd-part argument. A separate comparison covered the imported integer witnesses and their hypotheses. These were internal mathematical reviews. The [earlier discovery](https://github.com/1337isnot1337/solved-conjectures/issues/433) and [formalization work](https://github.com/1337isnot1337/solved-conjectures/issues/1#issuecomment-8082572664) concern a single catalogue result.

OpenAI Codex and Cinna Davis developed the direct argument. Juan Pablo Traverso Gianini developed the [three-square proof](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5) with Claude Opus 5.5 in Claude Code. The five imported modules retain his [Apache 2.0 license](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/LICENSE-three-squares). The adaptation changes the module paths and keeps only the needed sufficiency result from the final module.


## Reproducing the verification

The proof uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The target check rebuilds 50 modules with warnings treated as errors, audits their declarations and replays the kernel.

Use a separate clean checkout of the [publication base](https://github.com/1337isnot1337/solved-conjectures/tree/f9670cfdd2b83b1992b9f194504cbc1a96e33920) with the pinned dependencies installed. Copy this directory’s 14 Lean modules into its existing Conjectures directory, preserving subdirectories, and place the license alongside the other Lean licenses. The earlier 36 modules are already on the publication branch. Run the following command at the root of that checkout.

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SobolewskiUlasExceptionDirect \
  --require SobolewskiUlasException.sobolewski_ulas \
  --require SobolewskiUlasException.binaryPartitionEnumeration_nonregular \
  --out "$(mktemp -d)"
```
 
---

## [research/sporadic-apery-towers/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sporadic-apery-towers/README.md)
 # The fifteen sporadic Apéry-like sequences

**External contribution for mathematical review on research.** Farzeen Ilyas Zargar
([@farilyaz](https://github.com/farilyaz)), with AI assistance.
Adapted from [MathProofs at 07600ed](https://github.com/farilyaz/MathProofs/blob/07600ed6035d86ac04d043bdd81d83029eed8ea0/catalog/SPORADIC_TOWERS.md)
under the [MIT license](LICENSE).

**Proposed resolution under review.** Eight cases have arguments in
Roberto Blanco Gómez’s preprints. Seven further arguments are drafts in
this repository. Taken together they would establish the interpolation
conjecture for all fifteen sequences for every prime $`p\ge7`$. At $`p=5`$ the arguments cover fourteen cases.
For η the [exceptional prime draft](almkvist-eta/EXCEPTION.md)
rules out any analytic germ even on an infinite subsequence at five.
The earlier [nine-point test](almkvist-eta/FIVE.md) only
excludes a single series with integral coefficients.
The numerical checks do not establish this conclusion by themselves.

## What the conjecture asks

In the [original paper](https://doi.org/10.5281/zenodo.23935071), see
the conjecture following the numerical tests in the section on the other
nine sporadic sequences. For each sequence $`u`$, for all but finitely
many primes $`p`$, the aim is to find a character $`\chi`$ and, for each
positive integer $`m`$, two $`p`$-adic power series such that

```math
u(mp^r)=\Phi_m(p^r)+\chi(p)^r\Psi_m(p^r)\qquad(r\ge0).
```

Both series must converge on a disc of radius greater than one with
bounds uniform in $`m`$. A single series means $`\Psi_m=0`$.
The radius and bound can depend on the prime and sequence. At a fixed
prime the minimum radius and maximum bound across fifteen cases suffice.

## Existing preprints by Blanco Gómez

| Cases | Where to check the argument |
| --- | --- |
| $`A`$ (Franel), $`C`$, $`\alpha`$ (Domb), $`\gamma`$ (Apéry), $`\delta`$, $`\varepsilon`$ | [Six-case theorem](https://aixiv.online/abs/2611.01460) with the [earlier three cases](https://aixiv.online/abs/2611.01461). |
| $`E`$ | [Balanced digits](https://aixiv.online/abs/2611.01459) and the [seven-case integral result](https://aixiv.online/abs/2611.01458). |
| $`\zeta`$ | [Two-variable Frobenius structure](https://aixiv.online/abs/2611.01457), Theorem A. In the [source package](https://doi.org/10.5281/zenodo.24089765), see the proof using the integral vector $`\beta(m)`$ and the fixed matrix $`G^\natural(mz)`$. These give uniform bounds since $`\lvert m\rvert_p\le1`$. The negative part vanishes for $`p\equiv1\pmod6`$, so the character modulo three works. |

## How to read the seven arguments

The target concerns the entire tower, including level zero. Checking
arbitrarily many individual congruences would still leave convergence
on a larger disc and the uniform bound in the multiplier to prove.

Read B before F for the digit decomposition. For the Cooper cases,
start with the unit products in s₇, then the split into two ranges in
s₁₈, and finally the four thresholds in η. The separate argument at
five uses the same unit products but studies the radius of the forced
asymptotic series. The conjecture permits exceptional primes.

## Seven proof drafts

The character modulo three is positive at 1 and negative at 2.
The quadratic character modulo five is positive at 1 and 4 and negative
at 2 and 3. The prime column gives the range claimed in each draft.

| Case | Primes | Interpolation | Step to scrutinize |
| --- | --- | --- | --- |
| [Zagier B](zagier-b/README.md) | $`p\ge5`$ | Modulo three | Reflection of the fractional products in Section 4. |
| [Zagier D](apery-zeta-two/README.md) | $`p\ge3`$ | Single | Sum of the rational residues over all digits. |
| [Zagier F](zagier-f/README.md) | $`p\ge5`$ | Modulo three | Exterior determinant in Section 3 and comparison with C in Section 7. |
| [Cooper s₇](cooper-s7/README.md) | $`p\ge5`$ | Single | Boundary term at odd indices and divisibility at $`y=-1`$. |
| [Cooper s₁₀](fourth-powers/README.md) | $`p\ge3`$ | Single | Cancellation at all fractional parameters $`j/4`$. |
| [Cooper s₁₈](cooper-s18/README.md) | $`p\ge5`$ | Modulo three | Rank of the residue at $`y=-1/4`$ and the analytic inverse. |
| [Almkvist–Zudilin η](almkvist-eta/README.md) | $`p\ge7`$ | Modulo five | Two simultaneous intersections at $`y=-2/3`$ and the determinant in Section 4. |

The signed formulas allow a zero second series. The drafts give separate
arguments that a single series cannot suffice for $`B(5^r)`$, $`F(5^r)`$,
$`s_{18}(11^r)`$, $`\eta(7^r)`$ and $`\eta(13^r)`$. Those arguments use the
coefficient bounds as well as the finite calculations. For η there is
also an [explicit formula for the alternating cubic](almkvist-eta/README.md#5-detecting-the-alternating-term).

## Reproduce the finite checks

From the repository root with Python 3.10+ and [uv](https://github.com/astral-sh/uv) run

```sh
uv run --no-project --with sympy==1.14.0 --with mpmath==1.3.0 python -B research/sporadic-apery-towers/check_sporadic.py
```

With SymPy installed use
`python3 -B research/sporadic-apery-towers/check_sporadic.py`. The [runner](check_sporadic.py)
executes 13 scripts and stops on a failed check. The symbolic checks for
[s₁₈](cooper-s18/check_reduction.py) and
[η](almkvist-eta/check_reduction.py) retain the level
as an indeterminate. They verify the algebra used in the reduction.
The remaining steps include convergence, residue identities and
passage to infinite products. None of the seven proofs is Lean-certified.

For review, give the sequence, section, exact equation and the first
step you cannot justify. Include a theorem number and a link if you
know a prior resolution. The case list describes scope and attribution,
without a claim of priority.

## Review record

The [source workflow](https://github.com/farilyaz/MathProofs/actions/runs/50737915969)
ran these thirteen scripts at the pinned revision. The individual
scripts are unchanged. The runner locates the case folders beside it.
The computations check finite identities and examples. Independent
review of the analytic arguments and priority is outstanding.

The bounded search used the author's name, the source DOI, the aiXiv
identifier 2611.01460 and the terms “sporadic Apéry”, “interpolation”
and “Almkvist–Zudilin”. I checked both upstream branches
(`28d7851d7` and `8719546c2`), issues and pull requests, GitHub code,
DataCite, OpenAlex citations, Hexagon and Palomar. OpenAlex returned
the E, seven-case and ζ papers above and a
[paper on two cellular integrals](https://doi.org/10.5281/zenodo.24135489).
The [Gessel–Lucas computation](https://doi.org/10.5281/zenodo.25034836)
concerns congruences. I found no indexed proof of the precise seven
tower assertions in this search. Semantic Scholar did not resolve the
source DOI. This is a partial literature check and makes no claim of
priority. Please supply any earlier theorem implying these assertions.
 
---

## [research/sporadic-apery-towers/almkvist-eta/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sporadic-apery-towers/almkvist-eta/README.md)
 # Signed interpolation for the sporadic sequence η

**Proof draft for independent review.** This addresses the $`(\eta)`$ case
of [Blanco Gómez’s conjecture](https://aixiv.online/abs/2611.01460).
The [source paper](https://doi.org/10.5281/zenodo.23935071) gives the
single summand and explains the denominator problem. We use the
[two-index split for Cooper’s s₁₈](../cooper-s18/README.md) with four
thresholds instead of three. The sign comes from the residue class
of the prime modulo **five**.

## Statement and coordinates

Let $`p\ge7`$ be prime, and set $`\chi=1`$ for $`p\equiv1,4\pmod5`$
and $`\chi=-1`$ for $`p\equiv2,3\pmod5`$. For every positive integer
$`m`$ there are series over $`\mathbb Z_p`$ satisfying

```math
\eta(mp^r)=\Phi_m(p^r)+\chi^r\Psi_m(p^r)\quad(r\ge0)
```

with norms bounded independently of $`m`$ on a common closed disc
of radius greater than one. At $`m=1`$ the sign term is necessary for both $`p=7`$ and $`p=13`$
(Section 5). A [separate finite argument](FIVE.md) rules out one integral series at five.
The [exceptional prime draft](EXCEPTION.md) goes further. For every
positive $`m`$ it rules out analytic interpolation of $`\eta(m5^r)`$ even
on an infinite subsequence.

For positive integers $`y`$ put $`x=k-y/2`$ and

```math
S(y,k)=(-1)^k\binom yk^3\binom{4y-5k-1}{3y-1},\qquad
X_i(y)=\sum_{k=0}^y S(y,k)\frac{x^i}{y^{e_i}},\qquad
(i,e_i)=(1,1),(3,3),(5,4).
```

Use polynomial binomials for negative upper indices. Then
$`S(y,y-k)=-S(y,k)`$ and the open middle interval $`y/5<k<4y/5`$
contributes zero. Pairing the two arms gives
$`\eta(y)=-5X_1(y)/3`$ by the single-sum formula. All three coordinates
are integral at $`p`$. Indeed for $`v_p(k)<v_p(y)`$ on the left arm,
each $`\binom yk`$ contributes at least $`v_p(y)-v_p(k)`$, and the last
binomial contributes at least as much by extracting $`3y/(4y-5k)`$
from $`\binom{4y-5k}{3y}`$. Otherwise the normalized monomial is integral.

## 1. Four thresholds

In the notation of [the split argument](../cooper-s18/README.md#2-moving-a-fine-term-to-two-coarse-indices)
use the following factors for $`1\le i\le4`$.

```math
A=(k-y)^3(k-y/5),\qquad B=(k+1)^3(k+1-4y/5),
```

```math
L_i=k+(i-y)/5,\qquad R_i=k+(i-4y)/5.
```

Let $`N(k)=A L_{\le4}`$ and $`D(k+1)=B R_{\le4}`$, where the subscripts
denote products. Then $`D(k)=N(y-k)`$ and
$`D(k+1)S(y,k+1)=N(k)S(y,k)`$ by clearing the binomial ratios.
At digit zero $`S(py,pk)=H_0 S(y,k)`$ with

```math
H_0=\frac{U(y)^3U(4y-5k)}{U(k)^3 U(y-k)^3 U(3y)U(y-5k)}.
```

Here $`U(z)`$ is the normalized unit factorial from the linked argument.
Separating multiples of $`p`$ proves this on the left and reflection
proves it on the right using $`U(-z)=1/U(z)`$.

For $`1\le t<p`$ set $`j=\lfloor5t/p\rfloor`$. In the fine ratios for
steps $`s=0,\ldots,t-1`$ remove $`p^4 A`$ from the numerator at step zero.
The other factors divisible by $`p`$ occur when $`5s+i`$ is a multiple
of $`p`$. Remove their products $`p^j L_{\le j}`$ and $`p^j R_{\le j}`$
from numerator and denominator respectively. Let $`H_t`$ be $`H_0`$
times the surviving ratios. Multiplying forward from $`pk`$ and backward
from $`p(k+1)`$ gives

```math
R_{\le j} S(py,pk+t)=p^4H_t A L_{\le j} S(y,k),\quad
L_{>j} S(py,pk+t)=p^4H_t B R_{>j} S(y,k+1).
```

The product of the surviving ratios over all $`p`$ steps is
$`H_0(y,k+1)/H_0(y,k)`$ by the unit factorial recurrence, first on
$`y>5(k+1)`$ and then by density. Thus the same $`H_t`$ works in both
identities even at the boundary. Only unit factors were canceled.

Choose $`U_j,V_j`$ with $`R_{\le j}U_j+L_{>j}V_j=1`$.
At $`j=0,4`$ take $`(1,0),(0,1)`$ respectively. Otherwise put
$`d=3(y+1)(3y+1)(3y+2)`$ and take

```math
\begin{aligned}
dU_1&=-5(25k^2+5ky+40k+7y^2+13y+18),& dV_1&=125,
\\ dU_2&=25(10k+y+9),&dV_2&=25(-10k+11y-1),
\\ dU_3&=-125,&dV_3&=5(25k^2-55ky+10k+37y^2-2y+3).
\end{aligned}
```

Define $`B_j[h]=A L_{\le j}U_j h+(B R_{>j}V_j h)(k-1)`$ by shifting
the second sum. Then $`X_i(py)`$ is the sum against $`S(y,k)/y^{e_i}`$ of

```math
P_i=p^{i-e_i}x^i H_0+
\sum_{t=1}^{p-1}p^{4-e_i} B_{\lfloor5t/p\rfloor}[(px+t)^i H_t].
\tag{1}
```

## 2. Reduction and poles

Take the odd part in $`x`$ and reduce to $`x,x^3,x^5`$ by subtracting
$`\mathcal D Q=D(k)Q(k-1)-N(k)Q(k)`$. The sum of a difference is zero.
For $`Q=(k+(1-y)/2)^l`$ with $`l`$ even the leading term is
$`-(l+4)x^{l+7}`$. Odd projection of an arbitrary difference only
uses the part of $`Q`$ even about $`(y-1)/2`$.

After multiplication by $`d`$, use the [unit expansion and degree estimate](../cooper-s18/README.md#3-reduction-and-estimates).
Layer $`q`$ of $`H_t`$ has degree at most $`2q`$ and valuation at least
$`7q/10`$. Count powers of $`px`$ in the digit polynomial in that
same index. The total degree after clearing $`d`$ is at most $`2q+12`$,
since $`A L_{\le j}dU_j`$ and its companion have degree at most 11.
The leading homogeneous terms of a difference cancel, so reduction
never increases the total degree. Pivots are even integers through
at most $`2q+9`$. For $`q\le2`$ these even pivots are below $`2p`$.
For $`q\ge3`$ their product divides
$`2^b b!`$ with $`b=\lfloor(2q+9)/2\rfloor`$. Thus the valuation loss
is at most $`(2q+9)/12`$, strictly less than $`q/2`$ and leaving linear
growth even at seven. The reduced numerators are
therefore integral on the unit disc and analytic on a larger one.
Only layer zero matters modulo $`p`$.

If the reduced coefficients are $`a_{ib}`$, the transfer matrix
$`M`$ in $`X=(X_1,X_3,X_5)^t`$ has entries $`y^{e_b-e_i}a_{ib}`$.
No division introduces a pole at zero. Indeed $`\mathcal D Q`$ and
both shifted multipliers in $`B_j`$ start in total degree four, and
digit zero starts in degree $`i`$. Thus $`a_{ib}`$ vanishes to order
at least $`\max(0,e_i-b)`$.

Here are the pole details including a double intersection. At a root
$`y_0=-h/3`$ of $`d`$, $`h=1,2,3`$, the common factors of $`R_{\le j}`$
and $`L_{>j}`$ are indexed by $`a\le j<a+h\le4`$, with distinct roots
$`c=(4y_0-a)/5`$. Multiply by $`d`$ and specialize the Bézout identity.
The rational functions $`dU_j/L_{>j}`$ and $`-dV_j/R_{\le j}`$ then
agree and have only simple poles at those common roots.
Thus the possible residue rows are odd reductions of combinations of

```math
E_c=\frac{D(k)}{k-1-c}-\frac{N(k)}{k-c}.
```

Indeed a polynomial part gives a difference, and in each principal
part the multiplier can be replaced by its value at $`c`$ since the
remainder gives a difference. This applies layer by layer by the same
degree estimate. Reflection sends $`E_c`$ to $`E_{y_0-1-c}`$, corresponding
to $`a\mapsto5-h-a`$. Consequently for $`h=1`$ the three possible indices
give one pair and a fixed point, for $`h=2`$ the two indices give one
pair even when both occur at once, and for $`h=3`$ the only index is
fixed. The residue rank is at most one at the first two poles and
zero at the last. Row and column scaling at these nonzero points
preserves the bound. Thus $`M`$, every minor and its determinant have
denominator dividing $`\delta=(3y+1)(3y+2)`$ with integral analytic
numerators. Indeed two residue rows in a minor give zero. Removing
a linear factor preserves the estimates by translation to its root.

## 3. Exact finite calculation

At $`y=0`$ we have $`H_0=1`$, and $`H_t(0,k)=1/(pk+t)^4`$ for $`t>0`$,
since the consecutive ratio simplifies to $`k^4/(k+1)^4`$.
Thus $`(px+t)^5 H_t`$ equals $`pk+t`$ along $`y=0`$ and reduces to $`t`$
modulo $`p`$ since all surviving factors reduce to constants.
The first two rows of $`M`$ are the first two identity rows both at
zero and modulo $`p`$. For the assertion at zero use the total-degree
bound four for every correction other than the digit-zero multiplier.

For the last row write $`C_j,E_j`$ for the odd reductions of
$`B_j[1],B_j[x]`$ respectively, recording the coefficients of
$`x,x^3,x^5`$ divided by $`y^3,y,1`$. The following row gives the exact
specialization at zero and the exact reduction modulo $`p`$ of the
last row of $`M`$ by applying the respective operations to it.

```math
W=(0,0,p)+\sum_{j=0}^4 (b_j-a_j+1)
\left(\frac{a_j+b_j}{2} C_j+p E_j\right),
\quad
a_j=\lfloor jp/5\rfloor+1,\quad
b_j=\lceil(j+1)p/5\rceil-1 .
```

For the specialization, replacing $`(px+t)^5H_t`$ by $`px+t`$ changes
the answer by multiples of $`y`$ times reductions starting in degree
four. This leaves the three normalized values at zero unchanged.
The same applies to replacing $`H_0`$ by one in digit zero.

For reproducibility here are the expansion rules and outputs. In each
odd part subtract the degree-nine and degree-seven terms successively
using the two differences with $`l=2,0`$ and pivots $`-6,-4`$.
Write $`p=5m+h`$ with $`1\le h\le4`$ so that
$`a_j=jm+\lfloor jh/5\rfloor+1`$ and
$`b_j=(j+1)m+\lfloor((j+1)h-1)/5\rfloor`$.
Substitution and collection give

```math
W(0)=((\chi-1)/50,6(1-\chi)/25,\chi).
```

For the reduction modulo $`p`$ set $`m=-h/5`$ in this polynomial
calculation, obtaining the following values of $`200\delta W`$.

| $`h`$ | First | Second | Third |
| --- | --- | --- | --- |
| 1, 4 | $`-9y(4y+3)`$ | $`8y(50y+33)`$ | $`400`$ |
| 2, 3 | $`-(36y^2+45y+16)`$ | $`8(58y^2+75y+24)`$ | $`-400`$ |

[The symbolic checker](check_reduction.py) performs precisely these
operations with indeterminates $`y,m`$ and verifies all four cases.

## 4. Analytic interpolation

It follows that $`\delta\det M`$ is congruent to $`2\chi`$ modulo $`p`$,
hence is a unit on a sufficiently small enlargement of the unit disc.
Section 2 and the adjugate formula show that $`M^{-1}`$ is integral
analytic there even at the two exceptional parameters. Its reduction
modulo $`p`$ has first two rows unchanged and last row of degree at most
two by Section 3.

Change coordinates to $`V=(X_1,X_3,50X_5+X_1-12X_3)^t`$.
In this basis the inverse transfer $`G`$ has $`G(0)=J=\mathop{\mathrm{diag}} (1,1,\chi)`$ and $`V(y)=G(y)V(py)`$ for every positive integer $`y`$.
The reduction of the first two rows is still constant.
As in [the inverse product argument](../cooper-s18/README.md#6-interpolation-and-the-obstruction-at-eleven),
$`J^{-r}V(mp^r)`$ converges to an integral vector $`v`$ because successive
differences have norm at most $`p^{-r}`$. On a common closed disc of
radius $`1<R<p`$ inside the convergence disc,

```math
L(z)=\lim_{b\to\infty}G(mz)G(mpz)\cdots G(mp^{b-1}z)J^b
```

converges in Gauss norm with a uniform bound in $`m`$. All factors after
the first have norm at most one, and $`G(mp^a z)-J`$ has norm
$`O(p^{-a})`$. Replacing $`v`$ by $`J^{-(b+r)}V(mp^{b+r})`$ in the finite
product gives $`V(mp^r)=L(p^r)J^r v`$ in the limit. Separating the
first two coordinates of $`v`$ from the third and multiplying the first
output by $`-5/3`$ yields the asserted pair.

## 5. Detecting the alternating term

Suppose $`p\equiv2,3\pmod5`$ and $`m=1`$. Write $`[z^j]`$ for coefficient
extraction. The sign component of the first sequence satisfies

```math
[z^3]\Psi_1\equiv -p^3\sum_{p/5\lt t<2p/5}t^{-3}\pmod{p^4}.
```

In particular the residues of $`[z^3]\Psi_1/p^3`$ are 6 modulo 7 and
8 modulo 13. The original conjecture allows two series. This computation
shows why one cannot always replace them by a single one.

### Computing the cubic coefficient

Use the original coordinates $`(X_1,X_3,X_5)`$, with rows and columns
indexed by $`1,3,5`$. Let $`w(z)`$ be the alternating vector series in
these coordinates, obtained by undoing the change of basis in Section 4.
Then $`M(z)w(z)=-w(pz)`$ near zero by the product relation, and
$`w(0)=(0,0,v_3/50)^t`$, where $`v_3`$ is the last coordinate of $`v`$
in Section 4. To evaluate it modulo $`p`$, all transitions after the
first are $`J`$ modulo $`p`$, so $`v_3\equiv -V_3(p)`$. Using
$`X(1)=(-3,-3/4,-3/16)^t`$ and the second row of the table in Section 3
at $`y=1`$ gives $`X_5(p)\equiv-18/125`$, hence $`v_3\equiv6/5`$.

Both off-diagonal entries in the first row of $`M`$ vanish to order at
least three. For column five this follows from the scaling $`y^3`$.
For column three the factor is $`y^2`$ and the remaining coefficient
vanishes at zero. Indeed $`P_1(0,k)`$ is $`k`$ plus terms divisible by
$`k^4`$, as are the differences at zero. Thus $`w_1`$ starts in degree
at least three by comparing coefficients in $`M(z)w(z)=-w(pz)`$,
since $`M_{11}(0)=1`$ and $`1+p^a`$ is a unit for $`a>0`$. It follows that

```math
(1+p^3)[z^3]\Psi_1=\frac{v_3}{30}[y^3]M_{15}(y),
```

using $`\Psi_1=-5w_1/3`$. For the right side specialize the unscaled
first row at zero in (1). Digit zero gives only $`k`$. At positive digits
the input is $`p^3 B_j[(pk+t)^{-3}]`$. After division by $`p^3`$,
modulo $`p`$ only $`t^{-3}B_j[1]`$ survives by the estimates in Section 2.
The fifth coefficients of $`C_j`$ at zero in order $`j=0,\ldots,4`$ are
$`0,-25/2,0,25/2,0`$, by the same two polynomial reductions as in
Section 3. Pairing $`t`$ with $`p-t`$ now gives the stated formula.

If any single series at zero interpolated the tower even eventually,
its restrictions to even and odd indices would agree respectively
with $`\Phi_1+\Psi_1`$ and $`\Phi_1-\Psi_1`$. Uniqueness on each subsequence
accumulating at zero would force $`\Psi_1=0`$. Thus a nonzero residue
in the formula suffices to exclude any such series.

### A second test using only the first six levels and a coefficient bound

The first row of $`M`$ is $`(1,0,0)`$ modulo $`p^3`$ as a formal series at
zero. Positive digits already have the explicit factor $`p^3`$ and
Section 2 applies after removing it. For digit zero consider $`x(H_0-1)`$.
The logarithm layers 1 and 2 of the unit factorials have valuation
at least three since $`\sum_{a=1}^{p-1}a^{-2}\equiv0\pmod p`$ and
$`\sum_{a=1}^{p-1}a^{-1}\equiv0\pmod{p^2}`$ by pairing $`a,p-a`$.
Layers 3 through 7 of the logarithm have valuation at least three
by power summation. Exponentiation preserves this bound through
layer 7, and no even pivot through $`2q-2`$ in these layers is a
multiple of $`p`$. For $`q\ge8`$ the bound $`q/2-(q-1)/6\ge 3`$
applies since the $`k`$-degree is at most $`2q+1`$.
This proves the row congruence. It persists in the inverse and in
the products in Section 4, as the coordinate change preserves the
first coordinate. All positive degree coefficients of $`\Phi_1`$ and
$`\Psi_1`$ are therefore divisible by $`p^3`$.

Let $`E`$ shift $`r`$ forward and $`D=\prod_{a=0}^4(E-p^a)`$. If one series
sufficed, uniqueness as above would identify it with $`\Phi_1`$ on
every level. Then $`D`$ at level zero would give a multiple of $`p^{13}`$,
as each degree at least five contributes $`3+0+1+2+3+4`$ powers or more.
In fact the defining binomial sums give

| $`p`$ | $`D\eta(p^r)`$ at $`r=0`$ modulo $`p^{13}`$ |
| --- | --- |
| 7 | $`2\cdot7^{12}`$ |
| 13 | $`10\cdot13^{12}`$ |

These residues also match the cubic formula. The factor on the
alternating cubic is $`-2p^9`$ modulo $`p^{10}`$, while the alternating
degrees from four onward contribute at least $`3+0+1+2+3+4`$ powers.
The finite data alone would not rule out polynomial interpolation.

## Replay

From the repository root run the first check with standard Python 3.10+
and the second with SymPy installed (or use the command shown with uv).

```sh
python3 -B research/sporadic-apery-towers/almkvist-eta/verify.py
uv run --no-project --with sympy python -B research/sporadic-apery-towers/almkvist-eta/check_reduction.py
```

The [integer checker](verify.py) compares 100 terms with the recurrence,
checks 4,774 digit identities including 248 cases where the left coarse
term vanishes but the fine term survives, and tests 134 inverse relations
and 120 signed differences. Since $`L(z)\equiv G(mz)J\pmod p`$,
the operator $`(E-J_{ii})\prod_{a=1}^{h-1}(E^2-p^{2a})`$ for forward
shift $`E`$ on coordinate $`i`$ at level $`r`$ gives valuation at least
$`hr+h(h-1)`$, plus one in the first two coordinates or for $`h>2`$.
The sign check evaluates the left arm modulo $`p^{13+r}`$ and divides
by $`p^r`$ only at the end, maintaining the valuation separately from
the unit part at each step. It compares the fifth difference with the
predicted cubic at 7 and 13. Neither checker verifies the analytic
convergence argument.
 
---

## [research/sporadic-apery-towers/apery-zeta-two/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sporadic-apery-towers/apery-zeta-two/README.md)
 # Analytic interpolation of the Apéry numbers for ζ(2)

**Proof draft for independent review.** This addresses sequence $`D`$ in
[Roberto Blanco Gómez's conjecture on fifteen sporadic sequences](https://doi.org/10.5281/zenodo.23935071)
(see the [abstract and theorem statements](https://aixiv.online/abs/2611.01460)).
It uses his moment method and the same difference operator.
The issue identified there is genuine: reducing individual monomials
requires division at a dense set of exceptional parameters.
Here we reduce the **combined** weight for all residue classes.
At each exceptional parameter its obstruction is a sum of residues
of a single rational function, and that sum is zero.

## Statement

For $`n\ge1`$ define

```math
T(n,k)=\binom nk^2\binom{n+k}k,\qquad
D(n)=\sum_{k=0}^n T(n,k),\qquad
J(n)=\frac1n\sum_{k=0}^n kT(n,k).
```

These are integers since $`(k/n)\binom nk=\binom{n-1}{k-1}`$ for $`k>0`$.
The first sequence starts $`D(0)=1,D(1)=3,D(2)=19,D(3)=147`$.

**Theorem.** For every odd prime $`p`$ and integer $`m\ge1`$ there are
two series $`\Phi_m,\Psi_m`$ over $`\mathbb Q_p`$ such that for all $`r\ge0`$,

```math
D(mp^r)=\Phi_m(p^r),\qquad J(mp^r)=\Psi_m(p^r).
```

For either series $`\sum c_i z^i`$ we have $`|c_i|_p\le p^{-i/8}`$,
uniformly in $`m`$. In particular a single analytic function suffices
for $`D`$ on a disc of radius greater than one. There is no alternating
character required. This statement concerns one sequence of the fifteen.

## 1. Analytic weights

Use the closed disc of radius $`R=p^{1/8}`$ for each variable.
The norm of a series is the supremum of the absolute values of
its coefficients times $`R`$ to the total degree. We work in the completion
of the polynomials for this norm, so these weighted coefficients tend
to zero. Translation by an integer has norm at most one.

For nonnegative integral $`y`$ start with

```math
W_0(y,k)=\prod_{\substack{1\le i\le py\\p\nmid i}}
\frac{1+pk/i}{(1-pk/i)^2}.
```

This extends to the bidisc and $`\|W_0-1\|\le p^{-3/2}`$.
Indeed its logarithm is

```math
\sum_{a\ge1}(2+(-1)^{a-1})\frac{(pk)^a}{a} H_a(y),
\quad H_a(y)=\sum_{\substack{1\le i\le py\\p\nmid i}}i^{-a}.
```

Expand $`(pq+u)^{-a}`$ for $`1\le u<p`$, $`0\le q<y`$.
The term of degree $`b`$ in $`q`$ has coefficient divisible by $`p^b`$.
Summing $`q^b`$ gives a polynomial with zero constant and degree $`b+1`$,
losing at most $`\lfloor\log_p(b+1)\rfloor`$ powers of $`p`$ by expansion
in falling factorials (a falling factorial of order $`j`$ sums to the
one of order $`j+1`$ divided by $`j+1`$).
Thus the coefficient of $`y^n`$ has valuation at least
$`n-1-\lfloor\log_p n\rfloor`$ for $`n\ge1`$. For $`a=n=1`$ the bound
improves to one since the sum of the nonzero residues' inverses is
zero modulo an odd prime. Consequently each logarithm coefficient has
valuation minus $`(a+n)/8`$ at least $`3/2`$:
for $`a=1,n=1`$ use the improvement, for $`a=1,n=2,3`$ use the direct
bound, and for $`a\ge2,n=1`$ use $`a-v_p(a)\ge2`$ and
$`a-v_p(a)\ge(a+1)/2`$. In the remaining cases use
$`n-1-\lfloor\log_p n\rfloor\ge(n-1)/2`$ and
$`a-v_p(a)\ge(a+1)/2`$.
These estimates grow without bound with total degree. Exponentiation
preserves the claimed norm bound since $`v_p(l!)\le l/2`$.

For $`1\le t<p`$ put

```math
W_t=W_0\prod_{i=1}^t
\frac{(pk+i-1-py)^2(pk+i+py)}{(pk+i)^3}.
```

All denominators are units on the bidisc. The factor at $`i=1`$
gives $`\|W_t\|\le p^{-2}R^2`$. For integers $`0\le k\le y`$,

```math
T(py,pk+t)=T(y,k)W_t(y,k)
```

by canceling multiples of $`p`$ in the factorials at $`t=0`$, then taking
successive ratios. At $`k=y,t>0`$ the zero factor implements the cutoff.
Define $`f_i(y,k)=\sum_{t=0}^{p-1}(pk+t)^i W_t(y,k)`$ for $`i=0,1`$.
Then $`\|f_0-1\|,\|f_1-pk\|\le p^{-3/2}`$.

## 2. A division algorithm that retains the obstructions

Set

```math
\mathcal D_y Q=k^3 Q(y,k-1)-(k-y)^2(k+y+1)Q(y,k).
```

The coefficient of $`k^{j+2}`$ in $`\mathcal D_y k^j`$ is $`y-j-1`$,
and higher powers cancel. For every polynomial $`f`$ we obtain

```math
f=A(y)+kB(y)+\mathcal D_y Q+\sum_{n\ge1}e_n k^{n+1},
\qquad e_n\in\mathbb Q_p. \tag{1}
```

Indeed work downwards in $`k`$. At degree $`n+1`$ write the current
coefficient $`g(y)`$ as $`g(n)+(y-n)q(y)`$ and subtract
$`\mathcal D_y(q(y)k^{n-1})`$, retaining $`e_n=g(n)`$.
This algorithm is linear, and the four output norms, with $`kB`$ and
the whole obstruction series measured in the bidisc norm, are bounded
by $`\|f\|`$. In fact $`\|q\|\le\|g\|/R`$ by polynomial division, so
$`\|q k^{n-1}\|\le\|f\|/R^3`$ and $`\|\mathcal D_y\|\le R^3`$.
No step increases the norm. Therefore (1) extends by continuity to
all series on the bidisc, with the same bounds.

For an integer $`n\ge1`$ define the rational function

```math
R_n(k)=\frac{\prod_{i=1}^n(k+i)}{\prod_{i=0}^n(k-i)^2}.
```

Let $`\Lambda_n(g)`$ be the sum of the residues of $`R_n(k)g(k)`$
at $`0,1,\ldots,n`$. Here residue means the coefficient of the inverse
first power in the local expansion. This functional is continuous on
our disc because it uses finitely many evaluations and first derivatives.
Since $`R_n`$ starts at $`k^{-n-2}`$ at infinity,
$`\Lambda_n(k^j)=0`$ for $`j\le n`$ and $`\Lambda_n(k^{n+1})=1`$.
Also $`\Lambda_n(\mathcal D_n Q)=0`$: the ratio
$`R_n(k+1)/R_n(k)=(k-n)^2(k+n+1)/(k+1)^3`$
makes the two terms translates, with no leftover boundary residue
because $`k^3`$ and $`(k-n)^2`$ cancel the respective endpoint poles.
Equivalently check on polynomials and pass to the norm limit.

It follows from (1), evaluated at $`y=n`$, that if
$`\Lambda_n(f(n,\cdot))=0`$ for **every** positive integer $`n`$, then
all $`e_n`$ vanish. Indeed the equations give
$`e_n=-\sum_{l>n}e_l\Lambda_n(k^{l+1})`$. The multipliers are integers,
being coefficients in the expansion of $`R_n`$ at infinity. If some
$`e_n`$ were nonzero, take the last one of maximal absolute value,
which exists since $`e_l\to0`$. Its equation would be impossible.

## 3. The residue cancellation

For fixed $`y=n\ge1`$ we have the rational identity

```math
R_n(k)W_t(n,k)=\frac{p^2(pn)!}{n!}R_{pn}(pk+t).
\tag{2}
```

At $`t=0`$ separate multiples of $`p`$ in the numerator and denominator
of $`R_{pn}(pk)`$, extracting the constant factors from the remaining
terms. The ratio in Section 2 proves the other cases by induction.
For each $`t`$, the residues on the left at $`0,\ldots,n`$ correspond
on the right to the poles numbered $`t,p+t,\ldots`$ up to $`pn`$,
with the common change-of-variable factor $`1/p`$. Thus

```math
\Lambda_n(f_i(n,\cdot))=\frac{p(pn)!}{n!}
 \sum_{a=0}^{pn}\mathop{\mathrm{Res}}_{z=a} z^i R_{pn}(z)=0
\qquad(i=0,1).
```

The last equality follows from decay at infinity of order at least two.
Each pole is included exactly once. No individual residue class has
to vanish by itself. This removes **all** the obstructions in (1).

## 4. Removing the apparent singularity at zero

Denote the first two coefficients in the reduction of $`f_i`$ by
$`A_i,B_i`$. Summation against $`T(y,k)`$ kills $`\mathcal D_y Q`$ for
positive integral $`y`$: shift the first term by one using the consecutive
ratio of $`T`$, with both endpoint terms zero. Consequently

```math
\binom{D(py)}{J(py)}
=\Theta(y)\binom{D(y)}{J(y)},\qquad
\Theta(y)=\begin{pmatrix}
A_0(y)&y B_0(y)
\\ A_1(y)/(py)&B_1(y)/p
\end{pmatrix}. \tag{3}
```

The identity holds on integers, and the matrix extends to the whole
disc. Indeed at $`k=0`$ every $`W_t`$ for $`t>0`$ contains $`y^2`$ and
$`W_0=1`$. The constant in $`k`$ of $`\mathcal D_y Q`$ is
$`-y^2(y+1)Q(y,0)`$. Hence $`A_0-1,A_1`$ are divisible by $`y^2`$.
At $`y=0`$ we have $`W_0=1`$ and $`W_t`$ divisible by $`k^2`$ for $`t>0`$.
Also $`\mathcal D_0 Q`$ is divisible by $`k^2`$. Thus
$`B_0(0)=0`$, $`B_1(0)=p`$, and $`\Theta(0)=I`$.

By the norm bounds in Sections 1–2,
$`\|A_0-1\|,\|kB_0\|,\|A_1\|,\|k(B_1-p)\|\le p^{-3/2}`$.
Dividing a series with zero constant by $`y`$ reduces its norm by $`R`$.
Therefore $`\|\Theta-I\|\le p^{-1/2}<1`$, and $`\Theta`$ has an analytic
inverse on the disc with norm at most one.

## 5. Constructing the interpolants

Write $`Y_r=(D(mp^r),J(mp^r))^{\mathsf T}`$.
Since $`\Theta(0)=I`$, (3) implies $`Y_{r+1}-Y_r\to0`$.
The entries are integral and the field is complete and ultrametric,
so $`Y_r`$ converges to an integral column $`Y_\infty`$.
Define

```math
\binom{\Phi_m(z)}{\Psi_m(z)}
=\Theta(mz)^{-1}\Theta(mpz)^{-1}\Theta(mp^2z)^{-1}\cdots Y_\infty.
```

The factors approach the identity in the disc norm (the deviation
after scaling by $`p^j`$ is at most $`p^{-j-1/2}`$), so this ordered
product converges and has norm at most one, independently of $`m`$.
At $`z=p^r`$ the product recovers $`Y_r`$ by iterating (3) backwards.
The asserted coefficient bound follows from $`R=p^{1/8}`$.

## 6. Verification

For either coordinate $`Y_r`$, let $`E`$ shift $`r`$ forward by one.
The theorem gives for every $`d\ge1`$ and $`r\ge0`$

```math
\left(\prod_{i=0}^{d-1}(E-p^i)\right)Y_r
\equiv0\pmod{p^{rd+d(d-1)/2+\lceil d/8\rceil}}.
```

The operator kills all degrees below $`d`$ and on every higher degree
the factors have valuations $`0,1,\ldots,d-1`$. Run from the repository root:

~~~sh
python3 -B research/sporadic-apery-towers/apery-zeta-two/verify.py
~~~

The [checker](verify.py) tests (2) at a rational point, computes the
residue sums by exact fractions and checks the displayed congruences
on both coordinates using direct integer recurrences. These tests are
independent of the analytic reduction. The proof for all indices is
in Sections 1–5 above. This is not a Lean verification.

A separate [reduction checker](check_reduction.py) constructs both
weights modulo $`p^{10}`$, performs polynomial division as in Section 2
and checks that all obstruction coefficients vanish after summation
although some individual classes have nonzero obstructions. It tests
the resulting two rows on the first 30 positive inputs for each prime.

~~~sh
python3 -B research/sporadic-apery-towers/apery-zeta-two/check_reduction.py
~~~

For the truncation in that checker the coefficient of $`y^n k^a`$
in $`W_0`$ has valuation at least $`\max(n,a)/2`$. Indeed the logarithm
bound before subtracting the radius contribution is at least
$`(a+n)/2`$ for $`a,n\ge1`$. Dividing a product of $`l`$ such terms by
$`l!`$ loses at most $`l/2`$, with $`l\le\min(a,n)`$.
The rational factors for other classes preserve the bound.
This permits reconstruction by forward differences in $`y`$ with
extra precision for factorial denominators. The checker keeps powers
of $`k`$ through twice the precision before forming the moments.

## Scope and sources

- [OEIS A005258](https://oeis.org/A005258) identifies the sequence.
- [Blanco Gómez, sporadic sequences](https://aixiv.online/abs/2611.01460)
  supplies the conjecture and the obstruction for the first representation
  of $`D`$. The proof here uses the combined Frobenius weights. It does
  not invert the reduction on arbitrary monomials at a singular parameter.
- [The subsequent seven-sequence paper](https://aixiv.online/abs/2611.01458)
  includes the other Apéry sequence attached to $`\zeta(3)`$.
 
---

## [research/sporadic-apery-towers/cooper-s18/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sporadic-apery-towers/cooper-s18/README.md)
 # Signed interpolation for Cooper’s s₁₈

**Proof draft for independent review.** This addresses the $`s_{18}`$ case
of [Blanco Gómez’s conjecture](https://aixiv.online/abs/2611.01460).
The [source paper](https://doi.org/10.5281/zenodo.23935071) identifies
the denominator obstruction and predicts the sign. The
[known supercongruences](https://arminstraub.com/downloads/pub/supercongruences-sporadic.pdf)
compare adjacent levels. Here we use two moments, split each digit
between two consecutive indices and interpolate using the **inverse**
of the resulting matrix.

## Claim

Let $`p\ge5`$ be prime and $`\chi=1`$ for $`p\equiv1\pmod3`$ and $`-1`$
otherwise. For every positive integer $`m`$ there are power series over
$`\mathbb Z_p`$ with

```math
s_{18}(mp^r)=\Phi_m(p^r)+\chi^r\Psi_m(p^r)\qquad(r\ge0).
```

The series are uniformly bounded in $`m`$ on a common closed disc of
radius greater than one. At $`p=11,m=1`$ one series cannot suffice.
The proof makes no assertion for smaller primes.

## 1. Reflection

Use the polynomial convention for binomials with negative upper index.
For $`y\ge1`$, $`0\le k\le y`$ let

```math
S(y,k)=(-1)^k\binom yk\binom{2k}k\binom{2y-2k}{y-k}
\binom{2y-3k-1}{y-1},\qquad x=k-y/2 .
```

Write $`S=0`$ outside this interval. Then $`S(y,y-k)=-S(y,k)`$ and
$`S=0`$ for $`y/3<k<2y/3`$. Set

```math
X_i(y)=\sum_k (x/y)^i S(y,k)\quad(i=1,3),\qquad
V(y)=\binom{-3X_1}{-3X_1-36X_3}.
```

The first coordinate is $`s_{18}(y)`$ by pairing the two arms of the
sum and using the single-sum formula in the source paper. Both are
$`p`$-integral. Indeed on the left arm if $`a=v_p(y)>b=v_p(k)`$, then
$`\binom yk`$ contributes at least $`a-b`$ powers by absorbing $`k/y`$.
The last binomial contributes as many by writing it as
$`y\binom{2y-3k}y/(2y-3k)`$. For each $`b<j\le a`$ the nonzero residues
of $`k,y-k`$ modulo $`p^j`$ are complementary, so one of the two central
binomials contributes a carry at that place. This covers the cubic
denominator. For $`k=0`$ or $`v_p(k)\ge a`$ integrality is immediate.

## 2. Moving a fine term to two coarse indices

Suppress $`y`$ in polynomial arguments. Define

```math
A=(k-y)^2(k-y/3),\quad B=(k+1)^2(k+1-2y/3),
```

```math
L=(k+(1-y)/3,\ k+1/2,\ k+(2-y)/3),\quad
R=(k+(1-2y)/3,\ k+1/2-y,\ k+(2-2y)/3).
```

Use subscripts $`\le j`$ and $`>j`$ for products of the indicated
entries, indexed from 1. Put $`N(k)=A L_{\le3}`$ and
$`D(k+1)=B R_{\le3}`$. Then $`D(k)=N(y-k)`$ and

```math
D(k+1)S(y,k+1)=N(k)S(y,k).
```

This follows by multiplying out the binomial ratios, including
endpoints by the polynomial binomial identity. At digit zero,

```math
S(py,pk)=H_0 S(y,k),\qquad
H_0=\frac{U(2k)U(2y-2k)U(2y-3k)}
{U(k)^3U(y-k)^3 U(y-3k)} ,
```

where $`U(z)`$ is the unit factorial up to $`pz`$ divided by $`((p-1)!)^z`$,
extended by $`U(-z)=1/U(z)`$. Separate multiples of $`p`$ on the left
arm, use reflection on the right, and both sides vanish in the gap.

For $`1\le t<p`$, let $`j`$ count how many of $`p/3,p/2,2p/3`$ are below
$`t`$. Multiply the fine consecutive ratios from $`pk`$ through $`pk+t-1`$.
In the numerator remove the factors $`p^3 A`$ at the first step, then
the $`j`$ individual factors comprising $`p^j L_{\le j}`$.
In the denominator remove $`p^j R_{\le j}`$. Indeed for the two
thirds the fine factors crossed are the ones where $`3s+1`$ or $`3s+2`$
equals $`p`$ or $`2p`$, and for the half where $`2s+1=p`$.
Let $`H_t`$ be $`H_0`$ times the remaining unit factors in this ratio.
Then

```math
R_{\le j} S(py,pk+t)=p^3H_t A L_{\le j} S(y,k),
```

```math
L_{>j} S(py,pk+t)=p^3H_t B R_{>j} S(y,k+1).
```

The second formula follows by multiplying the remaining fine ratios
backward from $`p(k+1)`$. To check that its unit factor is the same,
the product of all $`p`$ ratios after removing coarse factors is
$`H_0(y,k+1)/H_0(y,k)`$ by the factorial recurrence. Equivalently this
holds on the dense set of integer pairs $`y>3(k+1)`$ and extends by
continuity. These two identities never require canceling a zero
coarse factor. Terms with $`k=y,t>0`$ are zero on both sides.

Let $`d=(y+1)(4y+1)`$. The following pairs satisfy
$`R_{\le j}U_j+L_{>j}V_j=1`$ by expansion.

```math
\begin{array}{c|cc}
j&U_j&V_j\\\hline
0&1&0
\\ 1&-3(6k+2y+5)/d&18/d
\\ 2&18/d&3(-6k+8y-1)/d
\\ 3&0&1
\end{array}
```

Hence a fine moment with multiplier $`(x+t/p)^i`$ contributes to
the coarse weight

```math
p^3\left[A L_{\le j}U_j h(k)
+\left(B R_{>j} V_j h\right)(k-1)\right],\qquad
h(k)=(x+t/p)^iH_t(y,k).
\tag{1}
```

This is the sum after shifting the second contribution by one.
Digit zero contributes $`x^i H_0`$. Denote the total by $`P_i`$.
Then $`X_i(py)=y^{-i}\sum_k S(y,k)P_i(y,k)`$.

## 3. Reduction and estimates

Take the odd part in $`x`$ since the even part sums to zero. Reduce it
to $`a_i(y)x+b_i(y)x^3`$ by subtracting

```math
\mathcal D Q=D(k)Q(k-1)-N(k)Q(k).
```

These differences sum to zero. For $`Q=(k+(1-y)/2)^l`$ with $`l`$
even the difference is odd, with leading term $`-(l+3)x^{l+5}`$.
Reduce in descending degree. The same odd projection kills differences
of arbitrary polynomials after reduction, since only the part of $`Q`$
even around $`(y-1)/2`$ contributes. This extends to the convergent
expansions below.

Here and below work first after multiplying by $`d`$. In the Gauss norm
at radius one a polynomial of total degree $`b\ge5`$ loses at most
$`v_p((b-2)!)\le (b-3)/(p-1)`$ digits through the divisions, since
each pivot is used at most once. Total degree does not increase because
the highest homogeneous terms of each difference cancel.

Expand $`H_t`$ in layers $`q\ge0`$ with degree at most $`2q`$ and
coefficient valuation at least $`2q/3`$ by the
[unit factorial estimate for primes at least five](../cooper-s7/README.md#3-polynomial-reduction-and-convergence).
The remaining unit factors and reciprocals use geometric expansions.

In (1) write $`p^3(x+t/p)^i=p^{3-i}(px+t)^i`$, counting powers
of $`px`$ in the layers. After multiplication by $`d`$ the total degree
in layer $`q`$ is at most $`2q+8`$. For the divisions use the degree in
$`k`$ alone. The table gives $`k`$-degree at most five in each cleared
multiplier before inserting the layers, so the largest pivot is at
most $`2q+3`$. The following bounds include $`p=5`$.

- At $`q=0`$ only the pivot 3 can occur.
- At $`q=1`$ the extra linear factors raise the degree to at most six,
  so their odd part still has degree at most five. A quadratic layer
  can come only from the first logarithm layer of the unit factorials.
  Its valuation is at least two since the sum of inverses of nonzero
  residues vanishes modulo $`p`$. This covers a possible division by 5
  and leaves at least one digit.
- At $`q=2,3`$ the valuation is at least two and the odd pivots through
  nine lose at most one digit for any fixed prime $`p\ge5`$.
- For $`q\ge4`$ the net valuation is at least $`2q/3-(2q+2)/4>0`$
  and grows linearly.

Thus the reduced numerators are integral analytic
series on a disc of radius greater than one. Only layer zero matters
modulo $`p`$. The same estimates allow specialization and odd reduction
after removal of a fixed linear factor at a root, using exact polynomial
division on each layer.

## 4. Two potential poles

Write $`M(y)`$ for the matrix from $`X(y)`$ to $`X(py)`$, with rows
$`(a_1,y^2 b_1)`$ and $`(a_3/y^2,b_3)`$. Here $`X=(X_1,X_3)^t`$.
The division at zero is harmless. Every term in $`P_3`$ starts in
total degree at least three, as do all differences. Thus $`a_3`$ is
divisible by $`y^2`$. We now show that $`M`$ has at most a simple pole
at $`-1/4`$ and that its residue has rank at most one.

At either root $`y_0`$ of $`d`$, multiply by $`d`$ and specialize.
In rows $`j=1,2`$ of the table the two products $`R_{\le j},L_{>j}`$
share exactly one factor $`k-c`$. The identity in Section 2 implies
that the specialized pair $`(dU_j,dV_j)`$ is a constant times

```math
\left(-L_{>j}/(k-c),\ R_{\le j}/(k-c)\right)
```

by coprimality after removal of the shared factor and the degree bounds.
Thus each residue is obtained by odd reduction of a scalar multiple of

```math
D(k)\frac{h(k-1)}{k-1-c}-N(k)\frac{h(k)}{k-c}.
```

Subtracting $`h(c)`$ from both evaluations changes this by a difference,
so only the constant $`h(c)`$ matters. For the resulting polynomial
$`E_c=D(k)/(k-1-c)-N(k)/(k-c)`$, reflection $`k\mapsto y_0-k`$ sends
$`E_c`$ to $`E_{y_0-1-c}`$. At $`y_0=-1`$ both shared roots are $`c=-1`$,
so the odd part is zero. At $`y_0=-1/4`$ the two roots $`-1/2,-3/4`$
are exchanged, so the odd projections span at most one dimension.
The common column scaling and individual row scalings preserve this
rank bound. This proves the assertion. Division by the removed monic
linear factor preserves integrality and convergence on a larger disc
by translation to its root.

## 5. The matrix at zero and modulo p

For $`j=0,1,2,3`$ let $`Q_j`$ be the odd reduction of
$`A L_{\le j}U_j+(B R_{>j}V_j)(k-1)`$. Direct expansion gives

```math
Q_0=Q_3=x^3+xy^2/12,
```

```math
Q_1=Q_2=\frac{2(2y-1)}{4y+1}x^3-
\frac{2y+1}{6(4y+1)}xy^2 .
```

To reproduce the calculation take the odd part and subtract its
$`x^5`$ coefficient times $`(D-N)/(-3)`$. The degree is at most five.
At $`y=0`$ one has $`H_0=1`$ and $`H_t(0,k)=1/(pk+t)^3`$ for $`t>0`$.
Indeed the consecutive ratio at parameter zero simplifies to
$`k^3/(k+1)^3`$ and $`L=R`$ there. In particular $`(px+t)^3 H_t`$
is identically one along $`y=0`$, and is one modulo $`p`$ everywhere
since each surviving unit factor reduces to a constant.

These observations have two consequences. First, modulo $`p`$ the first
row comes from $`x`$ alone, and the cubic input reduces to
$`x^3+\sum_{t>0}Q_{j(t)}`$. Second, this cubic expression also gives
the bottom row at zero **exactly**. In fact the omitted cubic terms
are multiples of $`y`$ times expressions starting in total degree
three, so after reduction they affect neither $`b_3(0)`$ nor the
coefficient of $`y^2`$ in $`a_3`$. In the first row only the term $`xH_0`$
affects $`a_1(0)`$ since every other term and all differences start
in degree three.

The middle two groups together have size
$`\lfloor2p/3\rfloor-\lfloor p/3\rfloor=(p-\chi)/3`$. Substitution yields

```math
M(0)=\begin{pmatrix}1&0\\(\chi-1)/12&\chi\end{pmatrix}.
```

In the coordinates $`V`$ of Section 1 let the transfer be $`T`$.
Then $`T(0)=J=\mathop{\mathrm{diag}}(1,\chi)`$ and, reducing rationally,

```math
T(y)\equiv\begin{pmatrix}
1&0\\8\chi y/(3(4y+1))&\chi/(4y+1)
\end{pmatrix}\pmod p .
```

Section 4 implies that $`(4y+1)\det T`$ is integral analytic since the
possible double pole has zero leading determinant. This product reduces
to the nonzero constant $`\chi`$. It is therefore a unit on a slightly
larger disc than the unit disc. The adjugate formula now shows that
$`G=T^{-1}`$ is integral analytic there, with

```math
G(0)=J,\qquad G(y)\equiv
\begin{pmatrix}1&0\\-8y/3&\chi(4y+1)\end{pmatrix}\pmod p .
```

The inverse has no exceptional argument, even when $`4y+1`$ is a
multiple of $`p`$. For positive integers $`y`$ we have $`V(y)=G(y)V(py)`$.

## 6. Interpolation and the obstruction at eleven

Set $`V_r=V(mp^r)`$. Then $`J^{-r}V_r`$ tends to an integral vector $`v`$
since successive differences have norm at most $`p^{-r}`$ by the
inverse relation and Section 1. Choose a closed radius $`R>1`$ inside
the convergence disc. The products

```math
L(z)=\lim_{b\to\infty}G(mz)G(mpz)\cdots G(mp^{b-1}z)J^b
```

converge in Gauss norm there. Indeed after the first factor all
factors have norm at most one for $`R<p`$, and factor number $`a`$
starting at zero differs from $`J`$ by $`O(p^{-a})`$ uniformly in $`m`$.
Thus $`L`$ is uniformly bounded. Substitution and cancellation give
$`V_r=L(p^r)J^r v`$ by replacing $`v`$ in the finite product by
$`J^{-(r+b)}V_{r+b}`$. Splitting the two coordinates of $`v`$ gives
the claim. We have $`L(0)=I`$ and $`L(z)\equiv G(mz)J\pmod p`$.
In particular the first row is constant modulo $`p`$, whereas the
second can have a linear term.

If a single power series at zero interpolated $`s_{18}(11^r)`$ even
eventually, uniqueness along the even and odd subsequences would
force $`\Psi_1=0`$ and the series to equal $`\Phi_1`$. Thus it would work
at all levels with all positive degree coefficients divisible by 11.
For the forward shift $`E`$, apply $`(E-1)(E-11)(E-121)`$ at level 2.
Degrees below three vanish, and degree $`a\ge3`$ contributes valuation
at least $`2a+1+0+1+2\ge10`$. But at levels $`2,3,4,5`$ the defining sums
give respectively modulo $`11^{10}`$

```math
8\,418\,906\,788,\quad24\,462\,163\,204,\quad
2\,597\,557\,342,\quad2\,597\,557\,342 .
```

The operator gives $`6\cdot11^9`$ modulo $`11^{10}`$, a contradiction.
The finite computation uses the preceding analytic bound.

## Replay

Run [the checker](verify.py) from the repository root with Python 3.10+.

```sh
python3 -B research/sporadic-apery-towers/cooper-s18/verify.py
```

At primes 5, 7, 11, 13, 17 and 19 it checks 5,082 positive-digit identities,
including 243 nonzero fine terms with zero left coarse term. It checks
100 reflected sums, 144 inverse congruences and 104 signed differences.
For coordinate $`i=0,1`$ the operator
$`(E-\chi^i)\prod_{a=1}^{h-1}(E^2-p^{2a})`$ kills lower degrees.
The valuation bound at level $`r`$ is $`hr+h(h-1)`$ plus one except
when $`i=h=1`$, by the reduction of $`L`$ above. The final test computes
the four residues while tracking numerator and denominator valuations
separately. These tests do not verify the analytic proof.
 
---

## [research/sporadic-apery-towers/cooper-s7/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sporadic-apery-towers/cooper-s7/README.md)
 # Analytic interpolation for Cooper’s s₇

**Proof draft for independent review.** This addresses the $`s_7`$ case of
[Blanco Gómez’s conjecture on fifteen sporadic sequences](https://aixiv.online/abs/2611.01460).
The [source paper](https://doi.org/10.5281/zenodo.23935071) identifies a pole
at $`k=(y-1)/2`$ in the digit decomposition. We use its Frobenius moment
method with an extra boundary value. A second apparent singularity, at
$`y=-1`$, then cancels to order two.

## Claim

For every prime $`p\ge5`$ and integer $`m\ge1`$, there is a series
$`\Phi_m\in\mathbb Z_p[[z]]`$ satisfying, for all $`r\ge0`$,

```math
\Phi_m(p^r)=s_7(mp^r),\qquad
s_7(n)=\sum_{k=0}^n\binom nk^2\binom{n+k}k\binom{2k}n .
```

On a closed disc of radius $`R>1`$ depending only on $`p`$, these series
have Gauss norm at most one. The same holds for two auxiliary sums below.
This concerns interpolation on the entire tower, beyond the known
supercongruences between adjacent levels.

## 1. Include the missing boundary value

Write $`L=2k-y+1`$. For positive integer $`y`$ use

```math
S(y,k)=\frac{(y+k)!(2k)!}{k!^3(y-k)!^2(2k-y+1)!}
=\frac1y\binom yk^2\binom{y+k}k\binom{2k}{y-1}
```

on $`\lfloor y/2\rfloor\le k\le y`$ and zero elsewhere.
The original summand is $`LS`$, including at the extra point $`L=0`$ for odd $`y`$.
Let $`X(y)`$ be the column of sums against $`S`$ of $`1,k/y,k^2/y`$. Set

```math
V(y)=M(y)X(y),\qquad
M(y)=\begin{pmatrix}1-y&2y&0\\0&1-y&2\\y&-2y&1\end{pmatrix}.
```

The three multipliers are $`L,kL/y,(k-y)^2/y`$. All three sums are
integers. For the second absorb $`k/y`$ into one binomial coefficient.
For the third the summand is
$`\binom{y-1}k^2\binom{y+k}k\binom{2k}{y-1}`$.
The first coordinate is $`s_7(y)`$.

## 2. Digit weights

Put $`h=(p-1)/2`$. Let $`U(x)`$ be the product of integers prime to $`p`$
from $`1`$ through $`px`$, divided by $`((p-1)!)^x`$. Extend backwards by
the same block recurrence, so $`U(-1)=1`$ for odd $`p`$.
Define

```math
C=\frac{U(y+k)U(2k)}{U(k)^3 U(y-k)^2 U(2k-y)} .
```

Write $`[x]_b=\prod_{1\le a\le b,\ p\nmid a}(px+a)`$ and
$`J_t=\prod_{a=1}^{t-1}(p(y-k)-a)^2`$ (empty products are one). Put

```math
F_t=C\frac{[y+k]_t[2k]_{2t}J_t}{[k]_t^3[2k-y]_{2t+1}},
\qquad
W_t=F_t\begin{cases}
L & t=0,
\\ p^2(k-y)^2 L & 0\lt t\lt h,
\\ p(k-y)^2 & t=h,
\\ p^2(k-y)^2(2k+1) & h\lt t\lt p.
\end{cases}
```

Then $`S(py,pk+t)=S(y,k)W_t`$. Indeed the factorials at multiples of
$`p`$ supply $`C`$ after cancellation of the block constants. For $`t>0`$
the two descending products start at $`p(y-k)`$. The denominator gains
$`pL`$ at $`2t+1\ge p`$ and the numerator gains $`p(2k+1)`$ at $`2t\ge p`$.
When $`2k-y=-1`$, the denominator factorial at the fine level is
$`(2t+1-p)!`$ for $`t\ge h`$. The negative units in $`[-1]_{2t+1}`$
supply $`(p-1)!`$, canceled by the backward block. Equivalently,
if $`A(x)`$ is the unnormalized unit product, the identity

```math
\frac{(px+2t+1)!}{(x+1)!}
=p^{x+1} A(x)[x]_{2t+1}\quad(t\ge h)
```

holds also at $`x=-1`$ with $`A(-1)=1/(p-1)!`$.
For $`t<h`$ both sides of the digit identity vanish at this boundary.
Every supported fine index projects to a supported coarse index.

## 3. Polynomial reduction and convergence

Set

```math
D=k^2(k-y/2)(k+(1-y)/2),\qquad
N=(k-y)^2(k+y+1)(k+1/2).
```

Summation against $`S`$ kills $`\mathcal D Q=D Q(y,k-1)-NQ(y,k)`$
because $`D(y,k+1)S(y,k+1)=N(y,k)S(y,k)`$, with zero endpoint terms.
The leading term of $`\mathcal D(k^j)`$ is $`-(j+1)k^{j+3}`$.
Reduce successively to degree two in $`k`$, writing $`f=P+\mathcal D Q`$.
A polynomial of total degree $`b`$ retains degree at most $`b`$ in $`P`$,
since the degree-four terms cancel in each step. Both outputs lose at
most $`v_p(\max(0,b-2)!)`$ digits of precision by the successive divisions.

Apply reduction to

```math
f_0=\sum_t W_t,\qquad
f_i=p^{-1}\sum_t(pk+t)^iW_t\quad(i=1,2).
```

Here are details ensuring convergence after all divisions. Expand each
$`F_t`$ into layers indexed by $`j\ge0`$ of degree at most $`2j`$ and
coefficient valuation at least $`2j/3`$. For the finite unit factors and
their reciprocals just count powers of $`p`$ in the linear terms. For
$`U(x)`$ expand its logarithm by summing $`\log(1+pq/a)`$ over
$`1\le a<p`$ and $`0\le q<x`$. Layer $`j\ge1`$ has degree at most $`j+1`$.
Summing falling factorials of degree $`l`$ divides by $`l+1`$, so a lower
bound for its valuation is

```math
j-v_p(j)-\lfloor\log_p(j+1)\rfloor+
v_p\left(\sum_{a=1}^{p-1}a^{-j}\right).
```

This is at least $`2j/3+1/4`$. For $`1\le j\le9`$ the bound without
the final summand suffices except at $`j=p=5`$, where the inverse
power sum vanishes modulo 5. For $`j\ge10`$ use
$`2\lfloor\log_5(j+1)\rfloor\le j/3-1/4`$, checking the first value
in each logarithmic interval. In the exponential a product of $`l`$
logarithm layers gains $`l/4`$ beyond $`2j/3`$ at total index $`j`$,
covering $`v_p(l!)\le l/4`$.
This also gives the backward extension by
the polynomial summation identity. All substitutions are integral linear.

In $`f_i`$ the $`t=0`$ multiplier is $`L`$, $`kL`$ or $`pk^2L`$. At $`t=h`$
it contains $`(k-y)^2`$, and at other positive digits it has an extra
factor $`p`$. Counting any additional $`pk`$ factors in the layer index,
the degree is at most $`2j+3`$ with valuation at least $`2j/3`$.
For $`j\ge1`$ reduction costs at most $`2j/4`$ by
$`v_p((2j+1)!)\le 2j/(p-1)`$. Thus every positive layer vanishes
modulo $`p`$ after reduction and both outputs converge on a bidisc of
radius $`p^{1/24}`$. This justifies summation, evaluation and reduction
of the series.

Write $`P_i=A_{i0}+A_{i1}k+A_{i2}k^2`$. Modulo $`p`$ only the digits
$`0,h`$ matter. The constant layer of $`F_h`$ is $`1/h^2`$ by cancellation
of the factorials. Hence

```math
(P_0,P_1,P_2)\equiv (L, kL-2(k-y)^2,(k-y)^2)\pmod p.
```

## 4. Two removable singularities

The digit identity gives $`X(py)=B(y)X(y)`$ where
$`B=\mathop{\mathrm{diag}}(1,1/y,1/y)A\mathop{\mathrm{diag}}(1,y,y)`$.
In the last two rows $`f_i`$ has no constant or pure linear $`y`$ term,
and $`\mathcal D Q`$ starts in total degree two. Thus $`y^2`$ divides
$`A_{10},A_{20}`$ and the division at zero is harmless.

In fact $`B(0)=I`$. At $`y=0`$, $`\mathcal D Q`$ is divisible by
$`k^2(k+1/2)`$. Thus value and derivative at $`k=0`$ and value at
$`k=-1/2`$ determine each reduced polynomial there. For $`f_0(0,0)`$
we get one. For $`f_1,f_2`$ the derivatives at zero are one and zero
respectively, from digit zero. At $`k=-1/2`$ only digit $`h`$ survives.
Here $`C(0,k)=1`$ since $`U(k)U(-k)=1`$ by reflection of the unit
blocks for positive integers $`k`$, then by continuity on $`\mathbb Z_p`$.
In particular

```math
W_h(0,k)=p^{-1}\left(\frac{pk}{pk+h}\right)^2,
\qquad W_h(0,-1/2)=p.
```

The first equality follows by canceling the paired factors in $`J_h`$
against $`[k]_h^2`$. Consequently $`f_i(0,-1/2)=(-1/2)^i`$ for
$`i=1,2`$, giving $`P_i(0,k)=k^i`$ in those two rows.

It remains to show that $`H(y)=M(py)B(y)M(y)^{-1}`$ has no pole
where $`\det M=(1+y)^2`$ vanishes. Set $`a=(y-1)/2`$. Each $`W_t(y,a)`$
is divisible by $`(1+y)^2`$ since either $`L=0`$ or it contains
$`(a-y)^2`$. Also $`D(y,a)=0`$ and $`N(y,a)`$ contains the latter square.
It follows that **each $`P_i(y,a)`$ is divisible by $`(1+y)^2`$**.

To see why this suffices, express any reduced polynomial $`P`$ as

```math
P=\alpha L+\beta kL/y+\gamma(k-y)^2/y.
```

Evaluation gives $`\gamma=4yP(y,a)/(1+y)^2`$. After subtraction of
the last term the remainder is divisible by $`L`$, which has unit leading
coefficient. Thus the coefficients are regular at $`-1`$ even when the
row is scaled by $`1/y`$. This proves removability there. More explicitly,
$`M(py)B(y)\mathop{\mathrm{adj}}(M(y))`$ has integral series entries
divisible by $`(1+y)^2`$. Exact division preserves integrality and the
radius above, by translating the center to $`-1`$, dropping two powers
and translating back.

Now $`H(0)=I`$. The congruences in Section 3 give

```math
B(y)\equiv\begin{pmatrix}
1-y&2y&0
\\ -2y&1+3y&0
\\ y&-2y&1
\end{pmatrix}\pmod p,\qquad M(0)B(y)\equiv M(y)\pmod p.
```

Thus $`H\equiv I\pmod p`$ by cancellation of the nonzero polynomial
$`(1+y)^2`$ in the reduction. This proves invertibility on a slightly
larger disc than the unit disc.

## 5. Interpolation

Choose $`1<R<p^{1/24}`$ sufficiently close to one that
$`\|H-I\|_R<1`$, using convergence at the larger radius and the last
congruence. Then $`H^{-1}`$ exists by geometric series and has norm
at most one. Since $`H(0)=I`$,
$`\|H(mp^a z)^{\pm1}-I\|_R\le p^{-a}\|H-I\|_R`$ for $`a\ge0`$.
The integral columns $`V_r=V(mp^r)`$ therefore converge to a column
$`V_\infty`$ by $`V_{r+1}=H(mp^r)V_r`$. The ordered product

```math
\lim_{b\to\infty}H(mz)^{-1}H(mpz)^{-1}\cdots
H(mp^{b-1}z)^{-1}V_\infty
```

converges in Gauss norm on this disc, with norm at most one uniformly
in $`m`$. At $`z=p^r`$ we can replace $`V_\infty`$ by $`V_{r+b}`$ at a cost
tending to zero. The factors then cancel to give $`V_r`$ exactly.
The first coordinate proves the claim.

## Replay

Run [the checker](verify.py) from the repository root with Python 3.10+.

```sh
python3 -B research/sporadic-apery-towers/cooper-s7/verify.py
```

It compares 100 vectors with direct sums, checks 4,187 digit identities
including the odd boundary, and tests 360 differences at primes
5, 7, 11, 13 and 17. For forward shift $`E`$ the test requires

```math
\prod_{b=0}^{q-1}(E-p^b)V_r\equiv0
\pmod{p^{qr+q(q-1)/2+1}},\qquad q\ge1.
```

The operator kills all degrees below $`q`$. The other coefficients
are multiples of $`p`$ by the Gauss bound at $`R>1`$ and each factor
adds valuation $`b`$. The finite tests do not certify the analytic proof.
 
---

## [research/sporadic-apery-towers/fourth-powers/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sporadic-apery-towers/fourth-powers/README.md)
 # Analytic interpolation of fourth powers of binomial coefficients

**Proof draft for review.** The case $`d=4`$ below addresses Cooper's
$`s_{10}`$ in [Blanco Gómez's conjecture on fifteen sporadic sequences](https://doi.org/10.5281/zenodo.23935071).
His [paper](https://aixiv.online/abs/2611.01460) identifies an obstruction:
ordinary moment reduction divides by $`4y-j`$, with $`j`$ running through
all nonnegative integers. The problem persists at nonintegral $`j/4`$.
We use his moment method, the [combined-weight approach for Zagier's D](../apery-zeta-two/README.md)
and a Laurent series in place of a rational function at fractional parameters.

## Theorem

Let $`d\ge2`$ be an integer and $`p`$ an odd prime not dividing $`d`$.
For $`0\le i\le d-2`$ set

```math
Y_i(n)=\sum_{k=0}^n (k/n)^i\,(-1)^{dk}\binom nk^d,\qquad n\ge1,
```

using $`0^0=1`$. For each positive integer $`m`$ there is a power series
$`\Phi_{m,i}(z)=\sum_{a\ge0} c_a z^a`$ over $`\mathbb Q_p`$ such that

```math
Y_i(mp^r)=\Phi_{m,i}(p^r)\quad(r\ge0),\qquad
|c_a|_p\le p^{-a/(4d)} .
```

The bound is independent of $`m`$. In particular, taking $`i=0,d=4`$
gives a single analytic function for each tower of
$`s_{10}(n)=\sum_k\binom nk^4`$ at **every odd prime**.
For odd $`d`$ the theorem concerns alternating sums.

## 1. Frobenius weights

Work on the closed bidisc in $`y,k`$ of radius $`R=p^{1/(4d)}`$.
Use the Gauss norm, the maximum of the coefficient absolute values
times $`R`$ to their total degrees, requiring these weighted values to
tend to zero. At nonnegative integer $`y`$ put

```math
W_0(y,k)=\prod_{1\le a\le py,\ p\nmid a}(1-pk/a)^{-d},\qquad
W_t=W_0\prod_{a=1}^t\left(\frac{pk+a-1-py}{pk+a}\right)^d
\quad(1\le t\lt p).
```

For $`T(n,k)=(-1)^{dk}\binom nk^d`$ we have
$`T(py,pk+t)=T(y,k)W_t(y,k)`$ at integers $`0\le k\le y`$.
For $`t=0`$, the product of $`1-pk/a`$ over units $`a`$ up to $`py`$
is the product of $`a-pk`$ divided by the product of $`a`$ over the same
units. The negative terms contribute sign $`(-1)^{(p-1)k}=1`$, leaving
the unit parts of the factorials at $`pk`$ and $`p(y-k)`$ divided by
the unit part at $`py`$ (here omit multiples of $`p`$ entirely).
The omitted factors give exactly $`\binom yk`$ in the binomial ratio.
Use consecutive ratios for the other digits. The factor $`(k-y)^d`$
implements the upper cutoff when $`t>0`$.

These weights extend to the bidisc. Indeed the coefficient of
$`k^a`$ in $`\log W_0`$ is $`(dp^a/a)\sum_{1\le l\le py,\ p\nmid l}l^{-a}`$
for $`a\ge1`$. In the unit sum expand $`(pq+u)^{-a}`$ for $`1\le u<p`$
and sum over $`0\le q<y`$. The coefficient of $`y^b`$ for $`b\ge1`$
has valuation at least $`b-1-\lfloor\log_p b\rfloor\ge(b-1)/2`$.
This follows by summing falling factorials: degree $`j`$ in $`q`$
comes with $`p^j`$ and loses at most $`\lfloor\log_p(j+1)\rfloor`$
powers on summation; $`j\ge b-1`$. Since $`a-v_p(a)\ge(a+1)/2`$,
the logarithm coefficient at $`k^a y^b`$ has valuation at least
$`(a+b)/2`$. In the exponential, the loss from $`l!`$ is at most
$`l/2`$, with $`l\le\min(a,b)`$. Thus the coefficient of $`W_0-1`$
has valuation at least $`\max(a,b)/2`$ and at least one.
In particular $`\|W_0-1\|\le p^{-1/2}`$:
for total degree at most four use integrality and $`R^4\le p^{1/2}`$,
and for larger degrees use $`\max(a,b)/2\ge(a+b)/4`$.
Also $`\|W_t\|\le p^{-d}R^d`$ for $`t>0`$.

Set $`f_i(y,k)=\sum_{t=0}^{p-1}(pk+t)^i W_t(y,k)`$. Then

```math
\|f_i-(pk)^i\|\le p^{-i} R^i p^{-1/2},\qquad 0\le i\le d-2.
\tag{1}
```

## 2. Reduction and its obstruction

Write $`\mathcal D_y Q=k^d Q(y,k-1)-(k-y)^dQ(y,k)`$.
The coefficient of $`k^{j+d-1}`$ in $`\mathcal D_y k^j`$ is $`dy-j`$,
and higher powers cancel. Descending in degree gives

```math
f=\sum_{l=0}^{d-2} A_l(y)k^l+\mathcal D_y Q+
\sum_{j\ge0}e_j k^{j+d-1} . \tag{2}
```

For a polynomial, at degree $`j+d-1`$ split the current coefficient as
$`g(y)=g(j/d)+(dy-j)q(y)`$. Keep $`e_j=g(j/d)`$, subtract
$`\mathcal D_y(q k^j)`$ and continue. As $`p\nmid d`$,
$`\|q\|\le\|g\|/R`$ by division at the integral point $`j/d`$.
The subtracted term has norm at most $`R^d\|q k^j\|`$, bounded by
the current norm. Thus the linear reduction extends by continuity
from polynomials to the bidisc, with every displayed component bounded
by $`\|f\|`$ and $`\|Q\|\le R^{-d}\|f\|`$.

We now construct one obstruction functional per $`j`$. The delicate
point is that $`y=j/d`$ need not be an ordinary integer.

## 3. A Laurent kernel at fractional parameters

Define $`B_y(w)`$ by continuously extending the coefficients of

```math
B_y(w)=\prod_{a=0}^{y-1}(1-aw)^{-d}
```

from nonnegative integers $`y`$ to $`\mathbb Z_p`$. Each coefficient
is a polynomial in $`y`$ over $`\mathbb Q`$: take the formal logarithm
and sum powers of $`a`$, then exponentiate. Each is integral on
$`\mathbb Z_p`$ by density. Thus the series converges for $`|w|_p<1`$.

Fix $`j\ge0`$ and henceforth put $`y=j/d`$. On $`|k|_p>1`$ define

```math
H(k)=k^{-j}B_y(1/k),\qquad K(k)=(k-y)^{-d}H(k).
```

We have

```math
H(k+1)=H(k)\left(\frac{k+1-y}{k+1}\right)^d,\qquad
K(k+1)=K(k)\left(\frac{k-y}{k+1}\right)^d. \tag{3}
```

For the first formula the coefficientwise identity
$`B_y(w/(1+w))=(1+w)^{dy-d}(1+(1-y)w)^d B_y(w)`$
holds by cancellation at nonnegative integers and polynomial
continuation in $`y`$. The second follows immediately.

Let $`\Lambda_j(g)=[k^{-1}]K(k)g(k)`$ on $`1<|k|_p<R`$.
Equivalently pair the coefficients of $`g`$ with the Laurent expansion
at infinity of $`K`$. This is continuous since $`K`$ has integral coefficients.
Its leading term is $`k^{-j-d}`$, so it kills degrees below $`j+d-1`$
and sends that degree to one. It kills $`\mathcal D_y Q`$ by (3) and
translation invariance of the inverse-first-power coefficient.
For polynomials this invariance follows by expanding each Laurent
monomial at infinity; then use continuity.

Consequently, if $`\Lambda_j(f(j/d,\cdot))=0`$ for every $`j\ge0`$,
all $`e_j`$ in (2) vanish. Otherwise choose the last $`e_j`$ of maximal
absolute value. Its equation would express it as a convergent sum
of strictly smaller terms, since all higher multipliers are integral.

## 4. Cancellation across the p discs

Introduce the exterior function

```math
G(z)=(z-py)^{-d}\prod_{s=0}^{p-1} H((z-s)/p)
```

where $`|z-s|_p>|p|_p`$ for every digit $`s`$. Here and below one can
take annuli over the completed algebraic closure. Reindexing the product
and applying (3) at $`(z+1-p)/p`$ gives

```math
G(z+1)=G(z)\left(\frac{z-py}{z+1}\right)^d. \tag{4}
```

On $`1<|k|_p<R`$ one has for a common nonzero constant $`C`$,

```math
G(pk+t)=C K(k) W_t(y,k),\qquad 0\le t\lt p. \tag{5}
```

To prove this first put $`t=0`$. The first factor and the $`s=0`$
factor give $`p^{-d}K(k)`$. For $`s\ne0`$ divide each remaining factor
by its value at $`k=0`$. This ratio is

```math
(1-pk/s)^{-j}\frac{B_y(p/(pk-s))}{B_y(-p/s)} .
```

Its product over $`1\le s<p`$ equals $`W_0(y,k)`$. Indeed replace
$`j`$ in this ratio by $`dy`$ and use the binomial series. For nonnegative
integral $`y`$ the product lists exactly the factors for $`a=s+pl`$,
$`0\le l<y`$. The identity extends by continuity on $`\mathbb Z_p`$
because $`|pk|_p<1`$, both arguments of $`B_y`$ have norm $`1/p`$, and
the denominators are units. This proves (5) at zero with
$`C=p^{-d}\prod_{s=1}^{p-1} H(-s/p)`$. Equation (4) gives all other digits.

For clarity, the sum over $`s`$ of the local coefficients of $`(z-s)^{-1}`$
in $`z^iG(z)`$ is zero for $`0\le i\le d-2`$. To see this without invoking
a residue theorem on analytic domains, truncate each $`B_y`$ at degree
$`N`$. The resulting rational function has poles only at the digits
and at $`py`$, the latter in the disc about zero. It decays at infinity
at least as fast as $`z^{i-d-pj}`$, hence at least quadratically.
On each annulus $`1/p<|z-s|_p<1`$ the inverse-first-power coefficient
is the sum of the ordinary residues in the enclosed disc, by partial
fractions. Their total is zero by the rational residue identity.
The truncated functions converge in the Laurent norm on any fixed
intermediate radius, so the same equality holds in the limit.

Taking $`z=pk+t`$ multiplies the local inverse-first-power coefficient
by $`1/p`$. Now (5) gives

```math
C\Lambda_j(f_i(y,\cdot))=\sum_{t=0}^{p-1}[k^{-1}](pk+t)^iG(pk+t)=0.
```

This proves the required vanishing at **all** fractional parameters.

## 5. From reduction to interpolation

Write $`A_{il}`$ for the coefficients in (2) for $`f_i`$. Summing against
$`T(n,k)`$ kills $`\mathcal D_n Q`$ by shifting the first sum one place,
since $`(k+1)^d T(n,k+1)=(k-n)^d T(n,k)`$ and the endpoint factors vanish.
Splitting the sum at level $`pn`$ by its last digit therefore gives

```math
(pn)^iY_i(pn)=\sum_{l=0}^{d-2}A_{il}(n)n^lY_l(n).
```

The series $`f_i-(pk)^i`$ has no terms of total degree below $`i+1`$.
Indeed $`W_0-1`$ has no constant term and the other weights contain
$`(k-y)^d`$. Also every term of $`\mathcal D_y Q`$ has total degree at
least $`d`$. Thus $`y^l(A_{il}-p^i\delta_{il})`$ is divisible by $`y^{i+1}`$.
Set

```math
\Theta_{il}(y)=p^{-i}y^{l-i} A_{il}(y).
```

This matrix is analytic at zero with $`\Theta(0)=I`$. Applying the
reduction bound to (1) bounds the norm of $`A_{il}-p^i\delta_{il}`$
by $`p^{-i}R^{i-l}p^{-1/2}`$. Multiplication or exact division by $`y`$
scales the norm by $`R`$ or $`R^{-1}`$ respectively, so
$`\|\Theta-I\|\le p^{-1/2}`$ in the maximum entry norm.
The inverse exists by the geometric series and satisfies the same
bound on its difference from the identity.

Let $`V_r`$ be the column of $`Y_i(mp^r)`$. Its entries are integers,
since for $`k>0`$ one can absorb each factor $`k/n`$ into a separate
binomial coefficient to get $`\binom{n-1}{k-1}`$. As
$`V_{r+1}=\Theta(mp^r)V_r`$, the difference has norm at most
$`p^{-r-1/2}`$ by the zero constant term of $`\Theta-I`$.
Consequently $`V_r`$ has a limit $`V_\infty`$. Define

```math
\Phi_m(z)=\lim_{N\to\infty}
\Theta(mz)^{-1}\Theta(mpz)^{-1}\cdots
\Theta(mp^{N-1}z)^{-1}V_\infty.
```

On the closed disc of radius $`R`$, factor number $`a`$ (starting at zero)
differs from the identity by at most $`p^{-a-1/2}`$. All partial products
have norm at most one, so the limit exists in the Gauss norm and
satisfies the claimed coefficient bound. At $`z=p^r`$, replacing
$`V_\infty`$ by $`V_{r+N}`$ changes the product by a quantity tending to
zero and gives exactly $`V_r`$ by cancellation. This proves the theorem.

## 6. Reproduce the finite checks

For the forward shift $`E`$ on $`r`$, every component of

```math
\prod_{b=0}^{h-1}(E-p^b)V_r
```

is divisible by $`p^{hr+h(h-1)/2+\lceil h/(4d)\rceil}`$ for $`h\ge1`$.
Indeed the operator kills series terms of degree below $`h`$. For degree
$`a\ge h`$, each factor contributes valuation $`b`$, evaluation contributes
$`ar`$, and the coefficient contributes at least $`\lceil a/(4d)\rceil`$.

Run from the repository root with standard Python 3.10 or later.

```sh
python3 -B research/sporadic-apery-towers/fourth-powers/verify.py
python3 -B research/sporadic-apery-towers/fourth-powers/check_reduction.py
```

The [integer test](verify.py) checks 1,168 differences. The
[reduction test](check_reduction.py) checks 1,220 moment identities
modulo $`p^{12}`$ for $`p\in\{3,5,7,11\}`$ and $`d\in\{3,4,6,8\}`$
with $`p\nmid d`$. It also reports fractional parameters where individual
digit weights have nonzero remainders before summation. These finite
tests do not verify the analytic continuation or the infinite product.
 
---

## [research/sporadic-apery-towers/zagier-b/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sporadic-apery-towers/zagier-b/README.md)
 # Signed analytic interpolation for Zagier’s sequence B

**Proof draft for review.** We address the $`B`$ case of
[Blanco Gómez’s conjecture on fifteen sporadic sequences](https://aixiv.online/abs/2611.01460).
The [paper](https://doi.org/10.5281/zenodo.23935071) gives the summand,
identifies the exceptional parameters $`y=j+1`$ in moment reduction and
predicts the character numerically. The [known supercongruences](https://doi.org/10.1080/10586458.2021.1982080)
compare adjacent levels. Here we seek analytic functions on the whole tower.

## Statement

For $`n\ge1`$ set

```math
T(n,k)=(-1)^k3^{n-3k}\frac{n!}{k!^3(n-3k)!},\qquad
V(n)=\sum_{0\le3k\le n} T(n,k)
\begin{pmatrix}1\\(n-3k)/n\end{pmatrix}.
```

The first component is Zagier's $`B_n`$. Both are integers since the
second replaces $`\binom n{3k}`$ in the summand by $`\binom{n-1}{3k}`$.

For each prime $`p\ge5`$, write $`\chi=1`$ if $`p\equiv1\pmod3`$ and
$`\chi=-1`$ otherwise. For every $`m\ge1`$ there are two vector series
over $`\mathbb Z_p`$ such that

```math
V(mp^r)=\Phi_m(p^r)+\chi^r\Psi_m(p^r)\qquad(r\ge0).
```

Their Gauss norms on a closed disc of radius $`R>1`$ depending only on
$`p`$ are at most one. If $`\chi=1`$ we may take $`\Psi_m=0`$.
For $`p=5,m=1`$ the first component actually requires the sign (Section 6).

## 1. Splitting into digits

Let $`U(x)`$ be the product of the units from 1 to $`px`$ divided by
$`((p-1)!)^x`$ at nonnegative integers. For $`0\le t<p`$ put

```math
W_0=(3^{p-1})^{y-3k}\frac{U(y)}{U(k)^3 U(y-3k)},\qquad
W_t=W_0\frac{(-1)^t}{27^t}
\frac{\prod_{a=0}^{3t-1}(p(y-3k)-a)}{\prod_{a=1}^t(pk+a)^3}.
```

The empty products agree with the first formula. Separating multiples
of $`p`$ in the factorials and then taking consecutive ratios gives
$`T(py,pk+t)=T(y,k)W_t`$ on the coarse support, with zero beyond the
fine cutoff. Write

```math
f=\sum_t W_t,\qquad g=\sum_t(y-3k-3t/p) W_t.
```

These are integral series on the unit bidisc, converging on a larger
closed bidisc. Indeed expand the logarithm of $`U(x)`$ as in
[the unit block calculation](../cooper-s7/README.md#3-polynomial-reduction-and-convergence).
For $`p\ge5`$ the layer from power $`j\ge1`$ has degree at most $`2j`$
and coefficient valuation at least
$`j-v_p(j)-\lfloor\log_p(j+1)\rfloor\ge j/2`$.
Exponentiating costs at most $`j/4`$ in layer $`j`$. The power of
$`3^{p-1}`$ is analytic by the same exponential estimate. All
denominators in the digit products expand geometrically, and for
$`t>0`$ the numerator contains $`p(y-3k)`$. Hence modulo $`p`$,

```math
f\equiv1,\qquad g\equiv c(y-3k)
```

for a constant $`c`$, since the other factors reduce to constants.
Also the linear part of $`g`$ is exactly a scalar multiple of $`y-3k`$.

## 2. Reduction

Put $`a_i=(y-i)/3`$ for $`i=0,1,2`$, and let

```math
N_y(k)=\prod_i(k-a_i),\qquad
\mathcal D Q=k^3Q(y,k-1)-N_y(k)Q(y,k).
```

Summation against $`T`$ kills this difference by the consecutive ratio
and the zeros at the endpoints. The leading term of $`\mathcal D k^j`$
is $`(y-1-j)k^{j+2}`$. As in the
[fourth-power reduction](../fourth-powers/README.md#2-reduction-and-its-obstruction)
split the coefficient of $`k^{j+2}`$ into its value at $`y=j+1`$ and
a multiple of $`y-1-j`$, subtract the corresponding difference and descend.
This gives for $`u=f,g`$

```math
u=P_u(y,k)+\mathcal D Q_u+\sum_{j\ge0} e_j k^{j+2},\qquad
\deg_k P_u\le1 .
```

For completeness, in the Gauss norm of radius $`R>1`$ division after
subtracting the value at $`j+1`$ costs a factor at most $`1/R`$.
The difference operator has norm at most $`R^3`$. Together with the
drop of two in $`k`$ degree, each step is nonexpanding. This works
also at radius one, preserves integrality and extends from polynomials
by continuity. In particular $`e_j\to0`$.

## 3. The exterior product

For $`b\in\mathbb Z_p`$ use the coefficientwise continuation

```math
F_b(w)=\prod_{0\le l\lt b}(1-lw)^{-1}
```

from nonnegative integers. Each coefficient is polynomial in $`b`$ by
formal logarithms and power summation, hence integral on $`\mathbb Z_p`$
by density. The series converges for $`|w|_p<1`$. For negative integer
$`b`$ the recurrence gives the reverse product over $`b\le l<0`$.

Fix an ordinary integer $`y\ge0`$. Define

```math
K_y(k)=k^{-y-2}\prod_i F_{1+a_i}(1/k).
```

It has integral Laurent coefficients and
$`K_y(k+1)/K_y(k)=N_y(k)/(k+1)^3`$ by telescoping. Indeed approximate
the $`a_i`$ by ordinary integers keeping their sum $`y-1`$ fixed, allowing
negative lengths. The total power stays fixed and the series converge
on every fixed radius $`|k|_p>1`$.

Now set $`A_i=(py-i)/3`$, let $`d_i`$ be its least residue modulo $`p`$
and $`q_i=(A_i-d_i)/p`$. The integers $`(i+3d_i)/p`$ permute $`0,1,2`$,
so the $`q_i`$ permute the $`a_i`$. For $`0\le s<p`$ write

```math
b_{is}=q_i+\mathbf1_{s\le d_i},\qquad b_s=\sum_i b_{is}.
```

Each $`b_s`$ is an ordinary integer. Define on $`|z-s|_p>1/p`$ for
every digit $`s`$

```math
G(z)=\prod_{s=0}^{p-1}(z-s)^{-b_s}
\prod_{s=0}^{p-1}\prod_i F_{b_{is}}(p/(z-s)).
```

Then $`G(z+1)/G(z)=N_{py}(z)/(z+1)^3`$. For integer $`q_i`$ with
fixed sum this is just the product of reciprocal factors $`z-l`$ for
$`0\le l\le pq_i+d_i`$ in each of three lists, split by the residue
of $`l`$, using reverse products for negative lengths. Shifting telescopes.
Approximate the $`q_i`$ with the same fixed sum as before. All exponents
$`b_s`$ remain fixed, which justifies passage to the limit. At infinity
$`G`$ starts with $`z^{-py-2}`$ since $`\sum_s b_s=py+2`$.

On $`1<|k|_p<R`$ with $`R<p`$ sufficiently close to one we have

```math
G(pk+t)=C_y K_y(k)W_t(y,k)
```

for a common nonzero constant. Indeed the $`s=0`$ factor at $`pk`$ is
$`p^{-y-2}K_y(k)`$ and all other factors are analytic units on the
$`k`$ disc. Divide their product times $`p^{-y-2}`$ by $`W_0`$.
This analytic function is periodic of period one. To see this, the
ratio of consecutive $`W_0`$ values is

```math
\frac{W_0(y,k+1)}{W_0(y,k)}
=\frac{\prod_{t=0}^{p-1}\bigl(N_{py}(pk+t)/(pk+t+1)^3\bigr)}
{N_y(k)/(k+1)^3}.
```

This follows by multiplying the factorial ratios for $`3(k+1)\le y`$,
then clearing denominators and extending by density of such integer
pairs in $`\mathbb Z_p^2`$. Combining with the two shift identities
proves periodicity on the annulus, hence on the disc by uniqueness.
An analytic function constant on the nonnegative integers is constant
on the disc. Shifting by $`t`$ now gives the assertion.

## 4. Residues and the sign

Write $`\Lambda_y(u)=[k^{-1}]K_y(k)u(y,k)`$. The shift identity for
$`K_y`$ and translation invariance of the Laurent residue give
$`\Lambda_y(\mathcal D Q)=0`$ (first for polynomials, then by continuity).
For a linear polynomial $`P`$ we have

```math
C_y\Lambda_y\left(\sum_t P(pk+t)W_t\right)
=\frac1p[z^{-1}]_\infty P(z)G(z).
```

Here the right side uses the Laurent coefficient at infinity without
a minus sign. Truncate all $`F`$ factors in $`G`$. The rational function
has poles only at the digits, so its local residues sum to that
coefficient by partial fractions. Substitution $`z=pk+t`$ divides a
local residue by $`p`$. The truncations converge in Laurent norm on
fixed intermediate radii $`1/p<|z-t|_p<1`$, proving the formula.

For $`y\ge1`$ the right side vanishes for both $`P=1`$ and $`P=y-3z/p`$.
At $`y=j+1`$ the functional kills powers below $`k^{j+2}`$ and sends
that monomial to one. Thus all $`e_j`$ vanish for both reductions.
Otherwise the last one of maximum absolute value would be expressed
as a sum of strictly smaller terms with integral multipliers.

At $`y=0`$ the residue at infinity for $`P=-3z/p`$ is $`-3/p`$. We need
the exact constant $`C_0`$. Since $`W_0(0,0)=1`$, it is $`p^{-2}`$ times
the product of all nonzero digit factors evaluated at zero.
The three residues $`d_i`$ are $`0,l,p-1-l`$ with $`l=\lfloor p/3\rfloor`$.
The index $`i=0`$ has length zero for $`s>0`$. The other two lengths
at $`s`$ match their negatives at $`p-s`$ after swapping indices, since
their $`q_i`$ sum to $`-1`$. The identity

```math
F_b(w) F_{-b}(-w/(1+w))=(1+w)^{-b}
```

follows by cancellation for nonnegative integers and by continuity.
Taking $`w=-p/s`$ shows that the paired factors, including
$`(-s)^{-b_s}(s-p)^{b_s}`$, multiply to $`(-1)^{b_s}`$.
For $`1\le s\le(p-1)/2`$ the integer $`b_s`$ is one through $`l`$ and
zero afterwards. Therefore

```math
C_0=p^{-2}(-1)^l=p^{-2}\chi,\qquad
\Lambda_0(g)=-3\chi .
```

## 5. Matrix and interpolation

Expand each $`P_u`$ in the basis $`1,y-3k`$. In the first row multiply
the second coefficient by $`y`$, and in the second row divide the first
coefficient by $`y`$. This gives the transfer matrix $`H`$ for
$`V(py)=H(y)V(y)`$ by the digit identity. To justify the division,
$`g`$ has zero constant and linear part proportional to $`y-3k`$.
The same is true of $`\mathcal D Q`$ since $`N_y`$ contains $`k-y/3`$.
Hence the first coefficient of $`P_g`$ is divisible by $`y^2`$.

At zero, $`P_f(0,0)=1`$. Also $`K_0`$ starts with $`k^{-2}`$, so
$`\Lambda_0(g)`$ is precisely the slope of $`P_g(0,k)`$.
It follows that $`H(0)=J=\mathop{\mathrm{diag}}(1,\chi)`$.
The congruences in Section 1 survive reduction because the displayed
polynomials already have degree at most one. Consequently
$`H\equiv J\pmod p`$, including after exact division by $`y`$.

Shrink $`R>1`$ so that $`\|H-J\|_R<1`$. Both $`H`$ and its inverse have
norm at most one. Put $`V_r=V(mp^r)`$. The vectors $`J^{-r}V_r`$
converge to some integral $`v`$ since successive differences have norm
at most $`p^{-r}`$. Also the ordered products

```math
L(z)=\lim_{b\to\infty}H(mz)^{-1}\cdots H(mp^{b-1}z)^{-1}J^b
```

converge in Gauss norm, since the added inverse times $`J`$ differs
from the identity by at most $`p^{-b}`$. At $`z=p^r`$ this gives
$`V_r=L(p^r)J^r v`$ by replacing $`v`$ in the finite product by
$`J^{-(r+b)}V_{r+b}`$ and canceling. Split $`v`$ into its two coordinates
to get the asserted series. In particular $`L(0)=I`$.

## 6. The sign is necessary at five

No single power series centered at zero interpolates $`B_{5^r}`$ even
for all sufficiently large $`r`$. To prove this, suppose such a series
exists. On even $`r`$ it agrees with the first component of $`\Phi_1+\Psi_1`$
and on odd $`r`$ with that of $`\Phi_1-\Psi_1`$. Both sets accumulate at
zero, so uniqueness forces the first component of $`\Psi_1`$ to vanish.
Thus the unsigned series from Section 5 must work at **every** level
and have all positive degree coefficients divisible by 5.

Let $`E`$ shift the level forward by one. At level $`r=2`$ the operator
$`(E-1)(E-5)(E-25)`$ kills degrees zero through two. For each degree
$`a\ge3`$ the evaluation contributes $`2a`$ powers of 5, the factors
contribute $`0+1+2`$, and the coefficient contributes at least one.
The result must therefore vanish modulo $`5^{10}`$.

But the defining finite sums at $`r=2,3,4,5`$ give respectively

```math
8\,975\,953,\quad 8\,397\,828,\quad
3\,319\,703,\quad 3\,319\,703\pmod{5^{10}} .
```

Applying the operator gives $`1\,953\,125=5^9`$ modulo $`5^{10}`$,
a contradiction. The checker also reproduces the four integers before
modular reduction via the recurrence with $`B_0=1,B_1=3`$ and
$`n^2B_n=(9n(n-1)+3)B_{n-1}-27(n-1)^2B_{n-2}`$.
The finite obstruction uses the analytic bound proved above. By itself
a finite list of values can always be interpolated by a polynomial.

## Replay

Run [the integer checks](verify.py) from the repository root.

```sh
python3 -B research/sporadic-apery-towers/zagier-b/verify.py
```

The script compares 100 vectors to direct sums, approximates $`p^2 C_0`$
modulo $`p^4`$ by integral lengths at six primes, and checks 156 signed
differences. Integral approximations of lengths modulo $`p^4`$ suffice
since only the first three nonconstant coefficients of $`F_b`$ contribute
and these have denominators prime to $`p\ge5`$ by power summation.
For coordinate $`i`$ and forward shift $`E`$ the tested operator is

```math
(E-J_{ii})\prod_{a=1}^{h-1}(E^2-p^{2a}).
```

It kills the constant contribution and degrees below $`h`$. At level $`r`$
the result is divisible by $`p^{hr+h(h-1)+1}`$ since every positive
degree coefficient is in $`p\mathbb Z_p`$. The checks sample consequences
of the argument and do not certify the analytic steps.
 
---

## [research/sporadic-apery-towers/zagier-f/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/sporadic-apery-towers/zagier-f/README.md)
 # Signed analytic interpolation for Zagier’s sequence F

**Proof draft for review.** The $`F`$ case of
[Blanco Gómez’s conjecture](https://aixiv.online/abs/2611.01460)
is a binomial transform of the Franel numbers. The inner sum prevents
direct application of the single-sum criterion in the
[source paper](https://doi.org/10.5281/zenodo.23935071).
We keep two inner moments and pair the transforms giving $`F`$ and $`C`$.
Their two unknown factors have a fixed product. A calculation with
central binomial coefficients determines the factor for $`C`$, hence both.

## Claim

Let $`p\ge5`$ be prime and $`\chi=1`$ if $`p\equiv1\pmod3`$, $`-1`$ otherwise.
For $`u=F,C`$, every $`m\ge1`$ and every $`r\ge0`$ we have

```math
\begin{pmatrix}u(mp^r)\\u(mp^r-1)\end{pmatrix}
=\Phi_m(p^r)+\chi^r\Psi_m(p^r)
```

with vector power series over $`\mathbb Z_p`$ of Gauss norm at most one
on a common closed disc of radius $`R>1`$ depending only on $`p`$.
The first coordinate of $`\Psi_m(0)`$ and second of $`\Phi_m(0)`$ may
be taken zero. For $`F(5^r)`$ the sign is indispensable (Section 8).
The original paper already gives signed interpolation for $`C`$.

## 1. Two transforms

Put $`f_n=\sum_j\binom nj^3`$ and $`a(k)=7k(k+1)+2`$. Write
$`g_k=k^2 f_{k-1}`$ with $`g_0=0`$. The Franel recurrence reads

```math
v(k+1)=A(k)v(k),\qquad
v(k)=\binom{f_k}{g_k},\qquad
A(k)=\begin{pmatrix}a(k)/(k+1)^2&8/(k+1)^2\\ (k+1)^2&0\end{pmatrix}.
```

One check is to multiply
$`x^2 f_x-a(x-1)f_{x-1}-8(x-1)^2 f_{x-2}`$ by $`x^3(x-1)`$ for $`x\ge2`$.
After factoring out $`\binom xj^3`$ the summand becomes
$`(x-j)^3 Q(j+1)-j^3 Q(j)`$, where
$`Q(j)=4j^3+(6-18x)j^2+(27x^2-15x)j-14x^3+10x^2`$.
The sum telescopes and $`f_0=1,f_1=2`$.

Use $`(\alpha,d,u)=(8,8,F)`$ or $`(-1,1,C)`$ and put

```math
T(y,k)=d^y(-1/\alpha)^k\binom yk,\qquad
u(y)=\sum_k T(y,k) f_k .
```

For $`C`$ this is also $`\sum_k\binom yk^2\binom{2k}k`$.
Indeed $`f_k`$ is the constant term of
$`((1+x)(1+z)(1+1/(xz)))^k`$. Adding one to the base gives
$`(1+x+xz)(1+1/x+1/(xz))`$, whose powers give the latter sum by
multinomial expansion and Vandermonde.

The recurrence for $`u`$ is

```math
(n+1)^2u(n+1)=(A_* n(n+1)+B_*)u(n)-C_* n^2u(n-1)
```

where the triples $`(A_*,B_*,C_*)`$ are $`(17,6,72)`$ and $`(10,3,9)`$,
respectively. To verify, with $`D=t\partial_t`$ the Franel generating
function $`Y`$ satisfies
$`[D^2-t(7D(D+1)+2)-8t^2(D+1)^2]Y=0`$.
Substitute $`U(t)=(1-dt)^{-1}Y(-dt/(\alpha(1-dt)))`$ and apply the
chain rule. The resulting operator on $`U`$ is
$`D^2-t(A_*D(D+1)+B_*)+C_*t^2(D+1)^2`$.

## 2. Inner Frobenius matrix

We give details to specify the normalization of the Franel method
used in [Blanco Gómez’s paper](https://aixiv.online/abs/2611.01460).
All series below converge on some closed disc or bidisc of radius
greater than one, decreased finitely many times as needed.

There is a matrix $`H(k)`$ with $`v(pk)=H(k)v(k)`$, integral coefficients,
first row congruent to $`(1,0)`$ modulo $`p`$, and
$`H(0)=\mathop{\mathrm{diag}}(1,p^2)`$. Here is a construction.
Split the inner index as $`pl+s`$, $`0\le s<p`$. The ratio of the fine
binomial cube to $`\binom kl^3`$ is

```math
W_s=\left(\frac{U(k)}{U(l)U(k-l)}
\prod_{i=0}^{s-1}\frac{p(k-l)-i}{pl+i+1}\right)^3,
```

where $`U`$ now denotes the normalized unit factorial from
[the unit block expansion](../zagier-b/README.md#1-splitting-into-digits).
That expansion gives integral coefficients, $`W_0\equiv1\pmod p`$,
and $`W_s`$ divisible by $`p^3(k-l)^3`$ for $`s>0`$.

Reduce $`\sum W_s`$ and $`\sum(pl+s)^2W_s`$ in $`l`$ modulo
$`l^3 Q(l-1)-(k-l)^3Q(l)`$, which sums to zero. The leading divisor is
2, so ordinary descending reduction is nonexpanding in Gauss norm
and leaves degrees at most two. The first moment is $`kf_k/2`$ by
symmetry. If $`M_2`$ is the second, symmetry of the third gives
$`g_k=3M_2/2-k^2 f_k/4`$ by absorbing $`(k-l)^3`$ into the binomial cube.
These rules give $`H`$. At $`k=0`$ all differences are divisible by $`l^3`$,
so the two remainders there are $`1,p^2l^2`$ since $`U(l)U(-l)=1`$
by reflection. This proves the assertions.

For $`0\le t<p`$ define $`H_t(k)=A(pk+t-1)\cdots A(pk)H(k)`$, with
$`H_0=H`$. These are integral analytic matrices whose first rows
reduce modulo $`p`$ to $`(f_t,0)`$ since the second row of $`H`$ is
divisible by $`p^2`$. We also have

```math
H(k+1)A(k)=A(pk+p-1)\cdots A(pk)H(k).
\tag{1}
```

Indeed after clearing poles the difference kills $`v(k)`$ at all
nonnegative integers. No nonzero analytic row can do this. Absorb
$`k^2`$ into its second entry and divide out the common order at zero.
At $`k=mp^r`$ for $`m=1,2`$, the columns $`(f_k,f_{k-1})`$ reduce modulo
$`p`$ to $`(f_m,f_{m-1})`$ by Lucas and $`f_{p-1}\equiv1`$. Their determinant
is $`-6`$, a unit. Applying the row at these two arguments and taking
$`r\to\infty`$ forces its value at zero to be zero, a contradiction.
Consequently, by determinants and $`\det A=-8`$,

```math
\det H(k)=p^2((-8)^{p-1})^k .
\tag{2}
```

The quotient is one-periodic, hence constant by continuity and density.
Powers with base in $`1+p\mathbb Z_p`$ always use the analytic branch.

## 3. Two exterior solutions

For each $`\alpha`$ define the reciprocal factorial series

```math
K_\alpha(z)=\sum_{j\ge0}\frac{u(j)}{9^j}
\frac{j!}{(z+1)\cdots(z+j+1)}.
```

It converges wherever $`|z-s|_p>1/p`$ for every digit $`s`$, uniformly
on closed subdomains bounded away from those discs. At most
$`\lceil(j+1)/p\rceil`$ denominator factors can have norm below one
and $`v_p(j!)=j/(p-1)+O(\log(j+2))`$. At infinity its leading term
is $`1/z`$. It satisfies

```math
\alpha(z+1)^2K_\alpha(z+1)-a(z)K_\alpha(z)
-(8/\alpha)z^2K_\alpha(z-1)=0 .
\tag{3}
```

To check this let $`\rho(x)=\sum_{j\ge0}u(j)((1-x)/9)^j`$.
The recurrence in Section 1, expanded at $`x=1`$, says exactly

```math
[x(\alpha x^2-7x-8/\alpha)\rho']'+(\alpha x-2)\rho=0 .
```

Apply the formal integral against $`x^z`$, meaning on polynomials the
rational function sending $`(1-x)^j`$ to the factorial fraction above.
For polynomial truncations integrate twice by parts first at integers
$`z\ge2`$, then use rational identity. Boundary terms vanish as the
leading polynomial vanishes at both endpoints. The adjoint acting on
$`x^z`$ gives the three terms of (3). The truncated differential equation
has only terms of degrees at least the truncation index minus one in
$`1-x`$, with bounded integral coefficients and bounded number of terms.
Their integrals tend to zero by the same factorial estimate.

Set $`w_\alpha(z)=(K_\alpha(z),z^2 K_\alpha(z-1)/\alpha)^t`$.
Then $`A(z)w_\alpha(z)=\alpha w_\alpha(z+1)`$.
The determinant of the two columns $`w_8,w_{-1}`$ is a nonzero constant
on the exterior domain. Indeed it is periodic by (3), hence constant
on $`|z|_p>1`$ by its Laurent expansion, with value $`-1-1/8`$ at infinity.
On each digit annulus periodicity by $`p`$ makes the derivative zero
by taking difference quotients with shifts $`p^n`$, so all nonconstant
Laurent coefficients vanish. To identify the constants, truncate both
series. The rational determinants are bounded at infinity with the same
constant there. Their partial fractions consist of this constant and
the negative Laurent parts at the digits. The latter tend to zero in
Laurent norm on a fixed radius between $`1/p`$ and 1 around each digit,
hence also at every other digit annulus. This proves the assertion.

## 4. Two constants with a fixed product

On $`1<|k|_p<R<p`$ write $`H(k)w_\alpha(k)`$ in the basis
$`w_\beta(pk)`$ for $`\beta=8,-1`$. By (1) its coefficient $`b_\beta`$
satisfies $`b_\beta(k+1)=(\beta^p/\alpha)b_\beta(k)`$.
For $`\beta\ne\alpha`$ the multiplier differs from 1 by a unit.
On each radius $`r>1`$, translation by one minus the identity has
operator norm at most $`1/r`$ by expanding Laurent monomials. Hence
this coefficient vanishes. In the other case divide by
$`(\alpha^{p-1})^k`$ and use periodicity as above. Thus

```math
H_t(k)w_\alpha(k)=\lambda_\alpha
(\alpha^{p-1})^k\alpha^t w_\alpha(pk+t),
\qquad \lambda_8\lambda_{-1}=p^2,
\tag{4}
```

the product following by (2) and the constant determinant.
We will determine both constants without assuming the predicted sign.

## 5. Outer reduction

Write $`Y(y)`$ for the column of sums against $`T(y,k)f_k`$ of $`1,k/y`$.
Its coordinates are integral, with $`Y_0=u(y)`$ and
$`Y_0-Y_1=d\,u(y-1)`$. Split the fine index as $`pk+t`$. The outer
weight ratio $`B_t=T(py,pk+t)/T(y,k)`$ extends as

```math
B_t=(d^{p-1})^y(\alpha^{p-1})^{-k}
\frac{U(y)}{U(k)U(y-k)}(-1/\alpha)^t
\prod_{i=0}^{t-1}\frac{p(y-k)-i}{pk+i+1}.
```

For $`i=0,1`$ take the first row of
$`\sum_t(k+t/p)^i B_t H_t(k)`$ and denote it by $`(b_i,c_i)`$.
These rows are integral since $`p(y-k)`$ occurs for $`t>0`$.
Inside the sum replace the row by a scalar multiplying $`f_k`$,

```math
P_i=b_i+(k-y)(k+1)c_i(y,k+1)/\alpha .
```

This follows by shifting the $`g_k`$ term. Modulo $`p`$, $`P_0\equiv1`$
and $`P_1\equiv k+c(k-y)`$ for a constant $`c`$ by Section 2.
Also the linear part of $`P_1`$ is exactly $`k`$ plus a multiple of
$`k-y`$ because $`H(0)_{11}=1`$ in one-based indexing.

The following operator has zero sum against $`T(y,k)f_k`$ by shifting
the Franel recurrence and then eliminating $`g_k`$ as above.

```math
\mathcal D Q=k^3Q(k-1)-\frac{(k-y)a(k)}\alpha Q(k)
-\frac8{\alpha^2}(k-y)(k+1-y)(k+1)Q(k+1).
```

Its leading term on $`k^j`$ is
$`(1+8/\alpha^2)(y-1-j)k^{j+2}`$ with unit prefactor.
Use [descending reduction](../zagier-b/README.md#2-reduction):
split each current coefficient at $`y=j+1`$ and divide the difference
by the leading multiplier. This yields

```math
P_i=A_i(y)+D_i(y)k+\mathcal D Q_i+\sum_{j\ge0}e_{ij}k^{j+2}.
```

It is nonexpanding at radius one and at $`R>1`$ because the operator
has norm at most $`R^3`$, division costs $`1/R`$, and degree drops by two.
In particular the reduction extends by continuity and $`e_{ij}\to0`$.

## 6. Cancellation at all exceptional parameters

For ordinary integers $`y\ge0`$ put
$`L_y(k)=1/\prod_{j=0}^y(k-j)`$ and define
$`\Lambda_y(P)=[k^{-1}]L_y(k)K_\alpha(k)P(k)`$ on the outer annulus.
This functional kills $`\mathcal D Q`$ by (3), the ratio
$`L_y(k+1)/L_y(k)=(k-y)/(k+1)`$ and translation invariance of the
Laurent residue. The elimination of $`c_i`$ in Section 5 likewise works
inside this residue, with $`w_\alpha`$ in place of $`v`$, since its second
entry is $`k^2 K_\alpha(k-1)/\alpha`$.

Separating the multiples of $`p`$ in $`L_{py}`$ gives

```math
L_y(k)B_t(k)(\alpha^{p-1})^k\alpha^t
=J_y L_{py}(pk+t),\qquad
J_y=p^{y+1}(d^{p-1})^y\prod_{1\le a\le py,\ p\nmid a}(-a).
```

Indeed $`U(y)/(U(k)U(y-k))=\prod_{1\le a\le py,\ p\nmid a}(1-pk/a)^{-1}`$
by the unit block recurrence, including its backward extension.
The other digits follow by consecutive ratios. Hence (4) gives

```math
\Lambda_y(P_i)=
\frac{J_y\lambda_\alpha}{p^{i+1}}
[z^{-1}]_\infty z^i L_{py}(z)K_\alpha(z).
```

To see this truncate the factorial series. All rational poles lie in
the digit discs, so the sum of the local residues is the coefficient
at infinity by partial fractions. The factor $`1/p`$ comes from
$`z=pk+t`$ and $`p^{-i}`$ from the normalized moment. Pass to the limit
by Section 3.

For $`y\ge1`$ this coefficient is zero for both rows. At $`y=j+1`$ the
functional kills degrees below $`j+2`$ and maps that monomial to one.
All higher multipliers are integral by the expansion at infinity.
Thus all $`e_{ij}`$ vanish, since otherwise the last of maximum absolute
value would be a sum of strictly smaller terms. At $`y=0,i=1`$ the
coefficient at infinity is one and $`J_0=p`$. Consequently
$`D_1(0)=\Lambda_0(P_1)=\lambda_\alpha/p`$.

## 7. Determining the signs

By Section 5, $`A_1(0)=0`$ and $`A_1'(0)+D_1(0)=1`$ since the linear
part of every difference is a multiple of $`k-y`$. Therefore the
analytic matrix taking $`Y(y)`$ to $`Y(py)`$ has rows
$`(A_0,yD_0),(A_1/y,D_1)`$. In coordinates $`(u(y),u(y-1))`$ its
conjugate $`M_\alpha(y)`$ satisfies

```math
M_\alpha(0)=\mathop{\mathrm{diag}}(1,\lambda_\alpha/p),\qquad
M_\alpha(y)\equiv M_\alpha(0)\pmod p.
```

The congruence follows from the linear remainders modulo $`p`$ in
Section 5. Both diagonal entries are units by (4).

For $`C`$ we now prove $`C(p^{r+1}-1)-\chi C(p^r-1)\to0`$, and
$`C(p^r-1)\equiv\chi^r\pmod p`$. Fix precision $`h\ge1`$ and $`r\ge2h`$.
Modulo $`p^h`$, the square of $`\binom{p^r-1}k`$ depends only on
$`b=\lfloor k/p^{r-h+1}\rfloor`$. Indeed in
$`\prod_{i=1}^k(1-p^r/i)^2`$ only multiples of $`p^{r-h+1}`$
contribute, giving $`\binom{p^{h-1}-1}b^2`$.
Thus the only dependence on $`r`$ is in sums of central binomials
over blocks of length $`p^{r-h+1}`$.

Let $`P=x+2+x^{-1}`$. The sum up to but excluding $`b p^s`$ is the
constant term at zero of

```math
(P^{b p^s}-1)\frac{x}{1+x+x^2}.
```

For $`s\ge h-1`$ we can replace $`P^{b p^s}`$ modulo $`p^h`$ by
$`P(x^{p^{s-h+1}})^{b p^{h-1}}`$ by Frobenius modulo $`p`$ followed by
$`h-1`$ powers of $`p`$. The coefficient of positive degree $`j`$ in
$`x/(1+x+x^2)`$ is the character modulo three evaluated at $`j`$.
Increasing $`s`$ by one therefore multiplies each such constant term
by $`\chi`$ modulo $`p^h`$. Take differences of endpoints and use the
fixed block weights to obtain the limit. At $`h=1`$ the one block
starts from the sum of length one, giving the asserted unit for all $`r`$.

Taking $`y=p^r`$ in the matrix recurrence and using integrality now
forces $`\lambda_{-1}/p=\chi`$. By (4), $`\lambda_8/p=\chi`$ as well.

Put $`J=\mathop{\mathrm{diag}}(1,\chi)`$ and shrink $`R>1`$ until
$`\|M_\alpha-J\|_R<1`$. Then $`M_\alpha`$ and its inverse have norm
at most one. For $`X_r=(u(mp^r),u(mp^r-1))^t`$,
$`J^{-r}X_r`$ converges to an integral vector $`v_*`$ since the
successive differences have norm at most $`p^{-r}`$. The products

```math
L(z)=\lim_{b\to\infty}M_\alpha(mz)^{-1}\cdots
M_\alpha(mp^{b-1}z)^{-1}J^b
```

converge in Gauss norm by the same bound, with $`L(0)=I`$. Replacing
$`v_*`$ by $`J^{-(r+b)}X_{r+b}`$ in the finite product at $`z=p^r`$
gives $`X_r=L(p^r)J^r v_*`$ in the limit. Splitting the vector into
its two coordinates proves the claim.

## 8. A single series fails at five

Suppose a single power series at zero gave $`F(5^r)`$ even just for
all sufficiently large $`r`$. By uniqueness along the even and odd
subsequences it would equal the first coordinate of both
$`\Phi_1+\Psi_1`$ and $`\Phi_1-\Psi_1`$. Thus the unsigned interpolation
would hold at every level with all positive-degree coefficients
divisible by 5, by the norm bound.

For forward shift $`E`$, apply $`(E-1)(E-5)(E-25)`$ at level 3.
It kills degrees below three. Degree $`a\ge3`$ contributes valuation
at least $`3a+1+0+1+2\ge13`$. Yet $`F(5^r)`$ for $`r=3,4,5,6`$
reduces modulo $`5^{13}`$ to

```math
29\,715\,631,\quad426\,200\,006,\quad279\,715\,631,\quad279\,715\,631 .
```

The operator gives $`244\,140\,625=5^{12}`$ modulo $`5^{13}`$, a contradiction.
This finite calculation depends on the analytic result above.

## Replay

From the repository root with Python 3.10+ and no external packages, run

```sh
python3 -B research/sporadic-apery-towers/zagier-f/verify.py
```

The [checker](verify.py) compares 202 transforms and 101 central-binomial
sums with the recurrences. It checks 280 differences at primes
5, 7, 11, 13 and 17 for $`m=1,2`$. For coordinate $`i=0,1`$ it applies

```math
(E-\chi^i)\prod_{a=1}^{h-1}(E^2-p^{2a}).
```

The constant contribution and degrees below $`h`$ vanish, so the result
at level $`r`$ must be divisible by $`p^{hr+h(h-1)+1}`$. Finally the
checker recomputes the four residues of Section 8 from both the
$`F`$ recurrence and the binomial transform using the Franel recurrence.
These tests do not certify the analytic argument.
 
---

## [research/subset-count-growth/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/subset-count-growth/README.md)
 # Superpolynomial growth of the recursive subset counts A400093

**Research draft for review.** For OEIS A400093 the proof gives a_n > n from eight, an adjacent ratio at most 21/20 from 78, and liminf log(a_n)/(log n)^2 at least (log 2)/16.

Buyun Shentu's [OEIS A400093](https://oeis.org/A400093) sets $`a_i=i`$ for
$`i=1,2,3`$. For $`n\ge4`$, $`a_n`$ counts subsets of $`\{1,\ldots,n-1\}`$ whose
weights $`a_i`$ sum to $`n`$. Equal weights at different indices count separately.

**Theorem.** The following bounds hold.

- $`a_n>n`$ for every $`n\ge8`$.
- $`a_{n+1}\le(21/20)a_n`$ for every $`n\ge78`$.
- With natural logarithms, $`\liminf_{n\to\infty}\log(a_n)/(\log n)^2\ge(\log 2)/16`$.
  In particular $`a_n/n^d\to\infty`$ for every fixed $`d>0`$.

This proves the superpolynomial growth conjecture and the all-index linear
bound asked about in the [entry](https://oeis.org/A400093/internal).
We use Shentu's conditional four-term argument for the linear bound.
The new step is a coefficient inequality that establishes the required
ratio bound by simultaneous induction. A sparse subsequence then supplies
the growth result. The separate strict monotonicity conjecture remains open
here.

## 1. A coefficient inequality

Write $`S_j=\sum_{i=1}^j a_i`$ and
$`p_j(r)=[x^r]\prod_{i=1}^j(1+x^{a_i})`$, extending coefficients by zero
outside $`[0,S_j]`$. Thus $`a_n=p_{n-1}(n)`$ for $`n\ge4`$. Define

```math
D_j(r)=21p_j(r)-20p_j(r+1),\qquad
h_j(r)=\min(r,S_j-1-r).
```

We will maintain, starting at $`j=141`$,

```math
D_j(r)\ge 230\max(0,h_j(r)-j)\quad(r\ge100),\qquad
D_j(r)\ge-230\quad(r<100). \tag{1}
```

The [integer verifier](verify_seed.py) computes the entire initial polynomial
by repeatedly adding a shifted copy. It gives $`S_{141}=569927`$, minimum
$`D_{141}(r)=-229`$ for $`r<100`$, and minimum excess over the first bound
of 5 for $`100\le r<S_{141}`$. At and beyond the degree the first bound
is immediate. It also checks that $`a_{78}=1972`$, $`a_{141}=19941`$, and
$`p_{141}(i)>20000`$ for $`142\le i\le20000`$. Induction over these indices
therefore gives $`a_i=p_{141}(i)`$ throughout that range, since no new
weight can contribute there. The verifier checks the first two theorem
bounds through index 20000.

**Propagation lemma.** Suppose (1) holds at $`j-1`$ with $`j\ge142`$.
It holds at $`j`$ if $`w=a_j>j`$ and $`S=S_{j-1}\ge5w`$.

Indeed $`D_j(r)=D_{j-1}(r)+D_{j-1}(r-w)`$. For $`r<100`$ the second term
vanishes. For $`r\ge100`$ put $`L=(S-1)/2`$.

- If $`r\le L`$, then $`h_{j-1}(r)=h_j(r)=r`$. The first term alone
  suffices unless the second is negative. In that case $`r-w\ge-1`$,
  so $`r\ge w-1\ge j`$. The first term then has at least 230 to spare,
  covering the worst possible loss.
- If $`r\ge L+w`$, then $`r-w\ge100`$ and $`h_{j-1}(r-w)=h_j(r)`$.
  The second term suffices and the first is nonnegative.
- If $`L<r<L+w`$, both arguments are at least 100 because $`S\ge5w`$
  and $`w\ge143`$. The old distances add to $`(S-1-r)+(r-w)=S-1-w`$.
  Dividing the sum of the two lower bounds by 230 gives at least
  $`S-1-w-2(j-1)`$. This is at least $`(S+w-1)/2-j`$ since
  $`S-3w-2j+3\ge0`$. Both terms are nonnegative and
  $`h_j(r)\le(S+w-1)/2`$, as required.

## 2. Closing the induction

Put $`C=21/20`$. Whenever the ratio bound is known through $`a_j`$ with
$`j\ge142`$, the eight preceding weights give

```math
S_{j-1}\ge8C^{-8}a_j>5a_j.
```

Thus the verified first two bounds propagate (1) through $`j=20000`$.

Now let $`n>20000`$ and assume both bounds and (1) through $`n-1`$.
Since $`a_{n-1}>n-1`$, we have $`p_{n-1}(n-1)=p_{n-2}(n-1)=a_{n-1}`$.
Applying (1) at $`j=r=n-1`$ gives $`20a_n\le21a_{n-1}`$.

For the linear bound, take the last $`i`$ from 78 through $`n-2`$ with
$`a_i\le n/2`$. It exists since $`a_{78}=1972`$. We have $`i+4<n-1`$,
since otherwise the known ratio bound would give
$`a_{n-1}\le C^4 n/2<3n/4`$, contradicting $`a_{n-1}\ge n`$.
Thus each of $`a_{i+1},\ldots,a_{i+4}`$ lies strictly between $`n/2`$ and
$`3n/4`$. For each corresponding index $`t`$, put $`m=n-a_t`$. The
$`a_m>m>n/4`$ subsets counted at $`m`$ omit $`t`$ because $`a_t>m`$.
Adjoining $`t`$ produces subsets counted at $`n`$. The four families are
disjoint because no such subset can contain two weights above $`n/2`$.
Hence $`a_n>n`$. The propagation lemma now gives (1) at $`n`$, completing
the simultaneous induction.

## 3. Reserving a sparse set of indices

First, for $`t>0`$ and $`i\ge8`$, the linear bound gives

```math
a_i\le e^{ti}\prod_{k\lt i}(1+e^{-t a_k})
\le 2^7\exp\left(ti+\sum_{k\ge1}e^{-tk}\right)
\le 2^7\exp(ti+1/t).
```

Taking $`t=i^{-1/2}`$ yields $`a_i\le128e^{2\sqrt i}`$.

We next reserve $`O(\log n)`$ indices below $`n`$ whose subset sums cover
every integer from zero through $`n`$. Start with indices 1 through 141.
Their sums fill $`[0,S_{141}]`$ in integers, since each successive weight
is at most one plus the preceding total, as checked by the verifier.
Take $`v=a_{141}`$. Scan indices 142 through $`n-1`$, reserving an index
whenever its weight exceeds $`5v/4`$, and resetting $`v`$ to this new weight.
Stop as soon as the reserved sum reaches $`n`$.

Before each selection the preceding sequence term is at most $`5v/4`$,
so the selected weight $`w`$ satisfies

```math
5v/4\lt w\le 21v/16<2v.
```

The reserved sum is initially at least $`2v`$. If it is at least $`2v`$
before a selection, it is at least $`2w`$ afterwards. Also $`w`$ is at
most the previous sum, so adding it preserves interval coverage by overlap.
If the scan ended without reaching $`n`$, then $`a_{n-1}\le5v/4`$ and
$`a_{n-1}\ge n`$, forcing the reserved sum to be at least $`2v\ge8n/5`$,
a contradiction. The geometric increase of $`v`$ before stopping bounds
the number of selections by $`O(\log n)`$.

Finally take $`J=\lfloor(\log n)^2/16\rfloor`$. For sufficiently large $`n`$
the first $`J`$ weights total at most $`128J\sqrt n<n`$. Choose any subset
of their unreserved indices. Its sum can be completed to exactly $`n`$
using only reserved indices. Distinct initial choices remain distinct
after completion, so

```math
a_n\ge2^{J-O(\log n)}.
```

Taking logarithms proves the stated liminf and the conjecture.

## Reproduction

Run Python 3 from the repository root. No external packages are needed.

~~~sh
python3 -B research/subset-count-growth/verify_seed.py
~~~

The computation is confined to the base cases in sections 1 and 3.
The induction and asymptotic argument are written proofs, open for review.

## Contribution and review

Adapted from [MathProofs](https://github.com/farilyaz/MathProofs/tree/07600ed6035d86ac04d043bdd81d83029eed8ea0/conjectures/subset-count-growth) by Farzeen Ilyas Zargar (@farilyaz) with AI assistance. See the [MIT license](LICENSE). The MathProofs proof was posted on December 15. A later Lean development proves superpolynomial growth and a sharper adjacent ratio. The explicit log-squared lower bound and the original argument are the focus here. [Later growth proof](https://github.com/the-omega-institute/trureturing/pull/46581) · [Sharp ratio](https://github.com/the-omega-institute/trureturing/pull/46587).

Please check the coefficient inequality used in the ratio induction and the count on the sparse subsequence. The finite seed supports the written induction.
 
---

## [research/triangular-word/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/triangular-word/README.md)
 # A smooth oscillation law for Shentu's triangular binary word

**Research draft for review.** Shentu’s word has no limiting density of ones. The proposed law gives a positive smooth periodic profile for each finite pattern, and proves that the profile for ones has least period one in log₂(log N).

[Buyun Shentu's A401154](https://oeis.org/A401154) starts with 0. At step
$`k=1,2,\ldots`$ append the first $`k`$ bits, changing the last bit of the
copy. Thus the first blocks are

~~~text
0 | 1 | 00 | 011 | 0101 | 01001 | 010000 | 0100010 | 01000111
~~~

The [OEIS comments](https://oeis.org/A401154/internal) prove that the density of
ones does not converge and suggest that its oscillation repeats when the
logarithm of the prefix length doubles. We prove a precise version of that
suggestion, including the fundamental period and an expansion to arbitrary order.

## Result

For a nonempty finite binary word $`w`$, let $`C_w(N)`$ count its occurrences
wholly inside the first $`N`$ bits, including overlaps. Use natural logarithms
except where a base is indicated. There is a strictly positive, smooth,
one-periodic function $`P_w`$ such that

```math
\frac{C_w(N)}{N}=P_w(\log_2\log N)+O_w(1/\log N).
```

For $`w=1`$ the least positive period is **exactly one**. In particular,
the proportion at $`N`$ and at $`N^2`$ differs by $`O(1/\log N)`$, and for
every real $`u`$ the limiting proportion along
$`N_j=\lfloor\exp(2^{j+u})\rfloor`$ is $`P_1(u)`$.
We obtain $`\min P_1\le0.3963`$ and $`\max P_1\ge0.4059`$ using the two
finite windows from OEIS.

More precisely, write $`G(x)=P_w(\log_2 x)`$ for $`x>0`$. For every fixed
integer $`m\ge0`$ there are universal constants $`b_k`$ such that

```math
\frac{C_w(N)}N=\sum_{k=0}^m b_k G^{(k)}(\log N)
  +O_{w,m}((\log N)^{-m-1}),\qquad b_0=1,\quad b_1=1-\log 2.
```

The derivative is with respect to $`x`$. The argument for the expansion is
analytic. The period and numerical extrema bounds use the finite
checks in [verify_windows.py](verify_windows.py).

## 1. The averaging equation

Suppress the subscript $`w`$ and put $`l=|w|`$. Set $`C(0)=0`$ and interpolate
$`C`$ linearly between integers. It is nondecreasing and 1-Lipschitz. Write
$`T(k)=k(k+1)/2`$ and $`N=1+T(k)+r`$ with $`0\le r\le k`$.
Each full block of length $`i`$ contributes $`C(i)`$ up to an error of one
from its final bit. Each join contributes at most $`l-1`$ further occurrences.
The partial block contributes at most $`k`$. Hence

```math
C(N)=\sum_{i=1}^k C(i)+O_l(k+1)
=\int_0^{\sqrt{2N}} C(t)\,dt+O_l(\sqrt N).
```

The latter estimate follows from the Lipschitz bound and
$`\sqrt{2N}=k+O(1)`$, and extends to real $`N\ge1`$ by interpolation.

Let $`f(x)=e^{-x}C(e^x)`$ for all real $`x`$. For $`x<0`$ this is the constant
$`C(1)`$. Write $`Y=(\log 2)/2-E`$, where $`E`$ is exponential of rate two.
Changing variables $`t=\sqrt{2N}e^{-v}`$ in the integral gives

```math
f(x)=(Tf)(x)+r(x),\qquad
(Tg)(x)=\mathbb E\,g(x/2+Y),\qquad |r(x)|\le K_l e^{-x/2}.
```

Here $`r`$ denotes the error function, bounded on the whole line and zero
for $`x\le-\log2`$. The displayed exponential bound also holds on the
negative half-line by increasing $`K_l`$.

## 2. Smoothing and exact scaling

For independent copies $`Y_i`$ let
$`Z_j=\sum_{i=0}^{j-1}2^{-i}Y_i`$, $`Z_0=0`$, and $`Z=\lim Z_j`$.
The series converges absolutely almost surely by summability of the
expected absolute values. All sums are bounded above by $`\log2`$ and
have uniformly bounded negative exponential moments of any order
$`0<s<2`$, since $`\prod_{i\ge0}(1-s2^{-i}/2)^{-1}`$ converges.
Write $`B_j g(x)=\mathbb E g(x+Z_j)`$ and $`Bg(x)=\mathbb E g(x+Z)`$.

For each $`k\ge0`$, uniformly for $`j\ge k+1`$,

```math
|(B_j r)^{(k)}(x)|+|(B r)^{(k)}(x)|\le K_{l,k} e^{-x/2}.
\tag{1}
```

Indeed the averaging operator for one summand $`2^{-i}Y_i`$ has the form
$`A_i g(x)=\int_0^\infty \lambda e^{-\lambda v}g(x+c-v)\,dv`$
where $`\lambda=2^{i+1}`$ and $`c=2^{-i}(\log2)/2`$. For continuous bounded
$`g`$, differentiation gives $`(A_i g)'=\lambda(g(x+c)-A_i g(x))`$.
All these operators and translations commute. Use one derivative on each
of the first $`k`$ factors. The resulting finite sum has the claimed bound by
the exponential moment estimate for the remaining averages. The same
argument gives uniform constant bounds using boundedness of $`r`$.

Set $`h=Bf`$ and $`H=Br`$. Since $`Y+Z'/2`$ has law $`Z`$ for an independent
copy $`Z'`$, the equation for $`f`$ becomes $`h(x)=h(x/2)+H(x)`$.
Here $`h`$ is smooth by the same argument as (1). For $`x>0`$ define

```math
G(x)=h(x)+\sum_{i\ge1} H(2^i x).
```

By (1) this converges smoothly on every compact subinterval of $`(0,\infty)`$.
The equation for $`h`$ gives $`G(2x)=G(x)`$, and $`P_w(u)=G(2^u)`$ is smooth
and one-periodic. For every fixed $`k`$, $`h^{(k)}(x)-G^{(k)}(x)=O_{l,k}(e^{-x})`$
as $`x\to\infty`$, and scaling gives $`G^{(k)}(x)=O_{l,k}(x^{-k})`$.

## 3. Removing the smoothing

Iterating the original equation gives

```math
f(x)=\mathbb E f(Z)+\sum_{j\ge0}(B_jr)(2^{-j}x).
```

Indeed $`T^j g(x)=(B_jg)(2^{-j}x)`$ by independence and reversal of the
summands, and $`T^j f(x)\to\mathbb E f(Z)`$ by bounded convergence.
For $`J=m+2`$ put $`g=T^J f`$. Then $`f-g`$ is the sum of the first $`J`$
error terms and is bounded by a constant times $`e^{-x/2^J}`$ everywhere.
The expansion for $`g`$ consists of the constant and the terms with $`j\ge J`$.
For $`1\le k\le m+1`$ its derivatives converge locally uniformly by (1), with

```math
|g^{(k)}(x)|\le K\sum_{j\ge J}2^{-jk}\exp(-2^{-j}x/2)=O(x^{-k})
\quad(x\ge1).
```

To see the last bound, split at $`2^j=x`$. The larger scales give a geometric
tail. On smaller scales, after multiplying by $`x^k`$, the quantities
$`(x/2^j)^k e^{-x/(2^{j+1})}`$ sum to a uniform constant by exponential decay.
All these derivatives are also globally bounded by the constant version of (1).
The same differentiation argument applied to $`B(f-g)`$ shows that its first
$`m`$ derivatives, including order zero, are exponentially small at positive infinity.

Let $`\mu_i=\mathbb E Z^i/i!`$ and define $`b_k`$ by the formal reciprocal
$`\sum_{k\ge0}b_k t^k=(\sum_{i\ge0}\mu_i t^i)^{-1}`$.
For $`0\le k\le m`$, Taylor expansion of $`g^{(k)}(x+Z)`$ gives

```math
h^{(k)}(x)=\sum_{i=0}^{m-k}\mu_i g^{(k+i)}(x)+O(x^{-m-1}).
```

On $`|Z|\le x/2`$ the remainder is bounded by a constant times
$`|Z|^{m-k+1}x^{-m-1}`$. The complementary event contributes exponentially
little by the moment bounds and bounded derivatives. Multiply by $`b_k`$ and
sum over $`k`$. The reciprocal identity leaves $`g(x)+O(x^{-m-1})`$.
Replacing $`g`$ by $`f`$ and $`h`$ by $`G`$ costs exponentially small errors.
This proves the expansion, with $`b_1=-\mathbb E Z=1-\log2`$.

## 4. The last new word and positive lower density

OEIS gives the first ending index $`e_l`$ of a run of $`l`$ ones (starting
at index zero), and observes for $`l\le5`$ that this is the last new word
of length $`l`$. This holds for **every** length. Indeed $`e_1=1`$ and
$`e_{l+1}=T(e_l+2)`$ by the OEIS argument. A new longer run cannot cross
a join since blocks after the first start with zero. It must end on a
flipped bit, and the bit immediately following the first run of $`l`$
ones in the original sequence must be zero (otherwise that first run
would continue past the end of its block).

Inductively each word of length $`l`$ first ends at some $`j\le e_l`$.
One extension occurs at $`j+1`$ and the other at $`T(j+2)`$ by the flipped
copy. Both are at most $`e_{l+1}`$, proving the induction from length one.
Only one word can end at the final index.

Now $`C(N)\to\infty`$ since arbitrarily many distinct continuations of
$`w`$ occur. Choose $`M\ge1`$ so $`C(M)\ge4`$, and choose $`0<\delta\le1/4`$
small enough that $`C(i)\ge\delta i+3`$ for all integers from $`M`$ through
$`1+T(M^2+10)`$. For larger $`N=1+T(k)+r`$, induction using only occurrences
inside complete blocks gives

```math
C(N)\ge\sum_{i=M}^k(C(i)-1)
\ge\delta(T(k)-T(M-1))+2(k-M+1)\ge\delta N+3.
```

Indeed $`k\ge M^2+10`$ gives $`2(k-M+1)\ge k`$ and
$`\delta(1+k+T(M-1))+3\le k`$. Taking limits along the subsequences
in the statement gives $`P_w(u)\ge\delta`$ for all $`u`$.

## 5. Certifying the least period for ones

Set $`w=1`$. We may take $`K_1=12`$ in Section 1. For real $`N\ge1`$ split
$`\lfloor N\rfloor`$ as before. The sum differs from $`C(N)`$ by at most
$`2k+1`$ including interpolation, and from the integral up to $`k`$ by
at most $`k`$. The remaining integral is at most $`3\sqrt{2N}`$ since
$`k\le\sqrt{2N}\le k+3`$. For negative $`x`$ use $`|r(x)|\le1`$.

We have $`\mathbb E e^{-Z/2}\le2`$ since
$`\prod_{i\ge0}(1-2^{-i}/4)\ge1-\sum_{i\ge0}2^{-i}/4=1/2`$.
Thus for $`x\ge30`$,

```math
|G(x)-h(x)|\le24\sum_{i\ge1}e^{-2^{i-1}x}\le25e^{-x}.
```

Also $`\Pr(Z<\log2-t)\le4e^{-2t}`$ for $`t>0`$. Indeed write
$`\log2-Z=E_0+V`$ with $`V=\sum_{i\ge1}2^{-i}E_i`$ for independent
rate-two exponentials. Conditioning on $`V`$ gives the bound
$`e^{-2t}\mathbb E e^{2V}`$. The moment is
$`\prod_{i\ge1}(1-2^{-i})^{-1}\le(8/3)/(1-1/4)<4`$ by separating
the first two factors.

Run `python3 research/triangular-word/verify_windows.py` from the repository
root. It reproduces the following OEIS bounds using only integer arithmetic.

| $`L`$ | $`U`$ | Bound for $`L\le N\le U`$ |
| --- | --- | --- |
| $`5\cdot10^{11}`$ | $`2\cdot10^{15}`$ | $`C(N)/N<0.3943`$ |
| $`2\cdot10^{17}`$ | $`8\cdot10^{20}`$ | $`C(N)/N>0.4079`$ |

For reproducibility, put $`S(n)=\sum_{i=1}^n C(i)`$. Counting the flips
gives $`C(1+T(k)+r)=D(k)+C(r)`$ with $`D(k)=S(k)+k-2C(k)`$.
Summing over $`0\le r\le k`$ gives $`(k+1)D(k)+S(k)`$, allowing prefix
sums to be tabulated a second level down. Between checkpoints $`a,b`$
use $`C(a)/b\le C(N)/N\le C(b)/a`$, valid also for the interpolation.

For $`\log(20L)\le x\le\log(U/2)`$ the argument $`e^{x+Z}`$ lies in
$`[L,U]`$ except with probability at most $`4/40^2`$ by taking $`t=\log40`$.
Since $`0\le f\le1`$, the window bounds transfer to $`G(x)`$ with error
less than $`0.0026`$ for $`x\ge30`$. In particular

```math
G(x)<0.3969\quad(30\le x\le34.5),\qquad
G(x)>0.4053\quad(43\le x\le47.4).
```

The script checks these inclusions by bounding $`e`$ between the sum of
$`1/j!`$ through $`j=10`$ and that sum plus $`2/11!`$, then raising to
integer powers to clear fractional exponents.

At $`32`$ and $`32\sqrt2`$ respectively we can use $`\log(25L)`$ as the
lower endpoint and $`t=\log50`$, giving error below $`0.002`$ and the
stronger extrema bounds stated above.

The two values at $`32`$ and $`32\sqrt2`$ exclude period $`1/2`$ for $`P_1`$.
A continuous nonconstant function of period one has least period $`1/q`$
for an integer $`q\ge1`$ since its periods form a closed proper subgroup
of the real line. The two displayed intervals in $`\log_2 x`$ must project
to disjoint arcs modulo $`1/q`$. Neither can cover the circle. Their total
length exceeds $`1/3`$ since $`((34.5/30)(47.4/43))^3>2`$. Thus $`q\ge3`$
is impossible too, proving the claim.

## Contribution and review

Adapted from [MathProofs](https://github.com/farilyaz/MathProofs/tree/07600ed6035d86ac04d043bdd81d83029eed8ea0/conjectures/triangular-word) by Farzeen Ilyas Zargar (@farilyaz) with AI assistance. See the [MIT license](LICENSE). The original OEIS comments establish nonconvergence. The periodic profile and the least-period argument are the claims submitted here.

Please check the accumulated error in the repeated rescaling and the exclusion of shorter periods. The two finite windows supply bounds on the profile, not the full asymptotic argument.
 
---

## [research/ulam-packing/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/32228ac0c148f8bfa671eb7d13369f44e5ad0742/research/ulam-packing/README.md)
 # Ulam's packing problem in three dimensions

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3036,
rank 456 at https://www.proofatlas.ai/open-problems/#problem-ulam-packing-conjecture-for-the-ball.
The global question remains open. Does every convex solid in three
dimensions have supremal packing density at least $\pi/\sqrt{18}$ under
all Euclidean isometries? The inequality permits equality.

## Asymmetric bodies near the ball

The estimate at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/RADIAL.md
applies to every convex body sufficiently close to the ball after an affine
change. The lower bound for density relative to the ball is

```math
1+c\,d(K)-(1/2-\kappa)G(K),
```

for absolute positive constants $c$ and $\kappa<1/2$. Here $d(K)$ is the
relative symmetric difference from a nearest equal-volume ellipsoid, with
an infimum used in the definition. The quantity $G(K)$ is the relative
volume increase on replacing the body by its half difference body.
Section 6 proves the comparison with the ball if the odd part of the
support function satisfies a small curvature bound. The even part may
be nonsmooth. The sign in the remaining cases is open.

## What a counterexample would require

The argument at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/ROUGHNESS.md>
bounds the angular scale of the remaining obstruction. Normalize the
centroid, volume and second moments as in the radial estimate. Write $L$
for the mean absolute radial error from the unit ball and $F$ for its
odd part. Assume $L>0$.

If no double-lattice packing beats the sphere density by a fixed small
multiple of $L$, then $F$ must have integral norm at least $cL$ in the
band of spherical harmonics of degrees between $b/\sqrt L$ and
$A/\sqrt L$, for absolute positive constants $b,c,A$. At every fixed
separation between $\sqrt L$ and $\pi$, a positive fraction of direction
pairs must see differences of order at least $L$ in $F$. This gives the
desired density gain, for example, when a sequence of odd parts can be
approximated in integral norm to error $o(L)$ by polynomials of degree
$o(1/\sqrt L)$. This argument does not exclude the required oscillations.

## Constant width and dependence at six contacts

For bodies of constant width two, measure the volume-radius deficit
$d$ from the unit ball. If a sequence approaches the ball without a
positive first-order density gain in $d$, examine its odd support
function on the angular scale $\sqrt d$ and divide its values by $d$.
The following results concern the resulting random functions in the
six planes tangent at the oblique contacts of hexagonal close packing.

1. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>
   shows that their joint limit is stationary under simultaneous shifts
   coming from infinitesimal rotations. In almost every ergodic component,
   any two fields are independent. A planar estimate on the mean squared
   gradient forces at least two fifths of the components to have dependent
   fields. Every such component requires a relation among nonzero
   translation frequencies.
2. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/INCIDENCE.md>
   proves a rigidity lemma. For triples of directions in the stated
   general position, three measurable tangent vectors, each depending
   only on its own direction, can sum to zero on a set of rotations
   of positive measure only by vanishing almost everywhere on that set.
3. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRIPLE.md>
   applies the lemma to the possible translation frequencies. It gives
   independence of every three fields and raises the necessary proportion
   of dependent components to five eighths. Relations involving four or
   more directions remain possible.
4. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/FOUR.md>
   rules out many patterns of dependence. In a positive fraction of
   components, at least three distinct quadruples must be dependent.
   For every split of the six labels into two triples, one of those
   quadruples must contain an entire side of the split.
5. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/AVERAGES.md>
   proves weak continuity of a trilinear rotation average. It shows
   that the frequencies entering four-term relations come from
   countable lists depending only on the individual directions.
6. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/RIGIDITY.md>
   classifies these relations. A single vector from a fixed countable
   set in three-space must give all four frequencies by orthogonal
   projection followed by multiplication by the coefficients of the
   primitive relation between the four directions. The proof extends
   measurable functional equations on positive-measure sets of
   rotations to countably many analytic solutions on the whole group.
7. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/PHASES.md>
   separates the common frequencies from the remaining randomness.
   Once their phases at all six contacts are fixed, the fields in any
   quadruple are conditionally independent. The last section gives
   a necessary inequality on a compact abelian group. Whether that
   inequality can hold at the required gradient energy remains open.

## A uniform result for rounded bodies

The proof at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/UNIFORM.md
gives an absolute threshold $T$. If $C$ is a nonempty compact
convex set, $B$ is the unit ball and $t>0$ is at least $T$ times the
diameter of $C$, the proposed bound for $C+tB$ is the sphere density.
The construction uses two translated lattices of centers. It reverses
the body through a point on passing from one lattice to the other.
It gives a strict improvement unless the rounded body is an ellipsoid.
The argument makes no smoothness or symmetry assumption on $C$.

The threshold does not treat every body close to a ball. The missing case
includes bodies with fine angular variation and no large ball summand.
The central difficulty is to make the decrease in the mean volume per
copy exceed the loss in volume of the body itself.

## Scope and sources checked on 27 December 2026

* In https://doi.org/10.1016/j.aim.2014.07.015, Theorem 5 and Remark 1
  establish the symmetric local case. See https://arxiv.org/pdf/1212.2551#page=17.
* In https://doi.org/10.2140/gt.2015.19.343, Section 3, Kallus proves
  a directional assertion for Minkowski addition. His interval can depend
  on the perturbing body. Section 4 asks about the unrestricted local
  comparison in three dimensions. See https://arxiv.org/pdf/1305.0289#page=14.
* The explicit radius in https://github.com/LeeMarshall1113/ai-math-results/tree/5f6ca518c9f6c6747fef93ed766ecdb41a6db4a8/results/ulam-explicit-radius
  assumes central symmetry. The estimate in https://doi.org/10.5281/zenodo.25124862
  is a lower bound below the sphere density for centrally symmetric bodies.
* The statement formalization at https://github.com/google-deepmind/formal-conjectures/pull/11203
  and the symmetry split at https://github.com/lefttosolve2/open-math-agents/pull/272060
  leave the asymmetric comparison to be proved.
* The density inequality in Proposition 2.2 of
  https://zenodo.org/records/19863521/files/Ulam_Packing_Revised.pdf#page=2
  fails for the unit ball. Its minimum pair distance is two, giving a
  proposed lower bound of one. This exceeds the optimal sphere density.
  The full text of https://zenodo.org/records/16452746 was restricted.

Searches for Ulam packing, local pessimum, pessimal packing, asymmetric
double lattices, parallel bodies and uniform Minkowski perturbations located
no earlier proof of the uniform statement. Sources included the author's
publication list, arXiv, DataCite, Semantic Scholar and OpenCitations,
the repository's prior-art venues, Omega problem records, Principia,
Mathlib and formalization trackers. OpenAlex rate-limited the forward
queries. Conjectures.io timed out. These are bounded searches.


## Review

On 27 December 2026 a separate OpenAI Codex session checked the rounding draft
with SHA-256 `532864a679b498a032ae556f1373f21c6c7c2e923eda586d3fcbddb337069bc1`.
It verified the contact multiplicities and the use of Kallus's multiplier,
the compactness argument, the layer separation and determinant, the annular
estimate, the affine normalization and the strictness condition. It found no
mathematical blocker. The proof now states explicitly that reflections
are allowed. Subsequent changes to this version are editorial and
mathematical typesetting only. There is no Lean proof or numerical
evaluation of the threshold.

The same reviewer separately checked the radial-contact draft with SHA-256
`4194a363d3e76d81b4de33b299a54d0e45600845686bc99746fcf0cfb4f08cc0`.
The review covered the convex hull bound, harmonic projections, displacements,
orientation average and mixed-volume criterion. It found no mathematical
blocker. Section 6 now explicitly repeats the near-ball hypothesis.

A different OpenAI Codex session checked the frequency argument at SHA-256
`2159f09a4c453f0cc3abcf18b0b72c6c8bacb628958e5c579260ac26a32dd4e6`.
It used the two earlier estimates, checked the negative tail, truncated
convex hull, supporting-plane estimates, propagation through all angles
and both spectral bounds, and reported no gap. This was an internal
mathematical review, without a formal check or assessment of priority.

A separate OpenAI Codex session checked the limit argument at SHA-256
`439e5b5485440c571409026f034dc6abc5200a5e63c67eba2e4561087b857e3a`.
It checked the normalization, stationary energy, generic line argument,
decomposition and tensor projection, taking the previous two packing
constructions and multiplier input as given. Another session checked
the standalone incidence lemma at SHA-256
`ce4b9f5091d41ffb72a583c448aacfb9abd42a18f6a236a0087111d2411a0474`,
including the positive-measure restriction, finite graph and two
differentiations. The first reviewer then checked the use of both
results at SHA-256
`f4a4efcb79db9802ef5da00b95877cd5a400527231e058860dd56bea8de503d4`,
including the conditional laws, enumeration of frequencies and atoms,
and the stronger proportion. These reviews found no mathematical
blocker. The incidence proof now makes truncation outside the retained
set explicit. The reviews cover the written arguments only.

The reviewer of the limit argument also checked the balanced cut
argument at SHA-256
`6d8b0f0e3328e9a9880b558d3c5f150e225f90b82cd7161046c7a28ff7db975d`,
including the simultaneous contact inequalities, the equality case
and the uniform gap by compactness. The reviewer of the frequency
bound checked the trilinear estimate at SHA-256
`ce76aaaeee8756d1e6cc7b9e3bc638879f2c50fabceb1ddd4e65f3561601823b`,
including the angular estimate, scale decomposition and projection of
frequency atoms. The reviewer of the incidence lemma checked the
general extension and classification at SHA-256
`ee12d0d113001486e18c32c8aeaf968fd02a25636e74ff5d0580a5983f2dcc39`,
including stability under small losses, the representation and the
harmonic calculation. Each of these internal mathematical reviews
accepted preceding results where cited and reported no blocker.
Later changes to the drafts are review status and formula formatting.

The reviewer of the limit argument checked the conditional phase
result at SHA-256
`fb90c36bd952c0788339178a4a81bfedde6ed79ad7d36bf264db50f66b45925d`,
assuming the four stated inputs. This check covered the additional
frequency terms, the testing by products of eigenfunctions including
outside phases and the final conditional bound. It found no mathematical
blocker. The subsequent edits to the draft are editorial.
 
---

