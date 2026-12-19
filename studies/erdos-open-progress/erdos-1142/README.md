# Erdős #1142

Open. Are $4,7,15,21,45,75,105$ the only integers $n>2$ such that $n-2^k$ is prime for every $k$ with $1<2^k<n$? Neither finiteness of the solution set nor an example beyond 105 is settled here. The results below are an exact classification up to a 46-digit bound with a sharp divisor cutoff, a binary-weight restriction with no size limit, and an unconditional obstruction showing why no fixed family of primes can finish the problem, and an obstruction for order sieves of the kind tested that is proved here only under the extended Riemann hypothesis (ERH).

The [official statement](https://www.erdosproblems.com/1142) uses $1<2^k<n$, so $k$ starts at 1; the range $n>2$ follows the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1142.lean). Write $P(n)$ for the property. Allowing $n=1,2$ adds vacuous cases, and allowing $k=0$ changes the question, since $105-1=104$.

## Exact classification through $2^{150}+2.69\cdot10^{27}$

Put

$$
U=1427247692705959883748679905783539173905809534=2^{150}+2690393936334044037523062910 .
$$

For $2<n\le U$ the complete list satisfying $P(n)$ is $4,7,15,21,45,75,105$. For **every** $105<n\le U$ some permitted difference $n-2^k$ has a proper prime divisor at most **509**, and 509 cannot be lowered even on $(105,2^{150})$.

The reduction is elementary. If $p>1$ divides $n-2^k$ and $P(n)$ holds then $n-2^k=p$; and for an odd prime $p$ with $h_p=\operatorname{ord}_p(2)$, $P(n)$ and $n>2^{h_p}+p$ force $n\bmod p\notin\langle2\rangle$, so primes with $h_p=p-1$ must divide $n$. The dyadic blocks $2^h+4096<n\le2^{h+1}+4096$, $16\le h\le149$, therefore reduce to consecutive odd multiples $n=b+2Mx$ of the product $M$ of forced primes, and each remaining index $x$ is sieved by the forbidden residues $(2^j-b)(2M)^{-1}\bmod q$ for odd primes $q\le4096$. The [census](census.txt) records for each of the 134 rows the forced product, first multiple, length $N$, survivors after 28 filters and after all primes through 251, and the largest least hitting prime.

| $h$ | $N$ | after 28 filters | after primes $\le251$ | largest least hit |
|---:|---:|---:|---:|---:|
| 120 | 1325785002126806 | 27664 | 4051 | 443 |
| 128 | 339400960544462155 | 317120 | 46377 | 421 |
| 135 | 331628419463291266 | 854816 | 185689 | 499 |
| 147 | 9772302202313964214 | 11681272 | 3372774 | 467 |
| 149 | 262343683283596355 | 12089415 | 4359051 | 509 |
| **all 134 blocks** | **23919323322179211460** | **77565920** | **23224303** | **509** |

The direct computation ends at $2^{150}+4096$; the forced-prime argument of the last row stays valid beyond it, and no further odd multiple of $M$ occurs before $b+2MN=U+1$, which gives the extension to $U$ and asserts nothing about the next multiple.

Two exhaustive programs with no shared code produce the census byte for byte. [oracle_a.cpp](oracle_a.cpp) enumerates eligible classes by an additive CRT split with bit-mask filtering (GMP endpoints, signed 128-bit carries); [oracle_b.c](oracle_b.c) lifts the cofactor $m=n/M$ directly through a $y-z$ decomposition with transposed Boolean tables. Neither reads the expected census, and neither needs a probable-prime test. [certificate.json](certificate.json) holds the rows, endpoints, totals and sharpness witness; [check_a.py](check_a.py) (factorial gcds) and [check_b.py](check_b.py) (direct residues) verify it against the two transcripts [trace_a.txt](trace_a.txt) and [trace_b.txt](trace_b.txt). A transcript check alone does not prove exhaustiveness; rerunning the native searches does.

**Sharpness of 509.** For $w=1045613410963058963507212293575857690341297945$, $2^{149}<w<2^{150}$, one has $w-2^{149}=509\cdot652238830275204367343947561593536585756237$, $\gcd(w-2^k,509!)=1$ for $1\le k<149$, and $\gcd(w-2^{149},508!)=1$. So $(149,509)$ is the only pair with $2\le p\le509$ dividing a permitted difference, even allowing composite $p$; this also shows that dropping the top exponent in a dyadic search could lose a decisive hit.

## Lean

[Powers1142.lean](lean/Powers1142.lean) proves `classification`: for every $n\le2^{77}$, $P(n)$ with $n>2$ holds exactly for the seven listed values. The certificate is twelve rows of bit-mask sieves over 255,379,840 multiplier positions, discharged by `decide +kernel` with no external files. The same module proves, with no upper bound on $n$, the equality exception, oddness above 4, the orbit exclusion, the forced-prime product, and `escape`: every finite prime set misses arbitrarily large odd $n$. [Lower1142.lean](lean/Lower1142.lean) proves the sharpness witness, including primality of 509 and all 149 gcd conditions. Lean covers neither the full range up to $U$ nor the analytic arguments; [lean/README.md](lean/README.md) gives the exact scope.

## Binary weight with no size cutoff

A solution above 105 with at most eight ones in binary must have exactly eight, its bit positions modulo 180 lie in one of [21 patterns up to rotation](digits/rotation.txt), and $2^{90}+1$ divides it. The [proof](digits/PROOF.md) applies to the weight of the positive representative modulo $2^{180}-1$; [rotate.cpp](digits/rotate.cpp) enumerates at period 180 and [lift.py](digits/lift.py) lifts independently from period 60, and both agree on every rotation. The [seven-one argument](https://github.com/1337isnot1337/solved-conjectures/blob/50e6b5bd4b9aacc528f4ae57948d7333b4664e89/research/erdos-1142-105-problem/cyclic-digits.md) in the 1337isnot1337/solved-conjectures notes motivated this extension.

## Why no fixed sieve can finish

For a finite prime set $S$ and $F=\prod_{p\in S,\,p>2}p$, every $n=F(2m+1)$ avoids every divisibility test from $S$ at every permitted exponent, and a CRT condition $n\equiv2\bmod q$ for one fresh prime makes such $n$ definite failures. Among odd integers the proportion avoiding all orbits from $S$ is exactly $\prod_{p\in S,\,p>2}(1-h_p/p)>0$. Bounded order cutoffs are finite sets of this kind, and Hough's minimum-modulus theorem does not supply the missing hit, because the multiples above have no exponent class for any chosen prime.

Let $E(X)=\#\{2<n\le X:P(n)\}$, $A=\prod_p(1-1/(p(p-1)))$ and $\beta=\log2-A$. [ANALYTIC.md](ANALYTIC.md) shows, **assuming ERH for Dedekind zeta functions** (see the ERH note below),

$$
E(X)\le X^{1-A/\log2}\exp\!\left[-\left(\frac{\sqrt\beta}{\log2}+o(1)\right)\frac{\log X}{\sqrt{\log\log X}}\right],
$$

and, under the same ERH assumption, [ORDER.md](ORDER.md) shows that for fixed $0<a<\sqrt{\beta/2}$, even testing every permitted exponent against **all** odd primes with $\operatorname{ord}_p(2)\le K\exp(a\sqrt{\log K})$ leaves $\exp(\beta K-(a+o(1))K/\sqrt{\log K})$ odd $n$ in the middle of $(2^K,2^{K+1})$ with $n-2$ composite, all differences squarefree and pairwise coprime, and only $O_a(\log K)$ prime differences. **Both statements are conditional on ERH for Dedekind zeta functions (and its consequence for primitive Dirichlet characters); they are not unconditional results.** They are paper proofs that take ERH as an input theorem, relying on a recent external formalization ([independent verification by Andrew Sutherland](https://math.mit.edu/~drew/erh/)); that formalization was not rebuilt or checked here, so nothing in this study treats ERH as proved. The finite results, the fixed-prime obstruction and the classical estimate in [Section 7 of ANALYTIC.md](ANALYTIC.md#7-classical-comparison-and-the-remaining-issue) do not use it. The character-sum construction builds on the [1337isnot1337 research notes](https://github.com/1337isnot1337/solved-conjectures/tree/50e6b5bd4b9aacc528f4ae57948d7333b4664e89/research/erdos-1142-105-problem), credited in detail in ANALYTIC.md.

## Where it stops

Vaughan's bound on the problem page, $E(X)\ll X\exp(-c\log X\,\log\log\log X/\log\log X)$, is a density estimate and allows infinitely many exceptions; the estimates above sharpen the exponent but still grow exponentially in $K$. For $2^K<n<2^{K+1}$, the set of odd $n$ with $n-2^K>1$ and no prime $p\le\sqrt{2^{K+1}}$ properly dividing any $n-2^k$ equals the solution set in that block, so the remaining problem is a pointwise sieve at the square-root level, and the growing-order construction (under ERH) shows that very extensive collections of tests below that level leave many false positives. This equality is a reformulation, not a proof of emptiness. Above $U$ the problem is untouched by computation.

The [forum thread](https://www.erdosproblems.com/forum/thread/1142) had five comments and no proof claim when checked on 18 December 2026, and the [teorth registry](https://github.com/teorth/erdosproblems) lists #1142 as open. [Bruns's post](https://www.erdosproblems.com/forum/thread/1142#post-6361) reported the interval $2^{120}<n<2^{128}$ and a [working report](https://www.erdosproblemaday.com/report/1142) covered a short interval from $2^{128}$; every block here was recomputed from scratch. Partial results also appear in the [1337isnot1337 research branch](https://github.com/1337isnot1337/solved-conjectures/issues/1208). The search for prior work cannot rule out unindexed results, and no claim of priority is made.

## Reproduction

```bash
export PYTHONDONTWRITEBYTECODE=1
bash replay.sh                                   # both native searches, byte equality with census.txt
timeout -k 5 200 python3 -I -B verify.py         # checkers, 3 modes, 48 controls each
bash digits/run.sh                               # binary-weight enumeration, 3 Python modes
(cd lean && bash verify.sh && bash verify_lower.sh)
```

[replay.sh](replay.sh) needs GCC with OpenMP and GNU 128-bit integers, plus GMP and its C++ bindings for program A. On x86-64 with GCC 16.2.1 and 8 threads program A took about 66 s and program B about 50 s ([native.log](native.log)); runs at 10 and 7 threads ([native10.log](native10.log), [native7.log](native7.log)) give the same census, SHA-256 `0af7e5b274722f1f72c81bb1b585f274055b43096533dd294b7492d37c3348ce`. [verify.py](verify.py) runs both checkers under `-I -B`, `-I -O -B` and `-I -B -W error`, requires identical exit codes, stdout and stderr, applies 48 distinct certificate mutations (288 rejections in total), and audits the sources for floating-point use, bare `assert` statements and bytecode caches ([verification.log](verification.log), about 20 s). The [digit log](digits/verify.log) records the three-mode parity of the lift.

The Lean modules use Lean and Mathlib v4.33.1 pinned in [lean/lake-manifest.json](lean/lake-manifest.json); run `lake exe cache get` in `lean/` first. Both builds, both axiom audits and both `leanchecker --fresh` replays return exit code 0 ([build.log](lean/build.log), [axioms.log](lean/axioms.log), [checker.log](lean/checker.log), [lower_build.log](lean/lower_build.log), [lower_axioms.log](lean/lower_axioms.log), [lower_checker.log](lean/lower_checker.log)). The 22 audited theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, or subsets of them, with no proof placeholders and no native decision shortcuts.
