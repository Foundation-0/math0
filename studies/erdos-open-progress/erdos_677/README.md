# Erdős #677

Open · 18 December 2026

No counterexample was found. The results below exclude finite ranges with the later start unrestricted, eliminate certain ratios at all heights, and constrain the prime factors and spacing of remaining solutions. None supplies a uniform upper bound on the earlier start.

## Exact question

The statement on [erdosproblems.com/677](https://www.erdosproblems.com/677):

> Let $M(n,k)=[n+1,\ldots,n+k]$ be the least common multiple of $\{n+1,\ldots,n+k\}$.
>
> Is it true that for all $m\geq n+k$\[M(n,k) \neq M(m,k)?\]

The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean) quantifies over natural numbers \(m,n,k\) with \(k>0\) and \(m\ge n+k\). This includes \(n=0\) and adjacent blocks. There is no exception, lower threshold on the positive length, or allowance for finitely many collisions.

The [forum thread](https://www.erdosproblems.com/forum/thread/677) had eight posts and no proof claims or expositions when read. Post 5214 gives unequal-length examples, 5151 links to formalizations and periodicity work, and 5155 points out the limitation of fixed-shift divisibility. Posts 5158, 5159, 5160, 5161 and 5162 discuss signatures and wiki coverage without adding a solution.

Two exact LCM routines checked all the following equalities.

| Common value | Blocks of different lengths |
|---:|---|
| 210 | \(M(4,3)=M(13,2)\) |
| 420 | \(M(0,7)=M(1,6)=M(2,5)=M(3,4)=M(19,2)\) |
| 1,980 | \(M(8,4)=M(43,2)\) |
| 1,861,860 | \(M(153,3)=M(1363,2)\) |

The equalities \(M(4,5)=M(5,5)\) and \(M(3,6)=M(4,6)\) have value 2,520 and overlap. All are rejected as counterexamples. Matching only the primes would also be insufficient, since the maximal exponents must agree.

## Every length

For **every** \(k\ge1,\ n\ge0,\ m\ge n+k\),
\[
  (n\le3\,500\,000\,000\quad\text{or}\quad m\le10^{10})
  \quad\Longrightarrow\quad M(m,k)\nmid M(n,k).
\]

The [derivation](runs/README.md) combines the inclusion of prime powers, a finite ratio list for small lengths, and two explicit estimates on primes. It identifies exactly where the external estimates enter. This rules out even a second run of \(k\) divisors of the earlier LCM in this domain.

* The [direct divisor search](runs/chains.cpp) checked \(0\le n\le32768,\ 1\le k\le128\) with \(m\) unrestricted beyond separation. No qualifying run occurred.
* The [congruence search](crt/README.md) covered **all** \(k\ge8,\ n+k\le m\le10^{10}\). After discarding later blocks containing prime powers, the sieve considered 132,005,545,743 pairs \((m,k)\). No earlier block matched the largest prime power divisor at every later position. See [segment totals](crt/result.txt).
* For \(3\le k\le12,\ 2n+k+1<2^{64}\), the [one-sided ratio search](forms/divides.log) excluded divisibility for unrestricted \(m\) by checking 5,544 fractions. For \(k=1,2\) strict increase suffices at all heights.

## Equality with unrestricted later start

Put \(x=2n+k+1\). The computation covers every center through \(2^{T_k}\).
Equivalently each row excludes \(0\le n\le\lfloor(2^{T_k}-k-1)/2\rfloor\)
for every \(m\ge n+k\).

| Length \(k\) | Exact exponent \(T_k\) | A simpler included bound on \(n\) |
|---|---:|---:|
| 8 | 2,097,200 | \(2^{2\,097\,152}\) |
| 9–10 | 524,336 | \(2^{524\,288}\) |
| 11–12 | 65,584 | \(2^{65\,536}\) |
| 13–16 | 8,240 | \(2^{8\,192}\) |
| 17–22 | 1,072 | \(2^{1\,024}\) |

[Proof and algorithm](forms/README.md) · [independent certificate verification](forms/check.log) · [base search](forms/base.log) · [second base search](local/base.csv)

The product equation with ratio \(u/v\) gives three integers close to an affine line. Put \(\alpha=(u/v)^{1/k}\), \(c=k^2-1\), \(\beta=c(\alpha+\alpha^{-1})/2\) and \(y=2m+k+1\). For \(2^s\le x\le2^t,\ s\ge64\),
\[
 (U,W,V)=(3x^2-c,3xy,3y^2-c),\quad
 |W-\alpha U-\beta|,\ |V-\alpha^2U|\le 6k^6/2^{2s}.
\]
An integer triple \((a,b,d)\) rules out the entire interval if
\[
 \operatorname{dist}(b\beta,\mathbb Z)>
  3\cdot 2^{2t}|a+b\alpha+d\alpha^2|
  +6 k^6 (|b|+|d|)/2^{2s}.
\]
Indeed \(aU+bW+dV\) would be an integer closer than this to \(b\beta\). The computation verifies the inequality by integer root brackets and integer arithmetic.

Two implementations checked \(x<2^{64}\) for the same 20,361 ratios and found zero disjoint product solutions. One enumerated 794,583,325 points after filtering the earlier center's parity. The other enumerated 351,144,924 points in a tighter region. Above that range the independent checker verified 128,471 certificates, including the continuity of all intervals and completeness of every ratio list.

## Unbounded heights for restricted ratios

Let \(C(z)=\prod_{i=1}^k(z+i)/M(z,k)\). For \(8\le k\le150\), any collision must have \(C(m)/C(n)\) outside the rational \(d\)-th powers for every prime divisor \(d\) of \(k\). The [polynomial truncation argument](local/README.md) bounds \(x\) for each power ratio. The remaining [finite calculation](local/runge.csv) treated 6,335 cases counting multiplicities and found zero disjoint product solutions. The largest cutoff had 761 bits. This gives no elimination of the 13 ratios at \(k=8\), all of which already fail to be squares.

## Further structural results and limitations

* The [common divisor argument](uniform/obstruction.md) gives \(g\le\max(2^{12k+1},2^{5k/2}\sqrt{m+k})\) for each cross-block gcd \(g\). At \(n+1>2^{15k}\), each entry must share prime powers above \(k\) with at least two opposite entries. At \(n+1>2^{288k^3}\) and \(k\ge8\), the two blocks must admit a perfect matching by distinct primes greater than \(k\). The proof gives several disjoint matchings above a larger threshold. Dense patterns are still possible under these restrictions.
* The [spacing argument](uniform/spacing.md) applies even to the one-sided ratios. For three solutions of one fixed ratio at \(k\ge8\), with centers \(2k\le x_1<x_2<x_3\), it forces \(x_3/x_1>(x_1/k)^{1/(2l)}/(128k^3)\) where \(l=k/\gcd(k,2)\). It does not exclude a lone very large point.
* A [local construction](local/README.md#why-a-fixed-collection-of-direct-congruences-cannot-settle-the-problem) realizes simultaneous agreement at any fixed finite set of primes to arbitrary prescribed precision, even with prescribed defect residues. Thus direct local tests by themselves cannot finish the global argument.
* [Sylvester–Schur](https://www.renyi.hu/~p_erdos/1971-23.pdf) ensures a prime above \(k\) divides the later product. The later block begins above \(k\), and a prime above \(k\) can occur at most once in each block. Matching forces \(p\mid(m-n)+(i-j)\) at the corresponding positions. Taking the shift divisible by all such primes would force \(i=j\) for those primes, omitting possibilities. The congruence sieve allows distinct positions.

## Relationship to earlier work

Finiteness for each fixed length follows from Thue–Siegel. [Julsgaard's preprint](https://aixiv.online/pdf/2612.03214v1) reports the exclusion for \(k\le6\) and analyzes the length-seven barrier. [Cheung Wang's update](https://isitsolved.com/journal/fb2b8a9473fb) reports \(k=7\) through \(n\le2^{176\,000\,000}\), \(k=8,9,10\) through \(x<2^{65537}\), a range through \(x<2^{43}\) for lengths up to 46, and further restricted results. These are external reports. I did not regenerate their computations or use their claimed exclusions as premises. The large-range equality search starts at eight. No claim of priority is made.

## Verification and remaining gap

* [Direct LCM](controls/direct.py) and [independent prime factorization](controls/factors.py) agree on 199,140 disjoint pairs with \(1\le k\le20,\ m\le150\). They rejected the same 56 negative controls in three interpreter modes, including nine numerical equalities outside the target. See [controls.log](controls/controls.log).
* [36/36 mutations](forms/mutations.log) of valid quadratic-form certificates were rejected, including all 30 coefficient changes and six structural changes. Together the two test suites have 92 distinct negative controls. The tests cover verifier behavior, not the missing infinite range.
* [Lean 4.36.0](lean/Separation.lean) checked the separation inequality and its use given the centered error bounds. The author reports that the axiom report has the standard axioms only; the transcript (`lean/result.log`) is not committed, and `replay.sh` compares Lean output only if that file is added. The analytic estimates, computational coverage, prime estimates and the full conjecture have no Lean proof here.
* All search decisions use integer arithmetic. The independent certificate checker uses no generator source code. The segmented sieve and the unrestricted-height perfect-power computation have internal checks but no second complete implementation in this directory. The independent oracle covers only the checked claims, not a complete solution.

**What is missing.** A collision with a non-power ratio beyond the finite ranges is still unexcluded, already at length seven. The existence of a suitable separating triple for every sufficiently high interval has not been proved. Nothing here supplies a counterexample or a proof for all \(k,n,m\).

## Reproduction

Run `bash replay.sh` for the certificates, base checks, direct runs, controls and Lean lemma. `bash replay.sh full` adds the two longer searches. The host needs GNU C++ with OpenMP, GMP/GMPXX, Python 3, Lean 4.36.0 and its matching mathlib cache. [lean/run.sh](lean/run.sh) uses the Mathlib pinned in [../lean-env](../lean-env) (run `lake exe cache get` there once) or the directory supplied as MATHLIB_PACKAGES. The coefficient files (about 175 MB) are omitted. `replay.sh` regenerates them with `forms/generate.sh` when absent, and [forms/OMITTED.sha256](forms/OMITTED.sha256) pins the archived copies.
