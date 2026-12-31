# Exact extremal cosine polynomials and explicit zero-free bounds

For Landau's objective the certificates prove
\[
 \boxed{34.488120000\ \le W_*\ <\ 34.488145977}.
\]
The upper witness has degree 156 and is a sum of two squared moduli with integer weights. The lower bound holds over **all degrees**. A separate degree 60 witness gives **48.158308** in the asymptotic formula of Mossinghoff, Trudgian and Yang, for sufficiently large height. No improvement to the classical all-height zeta constant is claimed.

[Polynomial proofs and reproduction](CERTIFICATES.md) · [Analytic derivations and full coefficient tables](ANALYTIC.md) · [One-sided approximation](MAJORANTS.md) · [Prime certificates](PRIMES.md) · [Verification transcript](R4.txt)

## Objectives and degree bounds

Put \(P(\theta)=\sum_{k=0}^d a_k\cos(k\theta)\ge0\), with \(a_k\ge0,\ a_1>a_0\). Write \(D=(\sqrt{a_1}-\sqrt{a_0})^2\), \(S=\sum_{k\ge1}a_k\), and \(\kappa=(5-\sqrt5)/10\). The brief's first-harmonic ratio is \(V=a_1/D\). Landau's ratio is \(W=S/D\). The Stechkin height and discriminant coefficients below are \(\kappa W\) and \(\kappa(a_0+S)/D\). The two numerators lead to different minimizers. Minimizing \(W\) alone does not control every term in a zero-free proof.

| Cap | Floor of the optimal \(V\) to nine places | OBSTRUCTION for \(W\) | Strict upper bound on \(W\) |
|---:|---:|---:|---:|
| 20 | 11.950956708 | 34.492475 | 34.492475632 |
| 40 | 11.736112680 | 34.488450 | 34.488450369 |
| 60 | 11.693093564 | 34.488220 | 34.488228825 |
| 80 | 11.677544356 | 34.488190 | 34.488191716 |
| 100 | 11.670217738 | 34.488180 | 34.488181380 |
| 156 | 11.662419929 | 34.488145 | 34.488145977 |

**OBSTRUCTION.** At cap \(d\) the sharp first-harmonic ratio \(a_1/a_0\) is at most \(2\cos(\pi/(d+2))\). Hence \(\inf V=6+4\sqrt2\) over all degrees. [Rational squares and measures](results/first.json) give matching nine-place floors independently of the closed form. For \(W\), the [upper witnesses](results/landau.json) and finite measures leave a gap below \(10^{-6}\) at degree 156. The [all-degree proof](results/dual_0.json) covers \(1\le a_1/a_0\le2\) by ten adjacent intervals. Convolution of the discrete witnesses with explicit nonnegative kernels of degree at most 540 kills every higher moment. This is why the global claim needs no extrapolation.

## Literature comparisons

N1 denotes a strict gain over the specified numerical benchmark in the indicated quantity. N0 denotes a reproduced datum. These labels convey no priority claim. The references were checked on 29 December 2026. All decimal endpoints below are rational.

### Zeta

| Source and scope | Reference | Certified comparison |
|---|---|---|
| [Mossinghoff and Trudgian, Theorem 2, Section 6 and Table 4](https://arxiv.org/pdf/1410.3926), Landau \(W\) | \(34.468305<W_*<34.4889920009\). Degree 20 upper 34.49321564 and degree 40 upper 34.488992000856 in the text | **N1** for both degree caps and the unrestricted upper bound. **OBSTRUCTION** raises the unrestricted lower bound to 34.48812 |
| [Kim, Proposition 6, (2) and Appendix A](https://hexagonmath.org/pdf/2611.01128), preprint, degree 126 | \(W<34.488157\). N0 expansion gives floor 34.488156850 to nine places | **N1** against this upper bound and the actual polynomial, \(W<34.488145977\) |
| [Mossinghoff, Trudgian and Yang, (3.6), (3.7), Tables 1 and 2](https://arxiv.org/pdf/2212.06867#page=22) | N0 reconstruction using printed square factors. At degrees 40 and 46, the floors of \(W\) are 34.515163399 and 34.522436954. Those of \(V\) are 16.906402238 and 16.873756967 | Both objectives improve at degree 156 using their respective witnesses |
| [Same paper, Theorems 1.1 and 1.2, (8.1) and (8.2)](https://arxiv.org/pdf/2212.06867#page=20), Vinogradov–Korobov | 55.241 for \(\lvert t\rvert\ge3\) at degree 40. Asymptotic 48.1588 at degree 46, \(B=4.45\) | **N1** only for the asymptotic method. The degree 60 value lies strictly between 48.158307610 and 48.158307611 |
| [Same paper, Theorem 1.3 and Section 9](https://arxiv.org/pdf/2212.06867#page=24), classical | 5.558691 for \(\lvert t\rvert\ge2\), degree 16 | Unchanged |
| [Bellotti, Trudgian and Yang, Theorem 1 and (35)](https://arxiv.org/pdf/2603.21490), classical | 4.896 for \(t\ge3\), degree 16 | N0 for (35), \(a_1/a_0=865534/497079,\ S/a_0=2919857/828465\). No new classical theorem |

The two named Vinogradov–Korobov constants multiply \((\log |t|)^{2/3}(\log\log |t|)^{1/3}\) in the denominator of the width. The degree 60 result follows by strict substitution in the cited asymptotic argument. There is no computed onset. A [separate preprint using frequency-dependent kernels](https://rstation.ai/problems/riemann_hypothesis/papers/98) reports 47.383 with degree 12 outside this fixed-kernel comparison. That claim is not used here.

### Dirichlet, Dedekind and Rankin–Selberg functions

| Source and scope | Benchmark | Outcome |
|---|---|---|
| [Khale, Theorem 1.1, (7.1) and Lemma 9.1](https://arxiv.org/pdf/2210.06457), \(q\ge3\) | Coefficients of \(\log q\) and the Vinogradov–Korobov scale are (10.5, 61.5) for \(\lvert t\rvert\ge10\), and (10.1, 49.13) eventually | N0 for the degree 4 polynomial with parameters 0.225, 0.9. No improved hybrid theorem |
| [Kadiri, (1.1) and Table 1](https://www.cs.uleth.ca/~kadiri/articles/explicit_zerofree_regions_for_dirichlet_l_functions.pdf), primitive nonprincipal, \(3\le q\le400000\) | Degree 16, \(5.60\log(q\max(1,\lvert t\rvert))\) | Unchanged |
| [Benli, Goel, Twiss and Zaman, Corollary 1.1](https://arxiv.org/pdf/2410.06082), \(q>400000,\ T\ge4\) | Repulsion parameters \((10,1,107,1/16)\) in (1.3) | Separate elementary two-real-zero inequality for one character. No exclusion of a first exceptional zero |
| [Lee, Theorem 1](https://arxiv.org/pdf/2002.05456) and [Das et al., Section 3.3](https://arxiv.org/pdf/2506.19319#page=9), Dedekind | Kadiri degree 4 gives \((12.55,9.69,3.03,58.63)\). Lee degree 16 gives \((12.2411,9.5347,0.05017,2.2692)\) | Smaller leading coefficients are possible. The additive terms here are deliberately conservative |
| [Das et al., (3.3), Theorem 1.1, Tables 9 to 11](https://arxiv.org/pdf/2506.19319#page=22), \(n_K\ge3,\ \lvert t\rvert>1\) | Degree 46 leading pair \((12.21124,9.54177)\). Degree 16 height coefficient 9.53466 | **N1** for the leading coefficients only. Degree 60 gives \((12.211082857,9.541694995)\) together. Separate extrema searched give 12.205876377 and 9.532289106 |
| [Humphries and Thorner, (1.1), (8.10) to (8.13)](https://arxiv.org/pdf/2103.05634#page=26) and [Brumley, (A.5) to (A.7)](https://arxiv.org/pdf/1703.05450#page=12) | Three shifts, pole order 3 and target multiplicity 4. The constants \(c_1(n,n')\), \(c_{18}(n)\) and the Appendix's absolute constant are unspecified | N0 for the weights \(3,4,2\). Explicit self-product calculation for ranks 2, 3, 4, 5, 6 and 8, without a numerical N1 claim against those theorems |

The supplied [identifier 2102.07725](https://arxiv.org/abs/2102.07725) is unrelated to automorphic functions. The single cuspidal self-product has a simple pole. The higher multiplicity occurs in an auxiliary product. [The derivation](ANALYTIC.md) distinguishes both and proves an **OBSTRUCTION** of 24 for the indicated integer shift cost.

For Dirichlet order \(h\), the degree 40 search discounts multiples of \(h\) because their primitive conductor is one. The unrounded objective is \((S-\tfrac12\sum_{h\mid k,\ k>0}a_k)/D\). In orders 2, 3, 4 and 6, the certified upper endpoints are respectively 28.306007928, 31.987927209, 33.827638700 and 34.486808967. The quartic lower endpoints in that same calculation are 28.812906438, 32.577492376, 34.411958200 and 34.936091293. These are comparisons within the displayed model. At zero height \(P(\pi)\ge0\) forces even mass at least odd mass. The degree two square attaining equality gives the two-zero test in [the proof](ANALYTIC.md).

For Dedekind functions the denominator is \(C_1\log|\Delta_K|+C_2 n_K\log|t|+C_3 n_K+C_4\). The new rows use \(C_3=102,\ C_4=89\) for every degree \(n_K\ge2\), including 2, 3, 4, 6 and 8. They improve the printed denominator only where the logarithmic savings exceed the extra additive cost. For the automorphic self-product over the rationals the height term is \(n^2 W/2\). [Full numerical rows and domains](ANALYTIC.md) include the conductor and remainder terms.

## One-sided bounds and finite ranges

All caps \(N=10,\ldots,60\) use the mean on the circle. The [one-sided proof](MAJORANTS.md) and [certificates](results/majorants.json) cover both sides.

| Target | Comparator | Result |
|---|---|---|
| Closed semicircle \(\alpha=\pi/2\) | [Vaaler, interval construction](https://doi.org/10.1090/S0273-0979-1985-15349-2), \(1/(N+1)\) | Real optimum \(1/(2\lfloor N/2\rfloor+2)\). Rational excess in \((0,2^{-190})\). **OBSTRUCTION** to exact rational attainment by conjugate contact values |
| Poisson kernel \(r=1/2\) | Rotated grids of order \(N+1\) | Exact optimum errors \(2/(2^{N+1}-1)\) above and \(2/(2^{N+1}+1)\) below |
| Principal-interval \(e^{-\lvert\theta\rvert}\), \(\lambda=1\) | Positive quadrature with measured moment defects | Excess below \(2^{-87}\) on each side by Hermite interpolation and rational intervals |
| Cyclic large sieve, denominator 244 | [Montgomery and Vaughan, (1.4)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf), 127 for 123 samples with separation \(1/4\) | Below 125.936 under the additional grid restriction |
| RH zero counting | [Carneiro, Chandee and Milinovich, Theorem 2](https://arxiv.org/pdf/1309.1526), leading \(1/4\) for \(S(t)\) | Unchanged. The entire approximants on the line require decay absent from periodic witnesses |

The degree 60 weights give \(102.035771\le\psi(1000123)-\psi(1000000)<113.901195\). A direct prime-power count puts the difference in \([110.524614,110.524615)\).

[The segmented sieve](prime_sieve.cpp) and [independent audit](verify_primes.py) cover every **integer** \(1\le x\le10^8\). In the next table \(E_f=(f(x)-x)/\sqrt x\). The locations specify exact values, with logs enclosed by rational inequalities.

| Quantity | Minimum and first location | Maximum and first location |
|---|---|---|
| \(E_\psi\) | \(-1\) at 1 | \([0.715727461,0.715727462]\) at 30,909,673 |
| \(E_\theta\) | \([-2.027020906,-2.027020905]\) at 1,422 | \([-0.344533434,-0.344533433]\) at 30,909,673 |
| \(\lvert M(x)\rvert/\sqrt x\) | 0 at 2 | 1 at 1 |

The endpoint has \(\pi(10^8)=5{,}761{,}455,\ M(10^8)=1{,}928\). **N0** for the largest gap 220 after 47,326,693, as in [Lander and Parkin, Table I](https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1967_v021_n099/2003253.pdf#page=5). [Eight audited rows](PRIMES.md) give brackets and the dependence on the classical \(R=5.558691\). On \(10^7<x\le10^8\) the measured bound is \(0.001304x\exp(-\sqrt{\log x/R})\) for \(\lvert\psi(x)-x\rvert\). The finite proof is by sieve. The zero-free theorem explains the scale of individual low-zero terms and does not by itself prove this measured bound.

## Audit and formal scope

[The verifier](verify_zeta_polys_exact.py) recomputes 25 cosine-polynomial certificates, including references, by exact coefficient expansion. It tests the dual covers, the algebraic objectives, the Taylor brackets for (8.2), one-sided pairs and all prime receipts. No optimizer code is imported. [The runner](run_r4_all.py) checks [the manifest](SHA256SUMS) and supports three isolated modes. All three gave the same [transcript](R4.txt), rejecting **225 of 225** semantic mutations per mode. The tests change square weights, factors, coefficient signs, identities, dual supports, moment caps, interval coverage, objective values, angle boxes and finite receipts. They exercise the mathematical checks after loading the data. No matrix pivots are needed because every harmonic witness uses explicit squares.

[The Lean module](lean/ExplicitZetaPolynomials.lean) compiled under **4.37.1** with warnings as errors and imports only `Init`. The proof index is as follows.

| Content | Main declarations |
|---|---|
| Chebyshev recurrence, Horner and square expansion | `T_step`, `corr_norm`, `corr_abs_square`, `fejer_riesz` |
| Pairing and pole optimization | `moment_pairing`, `lin_nonneg`, `stechkin_identity`, `optimal_shift`, `stechkin_bound` |
| Weak duality and comparison | `dual_affine`, `weak_duality`, `dual_interval`, `dual_first`, `ratio_floor`, `rational_comparison` |
| First-coefficient bound from pivots | `adjacent_le`, `sos_first_bound`, `universal_pivots` |

These are algebraic theorems for ordered structures with square roots specified by equations and signs. The module proves the certificate direction of Fejér–Riesz and the consequences of the analytic sample bounds. The explicit formulae, the analytic zero-free deductions and the external JSON replay are outside that formalization.
