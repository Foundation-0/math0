# Proof of the polynomial bounds and reproduction guide

Let \(x=\cos\theta\), \(T_k(x)=\cos(k\theta)\), \(a=a_0,\ b=a_1,\ S=\sum_{k\ge1}a_k,\ D=(\sqrt b-\sqrt a)^2\). We require \(P\ge0,\ b>a\ge0,\ a_k\ge0\). Integration against normalized Lebesgue measure implies \(a>0\) and \(b\le2a\). Normalize \(a=1\) and put \(r=b/a\), so \(1<r\le2\). This compact range is essential to the lower bounds.

## The two extremal problems

**First harmonic only.** The brief's \(V=b/D=r/(\sqrt r-1)^2\) is strictly decreasing in \(r\). At cap \(d\) the sharp real maximum of \(r\) is \(2\cos(\pi/(d+2))\). Here is a direct proof. Put \(m=d+2,\ c=\cos(\pi/m)\). On \(\theta_j=(2j+1)\pi/m,\ 0\le j<m\), use weights \((1-\cos\theta_j/c)/m\). They are nonnegative and sum to one. The geometric sum gives first cosine moment \(-1/(2c)\) and moments zero for \(2\le k\le d\). Integrate \(P\) to obtain \(b\le2ca\). Equality holds for the square with entries \(q_j=\sin((j+1)\pi/m)\), \(0\le j\le d\), by \(q_{j-1}+q_{j+1}=2cq_j\) with zero exterior entries. Its autocorrelations are positive. Rational approximations therefore have the same infimum. Over all degrees it is \(6+4\sqrt2\).

For each [rational witness](results/first.json) the abscissas are \(x_i/10^{48}\). Divide the positive integer weights by their sum to obtain a probability measure on \(\arccos(x_i/10^{48})\). The search adds a small measure on the unshifted grid to push high moments below zero. The audit requires the first moment \(\mu_1<0\), every remaining moment through \(d\) nonpositive, and \(0\le-1/\mu_1-b/a<10^{-23}\). Hence the dual upper bound \(-1/\mu_1\) on every feasible ratio and the submitted primal ratio certify the identical floor of \(10^9 V_*\) at that cap.

**Landau's objective.** Write \(W=S/D\). Given a nonnegative finite measure with cosine moments \(M_k\) and \(M_k\le1\) for \(2\le k\le d\),
\[
 0\le \int P\,d\mu\le a M_0+b M_1+S-b,\qquad
 S/a\ge (1-M_1)r-M_0.
\]
This is valid for every admissible polynomial of degree at most \(d\), irrespective of how nonnegativity is proved. For a proposed bound \(L>0\) the function
\[
 (1-M_1)r-M_0-L(r+1-2\sqrt r)
\]
is concave. Nonnegativity at the two endpoints suffices for the full interval. Comparing \(N\) to \(L(\sqrt u-\sqrt v)^2\) uses \(h=N-L(u+v)\). The inequality \(N\ge L(\sqrt u-\sqrt v)^2\) is equivalent to \(h\ge0\) or \(h^2\le4L^2uv\). This avoids any assumption that square roots are rational.

The files named `dual_d.json` encode successive right endpoints in units of \(10^{-11}\), starting from 1 and ending at 2. A null witness is the zero measure and gives \(S/a\ge r\). Each other witness stores pairs \([x_i,w_i]\) and a positive integer `cap`, denoted \(c\). Use the probability measure with weights \(w_i/\sum w_i\) on angles \(\arccos(x_i/2^{50})\), multiplied by the scale \(\sum w_i/c\). The verifier forms the exact moments with denominator \(c\,2^{50k}\) by the homogeneous Chebyshev recurrence.

**All degrees.** The [unrestricted certificate](results/dual_0.json) uses a different construction. For each segment take its own \(d\) and define
\[
 q_j=((j+1)(d+1-j))^2,\quad
 h_k=\sum_{j=0}^{d-k}q_j q_{j+k},\qquad
 K(\theta)=\frac{|\sum_{j=0}^d q_j e^{ij\theta}|^2}{h_0}.
\]
Reflect each atom evenly onto the circle and convolve with \(K\,d\theta/(2\pi)\). This preserves positivity and total mass. The new moment is \(M_k h_k/h_0\) through \(d\) and zero thereafter. The verifier applies this multiplier **also at frequency one** and tests every upper constraint, including those above the degree of the primal witness. Folding back onto \([0,\pi]\) preserves cosine moments. Thus a finite list of rational data proves the unrestricted bound. The smoothed measure itself has a density. A nonzero purely atomic finite measure of mass larger than one would fail the infinite list of upper constraints by simultaneous recurrence of its phases.

## Search and exact recovery

At fixed \(r\), minimize \(\sum_{k=2}^d c_k a_k\) with \(a_k\ge0\) and \(1+rx+\sum a_k T_k(x)\ge0\). For ordinary Landau search \(c_k=1\). The character search discounts multiples of the order. To discover smoothed duals the first ratio is multiplied by \(h_1/h_0\) and costs are bounded above by \(h_0/h_k\). The dual maximizes \(-M_0-r M_1\) under the corresponding moment caps. The C++17 exchange solver adds a violated abscissa or slack, prices a rational grid, and refines local minima by Newton steps. Its fixed-point iterates are disposable. The dual generation script rescales the masses and covers the ratio interval greedily.

For primal recovery, Newton iteration solves the autocorrelation equations approximately on a binary rational grid, with \(10^{-11}\) added to the normalized constant term. For the resulting integer vector \(q\), add a second square \(g|1+z+\cdots+z^d|^2\), choosing positive integer \(g\) large enough to correct every negative autocorrelation. Recompute coefficients and objective bounds from these squares. No convergence assumption enters the result.

In `sos` each entry is a positive integer weight followed by the integer vector in increasing powers. `coeff` is unnormalized. `floors` stores the integer floor after multiplication by \(10^9\) for \(V,W,\kappa W,\kappa(a+S)/D\), and \((S-S_h/2)/D\) in character orders 2, 3, 4, 6. The comparison file uses billionths for leading coefficients, integers for additive bounds and Euler-factor multipliers, and \(10^{-15}\) for the angle. The verifier evaluates \(Q(x+i\sqrt{1-x^2})=A+i\sqrt{1-x^2}B\) by Horner multiplication and expands \(A^2+(1-x^2)B^2\) in powers of \(x\). It constructs \(\sum a_kT_k\) independently. The entire identity is checked, including the vanishing of terms above degree \(d\). Sign checks and radical comparisons then use integer arithmetic. For \(\sqrt5\) the integer square root at scale \(10^{36}\) and its successor give a strict enclosure.

## Reproduction

* The audit uses only the standard library. Run `run_r4_all.py` with `--triple`. It verifies the manifest and starts isolated interpreters with `-I -B`, `-I -O -B`, and `-I -B -W error`. Each performs the full prime audit and mutation suite. Outputs must agree with each other and [the recorded transcript](R4.txt). With no argument the runner executes the current mode once. [The independent verifier](verify_zeta_polys_exact.py) can also be run directly without the integrity or mutation checks.
* For regeneration use the project directory as the working and temporary directory. Compile `exchange.cpp` as `exchange` with C++17, signed 128-bit integers, arithmetic right shift, optimization and signed-overflow diagnostics. Run `dual_search.py`, `build_polys.py`, `analytic.py` and `majorants.py` in ordinary script mode with bytecode writing disabled. `explore.py` optionally surveys the directional objectives, or scans Landau targets when given degree arguments. `build_polys.py` records the exact input ratios selected for recovery. Compile `prime_sieve.cpp` as C++17 and redirect its standard output to `results/primes.json`. The two literature inputs `results/tables.json` and `results/kim126.json` are transcribed decimal or integer columns from the specified tables. No network access is needed for replay.
* Check `lean/ExplicitZetaPolynomials.lean` under Lean 4.37.1 with warnings as errors. The proof module and numerical checker are independent. The manifest covers the sources, reports, transcript and result files. Its own digest is excluded.
