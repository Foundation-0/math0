# Self-avoiding walk bound survey

Search date 2026-12-30. The target is the growth of rooted, unweighted,
nearest-neighbor, vertex-self-avoiding walks. "Public" includes preprints and
posted computations, some still awaiting outside verification. I have not
replayed those computations. An estimate with error bars is never a benchmark
for a proof.

| Lattice | Published lower found | Published upper found | Notes |
|---|---:|---:|---|
| Square | 2.63332443 | 2.658651241600 | Registry series, Tomar |
| Simple cubic | 4.646973425 | 4.7234085521 | Hernandez v2 upper, v2-era lower |
| Triangular | 4.124341087 | 4.2169077015 | Both Hernandez |
| Kagome | 2.550092478 | $g(h) = 2.5674465\ldots$ | Lower Hernandez, upper classical |
| Honeycomb | $h = \sqrt{2+\sqrt2}$ | $h$ | Exact |

The search covered author and title searches, exact decimal searches, arXiv,
publisher pages, cited papers, public records and recent preprint indexes
through the search date.

I checked sources for "connective constant", "growth constant", "self-avoiding
walks", "upper bounds", "lower bounds", "finite memory", "irreducible bridges"
and "covering lattice", plus the candidate decimals with the lattice names. An
unsuccessful search cannot exclude another paper or recent posting.

## Extension and finite-memory methods

S. E. Alm, [Upper Bounds for the Connective Constant of Self-Avoiding
Walks](https://doi.org/10.1017/S0963548300000547), *Combin. Probab. Comput.*
**2** (1993), 115-136. The abstract gives 2.696, 4.278 and 4.756 for square,
triangular and simple cubic. This uses the spectral radius of an overlap
matrix.

A. Pönitz and P. Tittmann, [Improved Upper Bounds for Self-Avoiding Walks in
Z^d](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r21/pdf/),
*Electron. J. Combin.* **7** R21 (2000). Memory cutoff k = 22 gives 2.679192495
for square and k = 14 gives 4.7387 for cubic. They shorten histories by loop
feasibility, exploit symmetry and iterate the nonnegative matrix.

S. E. Alm, [Upper and lower bounds for the connective constants of
self-avoiding walks on the Archimedean and Laves
lattices](https://doi.org/10.1088/0305-4470/38/10/001), *J. Phys. A* **38**
(2005), 2055-2080. Triangular 4.251419, Kagome 2.605069 with lower 2.548497
from bridges through length 31. This planar study predates the exact honeycomb
value.

Q. He, [Upper bounds for the connective constant of weighted self-avoiding
walks](https://arxiv.org/pdf/2508.01993), *J. Phys. A* **58** (2025), 505003.
Weight-preserving variants of Alm. [Kim and
Pinna](https://arxiv.org/pdf/2509.04568) (2025) quote square 2.62002 to 2.66235
and cubic 4.57213 to 4.73871; their new values concern self-osculating walks.

## The 2026 finite-memory records

Hernandez, [version 1](https://doi.org/10.5281/zenodo.24624179) (2026-11-28),
certifies cubic $\mu \le 98827533296/20900728509$ (4.7284252917 rounded up) and
triangular $\mu \le 5886719893/1393113961$ (4.2255838775 rounded up).
[Version 2](https://doi.org/10.5281/zenodo.24986341) (2026-12-08) improves these
to 4.7234085521 and 4.2169077015.

The method uses forgetting-only automata, greedy policy iteration and an integer
Collatz-Wielandt certificate, and I credit it for all three. Its Table 2 uses
$g(h)$ as the Kagome upper bound, and Remark 8 notes that $g(h)$ lies well below
what its automaton reaches.

Other public cubic claims, which I did not verify: McBee 4.73788 (2026-12-25),
Qiu [arXiv:2611.31872](https://arxiv.org/pdf/2611.31872) at 4.73195 as cited by
Hernandez, and open pull requests on a public mathematics tracker down to
4.71933 (2026-12-29). The cubic lower bound 4.646973425 appears in
[zenodo.25551371](https://doi.org/10.5281/zenodo.25551371).

Our own separate direct-automaton tests gave cubic 4.734266465 and triangular
4.234970235 at memory k = 14. Both are N0: strictly weaker than Hernandez v1 and
v2, though slightly tighter at matched memory k = 14 (4.734266 against 4.734858
on cubic, 4.234970 against 4.236749 on triangular). They are not part of this
study's certificates.

For Kagome I found no upper bound below $g(h) = 2.5674465\ldots$ in any source
through the search date. The Kagome lower bound 2.550092478 and the triangular
lower bound 4.124341087 are both from Hernandez.

## Planar bounds and the covering transformation

I. Jensen, [Improved lower bounds on the connective constants for two-dimensional
self-avoiding walks](https://arxiv.org/pdf/cond-mat/0409381), *J. Phys. A* **37**
(2004), 11521. Irreducible bridges by transfer on bounded spans: square
2.625622, honeycomb 1.841925, triangular 4.118935, Kagome 2.548497.

[Alm and Parviainen](https://www2.math.uu.se/~sveralm/bcch.pdf), *J. Phys. A*
**37** (2004), 549-560, give honeycomb 1.833009764 to 1.868832.

A. J. Guttmann, R. Parviainen and A. Rechnitzer, [Self-avoiding walks and trails
on the 3.12^2 lattice](https://arxiv.org/pdf/cond-mat/0410241), *J. Phys. A*
**38** (2005), 543 ff. Their Theorem 8 prints 2.5674465 for vertex SAWs on
Kagome using the Nienhuis value, which is the $g(h)$ bound.

H. Duminil-Copin and S. Smirnov, [The connective constant of the honeycomb
lattice equals](https://arxiv.org/pdf/1007.0575) $\sqrt{2+\sqrt2}$, *Ann. Math.*
**175** (2012), 1653-1665. The parafermionic observable proof makes the exact
substitution in the transfer theorem rigorous.

E. J. Janse van Rensburg and S. G. Whittington, [Exponential growth rate of
lattice comb polymers](https://arxiv.org/pdf/2407.21112) (2024), still list
triangular 4.118935 to 4.25152 and Kagome 2.548497 to 2.590301.

[Jensen, triangular enumeration](https://arxiv.org/pdf/cond-mat/0409039) (2004)
gives the estimate 4.150797226(26). The Kagome estimate 2.560576765(10) uses
unpublished polygon counts.

## Square developments

O. Couronné, [New upper bound for the connective constant for square-lattice
self-avoiding walks](https://arxiv.org/pdf/2211.16146), *J. Stat. Phys.* **192**
(2025), 153. At k = 26 the paper gives 2.662342426 with 430,365,791 states.

T. S. Tomar, [An upper bound for the connective constant of the square
lattice](https://hexagonmath.org/pdf/2611.00474v2), v2 2026-11-15. Exact integer
check of 105432502045487/39656386815908 = 2.658651241600, preprint.

The [38a registry with linked certificates](https://teorth.github.io/optimizationproblems/constants/38a.html)
records a December 2026 lower-bound series up to Kamieth
[2.63332443](https://doi.org/10.5281/zenodo.25665530) (2026-12-26), posted with
varying verification status.

[Bacher and Bousquet-Mélou](https://arxiv.org/pdf/1010.3200) (2010) get about
2.5447 for a weakly directed subclass. [Jensen](https://arxiv.org/pdf/1309.6709)
(2013) counts to 79 steps. [Jacobsen, Scullard and
Guttmann](https://arxiv.org/pdf/1607.02984) (2016) extrapolate to
2.63815853032790(3), an estimate. [Lu](https://arxiv.org/pdf/2612.12470)
(December 2026) studies subexponential corrections of memory cutoffs.

## Simple cubic developments

T. Hara, G. Slade and A. D. Sokal, [New lower bounds on the self-avoiding-walk
connective constant](https://arxiv.org/pdf/hep-lat/9302003), *J. Stat. Phys.*
**72** (1993), 479, give 4.572140 by loop erasure. See also
[Slade's survey](https://personal.math.ubc.ca/~slade/kahane.pdf).

N. Clisby, R. Liang and G. Slade, [Self-avoiding walk enumeration via the lace
expansion](https://personal.math.ubc.ca/~slade/se.pdf), *J. Phys. A* **40**
(2007), 10973, section 7.2, explicitly reject the 4.7114 claim of MacDonald et
al. and retain 4.7387.

[Schram, Barkema and Bisseling](https://arxiv.org/pdf/1104.2184) (2011) reach
length 36 by inclusion-exclusion; their fitted values are estimates.
[Clisby](https://arxiv.org/pdf/1302.2106) (2013) gives 4.684039931(27) by pivot
sampling, and [Clisby, Conway and Guttmann](https://arxiv.org/pdf/1504.02085)
(2015) add terminal walks and bridges. None is a sharper rigorous upper.

The [Left to Solve cubic page](https://lefttosolve.com/physics/p/cubic-lattice-saw-connective-constant),
checked 2026-12-28, reports a rechecked integer loop-erasure lower 4.643569 and
five public upper-side contributions, the strongest being the Hernandez values
above.
