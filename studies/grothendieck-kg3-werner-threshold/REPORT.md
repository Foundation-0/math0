# A certified lower bound for the two-qubit Werner visibility v_c = 1/K_G(3)

## Result

| | Exact value | Decimal |
|---|---|---|
| Lower bound on v_c | **13839711/20000000** | 0.69198555 |
| Upper bound on K_G(3) | **20000000/13839711** | 1.44511688141464803708... |
| Margin over v record | 547901/2000000000000 | 0.00000027395050 |
| Margin under K_G(3) record | | 0.00000057210835196291... |

So **v_c >= 0.69198555 and K_G(3) <= 20000000/13839711 < 1.4451168815**. The verifier's internal safe downward display of the certified lower bound is 0.691985551485010.

A second, independent verifier that shares no code with the first (`independent_kg3_recheck.py`, see the section below) certifies a stronger bound on the exact same certificate: v_c >= 2469087479915483320995285507601187996730806765625/3568119415371223530125725194745157784574804592128 > 0.69198566317002088, hence K_G(3) < 1.4451166451. 

Against the best prior art found in a date-limited search as of 30 December 2026 (N. Abdul-Hadi, December 2026 preprints, not peer reviewed: v_c > 0.69198527604950, K_G(3) < 1.445117453523), the primary claim improves v_c by +2.7395e-7 and the independent claim by +3.8712e-7, and lowers the K_G(3) upper bound by 5.721e-7 and 8.0846e-7 respectively. 

The open two-qubit Werner visibility window is narrowed to [0.6919856631, 0.691999), that is K_G(3) in (1.44508879, 1.4451166451). Priority is claimed only as "best found in this date-limited search"; nothing here establishes universal priority or peer review.

This improves the best bounds found in the literature search (`PRIOR_ART_KG3.md`): v_c > 0.69198527604950 and K_G(3) < 1.445117453523, cited there to the pinned band manuscript and to equation (5) of Hexagon 2612.08251 v1.
The proof is computer-assisted: the lemmas below plus one run of `verify_kg3_werner.py`, which uses integers and `Fraction` only.

**Scope notes.**

1. **The verifier takes about 320-500 s with 4 worker processes.** At N = 3401 the certificate needs 951,160,000 node products; no smaller certificate that beats the record was found.
2. **The certificate inequality has the form v_c >= q c_1 / (1 + kappa S) with kappa = 1.7823**, not v_c >= q c_1 - S. The weaker form needs only Krivine's bound, proved below. The difference here is under 1e-7.

3. The lower bound K_G(3) > 1.44508879 (v_c < 0.691999) is from the literature and is not improved here.

## Notation

P_n is the Legendre polynomial and T_k the Chebyshev polynomial. N = 3401 and m = 1702, so N = 2m - 3.
The certificate has 46 pairs of closed curves on the unit sphere S^2 with weights w_p > 0 that sum to exactly 1 (integers over 2^40).
Each curve is x(s) = X(s)/|X(s)|, where X is a trigonometric polynomial with odd frequencies 1,...,639 and coefficients in 2^-44 Z.

kappa = 1.7823. v_c is the largest v such that v a.b (a, b in S^2) is a local correlation; v_c = 1/K_G(3) (Acín, Gisin, Toner).

## Lemma 1 (local model and filter)

Let f_p, g_p be odd measurable functions S^2 -> {-1,1}. Let R be a uniform random rotation and choose p with probability w_p.
Outputs f_p(Ra), g_p(Rb) have correlation C(a.b), with C = sum over odd n of c_n P_n, where

    c_n = (2n+1)/(16 pi^2) sum_p w_p  int int f_p(x) g_p(y) P_n(x.y) dx dy     (area measure on each sphere).

*Proof.* The average over R depends only on a.b. Integrate it against P_n and use int P_n^2 = 2/(2n+1). Even n vanish because f_p and g_p are odd. QED

Let rho(t) = const (P_m(t)/(t - r_m))^2, where r_m is the largest root of P_m, normalised to a probability density on the sphere around b.
Party B first replaces b by b' drawn from rho(b.b'). By Funk-Hecke, c_n is multiplied by lambda_n = E P_n(b.b'), so |lambda_n| <= 1.

* lambda_n = 0 for odd n > N, because rho has degree 2m - 2 = N + 1.
* lambda_1 = r_m, because int (t - r_m) rho dt is proportional to int P_m(t) [P_m(t)/(t - r_m)] dt = 0: the bracket has degree m - 1.

So no truncation assumption is made. The harmonics above N are removed exactly.

## Lemma 2 (Krivine) and the certificate inequality

*For every n and either sign, +-P_n(a.b)/kappa is a local correlation on S^2.*

*Proof.* By the addition theorem P_n(a.b) = <U(a), U(b)> with unit vectors U. Let c = log(1 + sqrt 2), so sinh c = 1.
In the direct sum of odd tensor powers put

    A(u) = sum_k sqrt(c^(2k+1)/(2k+1)!) u^(2k+1),    B(v) = sum_k (-1)^k sqrt(c^(2k+1)/(2k+1)!) v^(2k+1)   (tensor powers).

Both have squared length sinh c = 1, and <A(u), B(v)> = sin(c <u,v>). For a shared standard Gaussian family G,
E sign<G,A(u)> sign<G,B(v)> = (2/pi) arcsin(sin(c<u,v>)) = (2c/pi) <u,v>, since c < pi/2.
This gives P_n with factor 2c/pi, and 2c/pi >= 1/kappa: the program checks sinh(pi/(2 kappa)) <= 1. Mixing with independent coins lowers the factor to 1/kappa, and one party can flip the sign. QED

**Theorem.** If 0 < q <= r_m, c_1 > 0 and S >= sum over odd 3 <= n <= N of |c_n|, then v_c >= q c_1/(1 + kappa S).

*Proof.* Let s = sum |lambda_n c_n| <= S over the same n. Use the filtered model with probability 1/(1 + kappa s), and the Lemma 2 model for -sign(lambda_n c_n) P_n/kappa with probability kappa |lambda_n c_n|/(1 + kappa s).
All weights are nonnegative and sum to 1. The harmonics 3..N cancel and r_m c_1 a.b/(1 + kappa s) remains. A common fair sign makes the marginals uniform. QED

## Lemma 3 (rational bound for the Legendre root)

P_m is positive to the right of r_m. So P_m(q) <= 0 with 0 < q < 1 implies q <= r_m.
Only this lower bound for r_m is needed. With q = X/D the program computes A_k = k! D^k P_k(q) exactly from

    A_k = (2k-1) X A_(k-1) - (k-1)^2 D^2 A_(k-2)

and checks A_m <= 0.

## Lemma 4 (boundary integral)

*Let f = +1 on a region D and -1 elsewhere, g likewise with E, and let the boundaries be oriented piecewise smooth curves. For n >= 1*

    int int f(x) g(y) P_n(x.y) dx dy = 4/(n(n+1))  oint oint P_n(x.y) dx . dy.

*Proof.* Let L = x × grad on the sphere. Stokes gives oint_(bd D) F dx = int_D L F dA (as vectors), with the outward sphere normal and the induced boundary direction: the region lies on the left of the oriented boundary curve. Hence the double line integral equals int_D int_E L_x . L_y P_n(x.y).

Rotation invariance gives (L_x + L_y) P_n(x.y) = 0, so L_x . L_y P_n = -L_x^2 P_n = n(n+1) P_n, because L^2 is the spherical Laplacian.
So the line integral is n(n+1) int_D int_E P_n. Finally f = 2 1_D - 1, g = 2 1_E - 1 and int P_n = 0. QED

Therefore c_n = (2n+1)/(4 pi^2 n(n+1)) sum_p w_p oint oint P_n(x.y) dx . dy.

**The curves define odd sign functions.** All frequencies are odd, so x(s + pi) = -x(s).
The program checks at every node that X1 X2' - X2 X1' exceeds |X| |X''| (bounded by coefficient sums) times half the node spacing, so the longitude increases for all s.
It checks that each longitude step is below a right angle and that X1 changes sign once per half period, so the curve winds once.

The curve is then a graph over longitude, has no repeated point before closure, and bounds the northward region on its left; this is the induced boundary orientation used above. Put f = +1 above it and -1 below. The antipodal map exchanges the two sides, so f is odd.

**Sign convention on the boundary (zero measure).** Assigning -1 everywhere outside an open region fails literal oddness on the boundary curve itself. On that measure-zero set (zero probability under every Haar integration here) the sign is assigned by the first nonzero Cartesian coordinate of the point, which makes the antipodal oddness f(-x) = -f(x) literal everywhere, boundary included. 

Both curves of a pair have the same orientation.

**Normalisation.** For odd n the integrand is unchanged under s -> s + pi and under t -> t + pi. With M1, M2 nodes per half period the trapezoid rule gives

    c_n ~ (2n+1)/(n(n+1)) Lambda(P_n),   Lambda(P) = sum_p w_p/(M1 M2) sum_ij P(x_i.y_j) x'_i . y'_j,

and pi cancels.

## Lemma 5 (trapezoid error)

Let G be analytic and 2 pi-periodic in |Im s| <= eta. Its Fourier coefficient is G^(l) = (1/2pi) int G(s) e^(-i l s) ds, computed by integrating on the line displaced by -i sign(l) eta; the vertical edges cancel, giving |G^(l)| <= B e^(-|l| eta) with B the supremum of |G| on the two lines Im s = +-eta. 

Summing the two signs of the nonzero multiples of 2M gives the aliasing bound 2B/(e^(2 M eta) - 1): the mean over 2M nodes differs from the true mean by at most that amount. The half-period mean equals the full-grid mean.

For complex s write x(s) = X/sqrt(X.X) = a + ib. Then |a|^2 - |b|^2 = 1 and a.b = 0. With |b| = sinh tau, x(s).y for a real unit vector y lies in the closed Bernstein ellipse with foci +-1 and parameter e^tau.
There |P_n| <= e^(n tau), because P_n is a convex combination of the T_k with k <= n (Lemma 9).

Write X(s) = U + iV. Then sinh 2 tau = 2|U × V|/|X.X|, so tau <= |U × V|/(|U|^2 - |V|^2).

The program computes this ratio at all nodes of the line Im s = eta, giving tau0. Between nodes it uses M. 

Riesz's lemma in the following precise form: a real trigonometric polynomial of degree d, normalised to sup norm one, satisfies h(s) >= cos(d|s - s0|) at every point within distance **pi/d** of a maximum s0 (integrate the derivative inequality |h'| <= d sqrt(1 - h^2) for arccos h from the maximum, using continuity at the extrema; constant polynomials need no division).

**Centered cosine comparison.** For a range [L, H] subtract its midpoint. With c = cos(d delta/2) > 0, the sample nearest a maximum is at least [(1+c)H + (1-c)L]/2. If the sample values are nonpositive and L >= -B, then H <= B(1-c)/(1+c) = B tan^2(d delta/4). 

Apply this to h = e.(U × V) - tau0 (|U|^2 - |V|^2) for a fixed unit vector e, held fixed until after the bound, then aligned with the cross product; both factors are antipodal under a half shift, so their products have a full mesh of spacing pi/M. Here d = 2 × 639 and d delta/4 < 0.314. This gives tau <= tau0 + B tan^2(d delta/4)/min(|U|^2 - |V|^2).

**Separate cross-product supremum.** To bound the absolute cross product everywhere, apply the uncentered comparison to its projection at the largest norm, then divide the largest sampled norm by cos(2z) with z = d delta/4; the code uses cos(2z) >= 1 - 2z^2 and tan z <= z/(1 - z^2/2) and checks its upward surrogate is at most 1/2. This proves the first term of B; its second term bounds tau0 A with A = |U|^2 - |V|^2.

Analyticity inside the strip follows from |X.X| >= |U|^2 - |V|^2 > 0, checked with coefficient majorants valid for all |Im s| <= eta.
Also |x'| <= |X'| (1 + cosh 2 tau)/sqrt|X.X|, using cosh 2 tau <= 1 + 4 tau^2 for 2 tau <= 1. The rule is applied first in s for real t, then in t at real nodes.

## Lemma 6 (binning)

*Taylor remainder.* If |P| <= e^(N eta) on the ellipse with parameter e^eta, then around a real centre 1 - u in [-1,1] the Taylor polynomial of order Q (meaning Q terms, powers 0,...,Q-1) misses P by at most e^(N eta) (h/R)^Q/(1 - h/R) at distance h < R (Cauchy).
The circle of radius R lies in the ellipse with cosh eta = (|1+z| + |1-z|)/2 at its worst point, so

* eta <= sqrt(2) R/sqrt(u(2-u)) if 2R <= min(u, 2-u), from sqrt(a^2 + 2aRc + R^2) <= a + Rc + R^2(1-c^2)/(2(a+Rc)) and cosh eta >= 1 + eta^2/2;
* eta <= sqrt(2R) always.

For each node pair, u = 1 - x_i.y_j is assigned to a bin centre u_b of width w_b, and d, d e, d e^2, d e^3 are added as exact integers, with d = the weighted x'_i.y'_j in units 2^-60 and e = the offset in bin widths.

**Exact rounded-bin cuts.** There are three bin levels. Level 0 (width 2^-20) takes the strict central cut: bin indices 32769 through 2064383 before reflection (the deposit condition is 32768 < b < 2064384); the neighbouring cut indices themselves round into the finer bins, so any prose threshold is approximate and these indices are the exact cuts. 

After reflection by 2^53 - v (which flips the weight sign), the test v >= 2^40, that is u >= 2^-12, rounds into level 1 (width 2^-24) indices 4096 through at most 524304; smaller values round into level 2 (width 2^-28) indices 0 through 65536. The Taylor remainder with Q = 4 is charged with the total |d| of each range.

On the middle level the low 16 of the 32 bits of e are replaced by their midpoint in e^2 and e^3 only (a table lookup). This changes e^2 and e^3 by at most 2^-16, and with |P_n''|/2 <= (N/sin)^2 and |P_n'''|/6 <= (N/sin)^3 it is charged as 2^-16 (x^2 + x^3), x = N w_b/sin(theta).
Bins with t < 0 are folded using P(-t) = -P(t).

*Endpoint separation (enforced at runtime).* The deposit adds a positive 2^-50 bias to u, which in a different example could push an argument beyond the Markov interval |t| <= 1. Two guards close this. 

First, the verifier computes the minimum of 1 - |t| over the whole node grid exactly: the 90-bit normalized nodes are placed in cubes of side 2^-11 and only the 27 neighbouring cubes of each left node are examined (nodes in non-neighbouring cubes are at distance at least 2^-11, so their squared distance exceeds 2^158 in units 2^-180 and cannot attain the minimum); with the node error allowance of 2^-56 per vector 

subtracted, the check enforces 1 - |t| > 3.6219e-10 on the entire grid (the computed lower bound is 3.62190457e-10). Second, `deposit` rejects any biased argument that rounds below zero and any bin index outside its level's range. 

The residual overshoot of at most 2^-49 beyond |t| = 1 is covered by the short-extension bound: along an extension of length a <= sqrt(2 * 2^-49), T_k'(cosh a) = k sinh(ka)/sinh a <= k^2 e^(ka), so Markov's n^2 may be replaced by 2n^2 there, and the unused slack in T_ERR = 2^-47 suffices.

*Rounding.* An inner product is wrong by less than 2^-47 in total. This is charged through |P_n'| <= n/sin(theta) (Bernstein) away from the ends and n^2 at the ends. Each integer d is within 2 units, and 4 are charged.

*Trigonometric table error.* The cosine table has scale 2^64 with rigorous error **<= 2^-63** per entry, not a strict < 2^-64: at index 3M/2 the exact cosine is zero and the accumulated rotation error can reach one full unit of 2^-64 (the stored value there is -1 in table units). 

The bound 2^-63 covers the step series error, the rotation accumulation over at most 2M steps and the final flooring; the downstream guards (T_ERR and the node error allowance) were re-checked and still hold with 2^-63.

*Display directions.* Every displayed lower bound is rounded down (directed floor) and every displayed upper bound is rounded up (directed ceiling), so no printed decimal ever rounds a bound in the unsafe direction. The safe ceiling displays of the three upper bounds are 0.000000106186947 (tail sum), 0.000000013219353 (common error) and 0.000000000240014636 (aliasing cost), alongside their exact fractions.

## Lemma 7 (coarse cells)

Consecutive bins are merged into 1025 cells. On a cell the bin functional is applied to the Taylor polynomial of order 24 of T_k around the cell centre.
The remainder is analytic, so its derivatives at a bin centre are bounded by Cauchy on a circle of radius 2 w_b, which stays within the enlarged cell radius h. With offsets at most 1/2 this costs a factor at most sum 4^-q < 3/2.

The program checks that the cells cover every bin exactly once.

## Lemma 8 (recurrence rounding)

The Taylor polynomials follow T_(k+2) = 2 T_2 T_k - T_(k-2) in the ring of polynomials modulo z^24, with fixed point 2^-80. The multiplier 2 T_2 is exact, so each step adds at most one unit per coefficient.

An error made j steps earlier is multiplied by U_j(T_2), and |U_j(T_2)| <= (j+1) e^(N eta) on the cell disc. By Cauchy each of its 24 coefficients has the same bound. Summing gives the (J+1)^2 term in the program, J = (N+1)/2.

## Lemma 9 (Legendre from Chebyshev)

From (1 - 2t cos(theta) + t^2)^(-1/2) = (1 - t e^(i theta))^(-1/2) (1 - t e^(-i theta))^(-1/2):

    P_n = sum_(j=0..n) g_j g_(n-j) T_|n-2j|,   g_j = C(2j,j)/4^j > 0,   and the coefficients sum to P_n(1) = 1.

So P_n is a convex combination, and an error bound valid for every Lambda(T_k) is valid for every Lambda(P_n).

## Conclusion of the computation

Let e be the sum of all error terms. Then c_1 >= (3/2)(Lambda(P_1) - e) and |c_n| <= (2n+1)/(n(n+1)) (|Lambda(P_n)| + e). The program inserts these in the theorem with exact fractions:

```
certificate gzip sha256  b46cc5d6cd04cd8381a0341d2d460b37d1b886c0ab012c2487499a5e0eccd356
certificate json sha256  5bb4953771dc78a25ec65f3c08b9105ae5bf18a5f32f70bba23de59a5b78adb2
exact division sites     35
pairs, N, m              46 3401 1702
node products            951160000
Legendre root bound q    0.999999002384299
c_1 lower bound          0.691986372784586
sum |c_n| upper bound    0.000000106186947
uniform functional error 0.000000013219353
aliasing part            0.000000000240014636
v_c lower bound          0.691985551485010
claimed v_cert           13839711/20000000
K_G(3) <= 1/v_cert       20000000/13839711 < 1.445116881414649
margin over v record     0.000000273950500
margin under K record    0.000000572108351
VERIFIED
```

The gzip SHA-256 and the decompressed JSON SHA-256 are labelled separately; both are printed by the verifier at runtime.

## Numerical envelope (machine representation derivations)

This section records the arithmetic derivations behind the error allowances, so the machine representation can be checked line by line. All quantities are exact integers or Fractions; negative `//` and right shifts are floors.

**Step series and trigonometric table.** For 3200 <= M <= 5600, pi/M < 10^-3. In the 160-bit step series each term error from flooring is less than two units by geometric contraction, and terms have vanished by order 17. Per-step series and rotation errors below 100 * 2^-160 accumulate over at most 11,200 steps with negligible amplification; the initial step differs from pi/M by below 10^-30/M + 2^-160. 

Before flooring to 64 bits the total error is below 2^-97, and after flooring it is safely below 2^-63 (see the table error note in Lemma 6).

**Node and strip allowances.** Direct input bounds give S0 < 3, S1 < 6, S2 < 320, weighted absolute real coefficient sum below 8 in physical units, and complex derivative majorant below 26. Using the Frobenius bound on each of the six real coefficients, the sum of their absolute values per frequency is at most sqrt(6) times the amplitude. 

Tabulating and flooring real vectors at 70 bits costs less than 2^-57 in norm for either X or X' (with the 2^-63 table error). Product perturbations in J and the norms are below the 2^-50 guard. 

With |X| > 0.99 and |X'| < 6, the integer square root, the normalized vector and the projected derivative give errors below 2^-56 for the 60-bit vector and below 2^-51 for the 56-bit derivative: normalization changes by at most 2|dX|/0.99, the orthogonal projector by at most twice the unit-vector change, and reciprocation by at most |dX|/0.99^2; add the square-root floor below 2^-70 and at most sqrt(3) final units. 

With speeds below 2 the total product error after mixing is below 2^-48. The mass multiplying 2^-45 is safely above one (1.389472208474529, with well under 10^-12 uncertainty). The strip coefficient exponentials have k eta < 11; the reciprocal lower-exponential error in cosh is below 10^-16 and fits the budget 8K 2^-44 together with nearest coefficient rounding, table error and final floors. 

The code's `slack` covers both the cross error epsilon(|U|+|V|) + epsilon^2 and twice that for the real denominator; if r is the maximum tabulated ratio and a the smallest tabulated denominator, (r a + slack)/(a - slack) dominates all corrected ratios by monotonicity.

**Signed inter-lane carries.** The position scales are 2^56 and 2^60 and the dot scale is 2^116. Adding 2^66 means adding 2^-50 to u; the retained 52 fractional bits then incur less than 2^-52 extra loss, and the coordinate rounding brings the total below 2^-49 < 2^-47, so the unrounded u lanes are positive and far below 2^128. 

The high-word rounding at bit 95 is the nearest 2^-20 bin, and the 32 bits below bit 96 encode the signed residual, ties rounded up. The left weighted tangent is floored at effective scale 2^68 (56 + 40 - 28); the product with the right tangent has scale 2^124 and the signed high word scale 2^60. A negative lane can borrow from its neighbour. 

Writing B = 2^128 and the linear combination as sum p_i B^i, we have |p_i| < 2^102 from the actual speeds, weights below 1/16 and M1 M2 >= 10^7; the carry into lane i has magnitude at most 2^39 in its low units, by induction on floor((p_(i-1) + carry)/B). 

The extracted signed high word is floor((p_i + carry)/2^64), which differs by less than 1 + 2^-25 high units from the exact scaled product; that floor costs at most sqrt(3) * 2/256 high units. Total error is below two units per pair of nodes.

**Derivative normalization and speed mass versus rounded mass.** Write C = 951,160,000 and u_d = 2^-60. To avoid mixing rounded and true masses, first replace the true tangents, then replace the weights at true arguments, at cost below 2 C u_d. 

The rounded absolute mass summed over all bins is bounded by M_* + 2 C u_d < 2, where M_* is the verifier's mass; the finer levels carry direct sums of absolute deposited weights padded by C u_d each. 

For level zero, using M_* alone for the Taylor, argument and midpoint costs could miss at most 2 C u_d times the sum of their unit costs, which is below 10^-7 from the radii, sine and midpoint estimates; this is absorbed many times over by the remaining 2 C u_d of the integer-weight charge. The separate recurrence estimate already includes the larger mass.

**Recurrence slot capacity.** With total absolute integer mass below 2^61 and offsets at most 2^31, the magnitudes of the four moment fields are at most 2^61, 2^92, 2^123 and 2^154. These fit the separate worker biases 2^96, 2^126, 2^156 and 2^236 and the four-bias sums in widths 100, 130, 160 and 250, so no carry across bins can occur. 

For monomial degree j the code forms L^(-j) sum_(q=0..min(j,3)) C(j,q) 2^(q - 32q) sum_r m_rq (2r - i_min - i_max)^(j-q) with raw integer moments m_rq; the shared extra 96 bits cancel and the floor costs under one unit even for negative entries. At 80 fractional bits the true local Chebyshev coefficients are bounded by 403 in physical units and the propagated error is less than one unit in physical scale. 

With |t0|, h <= 1 the absolute sum of the three multiplier coefficients is at most 14, so the unshifted convolution has magnitude below 14 * 404 * 2^160 < 2^179 per slot, and the moment dot product below 24 * 404 * 2^(80+72) < 2^179 per convolution slot; this proves inductively that the signed bias, shift and mask implement separate floors and that discarded high powers cannot contaminate lower powers. 

The mirrored reversed-moment multiplication extracts exactly degree 23.

**90-bit conversion envelope.** For the downward 90-bit approximation of g_j, the recurrence contracts the previous error and adds less than 2^-90, so 0 <= g_j - g~_j <= j 2^-90 and the total weight perturbation is at most n(n+1) 2^-90 because each factor is at most one. 

Even bounding each computed Chebyshev functional by 3 from mass and the other errors, and including the final 2^-140 floor, the allowance 2^-40 M_* suffices. The final upward dyadic rounding of the common error and of every tail term is safe.

## Independent recheck (zero shared code)

`independent_kg3_recheck.py` is a second exact-integer verifier that shares no code with `verify_kg3_werner.py` and reads only the gzipped certificate. 

It recomputes all 951,160,000 node products from the raw curve coefficients with different fixed-point choices throughout: 90-bit normalized nodes, 224-bit signed lanes, a transposed Chebyshev recurrence at 110 fractional bits, and an exact binomial Legendre conversion with no recurrent rounding of the g_j. 

It prints both the gzip and the decompressed JSON SHA-256 for comparison, and writes all intermediates inside a temporary directory that is removed on exit, so a run leaves the working tree clean.

On the exact same certificate it certifies the stronger bound

    v_c >= 2469087479915483320995285507601187996730806765625 / 3568119415371223530125725194745157784574804592128 > 0.69198566317002088
    K_G(3) <= 3568119415371223530125725194745157784574804592128 / 2469087479915483320995285507601187996730806765625 < 1.4451166451

with c_1 >= 224562422146698368799558440474199/324518553658426726783156020576256 and tail sum <= 20120411896176114855006678074812253/696898287454081973172991196020261297061888. Its error budget differs from the primary verifier's (smaller weight and argument errors, full cubic moments, direct per-level absolute masses), which is where the additional margin comes from. 

Neither proof uses any floating-point diagnostic as evidence for an inequality.

## Checks

* **Three runs of the primary verifier** (`-I -B`, `-I -O -B`, `-I -B -W error`): all three exited 0 with empty stderr and byte-identical stdout, saved as `verify_stdout.txt` (SHA-256 recorded in `SHA256SUMS`).

* **Three full runs of the independent verifier** (`-I -B`, `-I -O -B`, `-I -B -W error`, each rebuilding all intermediates from scratch in a temporary directory): all three exited 0 with empty stderr and byte-identical stdout, saved as `independent_recheck_stdout.txt` (SHA-256 `f2cc3b4bab1329bcdc1a38d29f00aecf515cd9796900b3a5e4d239f9d73491f5`, also recorded in `SHA256SUMS`).

* **Mutations:** 148 of 148 mutants killed, 0 survivors (weights 17/17, structure 3/3, root 11/11, degree 9/9, radii 6/6, cells 20/20, claim 10/10, enclosures 26/26, constants 7/7, purity 8/8, curve validity 11/11, curve coefficients 20/20), saved as `audit_stdout.txt`. 

Scope, stated honestly: the baseline functional is recomputed end-to-end by a full run of the verifier's own analyse() on every execution, and no cache is read or written, so no cached intermediate can be stale. The structure, root, degree, radii, cell, claim, enclosure, constant, purity and curve-validity mutants are decided by the verifier's own functions on the full certificate data. 

The 20 curve-coefficient mutants are subsampled controls, not end-to-end reruns: their effect is evaluated on the degrees n <= 21 only, with every 8th node, replacing the old pair contribution by the new one in the baseline functional. They test the sensitivity of the low degrees, not full recomputation parity.

* **Division check:** the audit instruments every `/` site of the verifier source; path joins use `Path.joinpath()` in both scripts, so every remaining `/` site is a numerical division. 35 static sites, 32 executed, 84,779 calls, all returning Fraction; the 3 unexecuted sites are the `1/claim` displays in `main()`.

* **Input domain checks:** the verifier parses the JSON with duplicate-key rejection and integer-only leaves (booleans, nulls and floats are rejected before any computation), and validates level membership in (0, 1, 2), exact list lengths, positive denominators, frequency, grid, coefficient and degree envelopes before computing.

* No proof assistant was used. The lemmas and both verifiers were additionally reviewed in a separate independent pass; its findings are incorporated in this revision.

## Prior art

See `PRIOR_ART_KG3.md`. 

In short: the improved record (v_c > 0.69198527604950, K_G(3) < 1.445117453523) is cited to the pinned band manuscript at open-physics revision `d198d84246b39ef4d3cf6d444e370ab480f20ee1` and to equation (5) of Hexagon 2612.08251 v1 for the visibility interval; the strict K_G(3) < 1.44705 is cited directly to Porto, Designolle and Quintino (arXiv:2612.28059), while arXiv:2611.22893 (Márton, Bene, Diviánszky, Vértesi) 

quotes it non-strictly. All December 2026 sources are preprints, and the search was date-limited to 30 December 2026.

## Imports

Both verifiers and the mutation audit use only the Python standard library: `ast`, `gzip`, `hashlib`, `json`, `multiprocessing`, `struct`, `sys`, `tempfile`, `fractions`, `math` and `pathlib`. The verifiers use 4 worker processes through the `fork` context.

## Files

`verify_kg3_werner.py` (primary exact-integer verifier), `independent_kg3_recheck.py` (independent exact-integer verifier, zero shared code), `kg3_certificate.json.gz` (the 46-curve certificate), `audit_kg3_mutations.py` (negative controls), `verify_stdout.txt`, `independent_recheck_stdout.txt`, `audit_stdout.txt` (run receipts), `REPORT.md` (this file), `README.md`, `PRIOR_ART_KG3.md`, `SHA256SUMS` (manifest 

covering every file above except itself).

    python3 -I -B verify_kg3_werner.py
    python3 -I -B -W error independent_kg3_recheck.py
    python3 -I -B -W error audit_kg3_mutations.py
    sha256sum -c SHA256SUMS
