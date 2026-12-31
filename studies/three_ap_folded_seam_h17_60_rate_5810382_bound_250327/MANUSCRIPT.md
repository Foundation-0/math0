# A certified folded-seam lower bound for three-term progression-free sets

## Result

Theorem (certified by exact computation). For the two fixed folded-seam
recursions defined below, the per-coordinate spectral radii rho satisfy the
following witness bounds.

| Restricted intercept H | Lower witness | Upper witness |
|---|---|---|
| 0.2821 | 0.5810360 | 0.5810363 |
| 17/60 | 0.5810382 | 0.5810384 |

Consequently r_3(N) >= N 2^-(C+o(1)) sqrt(log_2 N) with

$$C=\sqrt{8\log_2(10^7/5810382)}<2.50326998790.$$

All decimals in this manuscript are exact rationals.

## Benchmark provenance

Behrend (1946) constructed progression-free sets with constant C = 2 sqrt 2, approximately
2.828427. Elkin (2010) improved the lower-order term to a factor (log N)^{1/4}, and Green and
Wolf (2010) gave a shorter proof of that improvement (https://arxiv.org/abs/0810.0732).

Hunter (2024) obtained the first improvement of the constant itself, by a computer-assisted
Behrend-type construction (https://arxiv.org/abs/2401.16106), and Elsholtz, Hunter, Proske and
Sauermann (2024) extended the method to integers and finite fields
(https://arxiv.org/abs/2406.12290).

The transfer from circle constructions to integers by base-Q digits, used in the last proof
section, is the standard digit transfer of these works.

The previously released folded-seam benchmark used the exact rational rate 3629/6250 = 0.58064.
Writing C(t) = sqrt(8 log_2(1/t)), this rate gives C(3629/6250) in the interval (2.50484990840,
2.50484990841), which rounds to the released bound 2.5049.

Our own earlier certified bound was C <= 2.504481, obtained from the rate 0.580733 with
C(0.580733) in (2.50448090869, 2.50448090870); it is recorded in Foundation-0/math0 issue #566.

Two refutations are verified alongside the new bound. First, a universal ceiling of 0.5810363
for every restricted intercept fails, because H = 17/60 with its dependent sheet cutoff admits
the lower witness 0.5810382, which exceeds 0.5810363. Second, the rate 0.5810363 alone does not
give 2.5031, since C(0.5810363) lies in (2.50327752623, 2.50327752624).

Also C(0.581036) lies in (2.50327871650, 2.50327871651).

| Rate t | Certified enclosure for C(t) = sqrt(8 log_2(1/t)) |
|---|---|
| 3629/6250 = 0.58064 | (2.50484990840, 2.50484990841) |
| 0.580733 | (2.50448090869, 2.50448090870) |
| 0.581036 | (2.50327871650, 2.50327871651) |
| 0.5810363 | (2.50327752623, 2.50327752624) |
| 0.5810382 | (2.50326998789, 2.50326998790) |

The last row gives the headline bound C < 2.50326998790 at H = 17/60, with rho
in [0.5810382, 0.5810384].

## Construction and admissibility

Work on a block of s independent circles of circumference one, starting at
state p = 1 in I = [-1/2, 1]. Take open phase intervals and discard ambiguous
phase boundaries. Use deterministic comparisons at state thresholds, including
the specified equality cases. Put

$$b=1.3,\quad g=-0.204,\quad l=-0.025,\quad j=0.131,\quad c=2/3,$$

$$A=-g/6,\qquad B=1/2-b/6=17/60.$$

Set L_0 = 1-2(B-A), c_0 = 3/2-2B, x_0 = c-2(A+j)-L_0, kappa = c-x_0-c_0,
beta = (1/2-kappa)/2, and beta_i = beta kappa^{i-1} for i >= 1.

With one coordinate left, record and accept only the interval (0.08, 0.12).
With two or three left use ordinary rows unless forced. Ordinary rows record
the input representative q in (m(p), C_p), where

$$m(p)=\max(gp/2,\min(bp/2-1/4,0)),\qquad C_p=\min(1/2+bp/2,3/4).$$

For floor M (normally m(p)), use low below M+1/2 and high above. Put
(sigma, o, Z) = (1, 0, 2q-1/3) or (-2, 1/2, 8/3-4q) respectively. Reset to Z
and replace the remaining inputs W_i, renumbered from one, by
sigma W_i + o + beta_i Z modulo one.

With at least four left and no force, choose the largest
h = -0.0165+0.0015i, 0 <= i <= 20, with p >= p_i = (1/2+2h)/b. If none exists
use ordinary. Otherwise set r = 2h-l and record q between consecutive marks

$$l,\quad 1/2+l,\quad 1/2+r,\quad 3/4+l,\quad 3/4+h.$$

Actions in order are low, seam, high, restricted high. The last uses high then
forces a direct low row on (j-2gy, H-2by) for y = q-3/4.

On the seam write q = 1/2+t. Define

$$d=(L_0-2(b-g)t-1/2)_+,\quad L=L_0-2(b-g)t-d,\quad U=(1+L)/2,$$

$$K=2(L_0-H+j)-d,\quad c_t=c_0-2bt-d,\quad T=(x_0+2bt+d+1/3)/2.$$

For the next input w put theta = w+beta(c+2t) and phi = -2w+1/2+beta(c-4t).
Record u = (c_t-phi) mod 1 in (0, U). Since 2T = 1/2+2beta-c_t, the two sheets
satisfy theta = T+u/2+e/2 with e = 0, 1. Sheet one also requires u < K.

Use (a, a', k) = (-0.335-0.45t, -0.19-1.7t, 1.63) below t = 0.012 and
(-0.36+2.8t, -0.235+1.6t, 1.74) above. Set

$$X=2T+u-1/3,\quad Y=2(c_t-u)-1/3,\quad F=\min(a+ku,X),$$

$$E=a'+ku,\quad G=\min(Y,-a-a'-k(2u-1)).$$

For u < L force an ordinary row at F on sheet zero or E on sheet one. Use their common floor
max(m(F), m(E)) except when F <= -0.04, when each uses its own. For u > L resume normal
selection immediately at G.

The tail after w, again indexed from one, becomes sigma W_i + o + beta_{i+1} Z + beta_i R using
the seam parent's low parameters and R = X below L, high and R = Y above, independently of
sheet.

## Verified ranges

Every nonterminal row has floor at least gp/2, cap at most 1/2+bp/2, width in
(0.1, 1) and direct low action below floor plus 1/2 within the row. Restricted
rows use p = -1/3-4y. The ordinary breakpoints are 0, J = 1/(2(b-g)) and
D = 1/(2b). Even C_{-1/2}-m(-1/2) = 0.124. The terminal width is 0.04.

The verifier checks update extrema, 0 < L <= 1/2 < K, and state containment by
affine endpoint or polygon vertex comparisons, splitting at the bend of d and
at the change of (a, a', k). It also checks F < E, and on the separate region
E < J and bF <= gE, hence C_F <= 1/2+m(E). All forced rows have at least two
coordinates left.

The minimum slacks, times 10^12 and floored, are reported per chart and per
row type so that neither pair can be misread:

| H | Minimum ordinary slack times 10^12 | Minimum enlarged slack times 10^12 |
|---|---|---|
| 0.2821 | 13606 | 57423 |
| 17/60 | 2704 | 33570 |

For H = 0.2821 the minimum ordinary slack is 13606 times 10^-12 and the minimum
enlarged slack is 57423 times 10^-12. For H = 17/60 the minimum ordinary slack
is 2704 times 10^-12 and the minimum enlarged slack is 33570 times 10^-12. The
ordinary figure comes from the 5199 grid cells and the enlarged figure from
the 21 levels.

## Excluding a first negative carry

Write the defect in endpoint, midpoint, endpoint order as q_1+q_3-2q_2. Assume
a torus arithmetic progression of the present tails.

Signed obstruction. Three accepted continuations of equal length cannot have state sum <= 0 and
input sum 1/2 modulo one in every coordinate. For nonterminal rows the sum of floors is
nonnegative and the sum of caps at most 3/2. Thus the phase sum equals 1/2. Each phase is below
its floor plus 1/2, so all use direct low, with new state sum zero and unchanged input sum
modulo one.

Iterate to the terminal window, where the sum is below 0.36.

Ordinary rows. With common floor M, caps are at most M+3/4. For defect -1, after subtracting M
the midpoint exceeds 1/2 and the endpoints sum to less than 1/2. For separate floors use M =
m(E), the smaller floor since F < E < J. Then C_F <= 1/2+m(E) forces the midpoint onto sheet
one, and both endpoints are low. Either way the pattern is low, high, low.

The new state sum is twice the defect plus two, hence zero. The remaining input sum becomes 1/2
by the progression and the high offset, contradicting the signed obstruction. A forced direct
restricted row and a terminal row each have width below 1/2, precluding defect -1.

Verified refutation by counterexamples. Dropping the terminal rule fails
already in dimension one. At p = 1 the ordinary phases (0.1, 0.6, 0.1) have
defect exactly -1: all three lie in the row interval (m(1), C(1)) = (0, 0.75),
the two endpoints are equal, and the pattern about the floor is low, high, low.

A non-degenerate triple with distinct endpoints does the same. For epsilon =
1/1000, 1/10000 or 3/1000 the phases (0.1, 0.6+epsilon, 0.1+2 epsilon) have
defect exactly -1, distinct endpoints 0.1 and 0.1+2 epsilon, and all phases
inside (0, 0.75). In every case the state sum after the low, high, low actions
is twice the defect plus two, hence zero, and the phases form a progression
modulo one.

Enlarged rows. For defect -1 the endpoints sum to twice the midpoint minus one. A direct
midpoint is impossible. A seam midpoint forces both endpoints below 2r-l < 1/6. A normal high
midpoint forces both below 1/2+l. A restricted midpoint forces both below 1/2+r and at most one
in the seam since 2(1/2+l) > 1/2+2h.

Two direct endpoints with a high midpoint give the same signed obstruction as before, including
restriction.

Seam midpoint 1/2+t. Direct endpoints s_i sum to 2t. Their states are negative, so their next
phases v_i are direct low in (A+gs_i, B+bs_i). Virtual high at the midpoint gives v_1+v_3+phi =
1/2 modulo one. Thus u = c_t-1/2+v_1+v_3 modulo one, whose right side lies strictly between L
and 1-d by substitution. This forces the high fold and v_1+v_3+c_t-u = 1/2.

Hence the second raw states sum to zero and the effective sum is nonpositive since G <= Y.

Seam endpoint 1/2+t. With other endpoint s and midpoint 3/4+y, one has
s+t = 2y, so s < 2h-l < 1/6. Their next phases v_s and v_y are direct low in
the above and restricted intervals respectively. Virtual low at the seam gives
theta = D' = 1/2-v_s-v_y modulo one. Substitution yields

$$T+K/2-1/2=1/2-B-H+bt<D'<1/2-A-j+gt=T+L/2.$$

Here -0.15 < D' < 0.4 and 0 < T+u/2 < 0.65, so D'-(T+u/2) is only 0 or -1/2.
The latter needs sheet one and u > K, impossible. Thus u < L, sheet zero, and
X = 2D'-1/3. Again second raw states sum to zero and F <= X.

In both mixed cases the virtual parent states sum to zero by the low, high, low
identity. In the tail sum both the beta_{i+1} and beta_i terms therefore
cancel. The single high offset gives the forbidden sum 1/2.

Angular rows. After equal seam outputs t is common. Defect -1 in u implies u_1+u_3 = 2u_2-1 < L
and u_2 > 1/2. Doubling the progression defect for theta gives -1+e_1+e_3-2e_2 = 0 modulo 2.
Thus the effective sum is at most a+a'+k(u_1+u_3)-a-a'-k(2u_2-1) = 0. Parent states sum to 2
and raw child states to 2X(t,0)+Y(t,1/2) = -2 kappa.

Their shifts cancel as 2 beta_{i+1}-2 kappa beta_i = 0, giving the signed obstruction.

Synchronization. Equal records preserve the progression of the remaining inputs. Equal angular
outputs can hide different sheets, but use identical raw transformations. In the separate case
any tied phase across sheets is below both switches. All tied forced phases therefore use the
same branch and reset identically.

This proves synchronization by induction, including equality of the current linear row on the
three affine pieces whenever their prefixes agree.

## Exact volumes and both witnesses

Each fixed-prefix tail map preserves Haar measure by integer multiplication and
translation. Each angular sheet has weight du/2. Let A_i integrate a
continuation over returns to normal selection after i coordinates, i = 1, 2, 3,
at depths at least four. Write P for the witness and P_j for its successive
primitives based at -1/2.

Switch invariance. Put p* = p_20. At a_0 = -1/2, 0, J, D, 1 the code checks min(c+2m(a_0),
c-4m(a_0)) > p*, hence everywhere by affinity. In particular c-4m(-1/2) = c-0.204 > p*. For any
ordinary floor M used here the strip between 1/2 and 1/2+M maps under both updates into [p*,
1], by these inequalities and the checked upper endpoints. Both integrands equal one there.

Even clipped to the row, the two strip integrals equal exactly its clipped length. Hence switch
at 1/2 for integrating P. This identity is only needed on P.

Define

$$R(z)=\begin{cases}P_1(c+bz)/2 & z<0,\\ (3P_1(c)-P_1(\max(-1/3,c-2bz)))/4 & z\ge0,\end{cases}$$

$$W(z)=P_1(2m(z)-1/3)/2.$$

Changing variables on the low and high intervals gives R(z)-W(z) for ordinary
rows, with W evaluated at the floor donor for forced ordinary. The common donor
maximizes W. For E <= D the maximum floor is max(gF, bE-1/2)/2 since F < E. The
former wins only when F <= J, the latter only when E >= J. For E >= D the code
checks F >= 0, so E wins. This proves the polygon split including ties.

For enlarged rows the three values A_i P in order are

$$[P_1(c+2l)-P_1(2l-1/3)]/2+[P_1(c-4r)-P_1(-1/3-4l)]/4,$$

$$\int_l^h\int_{j-2gy}^{H-2by}P(2v-1/3)\,dv\,dy+\tfrac12\int_l^r\int_L^U(1+\mathbf1_{u<K})P(G)\,du\,dt,$$

$$\tfrac12\int_l^r\int_0^L[R(F)+R(E)-S]\,du\,dt,$$

where S = W(F)+W(E) for separate floors and 2 max(W(F), W(E)) otherwise. For
ordinary rows only A_1 contributes.

The certificate generates exact knots and ordinates. Below p_0 use linear interpolation on the
1/6000 grid augmented by J, p_0 and all preimages of jumps p_i under c+bz and c-2bz on the
respective branches. The last ordinate is a left limit. From p_0 onward use right-continuous
steps of the listed heights divided by 10^12. Rounded integer iteration merely proposes the
ordinates.

Exact checks give 0 < P <= 1, nondecreasing with continuous-piece slopes at most 6/5.

For each table row with endpoints lambda and nu the code checks

$$\sum_i\lambda^{1-i}A_iP\ge\lambda P,\qquad \sum_i\nu^{1-i}A_iP\le\nu P.$$

On ordinary cells no jump crosses a primitive argument since 2m-1/3 < 0 and the other crossings
are knots. The absolute second derivative of R-W off finitely many points is bounded by
(6/5)(b^2+g^2)/2 on negative cells and (6/5)3b^2/2 elsewhere by the chain rule. The derivative
is continuous inside each cell.

Thus endpoint slack loses at most this bound times squared length divided by eight, by
comparison with the quadratic of constant curvature. All 5199 cells pass.

For each clipped polygon the code integrates f(z(t,u)) with z affine by the counterclockwise
boundary formula, using primitive f_2 for edge means. It checks equality to the triangle fan
sum of determinant times the second divided difference of f_2 on the three vertex values. That
formula follows by two integrations on the unit simplex, with repeated arguments taken by
continuity.

Primitives of R and W follow by affine substitution through P_3 and matching constants across
breaks.

On bounded Borel triples with sup norm take the positive operator T(f,g,h) = (A_1 f+A_2 g+A_3
h, f, g). The vectors (P, P/t, P/t^2) for t = lambda and t = nu are lower and upper
Collatz-Wielandt witnesses. They are bounded above and away from zero. Iteration and domination
of the unit ball by a multiple of the upper vector bound the spectral radius on both sides by
the norm formula.

Acceptance volumes V_n obey this recursion for n >= 4. At n = 1, 2, 3 they lie between
0.04(0.1)^{n-1} and one. The checked comparisons give by induction

$$\lambda^n P/5000\le V_n\le100\nu^n P.$$

## Transfer to integers

Fix s. Split by branches, wraps, thresholds and affine comparisons. Trim the
finitely many pieces to compact subsets in physical representatives, keeping
total measure mu >= lambda^s/10000. The record vector is affine on each,
triangular with diagonal signed powers of two (the angular row doubles the
current input).

On progression triples fix three pieces and the physical integer defect vector. This is a
compact stratum. Let E_i require equality across all three records through position i. Whenever
E_{i-1} is nonempty the three linear rows at i coincide by synchronization at one such point.
The real phase defect e is therefore constant throughout the stratum.

At that point it is integral by the progression, greater than -2 by the ranges, and cannot be
-1. Thus for psi(q) = (q+1/8)^2 its defect

$$(q_1-q_3)^2/2+2e(q_2+1/8)+e^2/2$$

is nonnegative with equality exactly at a tie.

Weight successive psi by 1, epsilon, ..., epsilon^{s-1} to form a block height. If E_i first
becomes empty, the first i unweighted psi defects have strictly positive minimum sum by
compactness. Their weighted sum dominates that minimum times epsilon^{i-1}, beating the bounded
later terms for small epsilon > 0, uniformly over finitely many strata.

Otherwise all phase defects are identically zero and the height defect dominates
epsilon^{s-1}/2 times squared endpoint record distance.

Use m blocks, d = sm, and least odd Q with Q^d >= N. Map 0 <= n < N to circle coordinates
b_i+n/Q^i for 1 <= i <= d. Independent shifts accept at least N mu^m numbers for some choice.
Integer progressions map to torus progressions. For distinct endpoints take the first i where
Q^i fails to divide their difference.

Earlier inputs agree, hence their current records differ modulo one by a signed power of two
times the input difference, of distance at least 1/Q by oddness. Total height defect is
therefore at least gamma_s/Q^2 for some gamma_s > 0. Bins of width gamma_s/(3Q^2) are
progression-free.

Block height is bounded, giving O_s(mQ^2) bins, so with n_0 = log_2 N and
alpha_s = log_2(1/mu)/s the binary loss is at most
alpha_s d + 2n_0/d + O_s(log n_0). Round sqrt(2n_0/alpha_s) to a multiple of s,
then take limsup in N before sending s to infinity. This gives C(lambda).

## Verification replay

The verifier verify_folded_seam_250327.py uses only integers and Fractions.
Per chart it checks the range identities above, replays 38 multi-coordinate
paths against direct affine tails with nonzero memory entering the seam, and
certifies the spectral witnesses on 5199 cells and 21 levels.

The 38 paths per chart comprise the original eight five-coordinate paths (low or high first
row, then low or high folds on both sheets) plus thirty expanded paths.

The expanded paths exercise deeper fold transitions across both sheets: fold-fold chains of
seven coordinates, low-fold then forced-ordinary then fold chains of eight coordinates, every
chart regime (below the bend of d, between the bend and the change of (a, a', k), and above
it), both sheets at every fold, both fold branches, and the restricted-high branch with its
forced direct low row.

The independent oracle independent_oracle.py shares no code with the verifier. It restates the
raw parameters, rebuilds the witness primitives from the certified ordinate table with its own
integrator, and recomputes the core inequalities, the ordinary and enlarged slack bounds, the
carry counterexamples, the path semantics and the coefficient enclosures.

For the enclosures it uses its own Mercator series with exact tail bounds rather than the
verifier's atanh series.

The mutation suite mutate_folded_seam_250327.py applies ten paired semantic
mutants, five pairs with one mutant per side of each check, and kills all ten
through check failures, with crash_as_kill = 0 and wrong_scorer = 0,
identically under -I -B and -I -O -B.

The carry counterexamples are replayed exactly: the degenerate triple
(0.1, 0.6, 0.1) and the distinct-endpoint triples
(0.1, 0.6+epsilon, 0.1+2 epsilon) for epsilon = 1/1000, 1/10000 and 3/1000,
each of defect exactly -1 at p = 1.

Logarithms in the verifier use 2 sum z^i/i over odd i up to 39 with
z = (x-1)/(x+1), with tail at most 2z^41/(41(1-z^2)). Also
10^(6*563) < 581036^563 * 2^441 and 8*441/563 < 2.5033^2, both checked in
integers.

## Scope and open problems

The certificate bounds the two stated recursions, not the whole parameter
family. World priority, global optimality and identity with earlier lost charts
are not claimed. The parameter search was numerical; every accepted value is
verified exactly. The proofs in prose have not been formally checked.

Open problems: whether some other restricted intercept admits a higher rate;
whether the sheet cutoff can be enlarged; whether the construction can be
formalised in a proof assistant.
