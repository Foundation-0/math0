# Independent audit of retracing and feedback

Normality of the transport alone allows amplification even under strict damping. The corrected null holds for scaled orthogonal transports, scalar damping and, more generally, when the damping commutes with the row Gram matrix. The [report](NON_NORMAL_RATCHET_REPORT.md) uses the corrected version.

Its matrix results, the [source companion](NS_DEC31_BARE_OPERATOR_SPEC.md) and the [T1-T4 tests](RECURSIVE_WHY_PEEL_RATCHET.md) passed review within the scope below.

## Three matched controls

1. At zero diffusion the retrace is the identity. Alternating the transports $U$ and $U^{-T}$ also gives identity at zero. A fixed post-rotation $Q$ instead leaves $Q$ at zero. For positive symmetric damping the alternating pair is exactly $R^TR$, with spectral radius $\|R\|_2^2$. Holding the original frame fixed gives $R^2$ with spectral radius $\rho(D)^2$.

2. For $0<D\le I$, $R=U^{-1}DU$, write $H=(UU^T)^{-1}$. If $[D,UU^T]=0$, then $H-DHD=H(I-D^2)\succeq0$ and $\|R\|_2\le1$. The positive definite symmetric $U=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$ and $D=\operatorname{diag}(3/4,1/4)$ give $Re_1=(5/4,-1)$ and squared length $41/16$.

   For the shear $s=1$ at $(r,t)=(3/5,1/5)$ both commutators $[D,U]$ and $[D,UU^T]$ are nonzero yet the norm is strictly below one.

3. With $a=5/4,q=1/4,c=0$, drive the graph from rest by a unit step. Gains $1/2,0,-1/2$ give $y_3=13/16,21/16,29/16$ respectively. The open **output** converges to $4/3$ while the hidden mode grows. With reversed sign both grow without bound. With correct sign the output tends to $-4/5$. The first sample is identical in all three cases. Internal stability and suppression of a given frequency are separate tests.

## Sharp uniform tests for every diagonal damping

A fixed damping and a family of dampings pose different questions. In dimension two all three universal questions have short answers. Let

$$
 U=\begin{pmatrix}a&b\\c&d\end{pmatrix},\qquad
 \Delta=ad-bc\ne0,\quad g=bc/\Delta,\quad
 A=\frac{a^2(c^2+d^2)}{\Delta^2},\quad B=\frac{d^2(a^2+b^2)}{\Delta^2}.
$$

Here $g$ is local to this calculation. Let $D=\operatorname{diag}(r,t)$ with $0<r,t\le1$.

| Property for every such $D$ | Necessary and sufficient condition |
|---|---|
| $\lVert R\rVert_2\le1$ | $ac+bd=0$ |
| $\lVert RD\rVert_2\le1$ | $A\le1$ and $B\le1$ |
| $\rho(RD)\le1$ | $-2\le g\le0$ |

**One pass.** By continuity the property includes the limiting coordinate projections. An idempotent contraction has perpendicular image and kernel, since $\|x\|\le\|x+sy\|$ for all real $s$ whenever $x$ is in the image and $y$ in the kernel.

Thus $U^{-1}e_1$ and $U^{-1}e_2$ are orthogonal, equivalently the rows of $U$ are orthogonal. The converse follows from the commuting metric test. This argument also works in higher dimensions using every coordinate projection.

**Two passes.** Put $M=RD$. Multiplication gives

$$
 M=\begin{pmatrix}r^2+gr(r-t)&bd\,t(r-t)/\Delta\\
 -ac\,r(r-t)/\Delta&t^2-gt(r-t)\end{pmatrix}.
$$

At $(r,t)=(1,0),(0,1)$ the squared norms are $A,B$ respectively. For sufficiency, use $\det M=r^2t^2$ and expand $1-\|M\|_F^2+(\det M)^2$ to get

$$
 \det(I-M^TM)=(1-r^4)(1-t^4)
 -(r-t)^2\big((A-1)r^2+2grt+(B-1)t^2\big).
$$

Since $(1+g)^2\le A$, the pair of bounds forces $g\le0$ and the displayed determinant is nonnegative. The squared singular values have product at most one, so neither can exceed one.

**Spectrum.** At $(1,0)$ the eigenvalues are $1+g,0$. Conversely, if $-2\le g\le0$ then

$$
 -(1+r^2t^2)\le -(r^2+t^2)+4rt\le
 \operatorname{tr}M=r^2+t^2+g(r-t)^2\le r^2+t^2\le1+r^2t^2.
$$

This is exactly the two-dimensional spectral test. Both implications down the table are strict. The rows of $\left(\begin{smallmatrix}0&1\\-1&1\end{smallmatrix}\right)$ are not orthogonal yet $A=0,B=1$. A nonzero upper unit shear has $g=0$ yet $B>1$.

If both diagonal entries are required to be strictly below one, continuity gives the same classification. The zero and unit endpoints in the necessity arguments are only limiting probes.

## Independent verification methods

The [oracle](verify_ns_ratchet_independent.py) was implemented from the mathematical statements before inspecting the primary program. Each runs alone with no project imports, shared routines, shared test data files or external packages. Their outputs intentionally describe different tests. Byte parity is checked across modes for each program separately.

| Claim | Independent check |
|---|---|
| A1-A2 and C4 | Write a planar real map as $z\mapsto u z+v\bar z$. Its norm is $\lvert u\rvert+\lvert v\rvert$ by alignment of phases. Compare to one by checking the sign before squaring. Test 1,300 shear triples and dual returns, including four nontrivial equalities. Check 2,600 rotations. Test the cotangent pairing on basis vectors. |
| Uniform table | All 496 invertible integer frames with entries from $-2$ through $2$, each with seven probes including both limiting corners. The three properties hold for 80, 248 and 456 frames respectively. |
| A3-A4 | Check the one-pass peak in $\mathbb Q(\sqrt6)$ after squaring. Differentiate the squared Frobenius norm of the determinant-one normalization in both orders. The two polynomial identities in the report have degrees at most eight in $z$ and three in $k$. The $9\times4$ grid proves equality by interpolation. Check both sides of the forward peak bracket and the delayed gain in reverse order. |
| A5 and C3 | Execute 13,640 modular traces, including negative shears. Use Cayley-Hamilton reduction of the correcting polynomials on all 32,768 matrices modulo 16 idempotent modulo two. Every ordered pair of corrections lifts to an idempotent. Each exact tilted projection remains fixed. |
| B1-B2 | Assemble the six-node Dirichlet system from the edges and solve both boundary probes by elimination. Check 225 drop pairs and collapse under equal contacts. For 2,157 feedback triples solve $P-M^TPM=I$ on symmetric matrices. Exactly 173 have a positive definite solution. For those, solve the steady and period-four responses directly. |
| B3 and C1-C2 | Feed the measured drops through the actual first coordinate of the retrace. Check the metric bound and all 2,080 intervals through 64 ticks by maximizing each linear functional over the input cube. Check 128 histories in a redundant realization with an invisible doubling mode. |
| Companion tests | Enumerate six full Hankel kernels where the same determinant valuation allows distinct precisions. Compute the exact error for twelve windows of a positive delay mixture using the signs of the translated interval weights. |

For the stability check a stable $M$ gives the unique solution $P=\sum_{j\ge0}(M^j)^TM^j$. The equation forces each eigenvalue inside the disk if $P$ is positive definite. Thus a singular linear system cannot hide a stable case. For the interval check the maximum over input histories is the sum of the absolute impulse coefficients of that interval.

The all-horizon bound of 44 still needs the metric argument in B3. If $c$ differs from $(1-a)/g$ by $\epsilon$, the stable unit-step limit is $-g\epsilon/(g-L)$. The positive lower bound on the magnitude in B2 applies with $c=0$ only.

The three initial impulse coefficients of the relative transfer already force mean squared magnitude at least $1+g^2/(1+a^2)$ for every $c$.

## Source audit

All locations below use the [upstream texts](https://github.com/openai/math/tree/main/preprints/) and the file key in the companion. I checked the report and companion against the cited statements and local estimates. There are 48 distinct marked label strings across 49 source locations.

The repeated label `thm:main` refers separately to Navier-Stokes I and Vacuum I. The 56 TeX files have collection digest `0546bb502c2b6185fe2d5357701c99941a47b4a6f24a77f745a2d0bfc5e05aab`. To reproduce it, sort by relative path components from the preprints directory.

For each file concatenate its lowercase SHA-256, two spaces, the relative slash-separated path and a newline. Hash the concatenation as UTF-8 with SHA-256.

| Source | Checked lines and decisive restrictions |
|---|---|
| Navier-Stokes I | 127-156, 204-258, 357-457, 558-620, 839-953, 1007-1112, 23146-23153, 27854-27931. The projected pullbacks surround **nonlinear** evolution. The pause $t_k=k^{-7/4}$ gives both return errors of order $k^{-1/8}$ because $r=k^{-1/4}$ and $\lambda=k^{-1/2}$. |
| II | 79-182, 300-319, 335-460, 39019-39175. Fixed balls permit small exterior forcing. The joint trial matches specified finite lists to $O(n^{-A})$ with incidents fixed under variation. |
| III | 70-96, 102-405, 427-512, 1191-1295, 1780-1841, 21072-21085. At frozen launch the estimate is in the subinterval primitive norm. The jump is $M/n^2$, the sharp-transition generator is proportional to the matrix in the companion, and $l^2\tau^2e^\Lambda=1$. The chamber for exact local control may depend on the measurement list. |
| IV | 53-88, 142-156, 207-222, 265-492, 692-712, 1053-1070, 1103-1110, 1194-1293, 3107-3164, 15469-15509, 20016-20067. The installed implication uses zero residuals and unit-budget joint tests. Closure must be uniform over finite prefixes. The whole-space finite lifespan and unique first site on $H^3_\sigma,L^\infty_\sigma$ balls, and the $L^3_\sigma$ extension, are source statements. Compact support and moment conditions apply to the center. |
| V | 76-82, 93-157, 182-210, 231-307, 328-344, 374-428, 440-491, 2916-2967, 2999-3031, 3114-3126, 3289-3302, 6839-6853. Viscosity-one profiles are continuous in $L^4_\sigma$. A finite list can be prescribed at one datum for arbitrary returning classes. Persistence on a ball requires local constancy and $q=0$. |
| Vacuum | I 229-306, 2077-2149, 2521-2533, 2686-2721, 5151-5175, 17903-17917 and 17932. IV 119-139, 206-255, 495-515. V 218-255. VI 137-147 and 224-270. Changing focus separation can reverse the sign. The loss of one tenth of a derivative in I differs from the one-order fixed-inflow estimate in IV. The prescribed quadratic coefficient is projected. At the second threshold in VI completeness still permits visible unbounded curvature. |
| Arithmetic tensor curve | Guide 205-260, 583-586, 623-650, 759-822. VII 445-460, VII.A 298-321 and 2709-2717, VII.B 262-295, XI 406-446, XVI.B 501-533, XXV 414-435, XXIX 376-421. Fixed-point differences contain additional information beyond traces. The one-prime comparison needs an entire action. The shared periods theorem retains selected systems in an exhaustion. |
| Newtonian | II 98-126, III 110-156, 408-464 and 3898-3911, IV 121-159, 188-212, 428-470, 493-504, 1445-1502 and 1512-1546, V 165-183. The symplectic target receives finite-accuracy approximation. Cell indices are exact on a success set. The scratch promise starts at zero. The uniform volume lower bound comes from the simultaneous signals proposition. The remaining-mass bound suffices for the specified approximants. |
| Register and quotient references | Borrowed registers 11-31 and 95, operator atlas 15-28. The unary defect uses a specified readout. The compensated commutator is an identity over the indicated ring. A collision of full live states prevents deterministic recovery of distinct required originals. |

**Heat deduction.** In I the scaled oscillation is $O(\lambda r)$ after gradient removal. At time $t=mk^{-7/4}$ its periodic primitive costs $O((1+t^{-1/2})/k)$ after return. For the horizontal mean the gradient subtraction in the companion saves a factor $r$ by integrating the composition difference along the displacement path.

This uses $\lambda kr^2=1$. Thus the stated $O(k^{-1/8})$ error through $m\le k^{13/8}$ and lower bound through $m\le c_0k^{7/4}$ are consistent. The compactness argument uses localized positive-time heat kernels, followed by the spectral subspace dimension argument on a fixed seed space.

The curl test forces the two displacement points to coincide and then forces the Jacobian to be orthogonal. These are deductions for the linear heat proxy. Realizing the inverse adjoint as another compactly supported projected displacement fails except at the identity.

**Finite lifts.** The profinite quotient $(\mathbb Z_p\oplus\prod_{n\ge1}\mathbb Z/p^n)/\mathbb Z_p(p,-\mathbf1)$ is the common-residue example of curve XXV 42847-42859. Send $(c,v)$ to $(c\bmod p,(c+pv_n\bmod p^{n+1})_{n\ge1})$.

The map is onto by choosing a lift of the common residue, and its kernel is precisely the displayed relation. Finite-support torsion is dense in the residue kernel. Every continuous integral functional therefore factors through the residue field and vanishes.

The cyclic group of order $p^{N+1}$ is a single-coordinate quotient. Keeping all coordinates through that order can retain extra torsion.

**Formal scope.** Static inspection confirms the cited comparator placeholders, including the definition at line 454 of the velocity comparator, and separate proof declarations. The staged subtree has 4,425 files and 1,658,494 lines.

Traversing imports from the Millennium module reaches 3,237 of these files and 460 distinct direct imports of project modules outside the staged tree. The sole returning-profile module reached is the auxiliary `Locking.Engine` interface.

The additional 505-module transitive count is from the separate dependency audit. No kernel replay or independent verification of the full analytic proofs is claimed.

**NO_FORCED_LINK.** The finite results neither establish a fluid singularity nor supply the required physical frame changes. The quarter-frequency test concerns the specified recurrence. Clean scratch, arbitrary borrowed data and restoration of an idempotence residual have different contracts.

A permutation of sites preserves the counting norm on the full field even when its two-coordinate real matrix expands. No inference performance, motivic fullness, identification with absolute shtukas or gravitational implementation follows from matching a scalar rule or a matrix statistic.

## Replay record

Both programs ran in separate empty directories in each of the three modes listed in the [receipt](STUDY_RECEIPT.md). Each returned success with identical bytes across its three runs, zero bytes of standard error and no cache or other generated file. Source inspection found no bare assertions or inexact literals.

| Program | Output bytes | SHA-256 of output |
|---|---:|---|
| Primary | 871 | `b6e2c4c94f0adbea2b65e0baf81358fdbdc3a6d2dc63c700ad3016a524f22277` |
| Independent | 709 | `f19c4e2115b6d98d162928c932928a2dd3f263151efb3ad4ee567aecdf04726c` |
