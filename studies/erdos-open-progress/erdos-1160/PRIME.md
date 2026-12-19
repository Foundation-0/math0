# Heugh v5, §§5–6, audit by line

Line numbers refer to `pdftotext -layout` applied to the v5 PDF and numbered with `nl -ba` (1,208 lines; the transcription is not redistributed here), here printed PDF pages 7–14. Program names refer to the files inside the original [version 5 deposit](https://doi.org/10.5281/zenodo.24912759), chiefly `certificates/`. This document audits the author's bounds. It does not use any improvement of the numerical margins in the present project to justify a step in v5.

**Finding.** I found no missing exponent or failed inequality in these sections, conditional on the inputs in §§2–4 and Appendices A, B and E. The delicate cases are the simultaneous use of a relative charge and an endpoint lower bound at lines 513–519, the distinction between marked and unmarked counts at 529–582, and the exact meaning of the positive part in the width-three program. I give the details below. I take standard finite-group and cohomology theorems as mathematical inputs.

Write \(D(d)=d(d+1)/2\), \(J(d)=d(d-1)/2\), \(G_d=|\mathrm{GL}_d(2)|\), \([n;k]_p\) for a Gaussian binomial (default field of size two), \(b(m)=g(2^m)\), \(Q(m)=2m^3/27-4m^2/9\). All bit counts below are base two. “Marking” means an identification of the Frattini quotient with a specified vector space. “Root” means the group modulo its third lower exponent-two central term, encoded by a space of quadratic forms. Put \(w=e-d\) for a group of order \(2^e\), and \(I=G_d/|\Gamma|\) for its number of markings up to automorphisms.

## §5, forms and growth

**372–385.** In rank \(2h>0\) of the alternating polar form, a zero restriction to the radical gives the two nonsingular Arf types on the quotient. A nonzero radical restriction requires \(2h<d\). With this functional fixed, adding a suitable radical vector to each complement basis vector changes every linear coefficient independently, so this gives one type. Polar rank zero contributes exactly one nonzero linear type for \(d\ge1\). The resulting count
\[
 N_d=1+\lfloor(d-1)/2\rfloor+2\lfloor d/2\rfloor
\]
agrees with `binary_counts.py:44–45`. Only positive ranks are needed here.

**386–403.** The automorphism image stabilizes the first-layer space \(F\). For every \(0\ne f\in F\), its entire linear orbit is covered by at most \(I\) translates of \(F\), hence has size at most \(I(2^t-1)\). The union of *all* form orbits satisfying that bound, plus zero, is a common pool invariant under the full linear group. For each root orbit there is a representative containing a chosen first form of one of at most \(N_d\) types. Every ordered completion inside this representative contributes one to the numerator count, and different spaces have disjoint sets of completed bases. Thus dividing by \(\prod_{i=1}^{t-1}(2^t-2^i)\) is valid, including the empty product at \(t=1\). The pool need not be a subspace. Along each counted prefix its span lies in the pool, so at least \(2^i\) vectors are forbidden. If \(I\le2^h\), the pool size is at most \(2^{L+h+t}\) with \(L=\lceil\log_2(2d+1)\rceil\). The denominator is at least \(2^{t(t-1)}/4\) by §2. Alternatively choose the remaining plane modulo the first vector, giving \(N_d[D(d)-1;t-1]\). These give the displayed minimum. `actions.py:24–38` stores pool size minus one, re-inserts the one in each numerator, and rounds the final quotient down, a valid integer cap. `binary_counts.py:55–58` also takes the full Gaussian bound. At \(t=0\) the root is unique.

**405–422.** For \(w=a-d>0\), the first dimension \(t\) is positive. Appendix A with \(s\le t\) and \(\kappa\le J(t)\) gives
\[
 L_t=(w-t)D(d)+t(w-t)(w-2)/2.
\]
For \(w\ge2\) its difference is \(-D(d)+(w-2t-1)(w-2)/2\le (w^2-d^2)/2\le-a^2/10\). Adding the stated root slope preserves a maximum at \(t=1\). At \(w=1\) this is the only possibility. Direct expansion with \(u=d-2a/3\) gives
\[
 L_1-2a^3/27+a^2/18
 =1-5a/6-(d+a/3+1)u^2/2-(7a/6-1)u .
\]
The last two terms together are at most \((7a/6)^2/(2\cdot14a/15)=35a/48\). Thus \(1-5a/48\le0\) at every \(a\ge10\). This proof also bounds all lifts together for a given \((d,t)\), without a separate factor for \(s\).

**424–437.** The mass from §2 at width two is at least \(I2^{d-2t-2w-6}\) if \(D(d)-t\ge2\). Failing the threshold \(4\cdot2^{2a}\) forces \(\log I<a+3w+2t+8\). In the other case \(D(d)-t\le1\), so the unrestricted slope is already the smaller one. For \(2^k\le a<2^{k+1}\) with \(k\ge6\), both \(L,\ell=\lceil\log_2(a+1)\rceil\) are at most \(k+2\le a/8\). Also
\[
 Q(a+2)=2a^3/27-8a/9-32/27\ge2a^3/27-a.
\]
For \(d\ge3a/5\) the slope is at most \(3a+a/8+8\le a^2/10\). Paying \(2a\) bits per core, two bits for a quarter, \(2\ell\) for all labels, \(L+2\) for the first form, and \(a\) for the endpoint deficit fits, since \(a^2/18\ge32a/9>3a+2\ell+L+4\). The elementary object is a singleton and needs no first form.

**438–453.** Dividing by \(a^3\), the first-term bound is \((1/8+2z)z^2\) and the minimum of slopes divided by \(a^2\) is bounded by the one in line 441. For the lifts, \(s\le a\min(x,y)\) and the term \(sJ(w-t)\) is zero if \(w=t\). The tower alternative is \(ad(a-d)/2\) bits. The overhead \((13/4+2z)z^2\) covers \(2a+a+2\ell+2\) bits. In `growth_linear.py:6–24`, each rectangle uses upper endpoints for growing factors, lower endpoints for subtractions, and a nonnegative clamp on terms vanishing at the edge. The program clips \(y_1\) to \(1-x_0\) and \(z_1\) to \(y_1\). The four closed intervals indexed by \(j=0,1,2,3\) cover \([0,1/64]\). `polar.py:37–54` discards only rectangles with \(y_0>1-x_0\), otherwise accepts a positive margin or subdivides all four children. The recorded result has 4,284 accepted rectangles, depth 10, minimum margin \(7183/22649241600\). The **single** \((a+1)^2\) label budget covers low and high ranks together. Paid and unpaid sources each cost at most a quarter, yielding \(2^{2a} b(a)\le b(a+2)/2\).

## §5, source partition and the finite prime checks

**454–464.** If the Sylow \(p\)-subgroup is normal, Schur–Zassenhaus gives the split extension with action into the cyclic \(2\)-part of \(\mathrm{Aut}(C_p)\). The number of homomorphisms is bounded both by its order to the power \(d\) and by the order of the source abelianization, by decomposing that abelianization into cyclic groups. Otherwise, after quotienting by \(O_2(G)\), Burnside's two-prime theorem gives a soluble group with trivial normal 2-core. Its Fitting subgroup must be \(C_p\), self-centralizing, so the quotient acts faithfully inside the cyclic \(\mathrm{Aut}(C_p)\). There is one semidirect product per depth \(0\le j\le v_2(p-1)\). If the odd action on the top of the kernel were trivial, a complement in its inverse image would centralize the kernel by the automorphism-kernel theorem. This would give a characteristic odd Sylow there, hence a normal one in the whole group, excluded. In particular the zero-dimensional kernel top adds no such cases.

**465–478.** For \(j=0\) one has a split extension and can conjugate the image of a fixed generator into one Sylow \(p\)-subgroup of the automorphism group. Its order divides the \(p\)-part of \(G_d\). Removing identity is valid by the previous paragraph. The parameter table is

| \(p\) | \(v_2(p-1)\) | \(f=\mathrm{ord}_p(2)\) | \((2^f-1)/p\) |
|---|---|---|---|
|3|1|2|1|
|5|2|4|3|
|7|1|3|1|
|11|1|10|93|
|13|2|12|315|

Each last entry is prime to \(p\). Lifting the exponent on the factors \(2^{if}-1\) gives \(v_p(G_d)=m+v_p(m!)\) for \(m=\lfloor d/f\rfloor\). The five integer comparisons \(p^{5p}<2^{6f(p-1)}\) and \(v_p(m!)\le m/(p-1)\) give \(|G_d|_p\le2^{6d/5}\). `direct.py:10–24` computes the valuation by repeated division, `actions.py:12–21` verifies the constants, and `prime_audit.py:8–16` checks against the full product from rank 0 through 64. Thus \(4W\le2^{6a/5+3}\le2^{2a+1}\) for \(a\ge64\). The growth lemma and monotonicity apply since every width is at least two.

**481–486.** The test in `actions.py:41–49` for \(p>3\) substitutes \(t,z\le w\) and \(I\ge1\) into §2. Where it fails the full rank cost is used. `binary_counts.py:40–75` takes the smaller of a central-line tree and a sum over root dimensions. Central lines in the Frattini subgroup cannot give the split class, so subtracting one is safe. The tree uses the previous rank count for order halved, with the same generator rank. A cyclic group and an elementary group each give one type. Depth one has exactly the nonzero form types above. The lift sum uses \(s=\min(d,t)\), maximizing both monotone bounds. Known totals are applied only up through exponent nine, with the extra \((9,7)\) cap 1,139 checked in `catalogue.g`. Here the symbol \(B(a,d)\) denotes a number of groups, distinct from the logarithmic bound \(B(a)\) used in §4.

**488–507.** Let \(x\) be a fixed-space cardinality on the dual, including zero. For \(x\ge2^k\), every factor except the last in the independent tuple count is at least its value at \(2^k\), giving the asserted affine lower bound. Otherwise \(x\) is a power of two at most \(2^{k-1}\), and that lower bound is nonpositive. Burnside's lemma and transitivity of the full group give each affine upper bound for the sign count. The trivial orbit count cap is \(2^d\). In `early_three.py:11–42`, write \(M/B=\alpha_d\lambda\), and each upper bound as \(h+bI/n\). Unpaid implies \((Mn-Bb)I<Bhn\). A nonpositive coefficient imposes no cut, otherwise the cap is exactly \(\lfloor(Bhn-1)/(Mn-Bb)\rfloor\). The code handles zero mass by using the unrestricted bound. The index cap is used both for the form pool and, by monotonicity, for sign orbits. A zero index cap omits the stratum. The unrestricted alternative \(2^d B(a,d)\) bounds the entire rank.

**508–520.** Let \(b_d\) denote the actual endpoint rank counts and \(E_d\le b_d\) their class-two lower bounds, extended by zero where appropriate. Frattini kernels preserve rank, so the relative contribution is at most \(\sum\alpha_d b_d\). For \(x\ge\max\alpha_d\), the condition \(A+\sum\alpha_d E_d\le x\sum E_d\) implies \(A\le\sum(x-\alpha_d)b_d\), exactly what is required. In `early_three.py:45–62` all ranks through \(a+2\) enter the denominator, and those above \(a\) have zero reserve. Choosing either 0 or \(2/3\) for each rank minimizes that rank's weighted numerator within the two choices. The output takes the maximum with the largest reserve. The exact tests use \(97/100\) and cover all \(10\le a\le63\), including both endpoints. The two absolute counts used here are justified below.

## §5, the involution and width-three comparisons

**522–532.** On the \(C_3\)-fixed space the complement has Jordan blocks of sizes one and two, giving \(1+\lfloor u/2\rfloor\) possibilities, including the identity. On the moving part the automorphism inverting the 3-cycle is semilinear over \(\mathbf F_4\). The proposed two vectors are fixed since \(\omega^2=1+\omega\) and \(\beta^2=1\). Their \(\mathbf F_4\)-span contains the original vector. Taking a basis from all the fixed vectors proves uniqueness of the moving type. With \(u=d-2r\), \(r\ge1\), there are at most \((d+1)^2\) pairs of multiplicity and Jordan rank, and \(\max(u,r)\le d-1\). The lift cost follows from the soluble argument of lines 656–664 with one generator, and the extension factor is \(2^e\). `three.py:43–55` uses the exact Jordan count. For the split sector there is no involution and one compatible split group per prescribed odd action up to conjugacy.

**535–555.** Work in \(\mathrm{Out}(K)\). Its kernel on the top is a 2-group, so the bound on odd Sylow size applies here too. Once the 3-cycle is fixed, conjugate an inverting involution into a Sylow 2-subgroup of the normalizer of that odd cyclic subgroup. If this conjugation inverts the prescribed 3-cycle, left multiplication of the conjugator by the resulting involution undoes that inversion while retaining the involution. The entire chosen Sylow acts unitriangularly in one basis. Appending a last column to a strictly upper triangular square-zero matrix gives
\[
 I(n,k)=2^k I(n-1,k)+(2^{n-k}-2^{k-1}) I(n-1,k-1)
\]
for feasible positive \(k\), from membership in the image or in the kernel outside the image. Set \(I(n,0)=1\) and impossible ranks to zero. Each summand is bounded by \(2^{k(n-k)}\) times the corresponding predecessor binomial coefficient, giving the claimed estimate by Pascal addition.

A top involution with \(\operatorname{rank}(\beta-1)=k\) has \(d-k\) module generators. Its fixed subspace in \(\operatorname{Hom}(V,L)\) therefore has dimension at most \((d-k)\dim L\). This bound passes to subspaces by inclusion and quotients by the equality of fixed and coinvariant dimensions for one operator. For the elementary abelian kernels of Appendix B, two lifts with square one differ by an element of the fixed space, since their difference is inverted and has exponent two. Counting all such lifts even if they fail to invert the odd element gives a valid upper bound. Summing
\(\binom dk2^{(d-k)(k+w)}\) costs at most \(d+e^2/4\) bits since the factors in the exponent sum to \(e\). Adding \(6d/5\) and \(e\) for the odd generator and the extension gives \(\log U=e^2/4+e+11d/5\).

**557–564.** At width three, the Gaussian ratio gives \(\log(m_3/I)\ge3D(d)-3t-3z-11-d^2\) when \(D(d)-t\ge3\). Failure of \(U\le m_3/8\) forces the bound at 562 by \(z\le w\). Use that conclusion **only under the dimension condition**. For a deficient dimension the finite program uses \(\log I\le d^2\), with an unrestricted root bound. The analytic large-rank range has the requisite dimension. The small-rank analytic argument uses no such index estimate.

**565–582.** Over a splitting field the eigenvalue multiplicities on the dual are \(u,r,r\) for \(1,\omega,\omega^2\). Counting weight-one quadratic monomials gives \(D_0=D(u)+r^2\), and the other two equal dimensions are \(D_1\). Convexity gives the maximum of \(D_0\) at \(r=1\) or \(\lfloor d/2\rfloor\). The first value is \(D(d)-2d+2\). For \(d=2n\) the difference of this bound from the second value is \((n-1)(n-2)\), and for \(d=2n+1\) it is \(n(n-1)\). For \(D_1\) use \(D(d)/2\) when \(d\ge6\). At \(d=2,3,4,5\) the respective maximum \(D_1\) values are \(1,2,3,5\).

The odd action lifts to \(\mathrm{Aut}(K)\) up to conjugation since the inner kernel has 2-power order. On the marked root the prescribed action is unique up to the kernel on the top, again by Schur–Zassenhaus. In each nontrivial third term, central elements of order dividing two form a nonzero invariant elementary abelian group, so one can remove a simple \(C_3\)-submodule. This leaves the top and root unchanged. In the reverse direction, invariant central-extension classes admit an odd lift because compatible automorphisms map onto the odd acting group with kernel \(\mathrm{Hom}(K_*/\Phi(K_*),L)\) for the central elementary layer \(L\). All such lifts are conjugate by that kernel. This justifies recording no extra action multiplicity at a step.

For a root of fixed and moving multiplicities \(t_0,t_1\), \(t=t_0+2t_1\), there are \([D_0;t_0]_2[D_1;t_1]_4\) invariant planes by semisimplicity. At depth \(k\) above the root the inflation dimensions in the two types are \(D_0-t_0,D_1-t_1\) in their own fields. At most \(E=t+\kappa(s,t)+sk\) binary dimensions remain by Appendix A. The two upper costs per binary dimension for a new central layer are therefore
\[
 D_0-t_0+E,\qquad D_1-t_1+\lfloor E/2\rfloor.
\]
For the moving simple the full cost is twice the second expression, since the endomorphism ring has order four. The maximum of the two costs is nondecreasing in \(k\), so summing it over consecutive binary depths covers all choices of layer sizes. `three.py:10–40` uses this rule, \(s=\min(d,t)\), and the Fibonacci count of words of sizes 1 and 2 of total length \(w-t\). This also checks the case \(w=t\), with a single empty word. Taking the crude \(2^{w-t}\) word bound and \(D_i\le D(d)-2d+2\) gives the net saving \((2d-3-t)(w-t)\) in lines 579–580.

The positive part of that saving in `three_bridge.py:42` is legitimate. When it is negative, count all marked groups by Appendix A instead. Given a single prescribed odd top action, each marked group contributes at most one lift of that odd action up to conjugacy fixing the mark, as above. The complement action and extension are already charged separately. In either estimate the polar restriction on the root remains necessary, so the Appendix A saving combines with the lift estimate.

**583–591.** For \(x=d/e\), \(y=t/e\), add the per-mark charge to the common cubic estimate of §4, retaining its \(-t^2\) term and subtracting the net lift saving. Outside the cubic, the terms excluding logarithms and the constant 2 are exactly
\[
 e^2[-x(1-x)/2+(1+x)y-2y^2]+e(3-2x-3y).
\]
Completing the square in \(y\) gives the stated convex quadratic in \(x\), at most \(1/5\) on \([0,3/5]\). Two logarithms cover the top choices and three cover \((d,t,s)\). Subtracting from \(Q(e+3)\) leaves the quadratic surplus \(e^2/45\), sufficient since \(5\ell\le e/4\) and \(e^2/45>4e+8\) from 256 onward, allowing the two bits for the quarter. `three_tail.py:5–14` tests both endpoints in \(x\), the starting inequality and slope, and the initial power-of-two logarithmic ceiling.

**592–600.** At \(d\ge3e/5\), replacing \(t\) by \(w\) in the index cap gives a quadratic term at most \(7e^2/100\) and a linear term \(7e-53d/10\le4e\). Thus the slope is at most \(e^2/10\) since \(L+14\le e/8\). The high-rank inequality yields coefficient \(-1/18+1/4=7/36\) after the unmarked charge, leaving \(1/36\). The bound \(L+6+3\ell\le e/4\) and \(16/5+2/3+1/4<5<e/36\) cover all remaining terms. Both logarithmic bounds hold at \(e=256\) and across each successive doubling, as used in `growth_linear.py:37–42`. The single elementary core needs only the unmarked charge. The total is at most \(1/4+1/8+1/4+1/4=7/8\).

**601–608.** The bridge uses all \(64\le a\le259\), hence \(63\le e=a-1\le258\). `three_bridge.py:12–64` subtracts two bits and the ceiling logarithm of the label count from the strongest integer class-two power exponent. The extra +1 there uses \(G_d\le2^{d^2-1}\). In the non-elementary case \(1\le t\le\min(D(d),w)\), \(1\le s\le\min(d,t)\), \(D(s)\ge t\). The test counts these labels even when that last inequality would omit one. Rank starts at two since there is a moving simple. At \(w=0\) the unique elementary core is charged by the unmarked bound. At positive depth the program rounds \(e^2/4\) and \(11d/5\) upward separately. A negative possible log index or a mass sufficient for all \(I\) markings pays the stratum relatively. Otherwise the program takes the smaller of the unmarked and marked estimates, stopping early when one suffices. The shortcut for zero lift length is the full Gaussian bound. For the marked estimate with lifts the maximum over allowed \(s\) works because the label count already includes \(s\). A largest excess \(\Delta\le0\) therefore gives absolute contribution at most \(2^{\Delta-2}\) times the chosen lower bound. `prime_finite.py:26–31` checks exact divisibility before its shift. Even at \(\Delta=0\) these three sectors cost at most \(1/4+1/8+1/4=5/8\). The analytic proof actually starts at \(e=256\) and thus overlaps the last three finite exponents.

## §6, the remaining small odd parts

**611–622.** A group of order nine is \(C_9\) or \(C_3^2\), and both Sylow subgroups of a group of order fifteen are normal by Sylow divisibility, so the latter group is \(C_{15}\). The relevant automorphism 2-parts are \(2,16,8\) from orders \(6,48,8\). A normal odd Hall subgroup splits off, and its action homomorphism from the Sylow 2-group can be conjugated into one fixed Sylow of the automorphism group. Counting generator images gives the asserted rank charges. Charging these at depth zero just uses their Sylow 2-subgroup as the parameter. It need not coincide with \(O_2(G)\). For all other cases \(O_2(G)\) is used. The soluble inventory and nonsoluble pair in `composite.py:14–17,110–116` agree entry by entry with Appendix E and the earlier `catalogue.log`. At \(q=15\) the additional types \(A_5,S_5\) occur at depths 2 and 3. At primes \(p>3\) the positive depths are \(1,2\) for 5 and 13, and 1 for 7 and 11.

**624–634.** The first module count uses simultaneous conjugation into a fixed Sylow of \(\mathrm{GL}_n(2)\), then counts the images of \(t\) generators. The other count chooses once a cyclic subgroup of index at most two in the domain. A generator acts by a unipotent Jordan matrix, with at most \(2^n\) partitions (bound by compositions, including the empty case). For rank two, its cyclic image is normal in the represented 2-group. In the normalizer of this image a fixed Sylow maps onto the normalizer modulo the centralizer because this quotient is a 2-group. First conjugate the image into that Sylow, then compose with a Sylow element inducing the inverse action on the cyclic image. This preserves the Jordan representative and leaves at most \(2^{J(n)}\) possibilities for the second generator. The two estimates give exactly `composite.py:86–88`, including zero-dimensional modules and trivial Sylow.

**635–655.** Apply the split of the module into two groups of indecomposable summands. The \(N\)-trivial sum is controlled by its Sylow restriction because \(S\twoheadrightarrow H/N\). For the other sum of dimension \(h\), its restriction determines an induced module of dimension \(qh\), in which the original is a direct summand since the index is odd. Every indecomposable on which \(N\) acts nontrivially has dimension at least \(r\). Indeed \(\mathrm{GL}_2(2)\) has order 6, \(\mathrm{GL}_1(2)\) is trivial, and a nontrivial action of the simple group \(A_5\) is faithful while 5 does not divide 168. Krull–Schmidt bounds the eligible subset choices by
\[
 U(q,h,r)=\sum_{i=0}^{\lfloor h/r\rfloor}\binom{\lfloor qh/r\rfloor}{i}.
\]
Labelling repeated indecomposable copies can only overcount. This argument also covers nonsplit indecomposables in characteristic two, without assuming complete reducibility for \(A_5\).

**656–666.** One can prescribe a single representative of every linear isomorphism type on a marked top because the marking itself is allowed to vary. The kernel filtration in Appendix B has elementary abelian quotients \(U_i\) obtained as subquotients of \(\mathrm{Hom}(V,L_i)\), with conjugation action determined by the linear representation. At each step two possible lifts differ by a cocycle. Conjugation in this kernel fixes the marking and changes the cocycle by a coboundary. If \(N\) has odd order, average to make the cocycle zero there. Comparing its values on \(sn\) and \((sns^{-1})s\) shows its values on Sylow generators are \(N\)-invariant. Taking invariants is exact. Also the averaging idempotent on \(V\) commutes with \(H\), so the moving summands have no trivial constituents upon restriction to \(N\). Every nontrivial simple there has the same minimum dimension bound \(r\). An \(N\)-map out of a simple module is determined by one generator, and its image lies in the corresponding isotypic component of \(L_i\). Thus the total dimension of the Hom space is bounded by the largest multiplicity in \(V\) times \(\dim L_i\). Summing gives \(tw\max(u,\lfloor h/r\rfloor)\). If \(h=0\), the preimage of the normal odd Hall subgroup is a direct product by the automorphism-kernel argument, with a characteristic odd Hall subgroup. These groups were counted at depth zero.

For \(A_5,S_5\), kill the restriction of the cocycle to a fixed cyclic group of order five by averaging. For \(A_5\), multiplying the indicated 5-cycle by \((12)(34)\) gives a 3-cycle, so the subgroup generated has order divisible by 30 and must be all of \(A_5\) by simplicity. In \(S_5\) the 5-cycle conjugates \((12)\) to adjacent transpositions. Consequently one other value determines the cocycle. Ignoring relations on that value costs at most \(d\dim L_i\) bits, hence \(dw\) total. This works also when \(h=0\).

**667–677.** For fixed outer action the number of extensions is bounded by \(|H^2(H,Z(K))|\) via the central factor-system difference. Restriction to \(S\) is injective because its index is odd. The center has at most \(e\) binary composition factors, all trivial as \(S\)-modules, so the cohomology long exact sequences give the asserted exponent \(eD(t)\) using Appendix E. Multiplying by the module and lift bounds gives `composite.py:91–107`. For an unmarked group the number of available markings is \(I\). When comparing charges to relative mass this factor cancels, while an absolute count uses the **marked** tower or root bounds. This accounts for both uses of the same mark in the proof.

**679–689.** The relative test in `composite.py:63–83` uses source \(C\) per marking, width \(v\), reserve \(2^{-R}\), and root dimension \(\mu\). It suffices that
\[
 v(D(d)-\mu-v-w)\ge \lceil\log_2(G_d C)\rceil+R+2.
\]
Indeed §2 bounds \(m_v/I\) from below by \(2^{v(D(d)-\mu-v-w)-2}/G_d\), and the test guarantees \(D(d)-\mu\ge v\). The program's integer upper limit on \(\mu\) is the floor obtained from this inequality. It returns zero absolute cost if all layers pass. Otherwise the full tower cost is always valid. The default composite path charges the entire rank absolutely when the full relative test fails. The prime path can leave paid layers out of the absolute count. The coarser root bound maximizes \(\kappa\) and \(s\) before allowing a factor \(2^{\lceil\log_2\min(d,\mu)\rceil}\) for all possible \(s\). The finer one enumerates \(s\) and uses the restriction saving. At \(w=0\) the tower is used if needed. `sum_powers` at 51–55 replaces every term smaller than the shift unit by one such unit and preserves every larger power exactly. Thus its approximation rounds **up**. The budget variable only selects when to stop tightening a valid bound.

The finite coverage and recorded worst bounds are as follows. I checked the sequence of exponents, the order field and the maxima from our replay log of the deposit's unmodified finite prime check (not redistributed). Except for selected exact rows the author's display rounds the final fraction up to a millionth. These are bounds on ratios, not observed group counts.

| Odd part | First \(a\) above 2000 | Last finite \(a\) | Rows | Upper fraction over those rows |
|---|---|---|---|---|
| 3 | 10 | 259 | 250 | \(97/100\) |
| 5 | 9 | 259 | 251 | \(35949/62500\) |
| 7 | 9 | 259 | 251 | \(668189/10^6\) |
| 11 | 8 | 259 | 252 | \(70679/250000\) |
| 13 | 8 | 259 | 252 | \(31421/10^5\) |
| 9 | 8 | 259 | 252 | \(5/16+1/4\) |
| 15 | 8 | 259 | 252 | \(4/8+1/16\) |

For the composite rows `composite.py:119–165` uses \(E(12)\) at \(a=8\), then the largest rank power. The earlier `composite.log` reports minimum floor-log margins of 1 and 3 **after doubling** the absolute contribution. With 5 depths at \(1/16\) or 4 at \(1/8\), respectively, the last two rows follow. `direct.py:27–39` takes only ranks at least three in the wider prime sectors, valid by the nontrivial odd action, and uses \(1/32\) per allowed depth. `prime_finite.py:16–74` uses \(E(a+c)\) through \(a=24\) for those four primes and the rank power thereafter. It pays the action reserve \(1/4\) at all these exponents and only needs an additional absolute charge for that action when \(a<64\). It compares before display rounding. Its 1,256 prime rows include all five prime cases above order 2000 through exponent 259. Together with 504 composite rows there are 1,760 checks. `six_orders.py` is a redundant cross-check of five ternary rows and one §3 row. The largest ternary ratio is at \(a=15\), \(n=98,304\), with the exact fraction
\[
 \frac{34143352099502319088086760409081012744504790185436418425342216038434662739}
 {35206757607407655036109926051107167118205020389790439635308445345962000716}
 <97/100.
\]

**691–702.** At \(a\ge260\), even the deepest quotient leaves \(e\ge256\). All widths lie between 4 and 8. Weighting the binomial sum by \(q^{-i}\) gives
\[
 U\le q^{h/r}(1+1/q)^{qh/r}\le(\exp(1)q)^{h/r}\le2^{3h}
\]
since \(\exp(1)<3\), \(q\le15\), \(r\ge2\). The top costs \(B_t(u)+B_t(h)\) are at most \(d\) or \(d+J(d)\) by superadditivity of \(J\). The lifts cost at most \(dw\) or \(2dw\), and the cohomology at most \(e\) or \(3e\). The maximum inventory is four terms counting the normal Hall action as one, each with at most \(e+1\) possible dimensions. The normal action is bounded by \(2^{4d+1}\), within one such allowance. This proves both \(X_i\), and rank two can occur only from width six on.

**703–708.** At \(d\le3e/5\), the quadratic terms are bounded by \(3dw/2\le3e^2/8\) or \(5dw/2+J(d)\le39e^2/50\). For the second, \(5x/2-2x^2\) is increasing up to \(3/5\) on the domain. The four logarithms cost at most \(e\) bits. Including the reserve and constants gives the stated \(22e/5+8\) and \(32e/5+8\). Subtracting from \(Q(e+4)\) and \(Q(e+6)\) yields the two absolute margins of the paper.

**709–727.** At \(d\ge3e/5\), \(D(d)-2w-16\ge9e^2/50-4e/5-16>0\), enough for the full Gaussian bound and increasing lower estimates over widths 4 through 8. The two differences at minimum width are
\[
 2d^2-ed+6d-9e-24-\ell,\qquad
 7d^2/2-2ed+23d/2-15e-44-\ell.
\]
Their derivatives in \(d\) are positive throughout this range. At the left endpoint use \(\ell\le e/4\). The four margins at 256, in the order absolute 4, absolute 6, relative 4, relative 6, are \(460936/135,1388792/225,159848/25,43764/25\). Every first and second forward difference there is positive. Since the polynomials are quadratic this proves positivity for all larger integers. `cofactor_tail.py:12–80` checks these margins, the width and depth conditions, and all 1,224 low-rank and 824 high-rank parameter combinations at the initial value. Combined relative and absolute charges cost at most \(1/8\) per depth. Thus 9 uses at most \(5/8\), 15 at most \(1/2\), and the wider primes at most \(1/4+2/8\) after adding the action reserve.

**728–758.** The union over odd parts is exhaustive when joined to §§1, 3 and 4. The two unbounded arguments use the finite checks only through explicit recurrences and inequalities. `verify.py:10–21,24–49` dispatches these checks, with Python optimization disabled. The prior replay logs are evidence of the numerical results. The author's verification scripts require assertions enabled and are separate from any new independent implementation. The disclosure about models, machines and review status is author testimony. No expert-review status follows from this audit.
