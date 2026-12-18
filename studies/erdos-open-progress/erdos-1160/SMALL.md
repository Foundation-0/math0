# A quantitative comparison for each odd part below 17

This proof is for \(n=2^a q\), \(q=3,5,7,9,11,13,15\), at the least endpoint \(m=a+c\ge13\), \(c=\lceil\log_2 q\rceil\). It uses the structural results proved in [ROOTS.md](ROOTS.md) and [PRIME.md](PRIME.md), without the conclusions of the v5 numerical comparisons. The calculations in this file specify the two implementations. The stated fractions are convenient uniform bounds. The machine outputs record the exact numerator and denominator digests and finer bounds where applicable.

## Notation and counting rules

Use binary logarithms, \(D(d)=d(d+1)/2\), \(J(d)=d(d-1)/2\), \(G_d=|\mathrm{GL}_d(2)|\), and \([n;t]\) for the Gaussian binomial over the binary field, zero when infeasible. Put
\[
 E_d(m)=\left\lceil [D(d);m-d]/G_d\right\rceil,\quad E(m)=\sum_{d=1}^m E_d(m),
 \qquad P(m)=\max_d\{(m-d)(D(d)-m+d)-d^2+1\},
\]
where the maximum uses \(1\le d\le m\), \(0\le m-d\le D(d)\). At the endpoint the actual rank totals \(b_d\) satisfy \(b_d\ge E_d\). Also \(b(m)\ge2^{P(m)}\), using \(G_d\le2^{d^2-1}\).

For a 2-core \(K\) of order \(2^e\), rank \(d\), set \(w=e-d,\ D=D(d)\). Here "core" can also designate a chosen Sylow group in the normal odd sector. Write \(t=\dim\Phi(K)/K_3\), \(K_3=\Phi(K)^2[\Phi(K),K]\), \(s\) for the least detecting dimension. In formulas that only increase with \(s\) we use \(s_*=\min(t,d)\). At \(w=0\) there is just \(t=0\), otherwise \(1\le t\le\min(w,D)\). Write \(\ell=w-t\), \(\kappa(s,t)=\min(J(t),\lfloor2st/3\rfloor)\). A marked root is a \(t\)-plane of quadratic forms. Its number of descendants is bounded by
\[
 2^{\ell(D+\kappa(s,t))+sJ(\ell)}.
\]
The unmarked bound per unmarked root is the same. If the top automorphism image has index \(I\), there are \(I\) marked versions. At width \(v=m-e\), the relative mass assigned to the core is at least
\[
 I\, [D-t;v]/(G_d[w+v;v]).
\]
The sum of these masses at one depth is at most \(b(m)\), and at a fixed rank at most \(b_d\). Thus the factor \(I\) pays for converting a per-mark estimate to an unmarked source estimate. Different depths get separate reserves.

## 1. Normal ternary actions for \(11\le a\le63\)

Take \(e=a\). We use three additional restrictions.

**Actual orbit sizes.** For rank zero of the polar form there is one nonzero orbit of size \(2^d-1\). For each polar rank \(2h>0\) let
\[
 A_h=[d;2h]\ G_{2h}/\prod_{i=1}^h 2^{2i-1}(2^{2i}-1).
\]
Choose the radical, then a nonsingular alternating form on the quotient. The product in the denominator counts symplectic bases for one such form by choosing a nonzero first vector, a partner pairing to one, and recursing on the orthogonal complement. For each alternating form the Arf types of refinements vanishing on the radical have counts \(2^{h-1}(2^h+1)\) and \(2^{h-1}(2^h-1)\), since one symplectic pair has three choices of Arf zero and one of Arf one and orthogonal sums add the invariants. The further type has count \((2^{d-2h}-1)2^{2h}\) when \(d>2h\). The shears in [PRIME.md](PRIME.md) give transitivity in this last type. Multiply the displayed refinement counts by \(A_h\) for the actual orbit sizes. In the second implementation, bordering an alternating matrix of rank \(2h\) by a row and column keeps its rank for precisely the \(2^{2h}\) column vectors in its image, and otherwise increases it by two. This yields the same list independently. Its sum is \(2^D-1\).

**Lifts outside inflation.** Suppose \(X\) is obtained by adding a central line inside \(X_3\) above a predecessor \(Y\) of the same root. No class inflated from the top of \(Y\) can occur. Indeed such an extension is the pullback of a central line extension of an elementary abelian group. Projection to that extension is injective on the line, yet kills \(X_3\) because the extension of the elementary abelian group has trivial third term. This contradicts inclusion of the line in \(X_3\). The inflation subspace has dimension \(D-t\) at every step. In this section replace the descendant bound by
\[
 L(d,w,t)=\prod_{k=0}^{w-t-1}\left(2^{D+\kappa(s_*,t)+ks_*}-2^{D-t}\right).
\]
Empty products are one. Every descendant has a suitable last line, so multiplying these upper bounds does not require a canonical choice of line.

**Subspaces inside the root.** Let \(T(e,d)\) here denote a *count*, and \(N_d\) the number of nonzero form orbits above. Set \(T(d,d)=T(e,1)=1\). Use the known caps \(b(e)\) through \(e=9\), and \(T(9,7)=1139\) from the rank census in our replay of the deposit's unmodified `catalogue.g` (GAP 4.16.1, SmallGrp 1.7.0). For \(w>0\) and \(d>1\) take the minimum, subject to these caps, of
\[
 (2^{D+\min(d(w-1),J(w-1))}-1)\,T(e-1,d),\quad
 N_d\sum_{t=1}^{\min(w,D)}[D-1;t-1]L(d,w,t).
\]
The first term peels a nonzero Frattini class. The second moves one nonzero form to an orbit representative before completing the space. For a \(t\)-plane choose an \(i\)-subspace, move it to an orbit representative, then count completions in the quotient. Every \(i\)-plane gives a class-two root of order \(2^{d+i}\) and rank \(d\), so the number of unmarked \(t\)-planes is at most
\[
 U(d,t)=\min_{0\le i\le\min(t,\max(1,9-d))} T(d+i,d)[D-i;t-i].
\]
The chosen limit on \(i\) is only a computational convenience. This is where the 512 catalogue information helps at much higher orders.

**Payment.** For each \(a\), let \(p=32\) if \(a=15\), \(p=12\) otherwise. Consider separately \(\alpha=0,1/p\) at each rank. Write
\[
 \lambda=[D-t;2]/(G_d[w+2;2]),\quad
 S(I)=\left\lfloor\min\left(2^d,\min_{1\le j\le d} 2^{j-1}(1+I/G_j)\right)\right\rfloor.
\]
The second expression bounds the number of normal sign actions up to isomorphism by the independent-tuple argument of [PRIME.md](PRIME.md), lines 489–507. Any unpaid core satisfies \(\alpha\lambda I<S(I)\). Let \(H\) be the largest nonnegative integer at most \(G_d\) satisfying the relaxed strict inequalities against all the **unrounded** lines, or zero if no positive integer qualifies. A positive slope difference gives the ceiling of the intercept divided by the difference, minus one. A nonpositive slope difference imposes no restriction. Use \(H=G_d\) for zero payment. At \(H=0\) the contribution is zero.

For \(t>0\), retain exactly the orbit sizes at most \(H(2^t-1)\). Put \(N\) equal to their number and \(M\) equal to one plus their sum. The root count is bounded by
\[
 R=\min\left(U(d,t),\left\lfloor N\prod_{i=1}^{t-1}\frac{M-2^i}{2^t-2^i}\right\rfloor\right)
\]
when \(M\ge2^t\), and zero otherwise. The restriction follows because the orbit of each constituent is covered by at most \(I\) translates of the plane. In counting ordered completions it suffices to consider prefixes extendible to such a plane. Their entire span lies in the pool, so the subtractions are valid. At \(t=0\) take \(R=1\).

Bound the unpaid rank cost \(A_d(\alpha)\) by the smaller of \(2^d T(a,d)\) and \(\sum_t R S(H)L(d,w,t)\) with the respective \(H\)'s. The normal contribution including its relative payment is thus at most \(\sum_d (A_d(\alpha_d)+\alpha_d b_d)\). Choose \(\alpha_d\) minimizing \(A_d(\alpha)+\alpha E_d(m)\) and use zero beyond \(a\). This comparison never pays the same absolute budget twice.

## 2. Both other early ternary sectors

For \(e=a\) count moving \(C_3\) actions, and for \(e=a-1\) count the extensions with quotient \(S_3\). For each \(2\le d\le e,\ 1\le r\le\lfloor d/2\rfloor\) write \(u=d-2r,\ D_0=D(u)+r^2,\ D_1=(D-D_0)/2\). For each \(t=t_0+2t_1\) there are at most \([D_0;t_0][D_1;t_1]_4\) marked invariant roots. The equivariant lifting argument in [PRIME.md](PRIME.md), lines 565–582, gives two possible kinds of steps. We sum over actual step lengths instead of multiplying the worst case by the number of words. Start a vector with \(f_0=1\), other entries zero. In increasing order \(0\le k<\ell\), put \(\eta_k=t+\kappa(s_*,t)+s_* k\) and add
\[
 f_k 2^{D_0-t_0+\eta_k}\ \text{to }f_{k+1},\qquad
 f_k 2^{2(D_1-t_1+\lfloor\eta_k/2\rfloor)}\ \text{to }f_{k+2}
\]
when the destination is at most \(\ell\). The extra dimension can supply at most \(\lfloor\eta_k/2\rfloor\) additional moving copies. Multiplication by two in the exponent counts the choices over \(\mathbf F_4\). The recurrence covers every word by its last step. Multiply the root count by \(f_\ell\), and for \(S_3\) also by
\((1+\lfloor u/2\rfloor)2^{e+w\max(u,r)}\).
The complement, cocycle and extension factors are justified at lines 508–532 and 656–668 of the audit. Sum all these bounds to give \(A_*\).

For \(x\ge1/p\), a sufficient condition is
\[
 A_*+\sum_{d=1}^a \min_\alpha(A_d(\alpha)+\alpha E_d(m))\le x E(m).
\]
Indeed each \(b_d-E_d\ge0\) incurs at most \(x(b_d-E_d)\) in additional payment. The two integers hashed in [early.txt](early.txt) are \(p\) times the left side and \(pE(m)\). The displayed integer is the quotient rounded **up** in billionths. It measures the criterion, so the upper fraction for the group count must also be at least \(1/p\). Both implementations verify \(x=1/11\) throughout and \(x=54/1000\) when \(a=15\). At \(a=15\) the criterion gives 53,368,288 billionths and the maximum relative payment is \(1/32\). In particular the earlier trial with \(1/10\) relative payment and a smaller absolute term could not by itself certify 4 percent.

## 3. Uniform marked count and the later ternary exponents

Use \(T_0(e,d)=\sum_{k=0}^{w-1}(D+\min(dk,J(k)))\) for the **logarithmic** marked tower of v5. For \(w>0\) define
\[
 r_0=\min\{i:D(i)\ge t+2\},\quad
 B=\max(0,J((d-2r_0+2)_+)-t-2).
\]
For each detecting dimension the log marked count is bounded by
\[
 F(d,w,t)=wD-t^2+2+
 \left\lfloor\max_{0\le s\le s_*}
 \left(\ell\min(J(t),2st/3)+sJ(\ell)-B(s-r_0)_+\right)\right\rfloor.
\]
This is precisely the Appendix A estimate with a continuous relaxation before taking the floor of the **integer exponent**. The identity \(J(d-2k)=J(d)-k(2d-2k-1)\) holds in the allowed range. Outside it the saving is zero. The slopes can drop only at \(r_0\) and \(3(t-1)/4\). Checking those clipped breakpoints and \(s_*\) suffices, since the initial slope is nonnegative. Oracle A evaluates the corners with \(4s\) integral. Oracle B integrates only the positive slopes up to the endpoint. Thus a whole marked rank costs at most \(2^{M(e,d)}\), where
\[
 M(e,d)=\min\left(T_0(e,d),\max_t F(d,w,t)+\lceil\log_2(w\min(w,d))\rceil\right).
\]
There are at most \(w\min(w,d)\) labels \((t,s)\). At \(w=0\) put \(M=0\).

**Prime actions from 64.** The normal and depth-zero sectors together cost at most \(2^{6a/5+1}b(a)\) by the prime valuations of [PRIME.md](PRIME.md), lines 465–478. Since \(6a/5+9\le2a+1\), the growth lemma pays these from \(b(m)/256\), for all five primes.

**The finite \(S_3\) comparison, \(64\le a\le259\).** Set \(e=a-1,\ v=3,\ m=e+3,\ L=\lceil\log_2(2d+1)\rceil,\ l_e=\lceil\log_2(e+1)\rceil\). For each rank \(2\le d\le e\) use
\[
 R=\lceil e^2/4\rceil+e+\lceil11d/5\rceil,\qquad
 C=e+(d-1)w+2\lceil\log_2(d+1)\rceil.
\]
These are the unmarked and per-mark costs in bits of lines 522–555. For \(w=0\) use \(R\) absolutely. Otherwise take \(T=3(D-w-t)-11-d^2\). If \(T>R+6\) or \(T\ge C+6\), charge relatively at most \(1/64\) of the assigned mass, since the latter is at least \(I2^T\). Either test implies \(D-t\ge3\). Otherwise an unpaid core has log index at most \(i=\min(d^2,R+6-T)\). For \(D-t<3\) this expression gives \(d^2\) automatically. Compare the smaller of the two bounds
\[
\begin{split}
 R+\min(t(D-t),tL+(t-1)i)+2+\ell(D+\kappa(s_*,t))+s_*J(\ell),\\
 C+F(d,w,t)-(2d-3-t)_+\ell
\end{split}
\]
with \(P(e+3)-3l_e-6\). The first counts unmarked roots, the second uses the equivariant saving proved at lines 565–582. The unmarked estimate covers all \(s\), and the marked one is valid per \(s\). Each label therefore costs at most the tested maximum, with at most \((e+1)^3\) labels. All 196 exponents pass, including the elementary case. This pays the absolute part with another \(1/64\).

**The \(S_3\) tail.** From \(a=260\), \(e\ge259\). Use the proof of lines 557–600 with relative threshold \(1/64\) and absolute reserves \(1/64\) each for low and high ranks. The unpaid index ceiling increases by three bits. At high rank its root slope is at most \(7e^2/100+4e+L+17\le e^2/10\) already at \(e\ge256\), since \(L\le e/8\). Thus the same high-rank lemma applies. The remaining expense is bounded by \(5e\), since
\[
 (16/5+2/3)e+L+3l_e+10\le 5e .
\]
At low rank the calculation with the smaller absolute reserve needs \(e^2/45>4e+12\). These and \(e^2/36>5e\) hold from 256, with increasing margins. The logarithm estimates follow on each dyadic interval from its left endpoint. The total for all three sectors is at most \(1/256+3/64=13/256<1/11\). This proves the ternary row.

## 4. Inputs for the other six odd parts

For primes \(q=5,7,11,13\), the positive complement depths are \(1\le j\le\nu_2(q-1)\) with one quotient each. For 9 and 15, here is a direct check of the inventories, independent of the GAP enumeration. For soluble \(H\) with \(O_2(H)=1\) the Fitting subgroup is odd and self-centralizing in the sense \(C_H(F)\le F\). A proper nontrivial odd divisor of 9 or 15 would give only \(C_3\) or \(C_5\), whose automorphism groups have 2-power order. This would leave an impossible odd factor in \(H/F\). Hence \(F\) has order \(q\), is abelian, and \(H\) splits with a Sylow 2-subgroup acting faithfully. Its conjugacy type as a subgroup of \(\mathrm{Aut}(F)\) suffices.

* For 15 the automorphism group is \(C_4\times C_2\). It has three subgroups of order two, two cyclic subgroups of order four, one four-group and itself. The nonsoluble cases are \(A_5,S_5\) by the short simple list and the outer order in [CHIEF.md](CHIEF.md). Their Sylow ranks are two.
* For 9 the cyclic Hall group contributes the trivial subgroup and one of order two. For \(C_3^2\), a Sylow of \(\mathrm{GL}_2(3)\) is \(\langle x,y\rangle=C_8\rtimes C_2\), by multiplication in \(\mathbf F_9\) and Frobenius, with \(yxy^{-1}=x^3\). Involutions are either \(-1\) or have distinct eigenvalues. Cyclic order-four groups are conjugate because their generators have irreducible polynomial \(X^2+1\). A four-group is diagonalizable simultaneously. An order-eight subgroup is either \(\langle x\rangle\) or generated by \(x^2\) and \(x^i y\) with \(i\) even or odd. Finally the whole Sylow is unique up to conjugacy. This proves the needed upper bounds, including the cyclic-index-two property.

The soluble ranks with repetitions by increasing depth are
\[
\begin{array}{c|ccccc}
 q &0&1&2&3&4\\\hline
 9&0,0&1,1,1&1,2&1,2,2&2\\
 15&0&1,1,1&1,1,2&2& -
\end{array}
\]
For 15 add one nonsoluble rank-two term at depths 2 and 3. For each composite also include the normal odd Hall contribution at depth zero. This means overcounting is harmless if a group has two descriptions.

**Stronger prime dimension restriction.** For a positive prime depth the moving part of the top has dimension a multiple of \(r=4,6,10,12\) for \(5,7,11,13\), respectively. In the cyclic group of order \(q\) each nontrivial simple over \(\mathbf F_2\) has dimension \(\mathrm{ord}_q(2)\), by the Frobenius orbit of a primitive root. At 7 there are two such orbits of size three, interchanged by the inverting involution. They occur equally often in any \(H\)-module, so each has multiplicity \(h/6\) in a moving space of dimension \(h\). In all cases the dimension constraint holds for each moving indecomposable and the multiplicity of each simple in that space is at most \(h/r\). This justifies changing both the induction count and the lift factor in the §6 proof. The use of six here does not change \(\mathrm{ord}_7(2)=3\) in the prime valuation calculation.

**Cost per mark.** For a quotient of Sylow rank \(T\), put \(B_0(x)=0,\ B_1(x)=\min(J(x),x),\ B_2(x)=J(x)+\min(J(x),x)\). For soluble composites use \(r=2\), for nonsoluble types \(r=4\), and for primes use the enhanced \(r\) above. Sum
\[
 2^{eD(T)}\sum_h
  2^{B_T(d-h)+B_T(h)+\lambda(h)}
  \sum_{i=0}^{\lfloor h/r\rfloor}\binom{\lfloor qh/r\rfloor}{i}
\]
over quotient types at depth \(j\), where \(e=a-j\). Use \(r\le h\le d\), multiples of \(r\) only for primes, also allowing \(h=0\) for nonsoluble types. The lift exponent is \(dw\) in the nonsoluble case and \(Tw\max(d-h,\lfloor h/r\rfloor)\) otherwise. At composite depth zero add \(2^d+16^d\) for 9 or \(8^d\) for 15. Denote the total by \(C\). The proof of this integer formula, including why \(eD(T)\) suffices for extensions, is in [PRIME.md](PRIME.md), lines 611–678. Using a per-core bound as a per-mark bound at depth zero is conservative.

## 5. Numerical joins for 5, 7, 9, 11, 13 and 15

**Prime normal and depth-zero sectors, \(a<64\).** Use the weight \(W=\min(2^a,2^{d\nu_2(q-1)})+|G_d|_q-1\) of lines 465–478. The rank is paid relatively when
\([D-w;c]\ge256 W G_d[w+c;c]\). Otherwise multiply \(W\) by the unmarked tower cap of section 1, this time omitting catalogue caps, using \(2d\) in place of \(N_d\), and using the original descendant bound with \(s_*\) instead of \(L\). This works because \(N_d\le 2d\). Call the sum of these absolute charges \(A_0\). Set it to zero for composites. From \(a=64\) the valuation and growth estimate of section 3 replaces the whole prime normal and depth-zero charge.

**From \(m=13\) to \(a=35\).** For each depth, each \(d=1,\ldots,e\) and each \(t\), take \(v=c+j\). A stratum is paid relatively at rate \(1/256\) if
\[
 [D-t;v]\ge256 C G_d[w+v;v].
\]
Otherwise add \(C[D;t]2^{\ell(D+\kappa(s_*,t))+s_*J(\ell)}\) to the absolute count. Denote the total including \(A_0\) by \(A\). There are \(p=5,4\) reserves for 9, 15 and \(p=1+\nu_2(q-1)\) for primes. Compare
\[
 25\{p E(m)+256 A\}\le256 E(m).
\]
This suffices since \(25p<256\) and \(E(m)\le b(m)\). The left brace and the right side are the two hashed integers. [small.txt](small.txt) records all 160 comparisons. The maxima of the brace divided by the right side, rounded up in billionths, in order \(5,7,9,11,13,15\), are \(16971819,9391707,33034407,7812501,11718751,17155069\). The last value uses \(h=0\) or \(h\ge4\) for the simple case. The first A trial also counted \(h=1,2,3\) there, harmless overcounting corrected after B disagreed.

**From \(a=36\) to 139.** When applicable, \(256 A_0\le2^{P(m)}\) is checked separately. For each nonzero cost \(C\) use \(Y=\lceil\log_2 C\rceil\) and test
\[
 v(D-2w-v)-d^2-2\ \ge Y+8
 \quad\text{or}\quad
 Y+M(e,d)+l_e+8\ \le P(m).
\]
The first is the relative mass test with both layer dimensions replaced by \(w\). It implies that the Gaussian numerator is feasible. The second pays at most \(2^{-8-l_e}\) of the endpoint per rank. Since \(e\le2^{l_e}\), the two parts use at most \(1/128\) per depth. The six maxima of the left side minus the right side of the absolute test, **among ranks needing it**, are \(-3,-95,-29,-694,-789,-28\). With at most five reserves, \(5/128<1/25\).

**From \(a=140\) to 259.** Here \(136\le e\le259\). For a depth with Sylow rank at most one use width 4 and
\(Y=dw+e+4d+l_e+2\). Otherwise use width 6 and
\(Y=2dw+J(d)+3e+4d+l_e+2\).
These are the elementary upper bounds of lines 691–702, valid at these finite exponents as well. The same two tests apply with \(P(e+v)\) at the chosen minimum width. For a relative success, \(D-2w\ge v+(Y+10+d^2)/v>16\) since \(Y\ge e\), so the left side increases to the actual width, at most eight. Absolute payment against the earlier endpoint suffices by monotonicity. The worst absolute excesses in the two scans are \(-8962\) and \(-108\) bits respectively. These generic scans cover all depths, including some that do not occur.

**From \(a=260\).** Now \(e\ge256\). Use the large-rank and small-rank proof of lines 691–727 but reserve eight bits for each comparison instead of four. This subtracts four from each margin in the table at 720–722. The four resulting margins are
\[
 \tfrac5{72}e^2-\tfrac{22}5e-12-\tfrac{64}{27},\quad
 \tfrac{49}{450}e^2-\tfrac{56}{15}e-12,\quad
 \tfrac3{25}e^2-\tfrac{113}{20}e-28,\quad
 \tfrac3{50}e^2-\tfrac{167}{20}e-48.
\]
All are positive at 256 and increasing thereafter. Both oracles verify this, one by forward differences, the other by comparing the increasing linear factor after removing \(e\). The identical cleared comparisons are formalized in Bridge.lean. As before at most five charges of \(1/128\) suffice. This completes every row below odd part 17.

## Independent implementations

The A and B implementations are disjoint. Both encode the specified mathematical bounds. A builds Gaussian products and the symplectic quotient, solves strict affine inequalities in the index, accumulates recurrence values by final depth and directly sums the module charges. B uses projective incidence, alternating matrix bordering and an Arf recursion, strict inequalities in the reciprocal index, forward propagation over all final depths, and collects module charges as polynomials evaluated at \(2^w\). It computes valuations directly from the factors of the linear-group order. The large ternary loops run in opposite directions, with B stopping once every lower layer is paid. Both use only exact integers for group counts. The finite \(S_3\) output line records the domain and six reserve bits, with both programs terminating on a single failed comparison. It is not a hash of all internal states.
