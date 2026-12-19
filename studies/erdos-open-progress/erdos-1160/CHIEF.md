# Heugh §§3–4, Appendices C–E, and a stronger bound for cofactor width at least five

References by line refer to `pdftotext -layout` applied to the v5 PDF and numbered with `nl -ba` (1,208 lines; the transcription is not redistributed here). Program lines refer to the supplement ZIP of the deposit, under `certificates/` except for `catalogue.g`. \(J(x)=\binom x2,\ D(x)=J(x+1)\), all logarithms are binary, \(b(k)=g(2^k)\), and \(Q(k)=2k^2(k-6)/27\).

**Finding.** These sections give a valid route through the wide-cofactor cases, using the structural bounds of A and B and the cited external results. I found no missing range, incorrect essential constant or fatal issue in them. One wording issue at L1169 is resolved by its context. The section below on independent verification gives

\[
  1024\,g(2^a q) \le b(a+c),
  \qquad q\ge17\ \text{odd},\quad c=\lceil\log q\rceil,\quad a\ge1,\quad a+c\ge13.
\]

This is a quantitative refinement using Heugh's strategy and structural lemmas. It does not assume his conclusion. The new route removes the width-five SmallGroups census from this inequality. It still uses standard group theory, the simple-group results and the short simple-order table. No optimality or priority is claimed.

## External inputs and quotient audit

- **L1111–14.** The [Kimmerle–Lyons–Sandling–Teague article](https://doi.org/10.1112/plms/s3-60.1.89) treats the stronger direct-power question. The application to a single simple factor and the numbering 5.1 are corroborated in [The codegree isomorphism problem for finite simple groups, §4](https://academic.oup.com/qjmath/article/75/3/1157/7712335). The exceptional pairs are precisely the stated \(A_8,\mathrm{PSL}_3(4)\) and the odd-characteristic \(B_n,C_n\) pairs with \(n\ge3\), so the multiplicity bound two suffices.
- **L1115–24.** The [Mazurov–Zenkov chapter summary and theorems](https://www.cambridge.org/core/books/abs/atlas-of-finite-groups-ten-years-on/intersections-of-sylow-subgroups-in-finite-groups/1E962FA7929EC5421299F65C1022C030) give two Sylows for nonabelian simple groups and at most three for general groups. Conjugate the first chosen Sylow to \(P\). The \(P\)-stabilizer of the other coset, or ordered pair of cosets, is the stated intersection. When \(O_2=1\) this yields \(|P|\le q^2\), hence \(j<2c\). The stronger simple-group bound \(|P|\le q\) is used only for the simple factors. Even order follows from Feit–Thompson. Sylow order two would force the normal complement by Burnside since \(\mathrm{Aut}(C_2)=1\). The two-prime theorem then gives odd part at least \(3\cdot5\).
- **L1125–28.** [Glasby–Praeger–Rosa–Verret, Lemma 2.3(b), p. 7](https://arxiv.org/pdf/1712.05520#page=7) gives the needed binary logarithm. The extra premise of a proper subgroup is met, for example, by the identity subgroup. The inequality is strict since the group order has an odd factor. No bound with a different logarithm base is needed.
- **L1131–42.** The soluble Fitting subgroup \(F\) is odd when \(O_2(H)=1\). Its centralizer is contained in \(F\), so a Sylow 2-subgroup acts faithfully on \(F\), hence also on the product of its Sylow Frattini quotients by the coprime kernel argument. To bound the 2-parts one need only inspect \(\prod p^{e_p}\le31,63\), which need not equal \(q\). The 2-parts of the general linear factors come entirely from \(\prod_{i=1}^{e_p}(p^i-1)\). Both new programs find maxima 32 and 64. See also `check_middle.py` L149–55.
- **L1143–53.** A second nonabelian socle factor would force odd part at least 225. The unique simple factor \(S\) of the radical quotient satisfies \(|S|\le32\cdot63\) by the simple case above. The exact list through 2016 and outer orders were checked by `catalogue.g` L18–23 in our GAP replay of the deposit. The orders 660 and 1092 have odd parts 165 and 273, respectively. The others give automorphism 2-parts \(8,16,32,8\). The soluble radical \(R\) has \(O_2(R)=1\) by characteristicity. For odd part at most four, \(R\ne1\) forces \(F(R)=C_3\), hence binary part at most two. For odd part at most two, \(R=1\). This proves both caps on \(j\).
- **L1154–69.** The loop `catalogue.g` L24–41 includes all eight odd parts and all six binary exponents including zero. It tests the actual 2-core and computes rank on the Frattini quotient. Our replay of the unmodified `catalogue.g` (GAP 4.16.1 with SmallGrp 1.7.0; the log is not redistributed) records the final successful run after installation failures, 10,237 examined, retained counts \(5,2,9,2,20,46,3,2\), maximum rank three. L42–68 covers 1,313 and 1,486 groups for 9 and 15 and matches all listed multiplicities and nonsoluble IDs. Here an abelian Fitting subgroup of order \(q\) is a normal Hall subgroup and multiplication by a Sylow 2-subgroup gives the split extension. The exponent test works because the exponent of a 2-group is attained by an element. At L1169 “every Sylow subgroup \(S\)” has to mean the Sylow **2**-subgroup denoted by \(S\) throughout the count. A literal all-primes reading would fail already for \(C_3^2\). The code and subsequent uses concern only the prime two.
- **L1170–75.** For a noncyclic group with cyclic subgroup of index two, the three relations reduce words to \(x^i y^j\), \(0\le i<|x|,0\le j<2\), since the cyclic subgroup is normal. Lifting to a central extension by \(C_2\) requires at most three binary relator choices. The lifted presentation has order at most twice the quotient order by the same collection argument. Therefore equal relator values give equivalent extensions. Cyclic nontrivial and trivial groups need one and zero relations. This gives \(h^2\le D(t)\) in all cases.

## Chief-series count

**L979–999.** A group modulo its soluble radical has no nontrivial soluble normal subgroup. Chief factors below the radical are elementary abelian irreducible modules. Work down a chosen series. The seed type fixes the number and identity of the initial atoms. The word and cuts determine subsequent factor sizes. Representatives may depend on the earlier extension choices. Bounds on the number of next choices can be used node by node in this tree, so labels do not require simultaneous canonical identifications of all quotients.

**L1000–12.** At a \(p^e\) layer the preimage \(Q\) of a Sylow \(P\) is Sylow. If \(x=d(Q)-d(P)\), then \(A=V_0\cap\Phi(Q)\) has dimension \(e-x\). Modulo \(A\) the kernel is central because \([V_0,Q]\le A\), and injects into the elementary abelian top. A linear retraction from that top splits the extension. For each possible \(P\)-submodule \(A\), exactness gives the stated image bound. Restriction followed by corestriction multiplies by the index, a unit on this cohomology, even with the given nontrivial action. A flag with trivial one-dimensional factors exists by fixed points and induction. The long exact sequences bound the image cardinality by \(p^{(e-x)h^2_p(P)}\). Counting all subspaces overcounts invariant ones, safely giving \({e\brack x}_p\).

**L1013–33.** At each prime the Frattini depth increases by \(e-x\), and other layers leave that Sylow type unchanged. Both cap formulas are monotone in rank and depth. For \(0<x<e\) the earlier Sylow is nontrivial. Hence \(D(r+x)-D(r)=rx+D(x)\ge2x\), so the \(e-x\) depth charges absorb the Gaussian. In fact \(\prod_{i\ge1}(1-2^{-i})>1/4\) by using the first two factors and bounding the remaining product below by \(1-\sum_{i\ge3}2^{-i}\). When \(x(e-x)=1\), use \(p+1\le p^2\) separately. At either endpoint the Gaussian equals one. Any seed depths skipped are nonnegative charges. Summing the odd cap yields \(bd_p(b-d_p)/2\le b\lfloor b^2/4\rfloor/2\). The seed and all jumps determine final ranks. Taking a maximum over ranks for each complete jump label does not require a multiplier for rank choices. At most one cut bit per atom and \(e+1\le 2^e\) jump choices give the two bits per atom.

**L1034–48.** For an \(e\)-dimensional module in characteristic \(p\), the normal closure removed here is killed by every possible representation, since its image has order dividing \(|\mathrm{GL}_e(p)|\). An irreducible with a fixed Sylow vector is a quotient of the coset permutation module. Distinct types consume at least \(e\) dimensions apiece in a composition series. Each surviving earlier \(r\)-atom contributes at most \(r<p^e\), so spreading it over \(e\) pairs costs at most \(\min(\log p,\log r)\) per pair. Seed atoms count as earlier atoms. No pair is charged twice. Positions of 2-atoms cost at most \(\log\binom{a+u}{a}\).

**L1049–79.** For \(z_p=e_p\log p\), the one-prime extension charge is at most \(z_p^3/20\) since \(8(19/12)^2>20\) and \(3^{12}>2^{19}\). The inequality
\(Z^3-\sum z_p^3\ge2Z\sum_{p<r}z_pz_r\) follows by subtracting \(Z\sum z_p^2\) in place of \(\sum z_p^3\). At \(c\ge9\), \(Z>8\), \(x>3/2\), \(y>9/4\) give \(Zxy/10>x+1\) for distinct odd primes with logs \(x<y\). The extra bit records the relative order of that pair. Identical atoms ordered by occurrence need no such bits. At widths 5 through 8 the published upward-rounded slacks \(47/32,177/40,22/5,271/160\) agree with `check_middle.py` L125–59. Independently, the exact maxima of the **multiplicative** odd-word, module and extension expression are \(27,81,6561,14348907\), verified by raising to power 20. This completes \(V(a,c)\) together with the seed cost.

**L1080–1108.** Put \(s=\min(\lfloor a/2\rfloor,\max\{h:15^h<2^c\})\), \(L=\log(2c)\). A nontrivial radical-free group has socle a direct product of nonabelian simples and trivial socle centralizer, since any nontrivial normal subgroup contains a minimal normal subgroup. It embeds into \(\mathrm{Aut}(\mathrm{soc})\) and contains all inner automorphisms, hence is a full preimage. The bounds on simple 2-parts and odd parts imply \(t\le s\). Labeling the factors, assigning odd atoms to them or to the remainder, and choosing binary exponents and types costs at most \((s+1)^{u+1}(2c)^s\), including the choice of \(t\). For \(t>0\), the outer order is at most \(t!\,(2c/t)^t\le(2c)^s\) since \(\sum_i \log|S_i|<2c\). For the trivial socle there is a single seed. In a group of order \(\le2^B\), a subgroup of size in \([2^l,2^{l+1})\) has at least \((|K|/2)^l\) generating tuples by choosing outside the generated subgroup until it fills \(K\), then freely. Otherwise after \(l\) doublings it would have a proper subgroup larger than half its order. This works also at \(l=0\). The exponent \(l(B+1-l)\) and the sum bounded by \(4\cdot 2^{(B+1)^2/4}\) follow by completing the square and summing the distance strips. Taking \(B=sL\) recovers exactly the seed bound.

## Sections 3 and 4

**L185–93.** The ranges in `catalogue.g` L4–17 exclude both powers and truncate only the final interval at 2000. Thus 1024 needs no source enumeration. The deposited maximum list matches and fits the endpoint bound, using \(E(10),E(11)\) for the last two. The orders 1 and 2 are dyadic.

**L194–218.** The recurrence removes the *last* elementary layer. It includes a nontrivial seed only for \(n\ge60,\ 4\mid n\) and at least two odd primes, which are necessary by Appendix D. Using width five for any smaller seed width only enlarges the available choices. In `initial.py` L14–53, \(h=n/p^e\) has \(p'\)-part \(h/p^{v-e}\), and a binary line affords just the trivial action. The odd extension exponent is integral because either the multiplicity is even or its squared quarter rounded down is even. The comparison in L66–90 runs over 260,143 integers. Of these 56 have odd part below 17, 260,084 succeed immediately and three use the special comparison. The inclusive lower and exclusive upper boundaries leave no extra case.

**L219–27.** At \(3^7,3^8,3^{10}\) the initial Frattini-line class decomposes into an alternating form and a Bockstein component. Fix an alternating representative for each even rank and allow every linear component. This yields at most \((1+\lfloor d/2\rfloor)3^d\) even if the zero class is included. `initial.py` L56–63 starts the remaining depths at one and ends at \(v-d-1\). The rank-\(v\) term is one. These exceptions are odd orders.

**L230–44.** For odd orders of width 19 or 20, using \(u!\) for the word instead of one bit per unlike pair and allocating every pair at both ends gives the convex coefficient bound on \([0,u]\). At \(u=11,12\) the upper values are \(10709/32,13211/32\) compared to lower exponents \(356,419\). At 21 the slack in \(Q(c)-c^3/20-2u\) is \(19/20\). For \(c\ge22\), \(u\le2c/3\) and the remaining quadratic after dividing by \(c\) is positive and increasing from 22. See `check_middle.py` L243–53.

**L246–60.** When \(c\ge64\), \(L^2/c\) and \(L/c\) decrease, and \(L=\log(2c)\) starts at 7. The product \(s^2L^2\le(a/2)(c/3)c\) gives the term \(ac^2/24\) in the seed estimate. For \(s>0,\ a\ge2\), the remaining terms divided by \(a\) are at most \(19c/32+13/8\le c^2/48\). The case \(s=0\) is immediate. The tower cap follows from summing \(D(d)+di\) and \(d(a-d)\le a^2/4\). Inserting the binary atoms costs at most \(a+u\) bits. Thus
\[
 U(a,c)=a^3/8+c^3/20+ac^2/16+ac+3(a+c)
\]
is valid. The negative cubic term of \(Q(a+c)-U\) is \(-11a^3/216\), so \(a\le4c\) indeed gives the three coefficients in L257. Even the constant term is greater than ten. Also \(U(2c,c)+L\le47c^3/40+2c^2+73c/8<3c^3/2\). Since \(U\) increases in \(a\), this handles all \(2c\) possible quotient orders together.

**L262–83.** Normalize the Appendix A exponent L869 by subtracting \(wd/2-t^2+2\), then doubling and dividing by \(a^3\). With \(x=d/a,\ y=t/a,\ v=s/a,\ b=1-x-y,\ \delta=1/a\) the leading term becomes \(f=x^2(1-x)\). The two \(\kappa\) bounds, dropping nonpositive linear terms in \(J\), give \(vb(b+4y/3)\) and \(by^2+vb^2\). The smallest \(r\) with \(D(r)\ge t+2\) is one plus the largest \(k\) with \(D(k)\le t+1\), explaining the discriminant \(8t+9\). For \(z=1/256\),
\[
 R=\sqrt{2yz+9z^2/4}+z/2,\qquad
 B=[(x-2(R-z))_+^2-z(x+2y)-4z^2]_+.
\]
Both \(\sqrt{2y\delta+9\delta^2/4}\pm\delta/2\) increase, since the derivative of the root is at least \(3/2\) by squaring. Consequently \(r/a\le R,\ k/a\le R-z\). The doubled normalized saving bracket equals \((x-2k/a)^2-\delta(x+2y)-4\delta^2+2\delta k/a\). The inner positive part in \(B\) is essential when replacing \(k/a\) by an upper bound. When \(2k>d\) it ensures \(B=0\). Thus \(2S/a^3\ge B(v-R)_+\).

**L284–91.** Put \(m=\min(x,y)\) locally and \(H(g)=g\min(m,R)+(g-B)_+(m-R)_+\). Maximizing \(vg-B(v-R)_+\) on \([0,m]\) gives this expression, by examining the two slopes. Maximizing each branch separately can only overestimate their minimum. On \(x\le3/5\) the leading \(f\) increases, while \(b(b+4y/3)\) decreases in both variables on the triangle. For the second branch use separate maxima of \(b\) and \(y^2\). \(H\) increases in \(m,R,g\) and decreases in \(B\). Thus the outward rounding in `polar.py` L19–35 is in the correct direction. The four-child subdivision in L37–61 covers every nonempty rectangle, with 566 accepted, maximum depth 11 and slack \(6687193/28991029248000\) in the published replay. Dividing the target \(4/27\) by two restores \(2a^3/27\).

**L293–313.** The image Sylow has rank \(t\le d\). Appendix A's estimate after subtracting \(t\) gives
\(e=J(t)+\min(t(j-t),J(j-t))\). The five-term sequence in Appendix B gives \(g_K\le g=\min(k,d+e)\) where \(k=a-j\). The inner automorphism charge uses \((k-1)_+\), which covers the trivial kernel. Then
\[
 X=kg+jd+t(d-t)+(t-1)_+(k-1)_+ +\lceil(c+3/2)g\rceil .
\]
The total inventory exponent \(N\) sums over quotient types, so one adds \(\max X\), with no further multiplication by the number of ranks or epimorphisms. The negative \(-\gamma_P\) survives, as needed later. The restriction to \(j\le a\) is essential and occurs in `check_middle.py` L88–101. \(j=0\) explicitly allows \(t=0\).

**L315–45.** In `check_middle.py` L18–85 the logarithm formula is \(\lceil32\log n\rceil/32\). All rounded overhead terms are monotone. The transition between \(J(i)\) and \(di\) is at \(2d+1\), giving the stated hockey-stick summation of the tower. The exact \(E(19)\) floor logarithm is 356 and the upward-rounded whole bound at \((14,5)\) is \(1399801/4096\). For each \(a\ge1\), reserving \(\lceil\log(a+1)\rceil\) bits suffices. The relative exponent \(L_d=cD(d)-2c(a-d)-c^2-2\) comes from bounding the numerator Gaussian below and the denominator above. Success forces \(D(d)-(a-d)\ge c\), so the numerator exists. The \(-\gamma_P\) terms cancel. For absolute ranks dividing the marked count by \(|\mathrm{GL}_d(2)|\ge2^{d^2-2}\) is valid because each \(P\) supplies \(|\mathrm{GL}_d(2)|\,2^{-\gamma_P}\) marked types. In L104–122 the shortcut at \(s_{\max}\) ignores a nonnegative saving, and the detailed loop only drops \(D(s)<\mu\), where restriction cannot be injective. Starting the maximum at zero is conservative. L206–40 tests widths 5 through 63, \(a=\max(1,19-c),\ldots,255\). The published totals are 13,752 whole pairs, then 151,190 chief, 26,337 relative and 45,214 absolute **ranks**.

**L347–68.** For \(a\ge\max(256,4c)\), \(k=a-j\ge j\), \(r=3a/5\). At \(c\ge9\),
\[
 kg+jd+t(d-t)+(t-1)_+(k-1)_+
 \le k^2+jd+j(d+k-j)=a^2+j(2d-a)-j^2,
\]
since \(j(d+k-j)-t(d+k-t)=(j-t)(d+k-j-t)\ge0\). Completing the square gives \(C(d)=a^2+(d-a/2)_+^2+(c+2)a+3c^3/2\). Take \(M=C(r)+a^2/24\) for the low ranks by maximizing \(ad/2-3d^2/2\). For smaller \(c\), using \(g\le d+E,\ t\le T\) gives
\[
 C(d)=ad+(E+T-1)a+(T+c+2)d+(c+2)E+3c^3/2.
\]
In \(M\) replace \(ad\) by \(3a^2/8\) and the remaining \(d\) by \(r\), using \(ad+(a-d)d/2-d^2\le3a^2/8\). Width five in v5 uses \(T=3,E=4\), valid by checking \(j\le5,\ t\le3\). For widths 6–8, \(T=2c-1,\ E=J(T)\) suffice. The extra five bits in the low-rank criterion come from \(+2\) in the root count, \(+2\) for dividing by the linear group and one for dividing the endpoint in half. At most \((a+1)^3\le2^a\) labels remain, valid at 256 and then by the consecutive ratio. On \(d\ge r\), \(L'_d-C'(d)\) increases since its slope is \(c\) or \(c-2\). The three tests in `check_middle.py` L165–203 are therefore sufficient. Polynomial degree at most three in each variable makes the \(4\times4\) difference table complete by Newton interpolation on nonnegative integers. For \(5\le c\le63\) one has \(4c<256\), while for \(c\ge64\) the case \(a=4c\) is included by both routes. The preceding inventory check includes \(c=6\) with the unrestricted \(2c-1\) cap.

## Independent quantitative verification

The two new programs `wide_a.py` and `wide_b.py` implement the following stronger comparison. Neither imports upstream files, the other oracle, nor group counts. Both treat the same mathematical inequalities and print matching coverage data. A comparison of their outputs alone would not detect a shared mathematical error. The structural arguments above and the independent audits of Appendices A and B are needed.

### Replacing the width-five census

For \(17\le q\le31\), \(O_2(H)=1\), we need only \(j\le5,\ t\le3\). The order cap was established above. For a soluble \(H\), the Fitting embedding has at most two factors when all \(e_p=1\), each with cyclic Sylow 2-subgroup. Otherwise the only possibilities of rank at least two are \(\mathrm{GL}_2(3),\mathrm{GL}_3(3),\mathrm{GL}_2(5)\) with no other factor. In the first, the multiplicative group of \(\mathbf F_9\) has order eight and sits at index two in a suitable Sylow. In the second, a block diagonal Sylow of the first times \(C_2\) already has the requisite order 32. These Sylows have a normal cyclic subgroup with quotient of order at most four. In the third, the monomial matrices form a Sylow of order 32 with abelian normal subgroup \(C_4^2\) of index two. Intersect any subgroup with the indicated normal subgroup and generate its image as well. At most three generators suffice.

In the nonsoluble case \(R=1\) and the socle is \(A_5\) or \(\mathrm{PSL}_2(7)\). The former has Sylow order four. The latter has Sylow order eight with an element of order four, obtained from the cyclic norm-one group of \(\mathbf F_{49}^\times\) acting on \(\mathbf F_7^2\) and factoring out \(\{\pm I\}\). Either simple Sylow needs at most two generators, and the outer group has order two. This proves the cap independent of the 10,237-group census.

### Initial range of the strengthening

For \(13\le m=a+c\le18\), apply the label recurrence of §3 with two changes. Throughout put \(\lambda(n)=\lceil\log n\rceil\). Round the seed cost up by using
\[
 Z(a,c)=(u+1)\lambda(s+1)+h+\left\lceil(h+1)^2/4\right\rceil+2,\qquad
 h=s\lambda(2c)
\]
when \(s>0\), and zero otherwise. In the initial recurrence use \(\max(5,c)\) for the seed width. If the layer removes the full \(p\)-part, the remaining group has trivial Sylow \(p\)-subgroup and \(x=e\) is forced. Replace \(e+1\) by one on these edges.

For \(6912=2^8\,3^3\) and \(13122=2\,3^8\), count directly by the two Sylow ranks. Both orders are soluble by Burnside. Start at order one with both ranks zero, weight one. From \(h\), append a \(p^e\) layer and increment the current \(p\)-rank \(r\) by \(x\in[0,e]\), with \(x=e\) compulsory if \(r=0\). Multiply by
\[
 M_{p,e}(h){e\brack x}_p\,
 p^{(e-x) C_p(r,v_p(h)-r)}
\]
and sum contributions to each new state. Here \(M_{2,1}=1\) and otherwise \(M_{p,e}=\lfloor h_{p'}/e\rfloor\), \(C_2(r,i)=D(r)+\min(ri,J(i))\), \(C_3(r,i)=D(r)+ri\). This follows directly from L1000–12 before spending the Gaussian against future depths. It gives respectively \(621572868794552850466082\) and \(2899449725888740595455915669735792\). No additional tower multiplier is used for these two orders.

A uses recursive divisor deletion, trial factorization and ordered-column products for \(E(m)\). B propagates counts forward through prime powers from a sieve and uses Gaussian Pascal recursion. Their maxima of upper bounds occur at the following orders. The last column is \(\lfloor\log(E(m)/\text{maximum})\rfloor\).

| \(m\) | Orders checked | Maximizing order | Bits |
|---|---:|---:|---:|
|13|2040|4374|12|
|14|4088|13122|11|
|15|8184|27648|19|
|16|16376|55296|28|
|17|32760|118098|22|
|18|65528|221184|44|

### Finite rank comparisons with ten extra bits

For the unchanged width and exponent ranges of L315–45, use
\[
 V^*(a,c)=\lceil c^3/20\rceil+au+2(a+u)+\lambda\binom{a+u}a+Z(a,c).
\]
Set \(J_0=c\) at 5 and 6, and \(2c-1\) elsewhere. Use \(N^*=\lambda(J_0+1)+\max_{0\le j\le J_0}(B(j)+V^*(j,c))\) even at width five. The lower exponent \(F_m\) is 356 for \(m=19\) and otherwise the maximum of \((m-d)(D(d)-m+d)-d^2\) over \(1\le d\le m\). Negative candidates from infeasible ranks cannot win over the positive value from the rank giving \(Q(m)\). Both programs first check
\(B(a)+V^*(a,c)+10\le F_m\).
Otherwise there are only \(a\) nontrivial ranks. Use \(R=10+\lambda(a)\) and require one of

1. \(T(a,d)+V^*(a,c)+R\le F_m\).
2. \(L_d\ge C^*(d)+R\).
3. \(M_d+C^*(d)+R\le F_m\), with \(M_d\) the absolute marked log estimate after division in L332–41, using \(\lambda\) for the logarithm of the number of strata.

Here \(C^*=N^*+\max X^*\). For \(X^*\) use \(X\) with \(e\) replaced by \(J(j)\), capped at four for width five. This works because \(J(t)+J(j-t)\le J(j)\) and the width-five excess is at most four. Thus the \(t\)-dependent part at \(j>0\) is the concave quadratic \(t(d+k'-t)-k'\), \(k'=(k-1)_+\), with \(1\le t\le\min(d,j)\), additionally \(t\le3\) for width five. At \(j=0\) take \(t=0\). The rank comparisons imply a factor \(2^{-R}\) per rank, and summing over the \(a\) ranks proves the gain of ten bits.

A sums the tower depth by depth and takes the truncated nearest integer to the quadratic vertex. It bounds the marked exponent by dropping the floor on \(2s\mu/3\) and maximizing the resulting continuous broken line on \(0\le s\le \min(d,\mu)\). The only internal breakpoints are \(r\) and \(3(\mu-1)/4\). Scaling \(s\) by 12 suffices to evaluate all candidates as integers, and flooring the maximum is legitimate for an integer exponent. B uses a closed tower sum, tests the endpoint or searches the integer quadratic, and scans the actual integer detecting dimensions whenever the no-saving bound fails. Its saving uses \(J(d-2k)=J(d)-k(2d-2k-1)\). Both report **13,751 whole pairs** and **151,183 chief, 26,268 relative, 45,342 absolute ranks**. At \((14,5)\) the upward-rounded whole bound is exactly 346, explaining the use of the exact floor 356. This is a limiting case for this implementation of the whole-order test.

### Unbounded range

The elementary wide comparison \(c\ge64,\ a\le4c\) already gives ten bits. For the common cubic bound the two oracles bisect one axis at a time, starting with \(y\), on \([0,3/5]\times[0,1]\). They accept **444** boxes, depth at most 22, minimum slack \(31224937/1855425871872000\). A uses rational endpoint arithmetic. B scales the unit by \(5\cdot2^{18}\), the discount by its square and both homogeneous costs by three times its cube. They use the same declared outward rounding of the root to multiples of \(2^{-18}\).

On \(a\ge\max(256,4c)\) use the tail argument above, with \(T=5,\ E=10\) at width five. Both programs check \(N^*(c,2c-1)\le3c^3/2\) for **every** \(5\le c\le63\). In the relative and absolute tests require the three margins
\[
 L'_r-C'(r),\qquad L_r-C(r)-11,\qquad Q(a+c)-2a^3/27-a-15-M
\]
to be nonnegative. This reserves \(2^{-11}\) for each of the two rank ranges, which sum to at most \(2^{-10}\). A uses binomial-coefficient interpolation via explicit alternating sums. B performs symbolic sparse polynomial multiplication in the ordinary monomial basis, clearing denominators. Their minimum constant terms coincide:

| Shift | Derivative | Relative | Absolute |
|---|---:|---:|---:|
| \(5\le c\le63,\ a=256+v\) | \(1025/2\) | \(257947/25\) | \(3629221/270\) |
| \(c=64+u,\ a=4c+v\) | \(49696/5\) | \(6659259/25\) | \(445288307/675\) |

This completes the ten-bit bound for every stated cofactor and exponent. For a larger endpoint use monotonicity of \(b\). The claim here begins at the **least** endpoint 13.

### Formalization boundary

`Wide.lean` proves the two families of shifted tail inequalities for all admissible integers. For \(c\ge9\) it uses the single larger domain \(a\ge3c+64\), a consequence of \(a\ge256,\ a\ge4c\), and explicit nonnegative polynomial identities. It also proves \(Q(a+c)\ge U(a,c)+10\) after clearing denominators for \(c\ge64,\ a\le4c\), checks the six numerical maxima against computed \(E(m)\) and \(2^{356}\le E(19)\), and kernel-evaluates the polar rectangle test including the outward square-root checks. The table `tab` was generated from A and rechecked in Lean by reverse substitution at every state with allowed ranks in the two exceptional rectangles. The `exceptional` theorem verifies the two dynamic recurrence totals. Additional Lean theorems prove the rank budget rule, truncated quadratic vertex and excess bound, and verify all 59 inventory comparisons at \(j=2c-1\) and the value 346 at \((14,5)\). The largest inventory argument suffices because extending the tower adds only nonnegative charges at each old rank, and every term of \(V^*\) is nondecreasing in its binary argument. The formalization does not derive the maxima from the label recursion, formalize the middle sweep, prove the interpretation of the rectangle function in terms of real variables, or encode the group-theoretic lemmas. Those parts remain mathematical arguments with the two executable verifiers.

