# Exact Hall transfer and an explicit Mordell bound

For every integer \(k\ge1\), take \(n=k+4,\ m=n+1,\ w=m+1,\ \gamma=m/w\) and any valid positive multiplier for abc over the rationals \(K=K(n)\) as specified below. For all integers \(x,y\), put \(X=\max(|x|^3,|y|^2)\) and require \(d=|x^3-y^2|>0\). Then
\[
 d\ \ge\ \min(1,K^{-\gamma})X^\theta,\qquad
 \theta=\frac{k}{6(k+6)}=\frac16-\frac1{k+6}.
 \tag{1}
\]
For \(x>0,\ y\ne0\), the **reversible** version is
\[
 d\ \ge\ K^{-\gamma}X^\theta g^{1/w}U V^{1/6}.
 \tag{2}
\]
The right side in (2) uses computable factors of the pair. Only this version carries the full abc information. The gap-only height bound, for the explicit \(K\ge1\) below, is
\[
 X\le J(d)^6\big(K^\gamma\operatorname{rad}d\big)^{1/\theta},
 \qquad J(d)=\prod_{p^e\parallel d}p^{\lfloor(e-1)/6\rfloor}.
 \tag{3}
\]
In particular replace \(d\) by \(|D|\) on \(y^2=x^3+D,\ D\ne0\), and take cube and square roots for \(|x|,|y|\). No coprimality or sixth-power-free assumption on \(D\) is needed. The often-used \(X\le K^{6m/k}d^{6w/k}\) discards the improvement in (3). The family tends to the weak Hall exponent. It gives no fixed positive constant at \(1/6\).

The direct applications require only the indicated abc input. Section B4 gives an additional **paper deduction conditional on the cited projective and vanishing results**. For the first positive index \(k=1\) it reduces the rounded parameter \(E\) in \(\exp(2^{2^E})\) from the previous best 103 to 102 and then tightens the multiplier before rounding. This extra argument is separate from applying the published abc endpoints. None of the analytic inputs was replayed in Lean here.

## B1. Reversibility including nonprimitive pairs

Take \(x>0\) and write \(y\) for \(|y|>0\) here. More generally let \(s,t\ge2\) be integers, \(X=\max(x^s,y^t)\), \(d=|x^s-y^t|>0\), \(g=\gcd(x^s,y^t)\). Define
\[
 (a,b,c)=((X-d)/g,d/g,X/g),\quad R=\operatorname{rad}(abc),\quad
 U=xyb/R,\qquad V=X^{s+t}/(xy)^{st}.
\]
Thus \(a+b=c\) is primitive. Let \(N=st,\ j=Nm-(s+t)w,\ \theta_{s,t}=j/(Nw)=\gamma-1/s-1/t\). Use \(m\ge1\) and \(j\ge0\). For \(s=3,t=2\), \(j=k\). The index \(k=0\) is allowed in the equivalence, but gives no height inversion.

**Exact identity.** Cancellation of \(xy\), followed by \(j+(s+t)w=Nm\) and \(w-1=m\), gives
\[
 \frac{X^j g^N}{d^{Nw}}U^{Nw}V^w
  = \left(\frac{c^m}{R^w}\right)^N. \tag{4}
\]
For every real \(K>0\), the abc assertion \(c^m\le K^mR^w\) on every primitive positive triple implies (2) with \(\theta_{s,t},V^{1/N}\) in place of \(\theta,V^{1/6}\). Raise to \(Nw\) to verify the converse on the image. The exact powered multiplicative slack is \(K^{Nm}(R^w/c^m)^N\). No rounding enters (4).

For \(\gcd(s,t)=1\), lift either orientation \(x^s/y^t=A/B\) where \((A,B)=(a,c)\) or \((c,a)\). Choose \(1\le i<t\) so that \(si\equiv1\bmod t\), \(h=(si-1)/t\). Then
\[
 x_0=A^iB^{t-i},\quad y_0=A^hB^{s-h}
\]
have the prescribed ratio, and primitivity recovers exactly \((a,b,c)\). For Hall this yields \(x_0=ac,\ y_0=ac^2\) or \(a^2c\). In one orientation \(u=x/x_0,\ v=y/y_0\) satisfy \(u^s=v^t\), so \(\lambda=v^i/u^h\) satisfies \(\lambda^t=u,\lambda^s=v\). Thus the quotient by rational weighted scaling with integral endpoints is precisely the primitive triples, separately in each orientation. For \(d_0=\gcd(s,t)>1\) the exact image condition is that \(A/B\) be a rational \(d_0\)-th power. Necessity follows from valuations. Apply the coprime construction to its root and \(s/d_0,t/d_0\) for sufficiency, allowing \(i=1\) when \(t/d_0=1\). Both sections then use the reduced weights.

**Loss ledger.** Write \(L=\operatorname{lcm}(x,y)\), \(h_0=\gcd(x,y)\) and \(Z=\prod_{s v_p(x)=t v_p(y)>0}p\). A prime divides \(ac\) exactly when the two valuations of the powers differ. Since \(b\) is coprime to \(ac\),
\[
 U=h_0\frac{L}{\operatorname{rad}L}\ Z\ \frac{b}{\operatorname{rad}b},\qquad
 V=\begin{cases}(c/a)^s & x^s>y^t,\\ (c/a)^t & x^s<y^t.\end{cases}
\]
All four support factors are positive integers and \(V>1\). Dropping \(V\), replacing \(U\) by \(h_0\), and finally dropping \(h_0,g\) are separate losses, yielding (1). If \(x\le0\) or \(y=0\) in (1), use \(d\ge X\ge1\). At \(k=0, K=1\), \(8+1=9\) fails \(9^5\le6^6\), but removing \(V\) at \((2,3)\) makes (4)'s left side 1. Removing \(U\) at \((8,24)\) gives \(64^{-30}(9/8)^{12}<1\). The weak inequality at \(k=0,K=1\) holds for every pair. This identifies the failure of a converse with the losses discarded in that specialization.

**Pillai with coefficients.** For positive integers \(P,Q\), use \(S=P x^s,T=Qy^t>0\), \(x,y>0\) and take \(X,d,g\) from \(S,T\). Set \(W=\operatorname{rad}(PQ)\), \(U=Wxyb/R,\ V=X^{s+t}/(S^tT^s)\). Multiply the right side of generalized (2) by \(P^{1/s}Q^{1/t}/W\). This follows because the left of (4) gains \((P^tQ^s/W^N)^w\) when expressed with these new factors. Again \(R\mid W L b\), so \(U\ge h_0\). The section condition uses \(AQ/(BP)\) for \(x^s/y^t\). In particular, for \(\theta_{s,t}>0\),
\[
 X \le \left(\frac{K^\gamma W d}{P^{1/s}Q^{1/t}}\right)^{1/\theta_{s,t}} .
\]
Use absolute powers for two negative terms. For opposite signs or a zero term, \(X\le d\) directly. For \(P=Q=1\), all exponents except \((2,2)\) have \(1/s+1/t\le5/6\), so the same \(k\ge1\) works uniformly. For two squares, their nonzero difference is at least the larger absolute base.

## B2. The sharp loss from keeping just the gap valuations

In the unweighted problem \(P=Q=1\) put
\[
 Q_0=g^\gamma R/(xy)=d/(U g^{1/w}).
\]
Equation (4) is equivalently \(X^{\theta_{s,t}}V^{1/N}=(c^m/R^w)^{1/w}Q_0\). At \(p\), let \(u=v_p(x), v=v_p(y), e=v_p(d), f=\min(su,tv)\). The exponent in \(Q_0\) is exactly
\[
 \gamma f+\mathbf1_{su\ne tv}+\mathbf1_{e>f}-u-v .
\]
For \(e=0\) this is at most 0. For \(e>0\), write \(e=q\ell+r,\ 1\le r\le\ell,\ \ell=\operatorname{lcm}(s,t)\). Under just \(f\le e\) and \(su\ne tv\Rightarrow f=e\), the maximum is \(q\ell\theta_{s,t}\) plus the maximum of the applicable entries below.

| Condition | Entry |
|---|---|
| Always | \(1\) |
| \(r=\ell\) | \(\ell\theta_{s,t}\) |
| \(r<\ell\), and \(s\mid r\) or \(t\mid r\) | \(1+\gamma r-\lceil r/s\rceil-\lceil r/t\rceil\) |

Indeed equal valuations with \(f<e\) give \(1+f\theta_{s,t}\), maximized at \(q\ell\). Equality \(f=e\) of both power valuations requires \(r=\ell\). Unequal valuations with \(f=e\) need the two ceiling exponents, adding 1 to one of them if both products equal \(e\). This proves attainability in the stated valuation constraints. Additional unit congruences can restrict the actual pairs. Multiplying the prime powers gives a gap-only bound for general Pillai. For Hall the third row only occurs at \(r=2,3,4\) and is at most 1. Also \(0\le6\theta=k/w<1\). Thus \(Q_0\le\operatorname{rad}(d) J(d)^{6\theta}\), proving (3). For the sign boundary, \(\operatorname{rad}(d)^6J(d)^6\ge d\) by comparing exponents. This covers \(X\le d\) as well. The specialization at the record gap \(1641843=3^3 7^2 17\cdot73\) gives \(J=1\), \(\operatorname{rad}(d)=26061\).

## B3. Explicit inputs and their provenance

The hypothesis is \(c^m\le K(n)^m R^w\) for **each** integer \(n\ge0\) and **every** positive primitive \(a+b=c\), with \(m=n+1\). The displayed Hall power fixes \(n=k+4\). For any of the following choices one can use the same \(K\) in (1)–(4).

* [The gln rational statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Statement/Explicit.lean#L8-L14) uses \(K=T_{10}(2^{15}(n+2))\), \(T_0(z)=z,\ T_{j+1}(z)=2^{T_j(z)}\). See [its NatAt definition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Foundations/Statement.lean#L10-L18) and [application](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Effective/Main.lean#L25-L39).
* [math0 #199, Rational.lean](https://github.com/Foundation-0/math0/blob/e9e3b1fa9aa70091d77058950a9a2271e1ce035a/studies/abc-improved/lean/AbcImproved/Rational.lean#L35-L41) supplies \(K=\exp(2^{2^{\lfloor23n/2\rfloor+84}})\). This is a fresh specialization of its sharper theorem. The older Hall consumer in that PR takes \(12n+89\).
* A prior sharp application combines the rational study above with the projective abc study. With \(z=2^l,\ D=3200l+6900,\ M=2D+11799,\ q=D-11799w\), search \(l\ge6,\ q>0\), \(r=\lceil8Dw/q\rceil,\ A=\lceil(20(r+z)+1)r/D\rceil,\ b_0=\lceil\log_2(2(z+1)AM+2)\rceil\). Minimize \(E=\lceil\log_2(211815584\cdot25(15r+18)(z+1)(1+(z+2)b_0))\rceil\). Stop once \(l\) reaches the best \(E\). The port gives \(\exp(2^{2^E})\) before the integer majorant \(2^{185\cdot2^{2^E-7}}\). The latter uses \(e^{128}<2^{185}\). For \(n=4,5\) the respective exponents are 95 and 103, versus 130 and 141 from the rational study. The quadratic 59 is confined to \(n=0\).

For an entirely rational description, replace \(\exp(H)\), \(H>0\), by \(q_e^{\lceil H\rceil}\) where
\[
 q_e=\sum_{i=0}^{32}1/i! + 34/(33\cdot33!).
\]
The tail from term 33 is dominated by the geometric series of ratio \(1/34\). The verifier checks \(q_e^{128}<2^{185}\). The exact multiplicative loss is \(q_e^{\lceil H\rceil}\exp(-H)\). One can retain the sharper real constant in the theorem. For rational \(K\ge1\), (1) reads \(K^{6m}d^{6w}\ge X^k\), using only integer powers after clearing denominators. An explicitly rational, slightly smaller coefficient in (1) is \(K^{-1}\) with loss \(K^{1/w}\).

## B4. A smaller projective cutoff and interpolation between two auxiliary powers

This argument uses the **underlying lemmas**. It does not plug smaller inadmissible parameters into the old endpoint. In particular, feasibility in this section does not claim feasibility in the earlier optimizer.

**Inputs.** The port `SharpProjective.lean` is specified by `prepare.py` from the [#268 source](https://github.com/Foundation-0/math0/blob/91cd169a4f9befe4294994d179c789a3325bbc6a/studies/sub-7-5-rational-abc-and-threshold-decoupling/lean/Sub74ProjectiveAbc.lean). Use its chart and atlas definitions and width/size lemmas at lines 589–685 and its chain integrality lemma at 915–923. Use the rational study's [range](https://github.com/Foundation-0/math0/blob/e9e3b1fa9aa70091d77058950a9a2271e1ce035a/studies/abc-improved/lean/AbcImproved/Range.lean#L104-L119) and [height theorem](https://github.com/Foundation-0/math0/blob/e9e3b1fa9aa70091d77058950a9a2271e1ce035a/studies/abc-improved/lean/AbcImproved/Vanishing.lean#L229-L236). In the port, compare the existing use of the latter at lines 1571–1654. No old slope assumption occurs in these input lemmas.

Take \(l\ge6,\ z=2^l,\ D=3200l+6900,\ M=2D+11799\). Choose integers \(A>0,\ r\ge2\) with \(r\le B-2\), and put
\[
 B=2(z+1)AM+2,\quad Y=\left\lceil\sqrt{2B^{2z+4}+2}\right\rceil,\quad
 G=211815584\cdot25(15r+18)(z+1),\qquad T=Y^{G-2}.
\]
Here \(A\) plays the port's auxiliary power \(K\), distinct from the abc multiplier. Define
\[
 C=AD(r-2)+(r+z)(r-1),\quad
 F=3AD(r-2)-AMr-3(r+z)-r,\quad L=(3AD+r+z)r.
\]
For **every** such tuple and every positive primitive triple, with \(h=\log c\), the claim is
\[
 h\ge T\quad\Longrightarrow\quad C\log R>Fh-L. \tag{5}
\]

**Local choice.** Sort the summands so \(a\le b\) within this proof. At \(p\mid abc\) set \(e=v_p(abc),\ j_p=\lceil e/r\rceil,\ k_p=\lfloor e/j_p\rfloor\). Put
\[
 P_0=\prod p^{j_p},\qquad N_0=\min\{N\equiv1\bmod R:\ N\ge P_0(c/a)^{1/r}\},\qquad u=P_0/N_0.
\]
Thus \(N_0\) is coprime to \(P_0\), and \(N_0\le2P_0(c/a)^{1/r}\) since \(R\le P_0\). At \((a,c,u,u^{-1},c^{-1})\) the port has a trivial chart \((1,a,c)\) with multiplier 1. It also allows \((u,t_0u^{-k},t_1)\) for \(1\le k\le r\), where \((t_0,t_1)\in\{(a,c),(b,c),(c,a)\}\), with multiplier \(u^{AD(1-k)+r+z}\). Use the latter with \(t_0\) divisible by \(p\) and \(k=k_p\). Exactly one numerator works, and \(1\le k_p\le r,\ k_pj_p\le e\), giving integral coordinates. Elsewhere at finite places take the trivial chart, including primes dividing \(N_0\).

At infinity \(s_0=\log(N_0/P_0)\in[\lambda/r,\lambda/r+\log 2]\), \(\lambda=\log(c/a)>0\). Use \(k_\infty=\lfloor\lambda/s_0\rfloor\le r\) with \((a,c)\), or the trivial chart if zero. This gives coordinate bounds \((1,c,c)\). All multipliers are nonzero.

**Sum of log absolute values.** Put \(H_0=\log(abc)+\lambda=\log b+2h\), so \(3h-\log 2\le H_0\le3h\). On a nontrivial chart write \(s_v=-\log|u|_v\), and let both \(s_v\) and its contribution be zero otherwise. The total of the \(s_v\) is at most
\[
 \log N_0\le(1-1/r)\log R+H_0/r+\log 2.
\]
Indeed \(j_p-1\le(e-1)/r\). The gain from the multiplier exponent \(AD(1-k)\) is controlled by
\[
 e-1-(k_p-1)j_p\le2(j_p-1)\le 2(e-1)/r.
\]
This uses the remainder at most \(j_p-1\) and is where the finite value groups matter. At infinity the gain divided by \(AD\) is at least \(\lambda-2s_0\), also for the trivial chart since \(\lambda<s_0\) in that case. Hence \(\sum(k_v-1)s_v\ge(1-2/r)(H_0-\log R)-2\log2\). The total log multiplier, less \(AMh+h\), multiplied by \(r\), is at least
\[
 AD[(r-2)(3h-\log R)-3r]-
 (r+z)[(r-1)\log R+3h+r]-r(AM+1)h
 = Fh-C\log R-L .
\]
We used \(\log2<1\). The verifier checks the three coefficients separately.

**Invoking the source theorem.** If (5) fails with \(h\ge T\), the last surplus is nonnegative. Set \(H=Y^2h\). Here is the full interface to the cited lemmas.

* Work over the top order of \(\mathbb Q\), log-house parameter 0, chain length 2, depth \(z+1\), width budget \(15r+18\), test polynomial \(a c^{-1}\) in the coordinates above. Its size is at most 2. The atlas width \(15r+13\) leaves the required \(2\cdot1+3\) slots.
* \(Y\ge B^4\), so \(256(z+1),15r+18,ADr+r+z\le Y\), and \(A(Dr+(r+1)M)+r+z\le Y^2\). These follow already from \(r,z,AD,AM\le B\) and \(B\ge256\). The elimination degree in the pole lemma is exactly \(B^{2z+4}\). Thus that lemma gives the required bound on \(T_1\) of every such chain with prime \(>Y^2\), using \(r\le Y^2\).
* \(H\ge Y^G\) pays the degree threshold and the smaller interpolant threshold with exponent \(6464\cdot25(15r+18)(z+1)\), taking the rational interpolant parameter 1. The discriminant log parameter is 8, covered by \(H/(2Y^2)=h/2\ge8\). This use of \(H\) explains the subtraction of two in \(T\).
* The inverse equations hold. Heights of \(a,c\) are at most \(h\). The height of \(u\) is at most \(\log N_0\le 3h+1\le H\) since \(\log R\le H_0\). Coordinate weights \(0,h,h\) and chart budget \(AMh\) are at most \(H\). The chosen charts meet the local bounds and the computed sum is at least \(AMh+H/Y^2\).

The cited logarithmic height theorem would give \(\operatorname{height}(a/c)<H/Y^2=h\), contradicting \(\gcd(a,c)=1\). This proves (5) subject to those source results.

### Selecting the constants

Set \(\tau=m/w\). Require \(wF-mC>0\), equivalently
\[
 A[(D-11799w)r-2D(2w+1)]>(r+z)[mr+2w+1]+rw. \tag{6}
\]
Then \(D>11799w\), \(w L\le5B^3\le T\). Since \(wF-mC\) is a positive integer, (5) forces \(\log R>\tau h\) for \(h\ge T\). Below \(T\), \(K=\exp T\) suffices. This treats every index. For fixed \(l,r\) the smallest admissible \(A\) is the larger of \(\lceil r/(2(z+1)M)\rceil\) and one plus the floor of the right of (6) divided by the bracket. Start \(l\) where \(D>11799w\) and \(r\) where that bracket is positive. To minimize \(T\), discard all larger \(r\) once
\[
 (G-2)(z+2)\lfloor\log_2(2(z+1)M+2)\rfloor\log 2
\]
reaches the best \(\log T\). Apply the same test at \(r=2\) to exclude all later depths. These lower bounds increase without limit.

| \(n\) | Minimizing \((l,r,A)\) | \(B\) | \(G\) | \(E\) with \(2^{2^{E-1}}<T<2^{2^E}\) | Candidates tested |
|---|---|---|---|---|---|
| 4 | \(21,598,125021\) | 83899688491829576 | 99813916766049494400 | 94 | 10,662 |
| 5 | \(24,2319,4163722\) | 25036131528432918254 | 3091964660273519589600 | 102 | 1,553 |

The minima concern \(T\) under (6) and this atlas and size convention. No claim of global optimality over abc proofs, or even over arbitrary ways to combine multiple thresholds, is needed.

**A further reduction using the predecessor.** Keep \(l,r\) fixed. Compute \(T',F',C',L'\) with \(A-1\) whenever that tuple still meets the domain of (5). It need not meet (6). Put
\[
 \delta=\max(0,1-F'/(\tau C')),\quad \beta=L'/(\tau C'),\qquad
 H_*=\min(T,\max(T',\delta T+\beta)).
\]
Then **\(K=\exp H_*\)** is valid. For \(h<T'\) use \(h-\log R/\tau\le T'\), between the thresholds apply (5) at the predecessor, and above \(T\) use (6). Where a predecessor is unavailable, use \(H_*=T\).

| \(n\) | \(\delta\) | \(\beta\) | Verified bound |
|---|---|---|---|
| 4 | \(6513/4602154690625\) | \(5318668212/1472689501\) | \(H_*<10^{-8}T\) |
| 5 | \(557/323008553313212\) | \(1131469452115597/323008553313212\) | \(H_*<10^{-11}T\) |

For both rows the verifier proves \(T'<2^{-48}T,\ T>2^{48},\ \delta>2^{-48},\ 0<\beta<4\). Thus the exact maximum is \(\delta T+\beta\). For example at \(k=1\) a completely explicit version of (1) is
\[
 d\ge\exp[-6(\delta T+\beta)/7]\, X^{1/42},
\]
with the second row in each table. The corresponding integer-power test at the rational majorant is \(q_e^{36\lceil\delta T+\beta\rceil}d^{42}\ge X\).

**How the comparison is checked.** Write \(L_0=(z+2)\log B+(\log2)/2\). Then \(L_0\le\log Y<L_0+2/B^4\) by the square root and ceiling, and \(2/B^4\le2^{-80}\). For \(1\le x\le2\) set \(u=(x-1)/(x+1)\). Integrating the geometric series gives \(\log x=2\sum_{i=0}^{19}u^{2i+1}/(2i+1)+\varepsilon\), \(0\le\varepsilon\le9u^{41}/(4\cdot41)\). Extract powers of two first. Each scaled summand is floored in units of \(2^{-80}\), then the upper endpoint adds 20 units and the rounded-up tail. The verifier requires disjoint intervals between the winner and all competitors. This avoids materializing \(Y,T,K\) and uses no floating point. The interval proof certifies comparisons of symbolic constants. It cannot certify the outside vanishing theorem. For a fixed gap problem one can take the best bound obtained by varying the index. For example, (3) for each fixed \(k\ge1\) is valid on every point, so their infimum is valid too.

## B5. Extremal pairs, exact slack and scope

The corpus is the full 54-entry [OEIS A078933 table](https://oeis.org/A078933/b078933.txt), including the 25 numbered rows displayed on [Elkies' page](https://people.math.harvard.edu/~elkies/hall.html) and the omitted case \(x=952764389446,\ x^3-y^2=852135\), documented by [Bennett and Ghadermarzi, Table 5 discussion](https://personal.math.ubc.ca/~bennett/BeGh-LMSJCM-2015.pdf#page=12). The digest counts 26 below \(10^{18}\), 44 through \(10^{29}\), and ten beyond, consistent with [NumberDB's coverage note](https://numberdb.org/Good_examples_of_Hall's_conjecture). No new exhaustive search or claim of worldwide completeness is made. The data are embedded, so replay needs no network.

For each listed \(x\), the verifier recovers \(y=\lfloor(\lfloor\sqrt{4x^3}\rfloor+1)/2\rfloor\), checks signed gaps and \(0<d^2<x\), and proves every factorization of \(x,y,d\). Small primes use trial division. For each of 686 larger primes the stored witness has order \(p-1\) modulo \(p\), proved by the complete recursively certified factorization of \(p-1\). This many distinct units forces primality. The primitive radical is recomputed **after** dividing by \(g\).

At \(m=5,6,11,37\) every row passes (4), both sections, the height inversion and all intermediate bounds. Exact slack is stored during the check as a rational coefficient of \(K^{6m}\). All stated large multipliers exceed \(2^{1024}\) at those tested indices when choosing the B3 inputs, or B4 at \(n=4,5\) as tabulated. Each tested coefficient exceeds \(2^{-6144m}\). The tightest coefficient at \(m=6\) is at \(x=2\), namely \((128/243)^6\). The smallest observed \(d/\sqrt{x}\) is at
\[
 (x,y,d)=(5853886516781223,\ 447884928428402042307918,\ 1641843).
\]
The squared ratio is \(898549478883/1951295505593741\). Here \(g=27,\ h_0=3,\ b=60809,\ U=63,\ V=(c/a)^3,\ R=2530684816802577035042938259636540748911502\). Thus the exact powered slack at \(m=6\) is \(K^{36}R^{42}(27/x^3)^{36}\). The next three \(x\) by the squared-ratio ordering are \(664947779818324205678136,\ 162921297743817207342396140787,\ 77148032713960680268604\). Zero failures on these finite tests are evidence for the arithmetic implementation only.

**Infinite-family check.** The [Danilov identity](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ODP-MoscowMathJ.pdf#page=14) also lets us test a whole unbounded family directly. Let \(u+v\sqrt{125}=(-1)^{j+1}(682+61\sqrt{125})^{2j+1}\), \(j\ge0\). Then \(u^2+1=125v^2,\ u\equiv68\bmod125,\ |u|\ge682\) by multiplication by the negative square. Set
\[
 x=(u^2-6u+4)/5,\quad y=|v(u^2-9u+19)|,\quad x^3-y^2=27(2u-11)/125.
\]
Multiplying through by 125 reduces this to a degree-six polynomial identity checked at seven distinct arguments. One has
\[
 \frac{d^2}{x}=\frac{729(2-11/u)^2}{3125(1-6/u+4/u^2)}\in(81/100,1),
\]
by bounding \(1/|u|\le1/682\) in each term separately. Consequently \(X\le2x^3<(2d)^6\), proving (1) directly for \(K^\gamma\ge2\) throughout this family. The verifier generates 32 terms, matching the first three to the finite corpus.

**Prior-art boundary.** Classical Hall/Pillai implications, the Pell family, and the cited abc sources are inherited. A prior study already gives (4) for \(3,2\), both sections, and the gcd gain. The coefficient extension, prime-by-prime gap bound, auxiliary rational choice and threshold interpolation are deductions here. This is a local provenance statement without a claim of first discovery.
