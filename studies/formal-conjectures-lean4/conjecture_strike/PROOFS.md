# Continuant periods, Franel valuations and optimal polygonal tests

These are mathematical proofs. The coefficient and set-cover certificates in §§2 and 4 depend on computation. See the [Lean audit](../FINDINGS_ROUND2_LEAN.md) for precise theorem statements. Build the [Lake project](../lean4/) for the synchronized source copies in this directory. The Lean argument uses a third neighboring equation in §1, and extends §2 to widths 2 through 20. Priority remains open.

## 1. Continuants with arbitrary slope

[FC #12502](https://github.com/google-deepmind/formal-conjectures/pull/12502) at `9b02b125adaa975fa95f3d5dfbc5683841cde1d6` poses both conjectures of [joro, MO 487169](https://mathoverflow.net/questions/487169/on-the-period-of-an-n-1an-1an-2-modulo-n) on [A001040](https://oeis.org/A001040). The separate complexity question is outside the PR.

**Theorem.** Take an integer c, a positive modulus N and
`a₀=0, a₁=1, aᵢ₊₁=ci aᵢ+aᵢ₋₁` for i≥1. Put L=N/gcd(N,c). Write A and E for least positive periods modulo N of a and of eᵢ=a₂ᵢ.

* For odd L, E=L. A=L exactly when (a_L,a_{L+1})=(0,1) modulo N, and A=2L otherwise. This includes L=1.
* For even L, put D=8 for c odd and D=4 for c even. If D divides L then (A,E)=(L,L/2). Otherwise (A,E)=(2L,L).

Thus for c=1 the two PR answers are yes, and **for all N**, E=N/2 when 8 divides N and E=N otherwise. For example N=4 gives (8,4), N=8 gives (8,4). These are periods from the start.

### Reflection and the full word

All congruences in this paragraph are modulo N. At i=L the two neighbors agree. For j≥1 the reflected difference Δⱼ=a_{L+j}−a_{L−j} obeys
`Δ_{j+1}=c(L+j)Δ_j+Δ_{j−1}+2cL a_{L−j}`
for j<L. Both initial values vanish. Hence a₂L=0 and a₂L₊₁=1 (use the recurrence at 2L). The coefficients repeat, so 2L is a period. Conversely a period p forces cp=0 by the equation at p+1 using a_p=0, a_{p+1}=1 and a_{p+2}=c. Thus L divides p. The pair test follows by deterministic propagation.

For L=2h, reflection at h works exactly when ch a_h vanishes modulo N, equivalently a_h is even. Necessity follows from a_{L−1}=1, a_L=0 if L is a period. Both the forward and reversed sequences agree at indices 0,1 and obey the same recurrence modulo N, hence agree also at h−1. Sufficiency follows from the same difference recursion at h. Modulo 2 the word is 0111 repeated when c is odd, and 01 repeated otherwise, by the recurrence and coefficient reset. This gives D.

### Recovering the lost coordinate

E divides L because 2L is a period of a. More generally the least period of a one-sided periodic word divides any period by Euclidean subtraction of periods. At any positive period t of e we have a_{2t}=0. Its neighbors coincide, say at y. The two adjacent even terms equal c, since e₁=c and e_{t−1}=e_{L−1}=c by periodicity and reflection (for L=1, c=0 modulo N). Thus
`(1+2t)y=(1−2t)y=1 (mod L)`
after cancelling c from congruences modulo N. Consequently y is a unit and L divides 4t. This finishes odd L. For c=1 and odd N this short argument suffices for the Lean target.

Suppose L even. For c even every odd-indexed a is odd. The integer sequence bᵢ=a_{2i}/c satisfies b₀=0 and bᵢ₊₁−bᵢ=(2i+1)a_{2i+1}, so t must be even by reduction modulo 2 of b_t=0 modulo L. Here c≠0 as L>1. For c odd the parity pattern also forces t even, and if 4 divides L then 4 divides t. Indeed e modulo 4 repeats 0,c,2,c by eight recurrence steps. Therefore for L twice an odd number E=L, and for c odd and L four times an odd number E=L.

It remains to rule out the possible extra halving t=L/4 when D divides L. In that case t is even for even c and a multiple of four for odd c. Work now over the integers with center t. The differences
`d_j=(a_{t+j}−a_{t−j})/(2t)`
are integral because d₀=0, d₁=c a_t/2 is integral, and
`d_{j+1}=c(t+j)d_j+d_{j−1}+c a_{t−j}`
for 1≤j<t. We claim d_{t−1} is even. For c even both initial values and forcing are even. For c odd, a_t mod 4 is 0 at t=0 mod 8 and 2 at t=4 mod 8. Modulo 2 the rule is
`d_{j+1}=j d_j+d_{j−1}+[4∤j]`.
The first eight entries starting at j=0 are 00111110 if d₁=0, and 01001001 if d₁=1. The next pair repeats the initial pair and the coefficients reset. Read position 7 in the first case and 3 in the second. Thus a_{2t−1}=1 mod 4t. This contradicts (1−2t)y=1 mod L since L=4t. Hence E=L/2 in the remaining case by the full period and divisibility. ∎

## 2. Generalized Franel sums at the binary boundary

[FC #12529](https://github.com/google-deepmind/formal-conjectures/pull/12529) at `b4362104da3dbb067626705faabe4d0d117b0368` asks about [Wiesner, MO 496222](https://mathoverflow.net/questions/496222/p-adic-valuation-of-some-generalized-franel-numbers). Write F(r)=Σ_{k=0}^n binom(n,k)^r, with n=2^q−1. The binary assertion with a fixed threshold is already [refuted](https://github.com/lefttosolve2/open-math-agents/pull/31863). The current [OMA proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-496222.lean) uses (m,q)=(20,5). The theorem below determines both sides of the transition and its exceptional point over a range of widths.

**Theorem (finite certificate plus unrestricted exponents).** For every 5≤q≤20 and every pair of distinct nonnegative integers u,v,
  
    ν₂(F(2u+1)−F(2v+1)) = 3q−2 + ν₂(u−v).

For all m≥1, with T=2^q−3q+2, the exact answer is

    ν₂(F(2^m+1)) = min(n,3q+m−3)   if m ≠ T,
                   n+2              if m = T.

The formula in the PR holds precisely for m<T on these widths. The first failure at q=5 is m=19, valuation 33 instead of 31. At m=20 it is 31 instead of 32. Independently of this width restriction, **every** q≥5 fails for all m≥n−1. Each odd a satisfies a^(2^m)=1 modulo 2^(m+2) by squaring from a²=1 mod 8. All entries a of the row are odd since the ratio from k−1 to k has equal powers of two in numerator 2^q−k and denominator k. Thus F(2^m+1)=F(1)=2^n mod 2^(n+1) for m≥n−1. This leaves the source's possible threshold depending on m open.

### Certificate and proof

Set h=3q−2 and S_j=Σ a(a²−1)^j over the row. The finite difference table in `verify_conjecture_results.py` certifies for each width, with b(j)=⌊log₂ j⌋, that

* S₁/2^h = 1 mod 8 and S₂/2^h = 12 mod 16.
* For 3≤j≤q+4, S_j is divisible by 2^(h+3+b(j)).

For larger j, symmetry and oddness give ν₂(S_j)≥3j+1. At j=q+5 this suffices, and afterward b increases by at most one per step. The finite checks use the independently evaluable identity S_j=Δ^j F(2x+1)|_{x=0}, summing odd powers of half the row twice, working modulo 2^(h+bitlength(q+4)+4). At step k the ratio is evaluated after cancelling 2^ν₂(k) exactly, so the remaining inverse is a unit. The modulus exceeds every required precision. There is no interpolation assumption.

By the binomial theorem F(2u+1)=Σ_j binom(u,j)S_j. Assume u>v. Vandermonde gives
`ν₂(binom(u,j)−binom(v,j)) ≥ ν₂(u−v)−b(j)`
for j≥1 by expanding in binom(u−v,i), i≥1, and using i binom(d,i)=d binom(d−1,i−1). Zero terms have infinite valuation. The j=1 term is strictly lowest since j=2 costs only one bit and S₂ has two extra. This proves the first assertion.

Set v=0, u=2^(m−1). Now F(1)=2^n. The lower valuation wins except at m=T. There divide F(2u+1) by u·2^h=2^n. Terms j≥3 vanish modulo 8, and the first three give
`1 + S₁/2^h + (u−1)S₂/2^(h+1) = 1+1−6 = 4 mod 8`
since 8 divides u. This proves the exact jump. ∎

## 3. Odd-prime part of the same PR

The restricted claim is [already proved in OMA #249530](https://github.com/lefttosolve2/open-math-agents/pull/249530). Here is a direct strengthening to **every positive even exponent** r+1. For an odd prime p, P=p^q with q≥1 and n=P−1,

    F(r+1) / (Pr) = −1 mod p, hence ν_p(F(r+1)) = q+ν_p(r).

Congruences for fractions are in the localization at p. Put B_k=(−1)^k binom(P−1,k). Then B_k/B_{k−1}=1−P/k, so B_k=1 mod p. The binomial theorem gives Σ B_k=0. The tail Σ_{i=k}^{P−1}B_i equals (−1)^k binom(P−2,k−1)=kB_k/(P−1) for k≥1 by Pascal cancellation. Since r+1 is even, summation by parts gives

    F(r+1) = Σ_{k=1}^{P−1} k B_k (B_k^r−B_{k−1}^r)/(P−1).

For x=P/k, ((1−x)^r−1)/(rx)=−1 mod p. Each term of degree j≥2 before division contributes after division a multiple of x^(j−1)/j, whose valuation is at least j−1−ν_p(j)≥1 for odd p. Dividing the displayed sum by Pr thus gives P−1 copies of −1/(P−1) modulo p. ∎

## Reproduction and scope

Run `python3 -I -B verify_conjecture_results.py` from this directory. The verifier imports only the standard library and reads no discovery code, data or other certificates. KMP on full cyclic words and direct rotations for N≤64 check the period classifications. A separate factorial sum checks the continuant expansion for N≤48 (the coefficient of c^(i−2k) in a_{i+1} is binom(i−k,k)(i−k)!/k! by substitution into the recurrence, with out-of-range terms zero). For q≤10 a full Pascal row checks the jump and its neighbors directly. The 477 odd-prime examples are regression checks. The infinite results rely on the proofs above.

The search covered the PR set, both source questions and their API answers, OEIS, OMA issue search, and targeted web searches on continuants and generalized Franel valuations. No claim of worldwide priority or peer review is implied. In particular the earlier [carryless product result](https://lefttosolve.com/p/mo-464360) was excluded from our novelty claims.

## 4. Minimum test sets for the two polygonal-number screens

[FC issue 9678](https://github.com/google-deepmind/formal-conjectures/issues/9678) reports extensive bounded searches against [OEIS/255916.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OEIS/255916.lean). We credit the issue for the nine additional candidates and the two endpoint values. Our result is the **optimal cardinality of a fixed set of test integers** over *unbounded* polygon parameters.

Write P_j(x)=x+(j−2)x(x−1)/2. For 3≤j≤k, let R_m(j,k) be the set of sums P_m(z)+P_j(x)+P_k(y) with z integral and x,y nonnegative integers. Write [B]={0,…,B}. A test set U⊆[B] is sufficient if for all j,k, containing U implies containing [B]. These tests concern the same pair throughout.

**Theorem.** The minimum possible size of U is 40 for (m,B)=(5,923) and 25 for (7,1722). Even fractional covers of the nonempty gap sets have these minima. The full prefix survivors are exactly

* m=5, the 66 pairs of sunPolygonalPairsSet2 plus (3,57).
* m=7, the 44 pairs of sunPolygonalPairsSet1 plus (3,k) for k in {34,35,36,37,38,40,43} and (4,38).

In particular universality requires membership in these enlarged lists, without any cutoff on j or k. Sufficiency for universality is unresolved. The endpoint B is indispensable in each screen. We make no minimality claim for tests that can use values above B.

**Proof with finite certificates.** Use the following test sets, in increasing order.

    m=5   10 11 19 20 21 25 32 33 34 38 43 46 60 65 68 75 81 84 96
          109 134 150 154 158 227 234 243 252 273 285 286 319 361
          399 414 439 490 571 839 923
    m=7   10 11 12 21 30 42 45 50 51 58 61 66 73 78 108 129 152 156
          195 211 220 274 367 923 1722

Both sets contain 10. For j≥11, both ordinary summands can only be 0 or 1 up through 10. Neither generalized sequence contains 8, 9 or 10, eliminating the entire tail. For 3≤j≤10 cap k at B+1, since P_k(2)=k and P_k increases. For |z|>B, P_m(z)≥|z|>B. These reductions leave 7,348 and 13,740 pairs. The independent verifier tabulates P_m(z)+P_j(x) in range and checks t by testing membership of t−P_k(y). All pairs passing the listed tests also pass every coordinate 0 through B and coincide with the lists above.

For the reverse inequality, `CERTS` in [the verifier](verify_conjecture_results.py#L149) supplies 40 and 25 explicit pairs respectively. Direct enumeration by triple sums gives nonempty, pairwise disjoint gap sets [B]∖R_m(j,k) within each certificate. Their unions contain 61 and 72 integers respectively. Each gap must be hit with weight at least one, so summing these constraints proves the lower bounds even for nonnegative real test weights. The gaps for (3,39) and (3,46) in the respective certificates are singletons {B}. All checks use integer arithmetic. ∎

The search that found these certificates used bitsets, inclusion pruning and a cover search. None of that search code is used to verify the witnesses. The covering argument has the same packing-versus-covering inequality as [SC #3050](https://github.com/1337isnot1337/solved-conjectures/pull/3050). Here equality is proved for unit costs by certificates. It does not establish ideality or equality at arbitrary integral costs.
