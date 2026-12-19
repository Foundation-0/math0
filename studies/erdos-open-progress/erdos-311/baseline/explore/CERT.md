# A certificate using fifteen successive records

This note proves an upper bound on the lower limit for every fixed rational target. It leaves the existence of a positive limit unresolved. The argument extends the consecutive-record idea of [Sawin](https://www.erdosproblems.com/forum/thread/311#post-7308), [the plateau argument of iis:2612.00594](https://isitsolved.com/journal/2612.00594/an-unconditional-record-spacing-bound-for-erdos-problem-311), and the [fifteen-factor manuscript](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos). The product here has degree 376.

Let \(d_t(n)\) be the smallest nonzero absolute error when subtracting a fixed rational \(t\) from a reciprocal subset sum of height at most \(n\). Then
\[
 \liminf_n\frac{-\log d_t(n)}n\le\frac{5}{2(2+q_*)}
 < 0.81272439812448,
\]
where \(q_*\) is specified below. All terminating decimals in the proof denote rationals.

## Record ratios

Suppose \(c\ge 0.8127=:c_0\) and \(d_t(n)\le \exp(-cn)\) eventually. List the successive strict record heights as \(n_m\) and choose signed errors \(e_m\) realizing them. There must be infinitely many, and
\[
 0<|e_m|=d_t(n_{m+1}-1)\le \exp(-cn_{m+1}+O(1)).
\]
The last identity uses the plateau between successive records. For large \(N\), the least common multiple \(L_N\) clears the errors of height at most \(N\), including the target. At a prime \(p\gg N\) up to \(N\) one has \(p^2>N\) eventually. In units of \(L_N/(2p)\) modulo \(p\), the scaled error \(L_N e\) has label 0 for height \(<p\), label in \(\{0,2\}\) below \(2p\), and label in \(\{0,1,2,3\}\) below \(3p\). This follows by reading the possible contributions of \(p\) and \(2p\).

Abbreviate \(x=e_m,y=e_{m-1},z=e_{m-2}\) and \(V=n_{m+1},N=n_m,M=n_{m-1}\). At every prime above \(N/2\) and at most \(N\), one of the scaled forms \(x,y,x-y\) vanishes modulo \(p\). The three are all nonzero by strict decrease of magnitudes. Thus
\[
 c(V+2N)\le\tfrac52 N+o(N).
\]
Indeed, the absolute value of the nonzero integer \(L_N^3xy(x-y)\) is at most \(\exp(3N-c(V+2N)+o(N))\) and at least \(\exp(N/2+o(N))\) by the prime number theorem. In particular \(r_m=n_{m+1}/n_m\) eventually satisfies \(r_m<1.077\).

None of the forms \(x-y-z,x-y+z,x+y-z\) vanishes for large \(m\). Otherwise one error equals the sum of the remaining two. All three would then have size \(O(\exp(-cN))\), since \(|z|\le|x|+|y|\). The two summands cannot both have label 2 at primes above \(N/2\) and up to \(N\). Their product scaled by \(L_N^2\) therefore yields \(2c\le 3/2+o(1)\), impossible.

For a lower bound on successive ratios use
\[
 [xyz(x-y)(x-z)(y-z)]^2(x-y-z)(x-y+z)(x+y-z).
\]
Above \(N/2\) at least six scaled factors vanish at each prime up to \(N\). Among the labels of \(0,x,y,z\), a split of two and two gives two equal pairs and two vanishing final factors. Every other split gives at least three equal pairs. In \((N/3,N/2]\) at least one factor vanishes, because distinct labels require \(1+2=3\). On \((M/2,N/2]\) at least two vanish since \(0,y,z\) have binary labels. The prime number theorem therefore gives
\[
 c_0(2V+4N+9M)\le (34/3)N+M/2+o(N).
\]
For \(r=\liminf r_m\), pass to a subsequence with \(r_{m-1}\to r\) to get
\[
 r\le f(r)=\frac{34/3+1/(2r)}{2c_0}-2-\frac9{2r}.
\]
On \([1,1.075]\), \(f(r)-r\) increases, and at 1.075 equals \(-94309/41935320\). Consequently eventually every ratio lies in \([l,u]=[1.075,1.077]\).

## The integer certificate

The file [certificate.txt](certificate.txt) gives a table of 15 rows and 9 nonnegative integers per row. Index rows by \(i=0,\ldots,14\) and put \(N_i=n_{m-i}\). Row \(i\) gives six exponents for
\[
 X,\quad X-Y,\quad X-Z,\quad X-Y-Z,\quad X-Y+Z,\quad X+Y-Z,
 \qquad (X,Y,Z)=(e_{m-i},e_{m-i-1},e_{m-i-2}).
\]
Terms outside the fifteen records always have exponent zero. Multiply all the indicated factors with multiplicity to form \(F\), nonzero by the preceding argument. Counting a form by its oldest participating error gives the vector
\[
 A=(4,14,28,38,24,32,46,38,24,29,36,19,11,18,15).
\]
Both the degree and \(\sum A_i\) equal 376. Hence
\[
 \log|F|\le -c\sum_{i=0}^{14} A_i n_{m+1-i}+O(1).
\]

Let \(h_{ij}\) be the last three entries of each row, \(j=1,2,3\). The number of factors that could have a pole at any prime \(N_{14}/3<p\le N_0\) is bounded by
\[
  \sum_{i,j} h_{ij}\mathbf 1_{p\le N_i/j}.
\]
To verify this, process the 45 events \((i,j)\) in decreasing order of \(N_i/j\), starting with all levels zero. The order agrees with sorting \(l^{-i}/j\) and also with sorting \(u^{-i}/j\). For any comparison between two rows their height ratio lies between the corresponding powers of \(l\) and \(u\). A crossing would require a power to straddle 2, 3 or \(3/2\). This is excluded by \(u^9<2<l^{10}\), \(u^{14}<3\), and \(u^5<3/2<l^6\).

An event sets the level of row \(i\) to \(j\). At levels 0, 1 and 2 use the three label sets already derived. At level 3 use a single wildcard. Every form involving a wildcard with nonzero coefficient counts toward the possible poles. For an ordinary form, count it when its evaluation on the labels is nonzero. A zero label evaluation guarantees divisibility by \(p\) after scaling, so the upper estimate is valid. For each prefix of events the maximum possible count, including multiplicity, is the cumulative sum of the entries \(h_{ij}\). The following finite recurrence reproduces the check. The use of a fresh symbol for each wildcard is equivalent to the wildcard rule.

~~~text
start with levels (0,...,0) and budget 0
for (i,j) in decreasing order of l^(-i)/j
    level[i] = j
    budget += h[i,j]
    states = {(0,0) -> 0}
    for k from 14 down to 0
        new = empty
        for ((y,z),v) in states
            for x in labels(level[k])
                score = v + dot(first six entries of row k,
                                 indicators for the six forms on x,y,z)
                take maximum of new[(x,y)] and score, defaulting to zero
        states = new
    check max(values(states)) = budget
~~~

In the recurrence the state gives the two oldest labels needed to extend a suffix by one row. Contributions from still older rows have already been maximized. Induction over the suffix length proves the recurrence. The successive maxima are

~~~text
14 44 56 68 98 128 140 152 182 197 203 203 219 233 241
256 262 262 278 278 294 296 304 308 314 316 330 332 342 346
346 350 356 358 366 368 368 372 372 373 373 375 376 376 376
~~~

For \(p\le N_{14}/3\) the full budget 376 bounds the number of possible poles, and prime powers beyond the first contribute at most \(376\sum_{p^k\le N_0, k\ge2}\log p=o(N_0)\) to the log denominator. The prime number theorem now gives
\[
 \log\operatorname{den}(F)\le \frac16\sum_i D_i n_{m-i}+o(n_m),
 \quad D_i=6h_{i1}+3h_{i2}+2h_{i3},
\]
where
\[
 D=(106,236,100,94,236,236,100,94,230,122,0,106,116,0,0).
\]
Since \(F\ne0\), its absolute value is at least the reciprocal of its reduced denominator. We have proved
\[
 6c\sum_i A_i n_{m+1-i}\le\sum_i D_i n_{m-i}+o(n_m).
\]

## Summation over records

Set \(q=\limsup_m n_m^{1/m}\in[l,u]\) and \(b_m=n_m q^{-m}\). Then \(\limsup b_m^{1/m}=1\). Choose \(m_s\ge s^2\) with \(b_{m_s}\ge\exp(-m_s/s)\). Multiply the last inequality by \(q^{-m}w_m\), where \(w_m=\exp(-2|m-m_s|/s)\), and sum over all \(m\ge m_0\) for sufficiently large fixed \(m_0\). The sum \(T_s=\sum_{m\ge m_0}b_m w_m\) converges for each \(s\), and \(T_s\ge\exp(-m_s/s)\). Every fixed initial segment contributes \(o(T_s)\) by the extra exponential decay in the weights. Thus an \(o(n_m)\) error contributes \(o(T_s)\) after summation by splitting off a fixed initial segment. For any fixed integer shift \(k\), the shifted weight ratio is between \(\exp(-2|k|/s)\) and \(\exp(2|k|/s)\). Changing index and disposing of finitely many boundary terms yields
\[
 \frac{\sum_{m\ge m_0} w_m q^{-m} n_{m+k}}{T_s}\to q^k.
\]
Apply this both to the fifteen-record inequality and the pair inequality. Consequently
\[
 c\le \min\{C(q), B(q)\},\quad
 C(q)=\frac{\sum_i D_i q^{14-i}}{6\sum_i A_i q^{15-i}},\qquad
 B(q)=\frac{5}{2(q+2)}.
\]
The function \(B\) strictly decreases. For \(C'\), after removing a positive factor, its sign is that of
\[
 \sum_{i,j}(j-i-1)D_i A_j q^{28-i-j}.
\]
Substituting \(l\) for \(q\) in positive summands and \(u\) in negative summands gives a rational lower bound exceeding 791814. Therefore \(C\) strictly increases. Direct substitution gives opposite signs, negative then positive, for \(C-B\) at 1.07607351984172 and 1.07607351984173. The unique crossing \(q_*\) on \([l,u]\) therefore gives the claimed bound. Any larger lower limit would allow an eventual \(c>B(q_*)\) in the initial hypothesis.

## Discovery and scope

A numerical linear program suggested the integer exponents. For fixed geometric ratios near the earlier threshold, the objective minimized a sum of interval lengths times maximum allowed pole counts, normalized by the archimedean weights. A dynamic program added constraints for the most expensive local labels. The proof depends only on the displayed integer certificate and exact comparisons. It needs neither an optimality claim for the search nor a geometric-ratio assumption on the actual records. No implication about zero lower limit or positive convergence follows.
