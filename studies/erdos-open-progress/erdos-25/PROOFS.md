# Erdős #25 — How much can a delayed congruence remove before its periodic density is visible?

**18 December 2026 · open, partial results**

I found neither a proof for arbitrary residues nor a counterexample. The main positive result below is an upper logarithmic density theorem with an explicit estimate on the exceptional scales, under a compatibility hypothesis on earlier tests. The estimate gives convergence in several regimes. A construction in Section 6 attains the extra logarithmic factor in the bound on one modulus. It leaves open whether such losses can accumulate. No novelty claim is needed for any of the conclusions.

## 1. Statement and prior art

Write \(D=\{n_1<n_2<\dots\}\subseteq\mathbb N_{>0}\), with one arbitrary \(a_q\in\{0,\ldots,q-1\}\) for each \(q\in D\). On positive integers put
\[
 B_q=\{m\ge q:m\equiv a_q\bmod q\}=\{a_q+qt:t=1,2,\ldots\},
 \qquad A=\mathbb N_{>0}\setminus\bigcup_{q\in D}B_q.
\]
The question is whether \(L_A(X)=(\log X)^{-1}\sum_{m\in A,\,m\le X}1/m\) has a limit as \(X\to\infty\). Equality activates the class, so it removes \(q\) if \(a_q=0\). If \(1\in D\), the answer for this system is immediate with \(A=\varnothing\). The use of real \(X>1\), inclusive upper cutoff, or \(H_{\lfloor X\rfloor}=\sum_{1\le m\le X}1/m\) in place of \(\log X\) makes no difference to existence, since \(H_{\lfloor X\rfloor}=\log X+O(1)\) by integral comparison.

I checked the [problem](https://www.erdosproblems.com/25), [thread](https://www.erdosproblems.com/forum/thread/25), [discussion](https://www.erdosproblems.com/forum/discuss/25), and [claims](https://www.erdosproblems.com/forum/thread/25/proof-claims). The two discussion views returned the same eight post identifiers. Seven comments, zero proof claims and zero expositions were displayed.

| Post | Visible content |
|---|---|
| [3374](https://www.erdosproblems.com/forum/thread/25#post-3374) | Tao relays Tenenbaum's interest and invitation to exchange ideas. |
| [4897](https://www.erdosproblems.com/forum/thread/25#post-4897) | Chojecki asks about those ideas. |
| [4898](https://www.erdosproblems.com/forum/thread/25#post-4898) | Tao points to contact information. |
| [4889](https://www.erdosproblems.com/forum/thread/25#post-4889) | Chojecki links two special cases and a quotient-sieve strategy. |
| [4893](https://www.erdosproblems.com/forum/thread/25#post-4893) | Sothanaphan links a check reporting a minor issue. |
| [4895](https://www.erdosproblems.com/forum/thread/25#post-4895) | Acknowledgment. |
| [1666](https://www.erdosproblems.com/forum/thread/25#post-1666) | Deleted placeholder. Its original text is unavailable. |
| [1668](https://www.erdosproblems.com/forum/thread/25#post-1668) | Weisenberg discusses \(n_1=1\). |

The [teorth registry, entry 25](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml#L457-L473) returned open, seven posts, with a formalized statement and no formal solution (file blob `beb76319ef213787aa3076cb50927a2884b30146`). The [formal-conjectures declaration](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/25.lean) at blob `10c055d34d5471f53101cb96fa9beb7cda927a2c` still had a proof placeholder. Public tree, catalogue and search checks on [humanfia/math](https://github.com/humanfia/math), [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) and [0thernes](https://github.com/0thernes) found no resolution. This finding is limited by public indexing and by the result caps of those searches.

* [Chojecki](https://www.ulam.ai/research/erdos25.pdf) supplies the first-removal decomposition, special cases and an unproved global charge condition. For the summable case the direct estimate \(|B_q\cap[1,X]|\le X/q\) justifies taking the infinite tail. For pairwise coprime moduli with divergent reciprocal sum, finite survival products tend to zero.
* [Wang, Sections 3–5](https://github.com/ShouqiaoW/erdos/blob/main/486/paper.pdf) uses repeated moduli bearing many different endpoint residues in #486, with strict activation. Its conclusion explicitly excludes a resolution of #25.
* [Mian and Siddique](https://github.com/ibrahimmian36/Triarius/blob/main/main.tex) give a profinite reduction and additional regimes. [Independent notes on #25](https://erdosproblems.ai/wiki/research/erdos_25/independent/bounded_quotient_blocks_and_recentering) give the total-footprint obstruction in Section 7 and a warning about recentering. [TheoremDB](https://theoremdb.org/records/R1222/) also records the unresolved question. The arguments needed below are included here.

## 2. Exact decomposition and results

Let \(C_q\) denote the full periodic class, without the lower cutoff. For finite periodic conditions use \(\mu\) for the fraction of residues in one common period satisfying them. Chinese remaindering is equivalent to using independent uniform prime-power coordinates. Indeed coprime moduli admit simultaneous representatives by Bézout's identity, unique modulo their product. For noncoprime moduli, pairwise agreement modulo each gcd suffices by retaining the deepest specified power at each prime.

Set
\[
 E_q=B_q\setminus\bigcup_{r\in D,\ r<q}B_r,\qquad
 e_q=\mu\left(C_q\setminus\bigcup_{r\in D,\ r<q}C_r\right),\qquad
 d_q=q e_q,\qquad \delta=1-\sum_{q\in D}e_q.
\]
The \(E_q\) partition the removed integers and the \(e_q\) telescope over finite prefixes. Hence \(0\le\delta\le 1\). On \(m\ge q\) all earlier tests are active. So \(E_q\) is periodic apart from a finite initial segment, and \(e_q=0\) means \(E_q\) is empty. Each fixed prefix has survivor logarithmic density \(1-\sum_{\rm prefix}e_q\). Indeed partial sums of a periodic indicator minus its period mean are bounded, so summation by parts against \(1/m\) gives error \(O(1)\), with a prefix-dependent constant. Consequently, without any extra assumptions,
\[
 \limsup_{X\to\infty} L_A(X)\le\delta. \tag{1}
\]
In particular \(\delta=0\) settles that case. Convergence of the finite periodic measures alone gives no reverse bound for the growing prefix.

**Compatibility hypothesis (H).** For each \(q\) with \(e_q>0\), take the earlier classes that intersect \(C_q\). Require that these earlier classes be pairwise compatible. This holds for a common profinite phase, meaning every finite list has a simultaneous representative. It also allows disjoint classes. It is a genuine restriction. For example the classes \(0\bmod 2\) and \(1\bmod 4\) both meet \(0\bmod 5\), are incompatible with each other, and leave positive new density for the last class.

**Theorem.** Under (H), put \(\ell_q=\log(2q)\) and for \(e_q>0\) set
\[
 b_q=1+\min\{\log(1/d_q),\,\log(1+\ell_q)\}.
\]
Terms multiplied by \(e_q=0\) are read as zero. With an absolute constant,
\[
 \sum_{m\le X,\ m\in E_q}\frac1m
 \ \ll\ e_q\left(\log(2X)+\ell_q b_q\right) \qquad(q\le X). \tag{2}
\]
The following are consequences.

1. \(\limsup L_A(X)=\delta\). More precisely for each \(\eta>0\), the indices \(j\ge1\) for which some \(X\in[\exp(2^j),\exp(2^{j+1})]\) satisfies \(|L_A(X)-\delta|>\eta\) have **finite sum of \(1/j\)**.
2. Convergence to \(\delta\) follows if \(\sum_{q\le X} e_q\ell_q b_q=o(\log X)\). In particular it follows if \(\sum_q e_q\log(1+\ell_q)<\infty\), or if \(j\sum_{2^{j-1}<\ell_q\le 2^j} e_q\to0\).
3. There is also a sufficient condition based on the primes supporting the earlier tests, proved in Section 5. Regardless of these sufficient conditions, a fixed power gap \(q\le m^{1-\epsilon}\) cannot contribute a persistent excess in (H).

The theorem permits infinitely many exceptional \(j\). It cannot by itself give the desired limit.

## 3. Quotients and the uniform upper sieve

For each relevant \(q\), retain only \(r<q\) with \(C_r\cap C_q\ne\varnothing\). Under (H) choose a simultaneous representative \(a_q+qB\) for these classes and \(C_q\), increasing it by a common period as necessary. On \(m=a_q+qt,\ t\ge1\), the earlier test becomes
\[
 r\mid q(t-B)\quad\Longleftrightarrow\quad v_r\mid t-B,\qquad v_r=r/\gcd(r,q).
\]
This follows by cancellation of the gcd. Write \(d_q(T)\) for the periodic fraction avoiding these tests when retaining only \(v_r\) having every prime factor \(\le T\), always retaining 1. The full avoidance fraction is \(d_q\) by counting along \(C_q\) over a common period. This also explains the eighth column of the finite oracles in the globally compatible case.

For fixed \(q\) and \(T\ge2\), take \(R_q\) to be the set of all prime divisors of retained or discarded \(v_r\), independent of \(T\). Requiring \(t-B\) to miss zero modulo every \(p\in R_q\) above \(T\) eliminates every discarded test, independently of the small-prime tests. Thus
\[
 d_q\le d_q(T)\le
 \min\left\{1,d_q\prod_{p\in R_q,\,p>T}(1-1/p)^{-1}\right\}. \tag{3}
\]
The following lemma converts the truncated density into an interval upper bound. The proof uses only finite prime sets and is included to make the uniformity explicit. In the lemma the letter \(E\) denotes a set of vectors, distinct from the integer sets \(E_q\).

### A uniform upper bound for decreasing divisibility conditions

This estimate applies to a common CRT phase, including the induced quotient of a coherent sieve. The implicit constant is absolute. The argument below includes the needed upper sieve.

#### Statement

Let \(T\ge 2\) be real, let \(I\) be any interval of length \(T\), and fix a residue system \(b\) compatible at every prime power. An ordinary integer or a profinite integer suffices. Write \(v_p(t-b)\) for the greatest matching depth, possibly infinity. Let \(E\) be any coordinatewise decreasing set of valuation vectors on the primes \(p\le T\). Let \(V_p\) be independent geometric variables with \(\Pr(V_p\ge a)=p^{-a}\) for integers \(a\ge 0\). Then
\[
 \#\{t\in I\cap\mathbb Z:(v_p(t-b))_{p\le T}\in E\}
 \ll T\Pr((V_p)_{p\le T}\in E).
 \tag{S1}
\]
The claim remains true for every interval of length at most \(T\), by enlargement. It does not require the modulus of a forbidden divisibility test to be at most \(T\), only its prime factors.

In particular choose increasing moduli \(q\) with one coherent phase \(A\), and representatives \(0\le a_q<q\). On \(m=a_q+qt\), \(t\ge1\), the earlier congruences are all active. Put
\[
 v_{q'}=q'/\gcd(q,q'),\qquad b=(A-a_q)/q.
\]
Here the division is coordinatewise in the profinite integers and is possible since \(A\equiv a_q\pmod q\). An earlier modulus \(q'<q\) hits exactly when \(t\equiv b\pmod{v_{q'}}\). For \(T\ge 2\), let \(d_q(T)\) be the periodic density of the complement of the union of those quotient congruences with all prime factors of \(v_{q'}\) at most \(T\), including \(v_{q'}=1\) if present. Their avoidance is a decreasing condition, with Haar probability \(d_q(T)\) by CRT. Thus the number of first hits in any quotient interval of length at most \(T\) is \(\ll T d_q(T)\). In particular the contribution to the harmonic sum for \(T<t\le 2T\) is \(\ll d_q(T)/q\). Dropping quotient tests containing a prime above \(T\) is essential to this argument. No summability across quotient scales is asserted.

#### Elementary estimates

For \(z\ge2\), the factorization of \(\lfloor z\rfloor!\) and \(\lfloor z/p\rfloor\ge z/(2p)\) for \(p\le z\) give
\[
 \sum_{p\le z}\frac{\log p}{p}\le 2\log z.
\]
Consequently
\[
 \log z\le Z(z):=\prod_{p\le z}(1-1/p)^{-1}\ll\log z .
 \tag{S2}
\]
Indeed the lower bound follows by retaining the positive integers up to \(z\) in the expanded product. For the upper bound compare to the product at \(s=1+1/\log z\), at most \(\sum n^{-s}\le1+\log z\). The log ratio is bounded by \(2\sum_{p\le z}(p^{-1}-p^{-s})\le4\). A related estimate for \(D_z=\prod_{p\le z}p^{V_p}\) is
\[
 \Pr(D_z\ge T^{1/4})\ll \exp(-\log T/(8\log z)).
 \tag{S3}
\]
In fact, for \(u=1/(2\log z)\),
\[
 \log\mathbb E D_z^u
 =\sum_{p\le z}\log\frac{1-p^{-1}}{1-p^{u-1}}
 \le \frac{e^{1/2}u}{1-e^{1/2}/2}\sum_{p\le z}\frac{\log p}{p}\ll1,
\]
and Markov's inequality suffices.

An interval of length \(N\ge z^5\) has \(\ll N/\log z\) integers avoiding one arbitrary prescribed residue modulo each prime \(p<z\). To see this, put \(R=z/2\) and let \(\mathcal D\) be the squarefree integers at most \(R\). Let \(\mu\) denote the Möbius function and \(\varphi\) Euler's totient. Define
\[
 G=\sum_{r\in\mathcal D}1/\varphi(r),\quad
 y_r=\mu(r)/(G\varphi(r)),\quad
 \lambda_d=d\sum_{r\in\mathcal D,\ d\mid r}\mu(r/d)y_r.
\]
Then \(\lambda_1=1\), \(|\lambda_d|\le d\), and Möbius inversion gives \(\sum_{d\in\mathcal D,\ r\mid d}\lambda_d/d=y_r\). Also \(G\gg\log z\). Indeed grouping \(\sum_{n\le R}1/n\) by the product \(r\) of the distinct prime divisors of \(n\) gives at most \(G\) on allowing every exponent \(\ge1\) at each such prime, and \(G\ge1\) covers small \(z\).

Let \(B_d(k)\) indicate that \(k\) satisfies the prescribed residue at every prime dividing \(d\). The square of \(\sum_{d\in\mathcal D}\lambda_d B_d(k)\) majorizes the desired avoidance indicator. Its sum over the interval is
\[
 N\sum_{d,e\in\mathcal D}\frac{\lambda_d\lambda_e}{\operatorname{lcm}(d,e)}
 + O(z^4)
 =N\sum_{r\in\mathcal D}\varphi(r)y_r^2+O(z^4)
 =N/G+O(z^4).
\]
This uses CRT with interval error at most two per pair, then \(\gcd(d,e)=\sum_{r\mid d,\ r\mid e}\varphi(r)\). The claimed sieve bound follows.

#### Proof of (S1)

We can assume \(T\ge 2^{16}\), since a nonempty decreasing set contains the zero vector and hence has probability at least \(1/Z(T)\). Put \(y=T^{1/16}\). Scan the primes \(p\le y\) in increasing order, keeping the running product of prime powers. As soon as it reaches \(T^{1/4}\), stop, recording on that last prime only the smallest exponent needed to reach the threshold. On earlier primes keep the exact exponents. If there is no crossing, record all the exponents through \(y\). These rules partition integer observations and geometric samples by the same finite family of records. A record gives a product \(d\le T^{5/16}\).

For a crossing at \(p\), an integer producing that record lies in a specified residue modulo \(d\). Upon writing it as \(r+dk\), the exact valuation conditions at each smaller prime \(\ell<p\) exclude one residue modulo \(\ell\) for \(k\). This follows by dividing the matching congruence by \(\ell^{v_\ell(d)}\), leaving an invertible coefficient modulo \(\ell\). For no crossing, the same holds at all primes through \(y\). The sieve above applies with \(z=p\) or \(z=y\) since \(T/d\ge T^{11/16}\ge y^5\). Therefore the number of integer observations per record is \(\ll T/(d\log z)\). This is \(\ll T\) times the geometric probability of that record, which is
\[
 \frac{1}{d}\prod_{\ell<p}(1-1/\ell)
 \quad\text{or}\quad
 \frac{1}{d}\prod_{\ell\le y}(1-1/\ell),
\]
respectively, by (S2).

Replace each record by the full vector of exponents of \(d\) on primes through \(T\), setting all unrecorded coordinates to zero and keeping the final exponent at the recorded minimum in the crossing case. These vectors are distinct, because running the scan on each vector recovers its record. Whenever an accepted observation has this record, the resulting vector lies in \(E\) by downward closure. Its geometric probability is \(1/(dZ(T))\). For no crossing, the record probability is at most a constant times this probability by (S2) and \(\log T/\log y=16\). Such observations consequently contribute \(\ll T\Pr(E)\).

For crossings, group the records by \(j\ge4\) with
\[
  2^{-j-1}\log T<\log p\le 2^{-j}\log T.
\]
The record probability is at most a constant times \(2^j\) times the probability of its full vector. Each such vector satisfies the increasing condition \(D_{T^{2^{-j}}}\ge T^{1/4}\). Increasing and decreasing events in a product law have intersection probability at most the product of their probabilities. For one coordinate this follows by taking an independent copy and multiplying the two oppositely signed differences of the indicator functions. Induct by conditioning on one coordinate, applying the remaining-coordinate inequality, and then using the one-coordinate inequality for the two monotone conditional expectations. Thus by (S3) the contribution of group \(j\), if nonempty, is
\[
 \ll T\, 2^j\Pr(E)\exp(-2^j/8).
\]
Summing proves (S1).

## 4. Proof of the theorem

Take \(T=2^h\), \(h\ge1\). On \(T\le t<2T\), the weight is at most \(1/(qT)\). The first-removal condition implies the decreasing condition from Section 3 after dropping the large-prime tests. Apply (S1) to this interval, using the common phase of just this \(q\) and its relevant predecessors. The harmonic contribution is
\[
 \ll \frac{d_q(T)}q
 \le \frac1q\min\{1,d_q\,W_q(T)\},\qquad
 W_q(T)=\prod_{\substack{p\in R_q\\p>T}}(1-1/p)^{-1}. \tag{4}
\]
Here and below the implicit constant in the first inequality is carried through the estimate. Since \(v_r\le r<q\), (S2) gives \(W_q(2^h)\ll\max(1,\ell_q/h)\). Also \(d_q\ge 1/Z(q)\) for \(q\ge2\) with \(e_q>0\). Indeed none of the \(v_r\) is 1, and missing zero on every prime up to \(q\) suffices. Thus the \(t=1\) contribution \(1/q\) at worst is \(O(e_q\ell_q)\), including the trivial \(q=1\) case.

For \(h>\lceil\log_2(2q)\rceil\) simply use \(O(e_q)\) per range. For the remaining ranges put \(n=\lceil\log_2(2q)\rceil\) and \(d=d_q\in(0,1]\). Their total is bounded by a constant times
\[
 \frac1q\sum_{h=1}^n\min(1,d n/h)
 \ll \frac{d n}{q}\big[1+\min(\log(1/d),\log(1+n))\big].
\]
For the first bound on the sum split at \(dn\), counting at most \(dn\) terms below the split and integrating \(1/h\) above it. If \(dn<1\), use \(1+\log n\le1+\log(1/d)\). The second bound follows directly from the harmonic sum. This proves (2).

Write \(F(X)=\sum_{q\le X} e_q\ell_q b_q\). For a fixed prefix through \(M\), subtract its future first removals and use (2). With \(\delta_M=1-\sum_{q\le M}e_q\), this yields for \(X\ge2\)
\[
 \delta_M-O_M(1/\log X)-C\left(\sum_{q>M}e_q+\frac{F(X)}{\log X}\right)
 \le L_A(X)\le\delta_M+O_M(1/\log X). \tag{5}
\]
In particular \(F(X)=o(\log X)\) suffices by first fixing \(M\) and finally sending it to infinity.

To prove the exceptional-index assertion, let \(\theta_0\) be the sum of \(e_q\) with \(\ell_q\le1\), and for \(i\ge1\) put \(\theta_i=\sum_{2^{i-1}<\ell_q\le2^i} e_q\). We have \(\sum\theta_i\le1\). Over the \(j\)-th interval in the theorem,
\[
 F(X)/\log X \ \ll\ G_j:=\sum_{0\le i\le j+2} 2^{i-j}(1+i)\theta_i.
\]
The extra two indices account for \(\log(2X)\). For \(i\ge4\), \(j\ge i-2\) implies \(1/j\le 2/i\). Interchanging nonnegative sums and using the geometric series, including the finitely many smaller \(i\) separately, gives
\[
 \sum_{j\ge1}G_j/j\ll\sum_{i\ge0}\theta_i<\infty. \tag{6}
\]
Given \(\eta\), choose \(M\) large enough to make all tail constants in (5) less than \(\eta/4\), then \(j\) large enough to control the fixed-prefix errors. Exceptions must have \(G_j\gg\eta\), proving the assertion. Since \(\sum1/j\) diverges there are arbitrarily late nonexceptional intervals for each tolerance. This and (1) give the limsup. If \((1+i)\theta_i\to0\), convolution with the geometric kernel gives \(G_j\to0\) by splitting off finitely many initial terms. The stated summability condition implies this because \(1+\log(1+\ell_q)\gg 1+i\) on the \(i\)-th band.

Finally, for \(0<\epsilon<1\), \(q\le m^{1-\epsilon}\) forces \(t+1>m/q\ge q^{\epsilon/(1-\epsilon)}\). Apart from finitely many small \(q\) depending on \(\epsilon\), every such range has \(h\gg_\epsilon\ell_q\). Hence (4) gives \(O_\epsilon(e_q)\) per range, and the limsup of the normalized sum from \(q>M\) satisfying the power gap is \(O_\epsilon(\sum_{q>M}e_q)\) for large \(M\). This tends to zero.

## 5. Additional convergence criteria

**Thin prime support of the quotient tests.** Under (H) suppose there are constants \(C_0\) and \(0\le\rho<1\) such that for every relevant \(q\ge2\) and \(2\le y\le q\),
\[
 \sum_{\substack{p\in R_q\\p>y}}\frac1p
 \le C_0+\rho\log\frac{\log q}{\log y}. \tag{7}
\]
Then the full limit is \(\delta\). Indeed \(-\log(1-1/p)=1/p+O(1/p^2)\) by summing the power series, so \(W_q(2^h)\ll_{C_0}\max(1,(\ell_q/h)^\rho)\). Since \(\sum_{h\le n}h^{-\rho}\ll_\rho n^{1-\rho}\), the charge through \(h=n\) is \(O_{C_0,\rho}(e_q\ell_q)\). The \(t=1\) estimate in Section 4 suffices. Now \(\sum_{q\le X}e_q\ell_q=o(\log X)\), by fixing a prefix and using \(\ell_q\le\log(2X)\) on the tail. Apply (5) with this improved charge.

**A more precise finite condition.** In (2) one can use
\[
 e_q\ell_q+\sum_{1\le h\le\lceil\log_2(2q)\rceil}d_q(2^h)/q
\]
in place of \(e_q\ell_q b_q\), directly by (4). For globally compatible residues and \(K\ge1\) an integer, the following exact identity measures how much is lost by omitting large primes. Fix a finite list, an initial prefix and the complementary suffix. Let \(N\ge2\) exceed or equal all moduli and \(K\). Draw \(V=\prod_{p\le N}p^{V_p}\) as in (S1), and let \(Q(V)\) be the least listed divisor of \(V\), when there is one. Here the definition of \(d_q(K)\) includes \(K=1\) and all zero increments. Only quotient modulus 1 survives the empty prime cutoff. If a compatible list has \(e_q=0\), some quotient modulus must equal 1, since otherwise \(t-B=1\) avoids all of them. With \(Z(1)=1\),
\[
 \sum_{q\ {\rm in\ suffix}}\frac{d_q(K)}{q}
 =\frac{Z(N)}{Z(K)}\Pr\big(Q(V)\ {\rm in\ suffix},\
 V/Q(V)\text{ has no prime above }K\big). \tag{8}
\]
For a fixed \(q\), write \(V=q r\). When \(r\) has no prime above \(K\), an earlier \(d\) divides \(V\) exactly when \(d/\gcd(d,q)\) divides \(r\), which is impossible for discarded tests. Each such \(q r\) has mass \(1/(qrZ(N))\). Summing over the allowed \(r\) gives \(Z(K)d_q(K)/(q Z(N))\) since divisibility in the independent geometric law agrees with periodic divisibility. The first-divisor events are disjoint. In particular the right side of (8) is bounded by \(Z(N)/Z(K)\) times the incremental periodic density, by translating the common phase to zero. The factor cannot just be discarded.

**Extensions.** The argument treats each \(q\) separately. It still works if the set of indices failing the local hypothesis has finite reciprocal sum, using \(H_{\lfloor X/q\rfloor}/q\) for each such term. Also, if there are finitely many lists each satisfying a sufficient convergence criterion above with its own prefix densities, the union of their deletions admits the finite-prefix approximation. For each list, the delayed union minus the fixed prefix has limiting logarithmic density equal to the difference of its total and prefix densities. This tends to zero as the prefix grows, and the union of finitely many errors is bounded by their sum. The exceptional-index conclusion likewise extends to a finite union by taking a common good index outside the union of the exceptional sets for each fixed tolerance and approximating each list by a fixed prefix there.

### Measuring the loss from incompatible predecessors

There is a version of the estimate that can be applied to **every** residue list. For \(e_q>0\), among the subsets \(S\) of earlier moduli for which \(C_q\) and the \(C_r,\ r\in S\), have a simultaneous representative, define
\[
 f_q=\min_S\mu\left(C_q\setminus\bigcup_{r\in S}C_r\right).
\]
Set \(f_q=0\) if \(e_q=0\). This is a finite optimization, with the empty subset allowed, and \(e_q\le f_q\le1/q\). For each \(q\) separately, its actual first removals form a subset of the first removals in a minimizing list followed by \(q\). The latter list satisfies (H). Thus (2) holds with the right side evaluated at \(f_q\) and \(qf_q\), even if no single coherent list realizes all the minima. In (5) the actual finite-prefix limit \(\delta_M\) stays unchanged. Only the error terms on the lower side need the replacement.

Consequently if \(\sum_q f_q<\infty\) then the exceptional-index result and the limsup equality follow by the same proof. If also \(\sum_{q\le X}f_q\ell_q[1+\min\{\log(1/(qf_q)),\log(1+\ell_q)\}]=o(\log X)\), with zero terms omitted, there is convergence. Under (H) these \(f_q\) equal \(e_q\). Outside (H) the finite-prefix telescoping applies only to \(e_q\). For the example with moduli \(2,4,5\), the values at 5 are \(e_5=1/20\) and \(f_5=1/10\). This route leaves an explicit cost for dropping incompatible earlier classes.



## 6. Sharpness for one modulus

Here is a family demonstrating the size of the error one must handle even for compatible residues. For every sufficiently large prime \(q\) use **all primes through \(q\)** as the list and take \(a_q=0\). At primes \(p<q\) take \(a_p\equiv q b_p\bmod p\). For \(p\le7\) put \(b_p=0\). Independently for \(7<p<q\) take \(b_p\) uniformly in
\[
 \{\lceil\sqrt p\rceil,\ldots,p-1\}.
\]
All the congruences are jointly compatible by CRT. At \(m=qt\), the class at \(q\) is the first removal precisely when every earlier \(p\) misses \(t\bmod p\) with its label \(b_p\). In particular
\[
 d_q=1/Z(q-1)\asymp1/\log q,\qquad e_q=d_q/q.
\]
For \(2\le t\le q\), \(t\equiv1\bmod 210\), primes up to 7 miss deterministically, as do the random primes \(p>t^2\). At remaining random primes the chance of a hit is at most \(1/(p-\lceil\sqrt p\rceil)\). Hence
\[
 \Pr(qt\in E_q)
 \ge\prod_{7<p\le t^2}\left(1-\frac1{p-\lceil\sqrt p\rceil}\right)
 \gg \frac1{\log(2t)} .
\]
Adding factors for primes outside the list only decreases the product. The ratios to \(1-1/p\) are positive and differ from 1 by \(O(p^{-3/2})\), so their finite products are uniformly bounded below by a positive constant, by taking logs and comparing to \(\sum_{n>7}n^{-3/2}\). Now use (S2).

Each sufficiently late interval \([2^h,2^{h+1})\) contains \(\gg 2^h\) of these \(t\), giving an expected harmonic contribution \(\gg1/(q(h+1))\) from each whole interval up through \(q\). Some labeling therefore gives
\[
 \sum_{\substack{m\le q^2\\ m\in E_q}}1/m\gg(\log\log q)/q,\qquad
 e_q\log(q^2)\asymp1/q. \tag{9}
\]
A deterministic choice is the lexicographically first maximizer of the rational sum on the left over this finite set of labels. Equation (2) gives a matching upper bound up to absolute constants. In particular a bound by a universal constant times \(e_q\log(2X)\) per first removal is false. The maximizing labels can depend on \(q\), and even the displayed lower bound divided by \(\log(q^2)\) vanishes. This is a counterexample to a proposed **estimate** only. It does not supply an oscillating infinite sieve. Extending any such prime list by all subsequent primes gives limiting density zero.

## 7. Counterconstruction analysis

### What a small periodic union can do

For a finite list \(F\) of distinct moduli write \(U_F\) for the union of the completed classes and \(M_F\) for the union of their zero classes. Then
\[
 \sum_{\substack{q\in F\\q\le X}}\frac1q
 \le\sum_{\substack{n\le X\\n\in M_F}}\frac1n
 \le H_{\lfloor X\rfloor}\mu(M_F)
 \le H_{\lfloor X\rfloor}\mu(U_F). \tag{10}
\]
For the last inequality decompose a common period into prime-power coordinates. With all other coordinates fixed the nonempty sections of the classes are residue cylinders in the remaining coordinate. Their union has measure at least the largest individual measure. Resetting that coordinate's residues to zero nests the sections and attains exactly this minimum. Repeat over coordinates. For the middle inequality discard moduli \(>X\) first. Draw the independent geometric exponents through \(X\) from (S1). The product has probability \(1/(n Z(X))\) at each integer composed of these primes. Conditional on product \(\le X\), its law is \(1/(n H_{\lfloor X\rfloor})\). Membership in the multiples is increasing and the cutoff decreasing. The product inequality proved in Section 3 and the CRT formula for the unconditioned probability prove (10). The empty list and \(X<2\) are immediate.

Let \(D_{F,K}(X)\) be the set of \(m\le X\) deleted by some \(q\in F\) with \(1\le\lfloor m/q\rfloor\le K\). Each \(q\) can supply only \(a_q+qt\), \(1\le t\le K\). Consequently
\[
 \frac1{H_{\lfloor X\rfloor}}\sum_{m\in D_{F,K}(X)}\frac1m
 \le H_K\,\mu(U_F). \tag{11}
\]
This is the bounded-quotient obstruction from the independent notes cited above. It holds for an entire epoch with arbitrary overlaps, also for growing \(K\) if \(H_K\mu(U_F)\to0\). It rules out the proposed small-total-measure construction by splitting Wang's moduli into distinct comparable variants. The original skeleton at scale \(2^j\) has at most \(2^{O(\sqrt j)}\) choices. An interval shorter than each modulus has room for at most one endpoint per singleton modulus. Even replacing the skeleton by a far larger one leaves (11).

For a common phase one can instead count only new coverage. If a deletion beyond a fixed prefix, missed by the prefix, uses \(q\), no earlier prefix modulus \(d\) divides \(q\). Otherwise \(C_q\subseteq C_d\) and \(m\ge q\ge d\). Thus the witnessing moduli themselves belong to \(M_F\setminus M_{\rm prefix}\) for a full list \(F\) through \(X\). Their normalized reciprocal sum has limsup bounded by the difference of total and prefix periodic densities. Indeed (10) bounds the first term and the fixed multiple union has its periodic limit. Under compatibility, multiple and completed densities agree at every finite stage by translation. Multiplying by \(H_K\) and then growing the prefix gives zero for each fixed \(K\). This argument also works for a finite union of common-phase lists, by considering the prefix within each list separately.

### A bound that retains the earlier classes for arbitrary residues

Let \(U\) be a fixed finite earlier union, and \(P\) any finite set of primes containing all prime factors of its period. In a finite new family \(F\) through \(X\), write each \(q=b h\) with all primes of \(b\) in \(P\) and none of \(h\) in \(P\). Define the finite periodic union \(V_h=\bigcup_{bh\in F}[a_{bh}]_b\) in the coordinates from \(P\), where \([a]_d\) means the full congruence modulo \(d\). With \(h\) ranging only over the nonempty groups,
\[
 \mu(U_F\setminus U)\ \ge\
 \left(\prod_{p\le X,\,p\notin P}(1-1/p)\right)
 \sum_h\frac{\mu(V_h\setminus U)}h. \tag{12}
\]
In fact the compression proof of (10) can be applied only outside \(P\), leaving \(U\) fixed. In those outer coordinates sample the independent geometric exponents. Whenever their product equals \(h\), every compressed test for group \(h\) passes its outer part, regardless of the inner coordinates. These product events are disjoint with probabilities \(\prod_{p\le X,p\notin P}(1-1/p)/h\). This proves (12).

This identifies the dependence on the old period. There is also a direct, albeit nonuniform, bounded-quotient estimate. Write \(L\) for any period of \(U\). In one surviving residue \(c\bmod L\), the new compatible tests give a union in the progression \(m=c+Ln\) with reduced moduli \(s=q/\gcd(q,L)\). Each \(s\) occurs at most \(\tau(L)\) times because \(q/s\) divides \(L\), with \(\tau\) denoting the divisor count. Keep a single class per distinct \(s\) and apply (10). Since \(1/q\le1/s\), the normalized harmonic sum of bounded-quotient deletions outside \(U\) is at most
\[
 H_K\,\tau(L)L\,\mu(U_F\setminus U). \tag{13}
\]
Indeed the per-residue upper bound is \(H_K\tau(L)\) times the conditional density of the entire new union in that residue, and the sum of those conditional densities over surviving residues is \(L\mu(U_F\setminus U)\). Delays of the old prefix do not affect new hits, since each occurs above its own modulus. Nothing proved here forces its remaining increment to decay faster than \(1/(L\tau(L))\). Replacing the right side of (11) by just the increment, without proving new uniformity, would miss this issue.

### The exact missing step for alternating epochs

For instance, fix \(0<4\eta<c<1\). Suppose that beyond every lower bound one could find a finite singleton family \(F\) with all moduli above that bound, \(\mu(U_F)\) arbitrarily small, and a cutoff \(Y>1\) where its delayed deletions have harmonic mass at least \(c\log Y\). Then there would be a counterexample. Recursively wait for \(X_j\) beyond the last cutoff at which finite-past survival is at least \(1-2\eta\) in logarithmic average. This is possible since the completed measures of the blocks can be required to be at most \(\eta 2^{-j}\), \(j\ge1\). Install such a block above \(X_j\), taking \(X_j\) sufficiently large to ensure \(H_{\lfloor Y\rfloor}/\log Y\le1+\eta\) at every later \(Y\). Wait past both \(Y_j\) and its largest modulus before the next step. These choices define a single strictly increasing sequence. The final averages are at least \(1-2\eta\) at \(X_j\) and at most \(1+\eta-c\) at \(Y_j\). By (11) the hypothetical input needs unbounded quotients. I do not have this input. A construction taking advantage of large overlaps with previous unions could also evade this particular sufficient criterion.

For the zero-phase case (10) plus the opposite fixed-prefix bound proves logarithmic convergence for every set of multiples. Thus blocks causing only natural-density excursions there cannot suffice. Even a direct finite comparison of translated delayed sums with the corresponding multiples fails. At \(X=18\), replacing the last residue in \((2,0),(3,0),(5,0)\) by 2 loses 5 and gains 7 and 17. The increase is \(1/7+1/17-1/5=1/595\), with unchanged completed density. This small example from the independent notes cautions against extending the product argument to an arbitrary translation.

## 8. What remains and how to reproduce the checks

For a finite family satisfying (H), summing (2) gives
\[
 \frac1{H_{\lfloor X\rfloor}}\sum_{\substack{m\le X\\m\in\cup_{q\in F}B_q}}\frac1m
 \ll \big(1+\log(1+\log(2X))\big)\,\mu(U_F)
 \quad (X\ge2).
\]
This permits **arbitrary quotients**. Within this class a fixed-size deletion at a very large cutoff costs at least a constant times \(1/\log\log X\) in total periodic measure. That cost can still be summable over very sparse cutoffs. Equation (6) has the same limitation. A summable sequence could have \(\theta_{2^k}=2^{-k}\), so summability alone does not imply \(i\theta_i\to0\). This illustrates a logical gap without asserting that such a sequence is realized by a sieve.

In the unrestricted problem the earlier tests on a quotient may even exclude several different residues at a single prime. The decreasing valuation condition used in (S1) then has no justification. Even in (H), (9) obstructs a termwise improvement of (2). A proof needs control over how often large errors can occur together, or another approach. No construction here realizes a persistent excess on a sequence of logarithmic windows. **The answer to #25 has not been determined in this report.**

### Exact finite checks

Run `./replay.sh` in this directory. The script bounds each Python invocation by `timeout -k 5` with an explicit duration. No C++ helpers were used. The three runs use `-I -B`, `-I -O -B` and `-I -B -W error`. The two implementations share only the specification and test data. They import no project code.

* [Oracle A](oracle_a.py) scans each positive integer directly and computes periodic fractions by recursively conditioning on one prime digit. For the quotient statistic, write \(q=u h\) with \(u\) supported on primes \(\le K\) and \(h\) on larger primes. Among earlier moduli \(d g\) split the same way, keep \(g\mid h\). The decrease in survival from adjoining \(u\) to these \(d\)'s, divided by \(h\), is the \(q\)-term of (8) after canceling the Euler factor.
* [Oracle B](oracle_b.py) uses generalized CRT inclusion–exclusion on intersections of progressions, with the largest selected activation as the lower endpoint. It scales weights by \(\operatorname{lcm}(1,\ldots,600)\). It computes the quotient statistic by removing common factors with \(\operatorname{lcm}(1,\dots,K)\) repeatedly and using inclusion–exclusion over earlier divisors of a multiple of \(q\).
* [Corpus](cases.py) and [comparison](audit.py) are external to both oracles. Input rows are `[X,K,cut,[[q,a],...]]`, with \(1\le X\le600,\ 1\le K\le100\), at most eight increasing moduli in \([1,30]\), signed representatives, and a prefix length from zero through the entire list. Output fields are full and prefix completed union densities, full delayed harmonic mass, delayed mass missed by the prefix, the latter restricted to existence of a witness with \(\lfloor m/q\rfloor\le K\), \(\sum_{q\le X}1/q\), a compatibility Boolean, and the left side of (8) or null for incompatible systems. The suffix in (8) includes listed moduli above \(X\). All rational outputs are reduced numerator-denominator pairs. The bounded statistic uses any witness, distinct from a bound on the first witness.
* The [replay log](logs/replay.txt) records byte-for-byte parity for 4,066 cases, including 3,031 globally compatible lists. The shared result SHA-256 is `0e4355b87a3989df024bab9fde5ff3f359cf88c3d989621c542daf1673667277`. The input corpus is regenerated by `cases.py` (SHA-256 `4b65824c960493e5f9a871d7df4e692ce2b2c915024002aed4a0a4b08b46e713`) and the reference output is [results.json](results.json). Each mode rejected 36/36 deliberately incorrect mathematical answers in each oracle's results. These use six primes and six errors covering activation on both sides, dependence, incompatibility, dropping the rough-prime condition in (8), and the quotient cap. The headline count of 36 excludes 32 additional output mutations and the separate malformed-input suites of 37 and 38. The audit checks source syntax for floating literals, ordinary division and bare assertions. The finite evidence does not verify infinite limits.

### Lean 4

Run `lean/check.sh`, or `./replay.sh --lean`. [Sieve25.lean](lean/Sieve25.lean) imports only Init. `lean/check.sh` is meant to run `lake build` and `lake env leanchecker --fresh Sieve25` and write `lean/build.log`, but no such log is committed and no CI job builds this project, so the Lean file is unreplayed in this repository. A text search finds no `sorry`, `admit`, `native_decide` or `axiom` in it; that it compiles, and that the dependencies printed by `#print axioms` are contained in `propext`, `Classical.choice` and `Quot.sound`, has not been checked here.

The theorems cover activation, gcd cancellation and the finite-phase quotient test, preservation of avoidance when passing to a divisor, exactness of removing nonsmooth tests for a smooth residual integer, uniqueness of the first divisor, and a scaled integer harmonic bound over dyadic ranges. In `logloss` one can choose a common multiple of the denominators as the weight to recover the rational inequality without rounding. The analytic sieve, probability bounds, limiting arguments and the unrestricted conjecture are outside this formalization.
