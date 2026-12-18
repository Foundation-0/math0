# An upper bound from three consecutive hits and three prime factors

Write \(A_k(x)\) for the part of \(A(x)\) with \(\Omega(u)=k\), counting multiplicity in \(\Omega\). Write \(L=\log x\) and \(\ell=\log L\). The following are **paper proofs**. The constants in the big-O bounds are absolute unless a parameter dependence is indicated.

\[
\boxed{\begin{aligned}
\sum_{k\ge3} A_k(x)&\ll x\ell^2/L^3,\\
A_2(x)&\le (\log(8/5))\, x/L + O(x\ell/L^2).
\end{aligned}}
\]

In particular the same upper bound as for \(A_2\) holds for \(A\). This improves the order of the upper bound recorded in [Jain's December 2026 preprint](https://aixiv.online/abs/2612.04324). No priority claim is made. This estimate is much larger than any fixed sublinear power of \(x\).

We use the standard prime number theorem in the form \(\pi(t)=t/\log t+O(t/\log^2 t)\). Only the semiprime leading constant needs the PNT, and the qualitative PNT suffices there if one accepts an \(o(x/L)\) remainder. Chebyshev's upper bound suffices for all other steps.

## 1. Averaging the number of factorial hits

For primes \(p\) put \(S_p=\{1\le n<p:p\mid n!+1\}\). We claim that for \(P\ge 2\)

\[
\sum_{P\le p<2P} |S_p|\ll P^{8/5}.
\tag{1}
\]

The first and last terms of each ordered set cost at most two hits. For interior terms, let \(a,b\) be the consecutive gaps before and after the hit \(n\). Neither gap can be one since \(j!\equiv (j+1)!\equiv-1\pmod p\) forces \(j\equiv0\pmod p\). For \(2\le H\le P\), at most \(4P/H\) interior hits per prime have a gap exceeding \(H\), by summing all gaps. At every other interior hit \(n\), cancellation modulo \(p\) gives a common root of

\[
 F_a(Z)=\prod_{i=0}^{a-1}(Z-i)-1,\qquad
 G_b(Z)=\prod_{j=1}^b(Z+j)-1
 \quad(2\le a,b\le H).
\]

Their resultant \(D_{a,b}\) is a nonzero integer. Indeed, if \(a,b\ge3\), for \(\Re z\le-1/2\) the first product has modulus at least \((1/2)(3/2)(5/2)>1\), and for \(\Re z\ge-1/2\) the second has the same lower bound. If \(a=2\), the irreducible quadratic \(F_2=Z^2-Z-1\) has a positive root, which cannot annul \(G_b\). A shared complex root would force both roots to be shared because the coefficients are rational. For \(b=2\), the irreducible quadratic \(G_2=Z^2+3Z+1\) has a root less than \(-2\), which cannot annul \(F_a\).

The Sylvester determinant has size \(a+b\le 2H\), with entries bounded by \(1+(\lfloor H\rfloor+1)!\) by the sums of absolute coefficients of the products. The determinant expansion gives

\[
 \log|D_{a,b}| \ll H^2\log(2H).
\]

If the polynomials share \(d_p\) distinct roots in \(\mathbb F_p\), the Sylvester matrix has rank deficiency at least \(d_p\) modulo \(p\). In the convention with rows consisting of coefficients of shifts \(Z^j F_a\) and \(Z^j G_b\), evaluation at those roots yields \(d_p\) independent null vectors by Vandermonde. Consequently \(p^{d_p}\mid D_{a,b}\), as one sees by selecting a row basis modulo \(p\) and subtracting integer combinations of those rows from all the other rows to make them divisible by \(p\). Every center for this fixed pair \((a,b)\) is a different residue modulo its prime. Thus

\[
 \sum_{P\le p<2P}d_p
 \le \frac{\log|D_{a,b}|}{\log P}
 \ll H^2.
\]

Summing over the gap pairs and including the discarded hits gives \(O(P+P^2/H+H^4)\). Take \(H=P^{2/5}\), enlarging the constant for bounded \(P\), to obtain (1). This method also counts visits to any one prescribed nonzero residue per prime.

## 2. Semiprimes

Let \(p=P^-(u)\). Every witness satisfies \(n<p\), and every prime dividing \(n!+1\) exceeds \(n\). There are at most \(n\) distinct such primes since \(n!+1\le(n+1)^n\). For \(u=pq\) and a fixed \(p\) this leaves at most \(p|S_p|\) possibilities for \(q\). Including impossible square lifts only enlarges the bound. By (1) and dyadic summation, **the number of qualifying semiprimes with least prime at most \(Y\) is \(O(Y^{13/5})\)**, without any upper cutoff on \(u\).

Choose \(Y=x^{5/13}/L\), so that this part costs \(O(x/L^{13/5})\). For larger \(p\), dropping the divisibility condition gives at most

\[
 \sum_{Y<p\le\sqrt x}\pi(x/p)
 =x\sum_{Y<p\le\sqrt x}\frac{1}{p\log(x/p)}+O(x/L^2)
 =\frac{x}{L}\int_{\log Y/L}^{1/2}\frac{dt}{t(1-t)}+O(x/L^2).
\]

Here \(\sum_{Y<p\le\sqrt x}1/p=O(1)\) by partial summation. For the last equality integrate \(w(v)=1/(v\log(x/v))\) against \(d\pi(v)\). Replacing \(\pi(v)\) by \(\operatorname{Li}(v)\) incurs endpoint errors \(O(L^{-3})\) and integral error \(\ll\int_Y^{\sqrt x}dv/(vL^3)\ll L^{-2}\) before multiplication by \(x\). Substitution \(v=x^t\) then gives the display. The integral equals \(\log(8/5)+O(\ell/L)\), as claimed.

## 3. Counting three prime factors

Let \(P,Q\) be powers of two with \(2\le P\le Q\). For \(1\le n\le 2P\) put

\[
 R_Q(n)=\#\{q\text{ prime}:Q\le q<2Q,\ q\mid n!+1\}.
\]

We claim

\[
 \sum_{1\le n\le 2P}R_Q(n)^3\ll P Q^2\log(2P).
\tag{2}
\]

If \(n<m\) give a common prime, it divides the positive integer \(\big(\prod_{i=n+1}^{m}i\big)-1\). This bounds the number of shared primes by \((m-n)\log(2P)/\log Q\le2(m-n)\).

Fix an integer \(1\le T\le2P\), and put \(H=T^2/(16Q)\le P/4\). In an interval of length \(H\), let \(h\) indices have \(R_Q(n)\ge T\). Select \(T\) primes at each index, with \(c_q\) selections of prime \(q\) in total. Cauchy–Schwarz and the intersection bound give

\[
 (hT)^2/Q\le\sum_q c_q^2\le hT+2h^2H.
\]

This implies \(h\ll Q/T\). Covering the entire index range by \(O(P/H)\) intervals, even if \(H<1\), bounds the number of indices with \(R_Q(n)\ge T\) by \(O(P Q^2/T^3)\). Since \(R_Q(n)\le n\le2P\), summing over dyadic \(T\) proves (2).

Take any three prime factors, including the smallest and largest, of a counted integer with \(\Omega(u)\ge3\). Allow repetitions. Let \(P\le Q\le R\) denote their respective dyadic lower endpoints. The witness is less than \(2P\). Hölder's inequality and (2) give at most

\[
 \sum_{n\le 2P} R_P(n)R_Q(n)R_R(n)
 \ll P(PQR)^{2/3}\log(2P)
\]

ordered triples, with any multiplicities in witnesses overcounted. Each triple allows at most \(x/(PQR)\) multiples below \(x\). Consequently for any \(D\ge 1\), the count with \(P^+(u)/P^-(u)\ge D\) and \(\Omega(u)\ge3\) is

\[
 \ll x\sum_{P\le x}\log(2P)
 \sum_{Q\ge P}\left(\frac{P}{Q}\right)^{1/3}
 \sum_{R\ge PD/2}\left(\frac{P}{R}\right)^{1/3}
 \ll xL^2 D^{-1/3},
\tag{3}
\]

where all three sums are over powers of two. This gives a genuine power saving on any subfamily with \(D=x^\delta\) for fixed \(\delta>0\).

## 4. Concentrated factors

Set \(D=L^{18}\) in (3), costing \(O(x/L^4)\). Discard all \(u<x/L^4\) at the same cost. We may assume \(p=P^-(u)>L^B\) for a sufficiently large fixed \(B\). To see this, the following argument also treats **all** small witnesses \(n\le L^B\). Put \(s=1-1/(2B)\) with \(B\ge1\). For each such \(n\),

\[
 \#\{d<x:d\mid n!+1\}
 \le x^s\prod_{q\mid n!+1,\ q\text{ prime}}(1-q^{-s})^{-1}
 \le x^s\exp(O(n^{1-s}))
 \le x^s\exp(O(\sqrt L)).
\tag{4}
\]

The middle inequality uses at most \(n\) primes above \(n\) and \(-\log(1-z)\ll z\) for \(0\le z\le 2^{-1/2}\). Summing (4) gives \(x^{1-1/(2B)+o(1)}\), negligible here.

If \(k=\Omega(u)\ge3\), then \(k\le L/(B\ell)\). Because the ratio of the extreme primes is at most \(L^{18}\), all prime factors lie in

\[
 I_k=[x^{1/k}/L^{22},\ x^{1/k}L^{18}].
\]

Indeed the geometric mean lies between \((x/L^4)^{1/k}\) and \(x^{1/k}\). For \(B\ge44\), logs of all numbers in \(I_k\) are at least \(L/(2k)\). Covering \(I_k\) by \(O(\ell)\) dyadic intervals and applying Chebyshev's upper bound gives

\[
 \sum_{q\in I_k,\ q\text{ prime}}1/q\le C k\ell/L
\]

for an absolute \(C\). Take \(B\ge\max(44,2C)\). Remove one prime factor, leaving \(m\), a product of \(k-1\) primes in \(I_k\). For any such \(m\) with at least one possible removed prime, \(\log(x/m)\ge L/(2k)\), so Chebyshev bounds its choices by \(O(kx/(mL))\). Summing over all ordered choices for the other factors, allowing repetitions, gives the total bound

\[
 \ll\frac{x}{L}\sum_{3\le k\le L/(B\ell)} k(C k\ell/L)^{k-1}
 \ll \frac{x\ell^2}{L^3}\sum_{k\ge3} k^3 2^{3-k}
 \ll\frac{x\ell^2}{L^3}.
\]

This completes the proof for \(\Omega\ge3\). The unresolved part includes semiprimes with two near-square-root factors, for which even the trivial count of all candidate pairs can be of order \(x/L^2\). The estimates do not imply any bound \(A(x)\ll x^c\) with \(c<1\).
