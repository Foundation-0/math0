# How many opposite positions must each entry meet?

These are necessary conditions for a collision in Erdős #677. They leave the unrestricted problem open. The argument uses the product equation and the grid of common divisors. Related work includes [Cheung Wang, Theorem G and its grid proof](https://isitsolved.com/journal/2612.01470/erdos-677-theorem-g-exclusions-to-2176-000-000-k-7-and-220). The two arguments below are self-contained. No priority claim is intended.

## Statements

Assume \(k\ge2,\ n\ge0,\ m\ge n+k\) and equal LCMs. Put
\[
 N=n+1,\quad V=m+k,\quad P(z)=\prod_{t=1}^k(z+t),\quad
 K=\operatorname{lcm}(1,\ldots,k),\quad D=\operatorname{lcm}(1,\ldots,k-1).
\]
Write \(P(m)/P(n)=b/a\) in lowest terms and put
\[
 e=\frac{k}{\gcd(k,\{v_p(b/a):p\mid ab\})}.
\]
Then \(e\ge k/\lfloor\log_2 k\rfloor\) and \(e\ge2\). As shown below, \(e=k\) whenever \(N>k^{10k}\).

For an entry \(X\) in **either** block and an opposite position \(j\), define \(E_j\) to be the product of those maximal prime powers \(p^{v_p(X)}>k\) of \(X\) which divide the entry at opposite position \(j\). Each such power occurs at precisely one opposite position. The \(E_j\) are pairwise coprime and \(X\mid K\prod_j E_j\). A base prime may itself be at most \(k\). Write \(E_{(1)}\ge\cdots\ge E_{(k)}\) in decreasing order.

1. Every cross-block gcd \(g\) satisfies
   \[
   g\le\max\{2^{12k+1},\ 2^{5k/2}\sqrt V\}.
   \]
   In particular if \(N>2^{15k}\) then **each entry in each block** has
   \[
   E_{(2)}^{k-1}\ge 2^{-7k}\sqrt N >1.
   \]
2. If \(1\le r\) and \(6r<k\), then
   \[
   N>2^{207k^2r}\quad\Longrightarrow\quad
   E_{(r+1)}^{k-r}\ge 2^{-27k}N^{1/3}>1.
   \]
3. At \(N>2^{288k^3}\), with \(r=\lfloor k/2\rfloor\), **each entry** satisfies
   \[
   E_{(r+1)}^{k-r}\ge 2^{-100k} N^{1/7}>1.
   \]
   This forces strictly more than half of the positions in every row and column to carry a prime power above \(k\).

4. For \(k\ge8\) and \(N>2^{288k^3}\), there must be a permutation \(\sigma\) and distinct primes \(p_i>k\) with \(p_i\mid n+i\) and \(p_i\mid m+\sigma(i)\) for every \(i\). At \(N>2^{2795k^3}\) there must be at least \(\lfloor3k/4\rfloor-\lfloor k/2\rfloor+1\) such permutations, with no repeated pair or prime across them.

The exponents here are convenient explicit choices. Part 2 and part 3 follow from a general inequality for a chosen subset of positions.

## Elementary preliminaries

For a block starting after \(z\) let \(c(z)=P(z)/M(z,k)\). At a prime power \(q=p^u\), the contribution to \(v_p(c(z))\) is the count of multiples of \(q\) in the block, decreased by one if positive. This count after adjustment is zero for \(q\ge k\), constant for \(q\mid k\), and varies by at most one otherwise. Equality of LCMs gives \(b/a=c(m)/c(n)\), hence \(a,b\mid K/k\). In particular \(b>a\) and every nonzero absolute valuation of the ratio is at most \(\lfloor\log_2 k\rfloor<k\), proving the claims about \(e\).

The estimate \(K\le 4^k\) follows by induction. For \(k=2s\), each prime power in \((s,2s]\) contributes a factor of its prime to \(\binom{2s}s\), with at most one such power per prime. For \(k=2s+1\) use powers in \((s+1,2s+1]\) and \(\binom{2s+1}s\le 2^{2s}\), as there are two equal middle terms. These bounds give the induction from the LCM through \(s\) or \(s+1\) respectively. Since \((m+1)^k\le (b/a)(n+k)^k\), we have \(V\le10N\) whenever \(N\ge k\).

For \(1\le i\le k\), use the notation
\[
 B_i=(-1)^{i-1}\binom{k-1}{i-1},\qquad
 A_i(Z)=Z\prod_{s\ne i}\left(1+\frac Z{s-i}\right),\qquad
 P(Z-i)=\frac{(k-1)!}{B_i}A_i(Z),
\]
where all slot indices run through \(1,\ldots,k\). The coefficient of degree \(u\ge1\) in \(A_i\) has denominator dividing \(D^{u-1}\).

## Part 1. Tangency and the size of a common divisor

Take \(X=n+i=g l,\ Y=m+j=g h\), where \(g=\gcd(X,Y)\) and \(h>l\ge1\). The identity
\[
 aB_i A_j(gh)=b B_j A_i(gl)
\]
gives a univariate polynomial in \(g\) with rational coefficients. For any such polynomial \(\sum c_u g^u=0\) with \(D^{u-1}c_u\) integral for \(u\ge1\), if the first nonzero term has degree \(s\ge1\) then
\[
 g\mid D^s c_s.
\]
Indeed, for \(p^w\parallel g\) and \(v=v_p(D)\), if \(w\le v\) this is immediate. Otherwise divide by \(g^s\) and multiply by \(D^s\). Each term of degree \(u>s\) has valuation at least \((u-s)(w-v)+v\ge w\).

If \(aB_i h-b B_j l\ne0\), this gives
\[
 g^2\le D(a|B_i|Y+b|B_j|X)\le 2^{5k}V.
\]
If the linear coefficient vanishes, coprimality gives \(h\le b|B_j|\le2^{3k}\). Cancel the equal factors \(aB_i h=bB_j l\). The new equality is between \(A_j(gh)/h\) and \(A_i(gl)/l\). Its linear terms agree and the same denominator bound holds. Put
\[
 T_i=\sum_{s\ne i}\frac1{s-i},\qquad U_i=\sum_{s\ne i}\frac1{(s-i)^2}.
\]
The new quadratic coefficient is \(h T_j-l T_i\). If nonzero then \(g\le D^2\cdot 2 k h\le 2^{8k}\). If it vanishes then \(|T_j|\le|T_i|\), so \(j\) is at least as close to the center as \(i\), and \(U_j\ge U_i>0\). Indeed \(T_i=H_{k-i}-H_{i-1}\) decreases strictly and changes sign under reflection, where \(H_t=\sum_{u=1}^t1/u\). Also \(U_i\) is symmetric and \(U_{i+1}-U_i=1/i^2-1/(k-i)^2\). The cubic coefficient is then
\[
 \frac{h^2(T_j^2-U_j)-l^2(T_i^2-U_i)}2
 =\frac{l^2U_i-h^2U_j}{2}\ne0.
\]
As \(U_j<4\) by the integral bound for the sum of reciprocal squares, \(g\le2D^3 h^2\le2^{12k+1}\). This proves the claimed bound including tangencies.

When \(N>2^{15k}\), using \(V\le10N\), both upper bounds on \(g\) are at most \(2^{5k}\sqrt N\). For either orientation of a row, \(E_{(1)}\le\max g\), and \(N\le K E_{(1)} E_{(2)}^{k-1}\). This proves part 1.

## A rational power cannot give a large solution

The exclusion of rational powers is also part of Cheung Wang's work. Here is an elementary version with a loose cutoff sufficient for the following argument.

Suppose \(e<k\). Then \(b/a=(q/p)^d\) for coprime positive integers \(p,q\), with \(d=k/e\ge2\). Set \(h=k/d\). Let \(U(T)\) be the polynomial part at positive infinity of
\[
 P(T)^{1/d}=T^h\prod_{i=1}^k (1+i/T)^{1/d}.
\]
Its coefficients have common denominator dividing \(B=d^h h!\le k^h\), by the generalized binomial formula and integrality of multinomial coefficients. For \(s\ge1\), the coefficient of \(T^{-s}\) in the product following \(T^h\) has absolute value at most \(k^s\binom{k+s-1}{s}\le k^{2s}\). Indeed \(|\binom{1/d}{j}|\le1\), and weak compositions are counted by nondecreasing words on \(k\) symbols. Therefore \(\|U\|_1\le2k^{2h}\le k^{3h}\), and for \(T\ge2k^2\),
\[
 |P(T)^{1/d}-U(T)|\le 2k^{2h+2}/T.
\]
If \(N>k^{10k}\), then \(n\ge k^{10k}\), and the integer \(B(pU(m)-qU(n))\) has absolute value at most \(2B(p+q)k^{2h+2}/n<1\). Here \(p,q\le K\le4^k\le k^{2k}\). Thus it vanishes. Consequently \(U(T)^d/P(T)\) has the same value at \(n\) and \(m\).

This rational function is nonconstant, as \(P\) has simple zeros. Its derivative has numerator \((U^d)'P-U^d P'\). Multiplying the numerator by \(B^d\) gives a nonzero integral polynomial of norm at most
\[
 2k B^d\|U\|_1^d\|P\|_1\le 2k\, k^{6k}<k^{10k}-1,
\]
using \(\|P\|_1=(k+1)!\le k^{2k}\). Its leading term dominates the other terms for \(T\ge k^{10k}\). Hence the rational function is strictly monotone there, a contradiction. This proves \(e=k\) in the claimed range.

## Simultaneous approximation at a subset of grid points

Fix either ordering \((x,y)\) of \((n,m)\), exchanging \(a,b\) when needed so that \(aP(y)=bP(x)\). The parameter \(e\) does not change. Fix \(X=x+i\), and any subset \(J\subseteq\{1,\ldots,k\}\) of size \(r\ge1\). For positive integers \(d<t\) let
\[
 L=\sum_{q=0}^{\min(d,e-1)}(d-q+1),\qquad
 C=rt,\qquad L>C,\qquad u=\left\lceil\frac{C}{L-C}\right\rceil .
\]
We will prove
\[
 N>2^{23 k^2 t u}\quad\Longrightarrow\quad
 \prod_{j\in J} E_j\le 2^{(6+18u)k}V^{d/t}. \tag{1}
\]

### Constructing the polynomial

Let \(F(Z,W)=aP(W)-bP(Z-i)\). Its branch at \((0,-j)\) has the formal parametrization \(W=-j+\psi_j(Z)\), with
\[
 \psi_j=I_j(\lambda_j A_i(Z)),\qquad
 I_j=A_j^{\langle-1\rangle},\qquad
 \lambda_j=\frac{bB_j}{aB_i}.
\]
Here \(I_j\) is the formal compositional inverse with linear term one. The series \(A_j(DZ)/D\) is integral with linear term one. Its inverse \(I_j(DZ)/D\) is integral by recursive substitution. Hence \([Z^s]I_j\) has denominator dividing \(D^{s-1}\). By formal Lagrange inversion its absolute value is at most
\[
 \frac1s[Z^{s-1}](1-Z)^{-(k-1)s}
 =\frac1s\binom{ks-2}{s-1}\le2^{ks}.
\]
For completeness, the inversion formula follows by taking the coefficient of \(Z^{-1}\) in \(I'_j(Z)Z^{-s}\) and changing variables \(Z=A_j(T)\). The resulting coefficient of \(T^{-1}\) in \(A_j(T)^{-s}\) equals \(s[Z^s]I_j(Z)\). Such a change preserves the residue because differentials of all Laurent monomials except exponent \(-1\) in the integrand are exact derivatives, and \(A'_j/A_j\) has residue one.

Set \(H=D a|B_i|\le 2^{6k}\). For \(v\ge1\), the coefficient \([Z^v]\psi_j\) has denominator dividing \(H^v\), since the term indexed by \(s\le v\) uses at most \(D^{s-1}D^{v-s}(a|B_i|)^s\). Its absolute value is at most \(2^{7kv}\) by summing the bounds \(2^{ks}\), \(|\lambda_j|^s\le 2^{4ks}\) and \(\|A_i\|_1^s\le2^{ks}\) multiplicatively over \(s\le v\). The norm here and below is the sum of absolute coefficients.

Seek an integral polynomial \(Q(Z,W)\) of total degree at most \(d\), with \(W\)-degree less than \(e\), imposing
\[
 [Z^v]Q(Z,-j+\psi_j(Z))=0\qquad (j\in J,\ 0\le v<t).
\]
These are \(C\) linear equations in \(L\) unknowns. Multiplication of each row by \(H^v\) makes it integral. For a monomial in that row, the absolute scaled coefficient is bounded by
\[
 2^{6kv}\,2^{v+d}\,k^d\,2^{7kv}\le 2^{15kt}.
\]
Indeed, expanding a power of the series uses at most \(\binom{v+d}d\le2^{v+d}\) weak compositions, and the constant term has absolute value \(j\le k\). Thus the row norm is at most \(2^{16kt}\), since \(L\le2^{2d}\).

Let \(B=2^{(16kt+2)u}\). The \((B+1)^L\) integral vectors in \([0,B]^L\) give at most \(((2\cdot 2^{16kt}+1)B)^C\) output vectors. This is strictly smaller than \((B+1)^L\) by the choice of \(u\). Taking a difference gives a nonzero \(Q\) with
\[
 \|Q\|_1\le LB\le2^{18ktu}.
\]

### Nonvanishing

Every nonconstant rational polynomial factor of \(F\) has \(W\)-degree at least \(e\). Its leading homogeneous part divides \(aW^k-bZ^k\), so has a root \((1,\beta)\) with \(\beta^k=b/a\). If \(f=[\mathbb Q(\beta):\mathbb Q]\), taking field norms gives \(k\mid f v_p(b/a)\) at every prime and hence \(e\mid f\). This proves the degree claim. Consequently \(F,Q\) are coprime over \(\mathbb Q(Z)\) as polynomials in \(W\), by Gauss's lemma. The nonzero resultant \(R(Z)=\operatorname{Res}_W(F,Q)\) satisfies
\[
 \|R\|_1\le\|F\|_1^d\|Q\|_1^k\le2^{22k^2tu}.
\]
The first bound follows by expanding the Sylvester determinant and bounding the sum by the product of column norms. The second uses \(\|F\|_1\le2K(k+1)^k\le 2^{4k^2}\). Since \(X\ge N>1+\|R\|_1\), its leading term dominates the rest, so \(Q(X,y)\ne0\).

### Divisibility

If \(p^w\parallel E_j\) then \(p^w\mid X\) and \(p^w\mid y+j\). Write \(s=v_p(H)\). If \(w>s\), the above series at \(Z=X\) converge \(p\)-adically and \(\psi_j(X)=y+j\). Indeed \(A_j(y+j)=\lambda_j A_i(X)\) and the inverse identity is valid for arguments of valuation greater than \(v_p(D)\). This follows by substituting after scaling by \(D\), where both power series are integral and the scaled arguments have positive valuation. Regrouping the composition into powers of \(X\) is valid since each summand of degree \(v\) has valuation at least \(v(w-s)\).

The first \(t\) coefficients of the substituted \(Q\) vanish. Each surviving term has valuation at least \(t(w-s)\), by the denominator bounds. When \(w\le s\) there is no condition to impose. As the \(E_j\) are pairwise coprime, this proves
\[
 \left(\prod_{j\in J} E_j\right)^t\mid H^t Q(X,y).
\]
Now \(0<|Q(X,y)|\le2^{18ktu}V^d\), yielding (1).

### Deductions

Both hypotheses on \(N\) in parts 2 and 3 imply \(N>k^{10k}\), so \(e=k\).

For part 2, take \(d=6r,\ t=9r\). Then \(L>18r^2\), \(C=9r^2\), \(u=1\). For the \(r\) largest cells, (1) and \(N\le K\prod_j E_j\) give
\[
 E_{(r+1)}^{k-r}\ge N/(K 2^{24k}V^{2/3})\ge 2^{-27k} N^{1/3}.
\]
Here \(k\ge7\) and \(V\le10N\).

For part 3, use \(d=2e,\ t=\lfloor5e/2\rfloor,\ r=\lfloor e/2\rfloor\). Then \(L=3e(e+1)/2\), \(C\le5e^2/4\), \(u\le5\), \(d/t\le6/7\) for \(e\ge2\). Thus \(23k^2tu\le288k^2e\), and (1) gives
\[
 E_{(r+1)}^{k-r}\ge N/(K 2^{96k}V^{6/7})\ge 2^{-100k}N^{1/7}.
\]
The lower bounds exceed one under the stated hypotheses.

## Part 4. An entire permutation of large prime matches

Take \(k\ge8\) and make a bipartite graph on the two blocks by joining entries sharing a prime power greater than \(k\). Such a power occurs at most once per block. For each prime there is at most one edge carrying a power of that prime greater than \(k\). By part 3 the minimum degree is at least \(\delta=\lfloor k/2\rfloor+1\). Deleting all edges that do not carry a prime greater than \(k\) costs at most \(\pi(k)<\delta\) edges in total. The last inequality follows by counting odd numbers, excluding 1 and 9, and adding 2, with \(k=8\) checked separately.

Any bipartite graph on two classes of size \(k\), of minimum degree at least \(\delta\), retains a perfect matching after fewer than \(\delta\) edge deletions. Otherwise Hall's theorem gives an empty rectangle of size \(s\) by \(k-s+1\) in its adjacency matrix after deletion. Its smaller side has length \(t\le\delta\). Before deletion, it contains at least \(t(\delta-t+1)\ge\delta\) edges, a contradiction. A matching now gives the required permutation, and edge uniqueness gives distinct primes.

For more matchings, take \(N>2^{2795k^3}\), \(e=k\), and in (1) take \(r=\lfloor3k/4\rfloor\), \(d=4k\), \(t=\lfloor9k/2\rfloor\). Then \(L=(7k^2+3k)/2\), \(C\le27k^2/8\), \(u\le27\), \(23 k^2 t u\le2795k^3\) and \(d/t\le10/11\) since \(k\ge8\). It follows that
\[
 E_{(r+1)}^{k-r}\ge N/(K2^{492k}V^{10/11})\ge 2^{-495k}N^{1/11}>1.
\]
Thus the initial minimum degree is at least \(r+1\). After removing any \(j\le r-\lfloor k/2\rfloor\) already chosen disjoint matchings, the graph still has minimum degree at least \(\delta\) before discarding the edges supported only by small primes. The same argument therefore provides the next matching.

These inequalities constrain how prime powers can be distributed. They do not exclude a configuration with many occupied cells, and they do not bound all possible starts.
