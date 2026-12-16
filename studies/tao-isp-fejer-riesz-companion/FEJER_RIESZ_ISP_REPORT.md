# Spectral shielding and endpoint cuts

Conventions follow [Tao, §§13–15](https://arxiv.org/abs/2612.21477v1). N0 denotes standard tools or source material. N1 denotes deductions and computational witnesses here, with no priority claim. No Lean build or literature priority audit was performed.

**Main results (exact, N1).** The continuous optimum is a Perron root. The equal-count optimum differs from it by a bounded additive term for each fixed M, so even its diverging subleading terms are determined. The table gives explicit realizations, with integer optimality proved in M=1,2 and at q=1. For larger M we give a finite decision formula for the integer optimum, without claiming to have evaluated all those decisions. The cyclic extension in §15 has commutator rank exactly 2d across its old d-dimensional space, even in the limit under the stated chain choices. This leaves the tridiagonal ISP open.

## 1. The relaxation

Put $r=\epsilon^{-2}$, $t=1/r$, $M=\lfloor(d-1)/2\rfloor$. Count only the middle multipliers in W, and include both endpoints in D. Sweeping each interior point onto the boundary by harmonic measure preserves its mass and analytic moments. Averaging over sign and conjugation preserves the targets. **Sign** kills odd moments. Conjugation alone need not. In the squared variable $z=e^{i\phi}$ the required moments are $s_0=W$, $s_{\pm k}=-2r^k$ for $1\le k\le M$.

Write $P=1+\sum a_k\cos k\phi$, $a_k=-c_k/r^k$. Averaging its M translates by $2\pi j/M$ leaves $1+a_M\cos M\phi\ge0$, including M=1. Hence $|a_M|\le1$. Taking $a_M=1$ alone attains objective $2r^M$, while Fourier integration gives $|a_k|\le2$ for all k. Thus
$$2r^M\le W^*\le2r^M+4\sum_{k<M,\ k\ge1}r^k,$$
proving $C_M=2$. The feasible example gives the lower bound, the coefficient bounds give the limit.

### Exact Gram solution and primal recovery

Index from 0 through M. Let $A_{ii}=0$, $A_{ij}=2r^{|i-j|}$ off diagonal. The moment matrix is $H=WI-A$. Necessarily $H\succeq0$. Take $W=\lambda_{\max}(A)$ and a positive Perron vector v, unique up to scaling and symmetric by reversal. The dual witness
$$P(\phi)=|V(e^{i\phi})|^2/(v^Tv),\qquad V(z)=\sum v_j z^j$$
has objective $v^TAv/(v^Tv)=W$. Equivalently the Fejér–Riesz SDP maximizes $\mathrm{tr}(AG)$ over positive Gram matrices of trace one (take the real part for even symmetry). Its optimal G is $vv^T/(v^Tv)$.

Here is a direct existence proof (N0 finite Toeplitz method). Realize H as the Gram matrix of $h_0,\ldots,h_M$ in dimension M. Either consecutive M vectors are independent since the only relation is v with nonzero endpoints. The shift $h_i\mapsto h_{i+1}$ on the first M is unitary by Toeplitz symmetry. Its cyclic vector $h_0$ sees M distinct eigenvalues, precisely the roots $z_j$ of V. Spectral masses are positive and give every specified moment. Explicitly with $b(z)=(1,z,\ldots,z^{M-1})^T$ and leading M-square block B of H,
$$w_j=1/(b(z_j)^*B^{-1}b(z_j)).$$
Indeed $B=\sum w_j b_j b_j^*$ with square invertible Vandermonde matrix. This proves uniqueness in the squared variable and exact equality of primal mass and dual objective. Lift each root to angles $\arg(z_j)/2$ and $\arg(z_j)/2+\pi$ with mass $w_j/2$ each. As $t\to0$, $t^MA/2$ tends to the endpoint exchange with simple top eigenvalue 1. Thus $V/v_0\to1+z^M$ and $w_j/W\to1/M$ by Vandermonde inversion. The limiting angles are $(2j+1)\pi/(2M)$ modulo $\pi$. These are roots of $u^{2M}=-1$ on the unit circle, not necessarily primitive roots of unity.

### Algebraic specification of every table entry

Set $n=1+\lfloor M/2\rfloor$, $C_{ij}=\sum_{k\in\{j,M-j\}}A_{ik}$ for $0\le i,j<n$, counting the middle index once. Use
$$p(X)=\det(XI_n-C),\qquad W=\text{largest real root of }p.$$
For $r\ge1$ it is the only positive root. Indeed $I+A/2=(r^{|i-j|})$ has successive elimination pivots $1,1-r^2,\ldots,1-r^2$ by subtracting r times the previous coordinate (simultaneous differences in both variables). At r=1 it has rank one. Restrict to the reflection subspace and subtract identity. The certificate records the **actual integer polynomials** in ascending order for all 30 entries, with root brackets $[k,k+1)10^{-19}$ and mirrored adjugate vectors. Degrees for M=1 through 6 are 1,2,2,3,3,4.

* $W_1=2r$, atom at $-1$.
* $W_2=r^2+\sqrt{r^4+8r^2}$. Two conjugate atoms have cosine $-2r/W_2$ and equal weights. At $\epsilon=6/7$ this gives $49/8$ and cosine $-4/9$.
* For M=3 the quotient has rows $(2r^3,2r+2r^2)$ and $(2r+2r^2,2r)$. Thus
$$W_3=r^3+r+\sqrt{(r^3-r)^2+4(r+r^2)^2}.$$
With $h=2(r+r^2)/(W_3-2r)$, $V/v_0=(1+z)(1+(h-1)z+z^2)$. The conjugate pair has cosine $x=(1-h)/2$ and combined mass $(W_3-2r)/(1+x)$, the rest at $-1$.

For M=2,3 the verifier clears the atomic denominators and reduces every moment modulo p. For all M including 4 it verifies $Hv=p(e_0+e_M)$ and $Wv^Tv-v^TAv=2v_0p$ as polynomial identities (here W is indeterminate). The unitary construction above supplies the positive primal interpretation. Indeed its total mass is $H_{00}=W$ and the recurrence gives the final moment. This is an exact gap check, independent of numerical eigenvectors.

### Universal series

For $y=t^M W/2$, let $F(Y,t)=\det(YI-t^MC/2)$. At zero $F(Y,0)=Y^{n-1}(Y-1)$. The convergent series near zero has $y_0=1$ and the all-orders rule
$$y_k=-[t^k]F(\sum_{j<k}y_jt^j,t).$$
More explicitly,
$$y=\sum_{0\le 2j\le M}t^{2j}+(M-1)t^M+O(t^{M+1}).$$
To see this let $a_i=t^i$ and b its reversal. Exactly $t^MA/2=ab^T+ba^T-t^M((t^{|i-j|})+I)$. The first two terms together have top eigenvalue $a^Tb+\|a\|^2=(M+1)t^M+\sum_{j=0}^M t^{2j}$. The correction is $-2t^M I+O(t^{M+1})$ in norm. Consequently $b_1=0,4,2$ for M=1,2,$\ge3$ respectively. Odd powers of t occur, e.g. $y_3(t)$ for M=3 starts $1+t^2+2t^3+t^4-2t^5-5t^6$. See the certificate through order 12.

## 2. Integer counts and polynomial benchmarks

Work with normalized squared variables $z=(u/\epsilon)^2$, lifting each to both signs. Their target sums are $-r^k$. At step k let $\Delta$ be the residual at k. If nonzero, take $c=\lceil|\Delta|/k\rceil$ copies of all k roots of $z^k=\Delta/(kc)$. These add $kc(\Delta/(kc))^{j/k}$ at multiples j of k and zero otherwise. This proves the exact algebraic packet algorithm used below. Earlier packets cost $O_M(r^{M-1})$ for large r by induction, so the total middle count is $2r^M+O_M(r^{M-1})$. For integer r the first packet is r copies of $\pm i/q$ when $r=q^2$. For M=3 use additionally $(r^2+r)/2$ copies with $z^2=-1$ and $(r^3-r)/3$ with $z^3=-1$.

**Bounded rounding loss.** Start instead with $\lfloor w_j/2\rfloor$ copies of each optimal squared atom. Each residual has magnitude at most M. Apply the same packet repair. If S counts repair variables so far, the next step adds at most $M+S+k$. Thus
$$\lceil W\rceil\le D^*-2\le W+2\sum_{k=1}^M 2^{M-k}(M+k).$$
This also works for noninteger r. Hence $D^*=2+W+O_M(1)$. For an exact finite decision formula put $L=\lceil W\rceil$ and K equal to the displayed additive constant. Then $D^*=2+L+\sum_{j=0}^{K-1}(1-F_{L+j})$, where $F_n$ is the Boolean output of real quantifier elimination on the original n disk inequalities and real and imaginary power equations (expand by binomial theorem). Zero padding gives monotonicity. This is computable for algebraic input but expensive. No assertion of discrete parity collapse follows from symmetrizing a measure. For example at $\epsilon=1$, $D^*=2M+2$ by taking the nonidentity $(M+1)$st roots in z. At nonintegral r, M=1, a mass exactly $2r$ would require equally many opposite imaginary endpoints, impossible even when $2r$ is an odd integer.

**Sharper M=2 for even integer r.** Set $L=r^2+2$, $J=L/2$ odd. Take J conjugate pairs of z, one pair at cosine $-r/L$ and $(J-1)/2$ pairs at each cosine $(-r\pm\sqrt{2J/(J-1)})/L$. The L cosines sum to $-r$ and their squares sum to 1, so the second moment is $2-L=-r^2$. All are in the disk. For $r\ge4$, squaring shows $2L-1<W_2<2L$, proving integer optimality. For M=1 at integer r the imaginary packet already attains W.

**Cutoff conventions (exact sufficient dimensions).** Use even $d=2M+2$ for comparisons. The original baseline uses $D_C=d(d-1)q^d+2d+1$, used here as a padded benchmark. Indeed $\mu=dq^d$ suffices by $\sum_{j=1}^M r^j<\mu$ and the binomial coefficient bound. The actual degree is $2M\mu$, and even $\mu=1+\sum r^j$ works, giving order $r^M$. The benchmark gap is not intrinsic to the binomial method.

Tao gives no unique degree. Define $p(x)=\sum_{j=1}^M x^j/j$, $l=\lfloor3(p(2r)+p(r))/2\rfloor$. Use the Taylor series of $\exp p(x)$ through degree l in $x=z^2$ (here z denotes the original polynomial argument). Positivity bounds the tail on the disk by $2^{-l-1}\exp p(2r)<\exp(-p(r))$ since $\log 2>2/3$ by midpoint convexity of $1/x$ on [1,2]. Thus $D_T=\max(2d+1,2l+2)$ is an exact certified choice of order $r^M$, not the least zero-free truncation. For other d or smaller r take also $l\ge\lceil d/2\rceil$. The discrete D column is the bare moment count with endpoints. Pad to at least $2d+1$ for the full §15 construction.

### Grid

W is rounded down at 15 decimal places. Add 2 for the continuous D bound. Columns C and T use the preceding conventions. The discrete column uses elementary packets or the sharper special cases, without bounded-loss rounding.

|M|q|W|W+2|discrete D|C|T|
|---:|---:|---:|---:|---:|---:|---:|
|1|1|2.000000000000000|4.000000000000000|4|21|10|
|1|2|8.000000000000000|10.000000000000000|10|201|38|
|1|4|32.000000000000000|34.000000000000000|34|3081|146|
|1|10|200.000000000000000|202.000000000000000|202|120009|902|
|1|100|20000.000000000000000|20002.000000000000000|20002|1200000009|90002|
|2|1|4.000000000000000|6.000000000000000|6|43|18|
|2|2|35.595917942265424|37.595917942265424|38|1933|158|
|2|4|515.969228948350731|517.969228948350731|518|122893|2066|
|2|10|20003.999200319840089|20005.999200319840089|20006|30000013|75902|
|2|100|200000003.999999920000003|200000005.999999920000003|200000006|30000000000013|750090002|
|3|1|6.000000000000000|8.000000000000000|8|73|26|
|3|2|140.111025509279785|142.111025509279785|170|14353|734|
|3|4|8228.106898514663212|8230.106898514663212|8738|3670033|38930|
|3|10|2000204.019589962452021|2000206.019589962452021|2020202|5600000017|9075902|
|3|100|2000000020004.000199959989999|2000000020006.000199959989999|2000200020002|560000000000000017|9000750090002|
|4|1|8.000000000000000|10.000000000000000|10|111|40|
|4|2|551.797866353705072|553.797866353705072|730|92181|3998|
|4|4|131591.991853622408017|131593.991853622408017|140386|94371861|874514|
|4|10|200020007.999799780030011|200020009.999799780030011|202040602|900000000021|1284075902|
|4|100|20000000200000007.999999979999997|20000000200000009.999999979999997|20002000400060002|9000000000000000000021|127509000750090002|
|5|1|10.000000000000000|12.000000000000000|12|157|60|
|5|2|2192.240238368076399|2194.240238368076399|2770|540697|24272|
|5|4|2105384.109775475479143|2105386.109775475479143|2237506|2214592537|21636318|
|5|10|20002000208.019601957196459|20002000210.019601957196459|20202040402|132000000000025|199284075902|
|5|100|200000002000000020008.000199960001999|200000002000000020010.000199960001999|200020002000400040002|132000000000000000000000025|1980127509000750090002|
|6|1|12.000000000000000|14.000000000000000|14|211|92|
|6|2|8747.857318143502726|8749.857318143502726|11050|2981917|157392|
|6|4|33686027.992154372857301|33686029.992154372857301|35799586|48855253021|566895838|
|6|10|2000200020011.999799979956005|2000200020013.999799979956005|2020204020202|18200000000000029|32699284075902|
|6|100|2000000020000000200000011.999999979999999|2000000020000000200000013.999999979999999|2000200020004000200020002|1820000000000000000000000000029|32501980127509000750090002|

## 3. Tridiagonal classification and reach

**Exact classification (N0 continuants).** Write diagonal $a_i$, upper $b_i$, lower $c_i$. Split at every $b_i c_i=0$. The characteristic polynomial factors over the intervals by the determinant recurrence, even with alternating one-way links. For each interval of length n, generate all possibilities as follows, using local indices.

1. Start with $P_n=x^n$ and any monic $P_{n-1}$ of degree $n-1$. Descend by monic division. In $P_k=(x-a_k)P_{k-1}-h_{k-1}P_{k-2}$ require remainder of degree exactly $k-2$, normalize $P_{k-2}$ monic and read off $h_{k-1}\ne0$. End with $P_1=x-a_1$, $P_0=1$.
2. Choose any nonzero $b_i$ and take $c_i=h_i/b_i$. Allow arbitrary one-way links or zero at the splits. Necessity and sufficiency follow from the leading principal determinant recurrence and factorization of a pure power. A Hermitian nilpotent must vanish by the spectral theorem.
3. For a prescribed exponent d retain precisely those with all entries of $T^d$ zero (sum products over length-d walks with steps $-1,0,1$). Equivalently every entry of $\operatorname{adj}(xI-T)$ is divisible by $x^{\max(n_{\rm total}-d,0)}$, by the finite resolvent series. This global check matters for one-way links. For a single irreducible block the index is exactly n by the nonzero corner of $T^{n-1}$. Restrict to $I-T^*T\succeq0$ for contractions, or scale any example down.

**Exact family, sampled n=2 through 6.** In the monomial basis $x^{n-1-j}y^j$ declared orthonormal take
$$T=(x+y)(\partial_x-\partial_y)/(2n^2).$$
The unscaled columns have entries $-j,n-1-2j,n-1-j$ at rows $j-1,j,j+1$. The Frobenius bound gives a contraction. Differentiation annihilates the multiplying factor, so the nth power vanishes and the previous one survives. Already n=2 gives the unscaled rows $(1,-1),(1,-1)$. Every internal coordinate cut has rank two for the commutator. The two endpoint Krylov matrices for T and its transpose starting at the first coordinate have independent first k columns spanning the first k coordinates, by triangularity. Their pairing has nonzero determinant at every k through n. Hence no premature two-sided Lanczos breakdown. Conversely starting both sides with a normalized kernel vector gives first-step termination. A genuine isotropic breakdown example is the n=3 matrix with right start $e_1$ and left row $(1,0,1)$ (one-based). Its first two moments are 2 and 4, hence the second Hankel determinant vanishes, with both residuals nonzero. These are statements about biorthogonalization. Unitary tridiagonalization is a different requirement.

For a finite nilpotent, $\Reach_2(v,w)=0$ exactly when w is orthogonal to all $T^jv$ for $2\le j<n$, by rescaling a witnessing monomial. In particular the minimum is zero for every such block. Even including degrees 0 and 1 gives zero minimum for n at least two by taking a kernel vector and an orthogonal target. From the first to last basis vector of an irreducible block the first possible hit is degree $n-1$ with value $\prod c_i$. Rank alone gives no uniform positive bound. For any coordinate cut the rank is $1_{b_i\ne0}+1_{c_i\ne0}$ by the two opposite corners. The converse bandwidth inference fails, for instance a single distant matrix unit has cut ranks at most one.

## 4. Exact rank for Tao's chain (N1)

Use the **specific cyclic chain**, with old cyclic basis $f_i=T^i e$, $0\le i<d$, $d\ge2$, new cyclic vector $g=e\otimes e_1$, $D\ge2d+1$, coupling $\eta>0$ in Y and $S=X+\delta R$, $\delta>0$. Blocks are one-based. Let J denote the normalized endpoint embedding and $P=JJ^*$. For any operator the rank of its commutator with P is the sum of the ranks of its two off-diagonal maps. X commutes with P. The embedding alone forces no growth.

Write $f_i[b]$ for placement in block b. The triangular identity
$$f_i[b]=\eta^{1-b}X^i\prod_{a<b}(Y-u_a X)g$$
and the chain rule $R X^iY^j g=1_{i=d-1}Y^{j+1}g$ show that
$$R f_i[b]=\eta^{1-b}[z^{d-1-i}]\prod_{a<b}(1-u_a z)\ Y^{b-d+1+i}g,$$
interpreting absent coefficients as zero before taking powers. At b=D the coefficient is 1 by the product congruence divided by $1-z$. Thus the endpoint inputs before normalization give $Yg$ for $i=d-1$ and $\eta^{1-D}Y^{D-d+1+i}g$ otherwise. The former has a pivot in block 2. For $i=0,\dots,d-3$ take the degree-zero pivots in blocks $D-d+2+i$. The last remaining column has a degree-one pivot in block D−1 since the coefficient there in $Y^{D-1}g$ is $\eta^{D-2}\sum_{a<D}u_a=-\eta^{D-2}$. These interior coordinates survive projection off J, giving outgoing rank d.

For incoming rank use $f_{d-1}[j]$ for $2\le j\le d-1$ and $j=D-1$. R sends these to $\eta^{1-j}Y^jg$. Projecting back by $J^*$ gives nonzero multiples of $f_j$ for the small j (the first block is $(-T)^je$), and of $f_0$ for D−1. The endpoint difference $f_{d-1}[1]-f_{d-1}[D]$ supplies $-f_1$ up to normalization. Thus incoming rank is d as well.

**Persistence to the norm limit.** Here is a direct argument that avoids assuming rank survives norm convergence. At each further step the compression $J^*RJ$ maps into the span of the first two cyclic vectors of that old stage by the endpoint input formula. On compressing back to the first extension of dimension dD, these two vectors always descend to multiples of $g,Xg$, supported in block 1, since the chain begins with those two vectors at each step. Thus no later correction touches the outgoing interior pivots.

For incoming rank use also the following support fact. The coefficient of the highest cyclic vector of S in a vector supported off block D is zero. Indeed the cyclic vectors are scaled $X^iY^j g$ in lexicographic order (j outer), and only the last group reaches D, where it gives a scaled copy of the old cyclic basis. More generally **both** highest coefficients vanish off D when $d\ge2$. By the endpoint input formula $J^*RJ$ depends only on the two highest old coefficients (the powers below D−1 here exceed the first-block nilpotency index). Under embedding, vanishing of both highest coefficients propagates by the same triangular argument. Hence all preceding interior incoming tests are unchanged by later compressed corrections.

For the missing direction use the **second extension**. In its interior block number d place the highest cyclic vector of S. This input is orthogonal to the first extension and its image under the ampliation still projects to zero. The second R sends it to a nonzero multiple of $Y_2^d g_2$, whose endpoint compression to the first extension is proportional to $(-S)^d g$ since $d<dD$ and the last block is out of reach. But $S^d g=\delta Yg$, giving a nonzero multiple of $f_1$ on projection to the original space. The input is supported away from block $D_2$ of the second extension, so every later compressed correction vanishes as above. This proves exact incoming rank d and total rank **2d** at every such cut in the limit. It also shows why the rank calculation needs the chain action away from the endpoints. Norm convergence passes each fixed matrix element to the limit.

Thus any ordered orthonormal basis whose prefixes realize these nested subspaces needs bandwidth at least d at the corresponding cut (each direction has rank at most the bandwidth). This excludes a tridiagonal realization **respecting that filtration**. It says nothing decisive about arbitrary changes of filtration or other constructions. Neither a finite block nor a rank bound alone settles the infinite problem.

## 5. Reproduction and scope

Run the following in this directory. The verifier uses integer and Fraction arithmetic only. It writes canonical compact sorted JSON with a final LF and prints the SHA-256 of those bytes. Rational nonintegers are encoded as strings.

```sh
python3 -I -B verify_fejer_riesz_isp.py
python3 -I -O -B verify_fejer_riesz_isp.py
python3 -I -B -W error verify_fejer_riesz_isp.py
```

Exact sampled checks include the polynomial identities, root brackets, packet counts, cutoff inequalities, nilpotent ranks, Hankel determinants and coordinate cuts for n=2 through 6. Endpoint samples test the derived pivot minors for d=2 through 6 at unit coupling, not a simulation of the infinite tower. The general arguments are mathematical proofs. Natural Pure Init targets are the packet divisibility sums, balanced cosine identities after clearing squares, continuant descent, and cyclic endpoint pivots.
