# Circular Costas permutations and zero-sum cycles modulo five

## Findings

| Question | Verdict | Evidence |
|---|---|---|
| Circular existence, $n\ge1$ | Exactly when $M=n+1$ is prime | Complete sign and Fourier proof in section 1 below |
| Prime rigidity | Every circular word is Welch | Determinant proof for a more general moment problem in section 2, independent search through $p=23$ |
| Singly periodic maps | Separation and identities hold with the stated hypotheses made explicit | The proposed order-ten asymmetric example cannot occur at a permutation lag. A sharper bound and replacement example appear in section 3 |
| D1 | The count is unconditional. Its **vanishing** is equivalent to index at most two | Direct proof and 117 group types |
| D2 | Proved through nine vertices | Exhaustive complement and weighting enumeration; the 102 classes include scalar multiplication |
| Diwan at ten vertices | **Every weighting has a zero cycle already at minimum degree six** | Exhaustive certificate on 71 types representing 64,971,795 labeled maximal complements |
| Arbitrary order | A smallest counterexample at minimum degree six contains no $K_{5,5}$ | Three matrix classes, separation and replacement in section 6 |

The finite graph results are computer-assisted proofs. Their completeness arguments and the precise finite computations are given below. The arbitrary-order Diwan question and the unrestricted singly periodic Golomb–Taylor conjecture are not settled here.

**Attribution.** The circular existence and Welch conclusions have prior proofs. See [Rubio and Torres, pp. 4–5, especially Proposition 9](https://arxiv.org/pdf/2210.16661#page=4) for the Golomb–Moreno prime condition and the classification, and [Muratović-Ribić, Pott, Thomson and Wang, Theorem 3.4](https://people.math.carleton.ca/~dthomson/Research/pdfs/DThomson-Costas-Polys.pdf#page=6). The determinant moment proof, independent finite enumerations, and graph certificates below are independent contributions. No claim of publication priority is made for the prior circular existence or Welch classification results. [Diwan, Question 2, p. 14](https://arxiv.org/pdf/2407.01198#page=14) asks for a zero-sum cycle modulo $k$ at minimum degree $k+1$, hence modulo five at minimum degree **six** when $k=5$. A bound of seven at order ten follows immediately by deleting any vertex and using D2.

## 1. Circular classification

### 1.1 Definition, boundary and parity

The input is a **permutation** of $\{0,\ldots,n-1\}$, $n>0$. Add one to the integer representative of each output, giving $f:\mathbb Z/n\to\{1,\ldots,n\}$ inside $\mathbb Z/M$. This preserves every difference. The defining condition is injectivity in $i$ of $D_d(i)=f(i+d)-f(i)\pmod M$ for every $d\ne0$. Since $i+d\ne i$ and the distinct output representatives remain distinct modulo $M$, zero is impossible. There are $n=M-1$ outputs, so each nonzero residue occurs exactly once. No unit or coprimality assumption on the outputs is justified or needed.

For $M=2$ there is a single word and no nonzero lag. For any prime $p$, a generator $g$ of $\mathbb F_p^\times$ gives $f(i)=a g^i$ with $a\ne0$. At nonzero lag $d$ the differences are $a(g^d-1)g^i$ and the factor is nonzero. Existence of the generator follows, for example, because in a finite multiplicative subgroup the exponent is realized by multiplying elements of the maximal prime-power orders, while every element is a root of $X^{\mathrm{exponent}}-1$. The root bound forces the exponent to equal the group order.

For even $M=2b\ge4$, lag one exists. Translation permutes positions, so the difference sum telescopes to zero. Its forced value is also
\[
\sum_{r=1}^{M-1}r=b(2b-1)\equiv -b\equiv b\ne0\pmod{2b}.
\]
The division by two occurred in the integers. This cannot be applied at $M=2$. The theorem quantifies **existence** of a permutation, not circularity of every permutation for a prime modulus.

### 1.2 Odd $M$, exact autocorrelation and phase

Write $n=M-1$, $\zeta_m=\exp(2\pi i/m)$, and put
\[
\epsilon(0)=0,\qquad \epsilon(f(i))=(-1)^i,\qquad
S_k=\sum_{x\bmod M}\epsilon(x)\zeta_M^{kx}.
\]
Parity is well-defined because $n$ is even. Exactly $n/2$ values have each sign, giving $S_0=0$. For $k\ne0\bmod M$,
\[
|S_k|^2=\sum_{d\bmod n}(-1)^d\sum_i\zeta_M^{kD_d(i)}
=n-\sum_{d=1}^{n-1}(-1)^d=n+1=M .
\]
Every nonzero lag contributes the sum over all nonzero residues, which is $-1$ by the geometric series even for a character of smaller order. This imprimitive-frequency step is essential.

With $C(t)=\sum_x\epsilon(x)\epsilon(x+t)$, expansion gives $|S_k|^2=\sum_t C(t)\zeta_M^{kt}$. Orthogonality gives $C(0)=M-1$ and $C(t)=-1$ for $t\ne0$. Equivalently, for a fixed nonzero output difference there is exactly one ordered pair from each nonzero lag, with sign product $(-1)^d$.

Let $D$ be the positive set, $B$ its indicator, and $U=1-\mathbf1_{\{0\}}$. Then $\epsilon=2B-U$. For $t\ne0$, the two cross sums in the expansion of $C$ are $|D|-B(-t)$ and $|D|-B(t)$, while $\sum U(x)U(x+t)=M-2$. Thus, writing $\lambda(t)=|D\cap(D-t)|$,
\[
C(t)=4\lambda(t)-M+2(B(t)+B(-t)),\qquad
4\lambda(t)=M-1-2(B(t)+B(-t)).
\]
If $M\equiv1\bmod4$, the indicator sum is 0 or 2. If $M\equiv3\bmod4$, it is 1. In both cases $\epsilon(-x)=\eta\epsilon(x)$ with $\eta=(-1)^{(M-1)/2}$. Consequently $\overline{S_k}=\eta S_k$ and
\[
S_k^2=\eta M=M^* \quad(k\ne0).
\]
There is no free sign on the square. Only the choice of its square root can vary. In general $S_k$ belongs to $\mathbb Q(\zeta_{M/\gcd(k,M)})$. For each $p\mid M$ take **$k=M/p$** to obtain a square root in $\mathbb Q(\zeta_p)$. It would be unjustified to put every frequency in every prime field.

### 1.3 Elementary cyclotomic details used below

The conjugates of a primitive $d$th root are its unit powers. For completeness, $\Phi_d$ is monic integral by recursively dividing $X^d-1$ by the factors for proper divisors. If $F$ is the monic minimal polynomial of a primitive root $\alpha$, it divides $\Phi_d$ integrally by Gauss's lemma. For a prime $\ell\nmid d$, if $\alpha^\ell$ belonged to a different irreducible factor $H$, then $F(X)$ would divide $H(X^\ell)$. Modulo $\ell$ the latter is $H(X)^\ell$, so the reductions of $F,H$ would share a factor, contradicting squarefreeness of $X^d-1$ in that characteristic. Iterating through prime factors of a unit representative proves the claim. In particular $\zeta_d\mapsto\zeta_d^a$ gives all automorphisms for $(a,d)=1$. An element fixed by all is rational, since its conjugates all coincide in this splitting field of characteristic zero.

For odd prime $p$, let $\chi$ be its quadratic character with $\chi(0)=0$. The squares have index two, so $\sum\chi=0$ and $\chi(-1)=(-1)^{(p-1)/2}$ by cyclicity. Put $g_p=\sum_u\chi(u)\zeta_p^u$. Changing variables gives $\sigma_a(g_p)=\chi(a)g_p$, in particular $\overline{g_p}=\chi(-1)g_p$. Using $u=tv$ for $v\ne0$,
\[
g_p\overline{g_p}=\sum_{t\ne0}\chi(t)\sum_{v\ne0}\zeta_p^{(t-1)v}
=(p-1)-\sum_{t\ne0,1}\chi(t)=p,
\quad g_p^2=p^*=\chi(-1)p .
\]

### 1.4 Case A

Suppose $M$ has at least two distinct prime factors and is not a square. Then $M^*$ is not a rational square, even if negative. For each prime divisor $p$ set $\alpha=S_{M/p}$. The assignment $a\mapsto\sigma_a(\alpha)/\alpha$ is a homomorphism to $\{\pm1\}$, because $\alpha^2$ is rational and signs are fixed. It is nontrivial since $\alpha$ is irrational. Cyclicity forces it to be $\chi$. Thus $\alpha/g_p$ is rational, proving the precise quadratic-subfield assertion directly. Squaring gives
\[
(\alpha/g_p)^2=(\eta/\chi(-1))\,M/p.
\]
The ratio of signs must be positive. The positive integer $M/p$ must be an integer square since a reduced rational with integral square has denominator one. This requires the odd exponents in $M$ to occur **exactly** at $p$. Two distinct choices of $p$ are incompatible. In particular $63=3^2\cdot7$ passes the square test at 7 and fails at 3. Neither mixed multiplicities nor choice of square root creates an exception.

### 1.5 Case B

Let $M=m^2>1$ be odd. Then $M\equiv1\bmod8$, $\eta=1$, and all nontrivial $S_k$ equal $\pm m$. For exact order $d>1$, the frequencies are $(M/d)a$ with $a$ a unit modulo $d$. They are conjugates in $\mathbb Q(\zeta_d)$ of the rational $S_{M/d}$, so share one sign $s_d$. Group the inverse transform at 1 by exact order. The primitive-root sum $c_d=\sum_{a\bmod d,\,(a,d)=1}\zeta_d^{-a}$ satisfies $\sum_{e\mid d}c_e=\mathbf1_{d=1}$ by partitioning all $d$th roots. This recurrence uniquely gives $c_d=\mu(d)$, since the squarefree signed divisor sum is $\prod_{p\mid d}(1-1)$ with empty product one. Hence
\[
|\epsilon(1)|=\frac1m\left|\sum_{d\mid M,\ d>1}s_d\mu(d)\right|
\le\frac{2^\omega-1}{m}\le\frac{2^\omega-1}{3^\omega}<1.
\]
Here $\omega$ counts distinct primes of $m$ or $M$ equally. The $d=1$ frequency was zero. There are $2^\omega-1$ nontrivial squarefree divisors and $m\ge\prod_{p\mid m}p\ge3^\omega$. For $M=p^{2k}$ the first bound is exactly $1/p^k$. No independence or cancellation assumption is used. This contradicts the prescribed unit magnitude.

### 1.6 Case C and prime boundary

Write $M=p^e$, $e=2k+1$. Then $\eta=\chi(-1)$, so for each $1\le j\le e$,
\[
S_{p^{e-j}}^2=p^{2k}p^*,\qquad S_{p^{e-j}}=s_jp^k g_p.
\]
Both sides live in $\mathbb Q(\zeta_{p^j})$ because $\zeta_p=\zeta_{p^j}^{p^{j-1}}$. Applying the order-$p^j$ automorphism indexed by $a$ prime to $p$ gives $S_{ap^{e-j}}=s_jp^k\chi(a)g_p$. The sign is shared within an order before twisting by $\chi(a)$.

**Polynomial congruence.** A congruence modulo a polynomial must specify a polynomial or Laurent polynomial. For $j\ge2$ let $h=p^{j-1}$, $q=p^j$ and
\[
P_j(X)=\sum_{a=0}^{q-1}\chi(a)X^a
=\left(\sum_{r=0}^{h-1}\chi(r)X^r\right)
  \left(\sum_{b=0}^{p-1}X^{bh}\right).
\]
Indeed $p\mid h$, so $\chi(r+bh)=\chi(r)$ including zeros. The second factor is exactly $\Phi_q(X)=(X^q-1)/(X^h-1)$. For $p\nmid x$, the substitution $u\equiv-ax\bmod q$ permutes residues and $\chi(a)=\chi(-x)\chi(u)$, using that the character of the inverse equals itself. Thus
\[
\sum_{a=0}^{q-1}\chi(a)X^{[-ax]_q}
=\chi(-x)P_j(X)\equiv0\pmod{\Phi_q(X)}
\]
in $\mathbb Z[X]$, with exponents reduced to $0,\ldots,q-1$. Reduction is legal at a primitive $q$th root since $\Phi_q\mid X^q-1$. This proves the required exact vanishing. It fails for unrestricted $x$, for instance $p=3,j=2,x=3$ gives $3\chi(-1)g_3\ne0$ upon evaluation.

For $j=1$ the inner inverse sum is $\chi(-x)g_p$, so for $p\nmid x$,
\[
\epsilon(x)=\frac{p^kg_p}{p^{2k+1}}
\sum_{j=1}^e s_j\sum_{a\bmod p^j}\chi(a)\zeta_{p^j}^{-ax}
=\frac{s_1p^k\chi(-x)g_p^2}{p^{2k+1}}
=\frac{s_1\chi(x)}{p^k}.
\]
The two factors $\chi(-1)$ cancel. For $k\ge1$ take $x=1$ to get a contradiction. At $k=0$ every nonzero $x$ is covered, giving Legendre rigidity. These three cases partition the odd composites. The counts $(A,B,C)$ are $(141,10,4)$ through 500 and $(672,21,5)$ through 2001. This proves a stronger statement about sign vectors alone. For odd $M>1$, a vector with one zero at 0, signs elsewhere and $C(t)=-1$ at every nonzero shift exists precisely at prime $M$, when it is $\pm\chi$. Balance follows even without assuming it, since $(\sum_x\epsilon(x))^2=\sum_t C(t)=0$. Prime existence follows from the Welch construction and section 1.2.

**Domain extension.** The same existence classification holds if the cyclic position domain is replaced by any finite abelian group $H$ of order $M-1$ and all nonidentity translates are tested, with the additional requirement that $H$ be cyclic. The even-$M$ obstruction uses any nonidentity translate. For odd $M$, an even-order abelian group has a nontrivial sign character by cyclic decomposition. Use that character in place of parity in section 1.2. Its values sum to zero and the product on each translated pair equals its value at the translate, so the same computation forces prime $M$. Section 2.2 then forces $H$ to be cyclic, with the singleton handled separately.


## 2. Welch rigidity and a moment extension

### 2.1 What the signs do and do not force

Scaling outputs by $f(0)^{-1}$ preserves circularity at a prime. With $f(0)=1$, Legendre rigidity fixes all even positions to squares and all odd positions to nonsquares. Alone that leaves $(n/2-1)!(n/2)!$ words. For instance $(1,3,2,5,4,6)$ modulo seven has this parity and repeats the difference 2 at lag one.

A second constraint uses every output as an endpoint. Circularity implies integer lag injectivity. For each $a=1,\ldots,n-1$, the displacement from value $a$ to $a+1$ is a different nonzero position lag, since the difference $+1$ cannot repeat at a lag. Summing these lags gives
\[
f^{-1}(n)-f^{-1}(1)\equiv n(n-1)/2\bmod n .
\]
For even $n$ this is $n/2$. Apply it to $f/f(i)$, whose value at $i$ is 1, to get **$f(i+n/2)=-f(i)$** for every $i$ over an odd prime. Only positions whose outputs are units permit this scaling at a composite modulus.

### 2.2 New determinant moment proof for shorter maps on abelian groups

Let $p$ be prime, $H$ a finite abelian group of order $2\le N<p$ and $F:H\to\mathbb F_p$ injective. Then
\[
\sum_{t\in H}(F(t+h)-F(t))^m=0
\quad(h\in H,\ 1\le m<N)
\tag{1}
\]
holds if and only if $F(t)=a+b\rho(t)$ with $a\in\mathbb F_p$, $b\in\mathbb F_p^\times$ and $\rho:H\hookrightarrow\mathbb F_p^\times$ a faithful character. In particular $H$ is cyclic and $N\mid p-1$.

**Proof.** Work first in an algebraic closure of $\mathbb F_p$. Decompose $H$ into cyclic factors. A factor of order $s$ has $s$ distinct character values at a generator because $p\nmid s$ and $X^s-1$ splits without multiple roots. Products give $N$ characters. The sum of a nontrivial character is zero by translation by an element on which its value differs from one. This proves orthogonality and invertibility of the character table since $N$ is invertible. Define
\[
T_{j,\chi}=\sum_t F(t)^j\chi(t),\quad 0\le j<N,\qquad
e_\chi=\min\{j:T_{j,\chi}\ne0\},
\]
using the constant function 1 in row zero. $T$ is a Vandermonde matrix at the distinct $F(t)$ times the character table, hence invertible. In particular each $e_\chi$ exists, $e_1=0$, and $e_\chi\ge1$ otherwise.

Multiply (1) by $\chi(h)$ and sum over $h$. With $u=t+h$, $\chi(h)=\chi(u)\chi^{-1}(t)$, giving
\[
0=\sum_{j=0}^m(-1)^{m-j}\binom mj T_{j,\chi}T_{m-j,\chi^{-1}}.
\]
If a nontrivial $\chi$ had $e_\chi+e_{\chi^{-1}}<N$, take this sum as $m$. Exactly the term with $j=e_\chi$ survives, with nonzero binomial coefficient since $m<p$. This is impossible, including for self-inverse $\chi$. As inversion permutes the nontrivial characters, summing gives $\sum e_\chi\ge N(N-1)/2$. A nonzero determinant term chooses distinct rows $j_\chi\ge e_\chi$ with sum exactly $N(N-1)/2$. Thus every chosen row is its column minimum, the minima are a permutation of $0,\ldots,N-1$, and $e_\chi+e_{\chi^{-1}}=N$ for every nontrivial character.

Exactly one nontrivial character can contribute to row one. Fourier inversion gives $F=a+b\rho$ for its inverse $\rho$. Here $a=N^{-1}\sum_t F(t)$ and $b=F(0)-a\ne0$ are in the base field. Therefore $\rho=(F-a)/b$ is base-field valued and injective. Conversely, each difference equals $b(\rho(h)-1)\rho(t)$, and the sum of $\rho^m$ vanishes for $1\le m<N$. This proves (1) in both directions. The determinant argument needs no moment of degree $N$.

At $N=p-1$ circularity forces (1), since the nonzero field elements have zero power sums at every such exponent. The missing value is zero, so $a=0$. Thus $f(t)=b g^t$ with $g$ primitive. Conversely these words are circular by section 1.1. This also gives the entire finite-field spectrum for a fixed primitive base $z$ and $g=z^r$,
\[
\sum_{t\bmod n} f(t)^j z^{dt}
= n b^j\,\mathbf1_{d+rj\equiv0\bmod n}.
\]
There are $\varphi(n)$ normalized and $n\varphi(n)$ labeled words.

### 2.3 Independent enumeration through $p=23$

This independent enumeration assigns positions $i,i+n/2$ as $x,-x$, marks both directed differences against every assigned position, and undoes exactly those insertions on backtracking. It includes the difference between the two new positions, even at the self-inverse lag. A repeated lag-residue pair cannot be repaired by later assignments. The only reductions are scaling to $f(0)=1$ and the proved antipodal identity. The full circular predicate is rerun at leaves, and the exact list is compared to independently generated Welch words. No Legendre pruning is needed.

| $p$ | Normalized | Labeled | Recursion nodes | Non-Welch |
|---|---:|---:|---:|---:|
| 3 | 1 | 2 | 2 | 0 |
| 5 | 2 | 8 | 4 | 0 |
| 7 | 2 | 12 | 8 | 0 |
| 11 | 4 | 40 | 82 | 0 |
| 13 | 4 | 48 | 272 | 0 |
| 17 | 8 | 128 | 3,820 | 0 |
| 19 | 6 | 108 | 13,248 | 0 |
| 23 | 10 | 220 | 177,756 | 0 |

The short-map check also exhausts injections of cyclic domains of all sizes $2\le N<p$ for $p=3,5,7$. The proof supplies the arbitrary-order statement.

## 3. First map and auxiliary claims

### 3.1 Golomb and Lempel arrays

Single periodicity (SP) means every rotation has distinct ordinary displacement vectors. This is equivalent to distinct **integer** cyclic differences at every nonzero lag. The latter implies the former immediately. Conversely reverse both pairs to reduce a repeated difference to $d\le n/2$. If the shorter cyclic separation between the starts is $u$, rotate to display both pairs without wrapping when $u+d<n$. Otherwise $u=d=n/2$ and the pairs are reversals, with opposite nonzero differences. Thus the equivalence holds. In particular SP itself implies ordinary Costas. The endpoint sum in section 2.1 now applies to SP, excluding odd $n\ge3$ because the endpoints would coincide.

For primitive $\alpha,\beta$ in $\mathbb F_q$, the equation $\alpha^i+\beta^j=1$ gives one permutation on $1,\ldots,q-2$. A common ordinary displacement $(h,l)$ would give the two linear equations $X+Y=1$, $\alpha^h X+\beta^lY=1$ at both starting points. If the two coefficients agree they must be 1, impossible for $0<h<q-1$. Otherwise the start is unique. Odd $q\ge5$ gives odd $n=q-2$ and is excluded from SP.

For $q=2^k\ge8$, write $M=q-1$, $\beta=\alpha^r$ with $1\le r\le n$ and $(r,M)=1$. Let $p_a$ be the position of $a$, so $\alpha^{p_a}=1+\beta^a$, and write $a_b$ for the value at position $b$.

* **Endpoint filter.** The quotient $(1+\beta^{-1})/(1+\beta)=\beta^{-1}$ forces $p_n-p_1\in\{-r,M-r\}$ by its integer range. At $r=1$, $M-r=n$ is too large. At even $n$ antipodality demands actual difference $\pm n/2$, leaving only $r=n/2$ or $n/2+1$. This is a necessary filter.
* **Step residues.** For $a=1,\ldots,n-1$, $x=\beta^a$ avoids exactly $0,1,\beta^{-1}$. The ratio $(1+\beta x)/(1+x)$ is injective by cross multiplication since $\beta\ne1$, and avoids $0,1,\beta$. Counting gives the claimed range. Thus step residues $u$ modulo $M$ omit exactly $r$ among $1,\ldots,n$. Their representatives modulo $n$ are $u$ for positive steps and $u-1$ for negative steps. At $u=1$ a negative lift is too small, and at $u=n$ a positive lift is too large, whenever these residues occur. Starting from 1, each $u<r$ must stay positive to avoid the preceding image. Descending from $n$, each $u>r$ must be negative to avoid the next image. These signs also suffice for step bijectivity.
* **First exceptional exponent.** For $r=n/2+1$, $\alpha=\beta^2$, hence $a_n\equiv a_1-2\bmod M$. If $a_1=1$ then $\beta^2+\beta+1=0$, impossible at order $M\ge7$. If $a_1=2$ then $\beta^2=1+\beta^2$. Therefore $a_n=a_1-2$ without wrap. The two successive steps from position $n$ through the intermediate position to 1 are negative. Their positive residues sum to $1-n+2M=2r+1$, below $2(r+1)$.
* **Second exceptional exponent.** For $r=n/2$, $\alpha=\beta^{-2}$. Now $\beta^{a_n}=1+\beta^2$, so the same exclusions give $a_n\ge3$, $a_1=a_n-2$. The two positive steps sum to $n-1=2r-1>2(r-1)$. Both cases contradict the step-residue count. At $q=4$ both possible order-two words are Welch.

The new verifier validates the binary field generators by their full periods and checks the step proof for **both** primitive exponents varying. Counts at $q=4,8,16,32,64,128$ are $4,36,64,900,1296,15876$ ordered pairs.

### 3.2 Two different sieves

The cyclotomic phase argument includes the required integrality step. Let $\zeta$ have order $p^e$. For the faithful frequency $F$, $F\bar F=p^e$. Total ramification leaves just one prime over $p$, fixed by conjugation, and there can be no other prime factors in $(F)$. Take $B=p^{e/2}$ for even $e$, $B=p^{(e-1)/2}g_p$ for odd $e$. Since $B\bar B=p^e$, equality of doubled valuations gives $(F)=(B)$. Thus $F/B$ is an algebraic unit with all conjugates of absolute value one. Its powers have bounded-degree monic integral minimal polynomials with bounded coefficients by the elementary symmetric formulas. There are finitely many possibilities, so two powers coincide. Roots of unity here are $\pm\zeta^c$ (adjoining one of order $l$ gives conductor $\operatorname{lcm}(l,p^e)$ whose totient must still equal $\varphi(p^e)$). In fact section 1.2 already removes any need for this phase factor for the centered signs.

Reduction modulo $\Phi_{p^e}$ subtracts the last coefficient in each progression of step $p^{e-1}$ from all preceding ones. For the sign vector each difference has magnitude at most two. For $\pm\zeta^c B$ all are multiples of $p^{\lfloor e/2\rfloor}$ and at least one is nonzero, since the algebraic number is nonzero. The lower bound is attained by a monomial for even $e$ and by shifting the zero of the Gauss coefficient block to the last position for odd $e$. For $e\ge2$ the bounds contradict each other.

The self-conjugacy argument uses a prime $r\ne q$ unramified in $\mathbb Q(\zeta_q)$. A way to see the required even valuation directly is to reduce $\Phi_q$ modulo $r$. Its roots are distinct since $r\nmid q$, and the Frobenius orbits on primitive roots are the irreducible factors. Even $\operatorname{ord}_q(r)$ implies $r^{\operatorname{ord}/2}\equiv-1\bmod q$, so inversion preserves each orbit. Thus in the product of the residue fields conjugation acts within each factor. If $F\bar F=M$ is divisible by $r$, every component of $F$ is zero, so $F\in r\mathbb Z[\zeta_q]$. Divide out $r$ and repeat, consuming powers in pairs. An odd valuation is impossible. These two tests give $137/155$ through 500, first survivor 39.

For the group-ring computation let $D$ now also denote the group-ring sum over the positive set, $J$ the whole group and $I$ the identity. From the intersection counts and $D^{(-1)}=D$ or $J-I-D$ respectively,
\[
D^2=\begin{cases}
(M-1)(I+J)/4-D & (M\equiv1\bmod4),\\
(M+1)(J-I)/4-D & (M\equiv3\bmod4).
\end{cases}
\]
In characteristic two squaring doubles the indices. Hence $\epsilon(2x)=s\epsilon(x)$ with $s=1$ at $M\equiv1,7\bmod8$ and $s=-1$ otherwise. On an element of additive order $p\mid M$ this requires $s^t=1$ for $t=\operatorname{ord}_p(2)$ and, if $t$ is even, $s^{t/2}=\eta$. These are precisely the binary checks implemented in the verifier.

| Test through 500 | All odd composites excluded out of 155 | Squarefree excluded out of 109 |
|---|---:|---:|
| Binary multiplier alone | 99 | 76 |
| Self-conjugacy alone | 125 | 102 |
| Union of those two | 138 | 109 |
| Union plus odd squares | 148 | 109 |

The last row is the implemented algorithm. Of its seven survivors, $171,363,387$ are in A and $27,125,243,343$ in C. The field obstruction in section 1 stands independently.

### 3.3 Collision laws and a correction

Fix an SP word of even order and $d\ne0$. Let $D_d$ be its signed integer differences and $W_d$ the number of negative ones. The step argument puts $+1$ at every lag, and reversal does the same for $-1$. These have singleton fibers modulo $M$. All other residues have at most two lifts in $[-(n-1),n-1]$, namely $u$ and $u-M$ when available. If $C_d,O_d$ denote double and missing residues, both lie in $[2,n-1]$ and have equal size $r$. Summing representatives adds $M$ for each negative lift to the zero integer sum. Therefore
\[
\sum C_d-\sum O_d=M(W_d-n/2).
\]
This rules out $r=1$. Globally each nonzero residue occurs $M-2=n-1$ times among all ordered pairs of distinct outputs because the start can be neither 0 nor the negative of the residue. This proves conservation one residue at a time. At $d=n/2$, reversing pairs preserves the lag, so $W_d=n/2$, collisions are paired by $u\mapsto M-u$ with no fixed point, and antipodality gives $\pm(n-1)$.

**Stronger bound.** At any other lag, $\pm(n-1)$ cannot occur. Thus $C_d\subseteq[3,n-2]$ since the double residues $2,n-1$ would require one of those extreme differences. Taking the largest $r$ possible collided and smallest $r$ omitted residues, or reversing the choices, yields
\[
M|W_d-n/2|\le r(n-3-r).
\]
For $r=2$ this is $2n-10<n+1$ through even $n=10$, so SP forces balance there too.

**A realizable local example.** A synthetic difference set can satisfy an arithmetic equality without coming from a permutation lag. A realizable single-lag example is $(1,10,8,5,6,2,9,4,3,7)$ at lag one. Its ten differences are $(9,-2,-3,1,-4,7,-5,-1,4,-6)$, giving $W=6,C=\{7,9\},O=\{2,3\}$. It fails SP, as the endpoint condition predicts.

For a nontrivial additive character $\psi$ put $E_d=1+\sum_i\psi(D_d(i))$ for nonzero $d$, using multiplicity even outside SP. Global counting gives $\sum_{d\ne0}E_d=0$. The quadratic position character then has energy $M+2\sum_{d\ne0,\ d\ {\rm even}} E_d$. Pairing opposite lags makes the sum real. When $3\mid M$ and $\psi(x)=\zeta_3^x$, define $\Delta_d=\#\{i:3\mid D_d(i)\}-(M/3-1)$. Then $\Re E_d=3\Delta_d/2$. The even-lag sum of $\Delta_d$ is even by pairing $d,-d$ and, at any self-paired lag, pairing starts and using even $M/3-1$. Thus $K=\tfrac12\sum_{d\ne0,\ d\ {\rm even}}\Delta_d$ is integral and the squared norm is $M+6K$. On SP words $\Delta_d$ also equals the excess of collided over omitted multiples of three.

The norm is $u^2-uv+v^2$. A prime $r\equiv2\bmod3$ dividing it divides both coordinates, since otherwise there would be a nontrivial cube root of unity modulo $r$ (use $-u/v$). Hence such valuations are even and a non-norm $M$ forces $K\ne0$. The two explicit words give $(M,K)=(9,0),(15,2)$ with steps bijective and SP false. This disproves sufficiency of the listed tests. It does not prove impossibility of all single-character arguments or necessity of a particular future proof method.


## 4. Diwan audit

Throughout, graphs are nonempty finite simple undirected graphs. A cycle is simple of length at least three. Weights are summed once per edge and once per vertex, without orientation signs. Call a weighting zero-free when it has no zero-weight cycle.

### 4.1 Exact PureEdgeStall(A) characterization

Let $T=A[2]$, $a=|A|$, $b=|T|$. The three respective equalities of $-(x+y)$ with $x+y,y-x,x-y$ are equivalent to $2(x+y)=0,2y=0,2x=0$. A stall therefore requires $x\notin T$ and $y\notin T\cup(-x+T)$. For such $x$ the cosets are disjoint. This proves
\[
\#\mathrm{PureEdgeStall}(A)=(a-b)(a-2b)
\]
for **all** finite abelian groups, including $T=A$ where the first factor is zero. Only zero count is equivalent to $[A:T]\le2$. The exhaustive check covers 117 finite abelian group types of order at most 64. At index one $A$ is elementary abelian of exponent dividing two. At index two, $2A$ has order two. Choose $x$ with $2x\ne0$. Then $x$ has order four. Extend $2x$ to a basis of $T$ over $\mathbb F_2$ and let $B$ span the remaining vectors. Now $\langle x\rangle\cap B=0$ and $A=\langle x\rangle\oplus B$ by counting. The converse is immediate. For $\mathbb Z/5$ the count is 12. This describes a local obstruction to a proof step, not a counterexample to the cycle theorem.

**Why the mixed-group consequence follows.** Here is a proof for pure edge weights with $k=|A|\ge2$. Suppose there is no zero cycle. On any nonempty induced subgraph $U$ with nonnegative deficits $m$ satisfying $\deg_U(x)+m(x)\ge k+1$, either some $m(x)\ge k+1$ or there are distinct $x,y$ with $r$ simple paths of distinct weights between them, $1\le r\le k$, and both deficits at least $k+1-r$.

Induct on size. A singleton is immediate. Remove a vertex $v$ of maximum deficit and add one to the deficits of its neighbors. If the first conclusion holds after removal, it persists or yields the edge $vx$ with both deficits at least $k$. For a path family, if $v$ misses both ends, keep it. If $v$ hits just one, extend that end to $v$. The unchanged end meets the original threshold, hence so does $v$ by maximality. If $v$ hits both, all three deficits meet the threshold for $r+1$. Let the two new weights be $x',y'$ and $S$ the set of the $r$ path weights. Closing through $v$ forbids $-(x'+y')\in S$, already impossible at $r=k$. Otherwise at least one of $x'+y',y'-x',x'-y'$ is absent by no-stall. In the first case add the path through $v$. In the second prepend $vx$ to every path and add $vy$, and in the third append $yv$ and add $xv$. Each yields $r+1$ distinct weights. All paths remain simple since the old ones avoided $v$. The induction contradicts taking the full graph with $m=0$ and minimum degree $k+1$. Thus the mixed groups do inherit the pure-edge consequence.

### 4.2 D2, weight reduction and search completeness

The weight reduction uses $2^{-1}=3\bmod5$. Put $w(uv)=w_e(uv)+3(w_v(u)+w_v(v))$. On a cycle each vertex occurs twice in the added term, giving exactly the initial cycle sum. This is surjective, with $5^{|V|}$ preimages over $\mathbb F_5$ for each edge vector. It is bijective only after fixing the vertex labels. Once vertex weights are removed, shifting by $\phi(u)+\phi(v)$ changes a cycle sum by $2\sum_{u\in C}\phi(u)$. An explicit control creates 12 zero cycles from none. No tree normalization is legitimate on that basis.

For the last-edge enumeration, every simple cycle has a unique last edge in the specified ordering. Removing it leaves a simple path between its endpoints using earlier edges. The traversal fixes its starting endpoint, stops on reaching the target, and marks visited vertices. Thus it generates every such cycle once. The solver forbids precisely the negatives of these earlier path sums. When the mask reaches 31 all five choices fail. Earlier edges alone are read, so stale suffix values are immaterial. The solver assumes valid prefixes and never passes a solution cap in D2.

Scaling **all** weights by the same nonzero scalar preserves exactly the zero cycles. A permutation used on a prefix must extend to a graph automorphism of the target to guarantee coverage. The image of a full solution then extends the canonical prefix. No stabilizer of the particular weighting needs to be assumed.

| Case | Prefix and extension check |
|---|---|
| Cliques | Exhaust all $5^6$ vectors for $K_4$. All vertex permutations of a clique extend to the next clique by fixing the new vertex. Hence successive canonicalization at sizes four, five and six preserves completeness. |
| Order eight | The four chosen vertices in $K_8-M$ have four distinct omitted matching partners. Permute partners along with the prefix. |
| Tripartite graph | The initial triangle uses one vertex per part. Part permutations induce all six permutations of its edges. An octahedron automorphism permutes the three nonedge pairs and swaps their endpoints independently. All $6\cdot2^3=48$ extend to $K_{3,3,3}$ by taking the omitted vertex of each part along with that part. |
| Edge reconstruction | The additional vertices 2, 5 and 8 contribute 4, 5 and 6 edges respectively, each to the earlier vertices outside its part. This yields $12+4+5+6=27$ distinct edges and exactly the desired graph. |
| General prefixes | Relabeling puts a clique first and uses the same six-edge order. Each candidate permutation of the four vertices is paired with every permutation of the other five until an extension preserves all nonedges. Since the map is bijective, inclusion implies equality of the nonedge set. The code only takes minima over successful prefix permutations and the four scalars. |

**Independent orbit check.** Enumerate all labeled zero-free vectors from the empty prefix, then remove whole orbits, requiring each to be contained in the remaining set before deletion. For each full orbit, the quotient of its size by its ordinary orbit size counts the ordinary orbits it comprises, since scaling commutes with vertex permutations. The results distinguish the two actions.

| Prefix | Valid labeled vectors | Vertex automorphisms alone | With global scaling |
|---|---:|---:|---:|
| $K_3$ | 100 | 28 | 7 |
| $K_4$ | 3,276 | 220 | 55 |
| $K_5$ | 11,300 | 220 | 55 |
| $K_6$ | 3,960 | 44 | 11 |
| $K_{2,2,2}$ | 12,324 | 408 | 102 |

The octahedron orbit sizes $12,24,48,96,192$ have multiplicities $1,3,9,55,34$. These sum to 102 and their weighted sum is 12,324. The enumeration includes global scaling and checks that every prefix permutation extends to an automorphism of the target graph.

### 4.3 Audit of the small graphs and D3

For minimum degree six there is no instance below order seven. At seven only $K_7$ is possible. At eight the complement is a matching and extends to a perfect matching. At nine a maximal complement of maximum degree two consists of cycles and at most one isolated vertex or one isolated edge. Indeed all vertices below the degree cap must form a clique, or another edge could be inserted. This rules out longer path components and two separate deficient components. Partitions of $9,8,7$ into parts at least three give $4+3+2=9$ types. The nine implemented edge lists coincide with these types. The original replay gives the following values. A dash indicates a different seed graph.

| Missing graph | Extendable $K_4$ permutations | Scaled prefix classes | Original DFS nodes | Solutions |
|---|---:|---:|---:|---:|
| $3C_3$ | — | 102 | 2,660 | 0 |
| $C_9$ | 2 | 435 | 91,485 | 0 |
| $C_6+C_3$ | 6 | 163 | 43,822 | 0 |
| $C_5+C_4$ | 4 | 243 | 87,447 | 0 |
| $C_8+P_1$ | 8 | 135 | 41,777 | 0 |
| $C_5+C_3+P_1$ | 2 | 435 | 66,459 | 0 |
| $2C_4+P_1$ | 8 | 135 | 49,412 | 0 |
| $C_7+P_2$ | 2 | 435 | 69,019 | 0 |
| $C_4+C_3+P_2$ | 2 | 435 | 79,308 | 0 |

The original $K_7$ and $K_8-M$ runs took 98 and 11,077 DFS nodes respectively. A separate search below uses no prefix vertex quotient.

The sharpness witnesses check all stated cycle counts. For an edge vector $w_{ij}=a_i+a_j$, the triangle forces $a_0=3(w_{01}+w_{02}-w_{12})$ and all other $a_i=w_{0i}-a_0$. Testing every edge gives one induced $K_6$ class of eleven. On the $K_7-e$ witness this would give $a_0=2,a_1=3,a_4=1$, contradicting $w_{14}=3$. In increasing larger endpoint, then increasing smaller endpoint order, the witness is
`(0,0,1,0,1,1,3,3,3,3,3,3,3,3,0,3,3,3,3,0)`.
There are zero hits among 847 cycles. Restoring $(5,6)$ at weights $0,1,2,3,4$ gives respectively $1,12,126,138,48$ hits. A cycle in $K_{k,m}$ uses between two and $k$ left vertices, hence between one and $k-1$ of the marked vertices. Vertex weights one on the marked vertices suffice. Giving every incident edge there weight one doubles that sum and works for odd $k$. The direct counts are 3,940 and 15,390 cycles on $K_{5,5},K_{5,6}$, all nonzero. On $K_{5,5}$ with all edges one, exactly the 1,440 Hamiltonian cycles vanish.

## 5. Exhaustive certificate at order ten and exact threshold $\delta\ge6$

**Theorem.** Every finite simple graph on at most ten vertices with minimum degree at least six has a zero-sum simple cycle modulo five under every vertex and edge weighting.

### 5.1 Exhaustive coverage of underlying graphs

Work in the complement with cap $d=n-7$. Extend it until edge-maximal subject to the cap. This only deletes edges of the original, and a zero cycle of the resulting spanning subgraph is still a zero cycle in the original. Below-cap vertices form a clique, a condition also sufficient for maximality.

At $n=10$, $d=3$. At most three vertices can be below the cap. With three, each would have degree two and the total deficit from 30 would be three, impossible by parity. With two, they must be adjacent, each of degree one or two, with an even total deficit. Hence their degrees coincide. A single deficient vertex must have degree one. The only degree profiles are therefore $3^{10}$, $1\,3^9$, $1^2 3^8$, $2^2 3^8$, with the obligatory low-low edge when there are two.

The verifier generates representatives for each profile as follows.

1. Fix the ordered degrees, low vertices first. At row $i$ choose exactly the residual degree among higher vertices of positive residual degree. Enforce the required low-low edge. Consecutive higher vertices with equal target degrees and identical neighborhoods in the processed prefix are interchangeable. Within a run of these vertices take an initial segment as neighbors. Permuting an arbitrary completion within a run preserves all prior rows and realizes that choice. This proves coverage inductively and may leave duplicates.
2. Remove duplicates by the lexicographically greatest triangular adjacency word. Earlier rows partition the remaining vertices into ordered cells of identical earlier bits. The next vertex must come from the first cell, and within each cell its neighbors must precede its nonneighbors to maximize the next row. Try all such choices, retain all ties for the best row, and recurse. The word determines the graph, and the number of orders attaining it is the automorphism order, since any two such orders differ by an automorphism and each automorphism gives such an order.
3. Independently compute labeled counts by choosing **all** possible neighbor subsets of a fixed vertex of prescribed residual degree, subtracting one from the chosen degrees and recurring. Sorting the residual list reuses counts, without dropping multiplicities. For two low vertices preassign their edge and process the remaining neighbors of the first before removing it. Multiply by $\binom nt$ for $t$ low vertices. Require equality with $\sum n!/|\mathrm{Aut}|$ in each row.

### 5.2 Completeness of the weighting test

For each original graph choose six vertices inducing $H$, with connected nonempty exterior $T=G-V(H)$. Existence for each representative is checked by enumeration. Every vertex of $H$ has a neighbor in $T$ since its internal degree is at most five. The verifier reconstructs the complete edge set under the chosen order. The preference for more internal edges only selects among eligible splits.

For distinct $i,j\in H$ let $P_{ij}$ be the set of simple $i$–$j$ path weights entirely in $H$. Use $P_{ii}=\{0\}$ for the empty path. All calculations below are in $\mathbb F_5$.

1. Generate every zero-free weighting of $H$ by the last-edge rule, normalizing only the first nonzero entry to one. Multiplying the **whole** putative solution by its inverse is legal. The all-zero prefix is never discarded solely by normalization. No quotient by a vertex symmetry of the weighted prefix is used.
2. Reject a full $P_{ij}$ for $i\ne j$. There is a path between them through $T$, using a common neighbor or two neighbors connected inside $T$. Its negative weight is realized inside $H$, giving a simple zero cycle.
3. For each $x\in T$ attach its star into $H$ by trying every edge label. For two distinct neighbors $i,j\in N_H(x)$, exclude $w(xi)+w(xj)\in-P_{ij}$. No edge $ij$ is required. These are exactly closures through one exterior vertex.
4. For each distinct $x,y\in T$ form
\[
B_{xy}=\bigcup_{i\in N_H(x),\,j\in N_H(y)}
   \bigl(-P_{ij}-w(xi)-w(yj)\bigr).
\]
Any simple $x$–$y$ path inside $T$ with weight in $B_{xy}$ closes a zero cycle through $H$. When $i=j$ the two distinct arms meet at one vertex and the empty path is correct. If this mask contains all five residues, connectivity of $T$ rules out the assignment. The bit table `SHIFT[b][a]` has bit $v$ iff $b$ has bit $(v+a)\bmod5$, so the two translations have the required signs.
5. Enumerate the labels inside $T$, testing all internal cycles and all such paths at their last edges. Mask tuples and unordered pairs are both ordered by larger endpoint then smaller. Memoization identifies only identical exterior constraints on the same exterior graph. Cycles making multiple visits to the core could escape these tests. For **every** complete survivor run a separate unrestricted simple-cycle DFS on the whole graph. Start at the maximum vertex, visit only smaller vertices without repetition and omit immediate edge reversals. A return then gives a simple cycle of length at least three. Every cycle is reachable in this traversal.

Every exclusion exhibits a necessary condition or a zero cycle. The direct traversal finishes the cases left by the necessary conditions. The positive control $K_5\vee\overline K_3$ at degree five carries weights induced by marking four clique vertices. Its explicit normalized weighting passes the prefix, stars, exterior and whole-graph checks.

### 5.3 Replay totals

The low column lists deficient degrees in the complement. The prefix column counts scaled six-vertex weightings after the full-path test, summed over types. Stars counts complete assignments of all cross edges passing the pair tests. Final counts full weightings sent to the last traversal. Every row ends with zero zero-free solutions.

| $n$ | Low | Generated | Types | Labeled | Prefix | Stars | Final |
|---:|---|---:|---:|---:|---:|---:|---:|
| 7 | none | 1 | 1 | 1 | 150 | 0 | 0 |
| 8 | none | 1 | 1 | 105 | 338 | 432 | 432 |
| 9 | none | 6 | 4 | 30,016 | 2,763 | 11,584 | 1,238 |
| 9 | 0 | 4 | 3 | 31,563 | 1,096 | 2,469 | 0 |
| 9 | 1,1 | 3 | 2 | 16,740 | 676 | 1,272 | 0 |
| 10 | none | 256 | 21 | 11,180,820 | 13,389 | 129,952 | 456 |
| 10 | 1 | 30 | 20 | 25,439,400 | 10,063 | 144,056 | 2,036 |
| 10 | 1,1 | 25 | 6 | 870,975 | 2,019 | 9,285 | 0 |
| 10 | 2,2 | 34 | 24 | 27,480,600 | 10,833 | 74,876 | 864 |

At ten vertices the 345 generated graphs reduce to **71 types representing 64,971,795 labeled maximal complements**, and 3,356 full weightings reach the last traversal. The independent labeled total is exactly 64,971,795. This proves the theorem, including the requested degree-seven case.

**Consequences.** For $n\ge10$ and $\delta\ge n-4$, every induced ten-set has minimum degree at least six, so each contains a zero cycle. More generally any subdivision of a graph just certified forces a zero cycle. After absorbing vertex weights, label each original edge by its replacing path sum and lift the resulting simple cycle through internally disjoint paths.

At $6\le n\le10$ the maximum possible minimum degree of a zero-free example is exactly five, and the maximum edge count is exactly $5n-15$. In fact every nonempty subgraph of a zero-free example has a vertex of degree at most five, by the theorem applied to that subgraph. Delete such vertices down to five to obtain at most $5(n-5)+10$ edges. For sharpness take Diwan's $K_4\vee T$ with $T$ any tree on $n-4$ vertices, weighting the clique vertices one and everything else zero. Every cycle meets between one and four marked vertices. Minimum degree is five and the edge count is $6+4(n-4)+(n-5)$.


## 6. A structural obstruction at every order

**Theorem.** If a zero-free graph modulo five contains a copy of $K_{5,5}$, deleting one of its parts leaves the five vertices of the other part in pairwise distinct connected components. Moreover, a minimum-order counterexample to the minimum-degree-six question contains **no** $K_{5,5}$, even as a noninduced subgraph.

### 6.1 Finite input to the proof

Absorb vertex weights once. Represent the bipartite edge weights by a matrix. The allowed transformations are row permutations, column permutations and one nonzero scalar. To adjoin a row to an $a\times b$ valid matrix, list all old simple paths between columns $i,j$ and forbid their negative sums as values of $w_i+w_j$. Every new cycle visits the new row exactly once, so these conditions are necessary and sufficient. A path alternates distinct columns and distinct rows. The recursion records both visited sets and stops adding vertices when no unused choice is possible. Every row and column permutation of the old rectangle extends to the enlarged one by fixing the new row. Sorting rows after trying every column permutation and scalar therefore suffices. Transposition between stages is a bijection to the opposite orientation, with no quotient by transposition.

| Shape | $1\times2$ | $2\times2$ | $3\times2$ | $3\times3$ | $4\times3$ | $4\times4$ | $5\times4$ | $5\times5$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Classes | 5 | 35 | 199 | 580 | 413 | 31 | 25 | 3 |

The verifier checks equality of the last set with the following three explicit representatives and independently counts all 3,940 simple cycles for each.

* Five identical rows $(0,1,1,1,1)$.
* Its transpose.
* One row $(0,0,0,0,1)$ and four rows $(1,1,1,1,0)$.

Rows, columns and scaling in this classification only describe the restriction to the specified copy. No ambient graph automorphism is assumed. A scalar normalization can always be extended to every edge.

### 6.2 Separation, including intersecting paths

Call a path between distinct vertices of the copy **external** if it uses no edge of the copy and has no internal vertex in the copy. An extra same-part edge is allowed. An internal path in the copy and an external path with the same ends form a simple cycle. Thus if internal path weights include $P$, an external path must have weight outside $-P$.

With five identical rows any two rows admit weight zero via the exceptional column and weights $2t$ via $t=1,2,3,4$ ordinary columns with distinct intermediate rows. These are all five residues. No external path connects rows. Removing the columns separates the rows, since a connecting path would contain a subpath between consecutive rows. Transposition covers the second form.

In the third form write $R,C$ for the exceptional row and column and $r_i,c_i$ for the ordinary ones, $1\le i\le4$. Edges $RC$ and $r_i c_j$ weigh one, the others zero. The following internal sums suffice. The verifier independently enumerates all of them.

| Ends, with distinct vertices where applicable | Internal sums | Necessary external weight |
|---|---|---|
| $R,c_i$ or $C,r_i$ | $0,1,2,3,4$ | impossible |
| $R,r_i$ or $C,c_i$ | $0,1,2,3$ | 1 |
| $r_i,r_j$ or $c_i,c_j$ | $0,1,2,4$ | 2 |
| $r_i,c_j$ | $0,1,2,3$ | 1 |

For the first row use the direct edge, or go through $RC$, then a zero edge, then $2t-1$ ordinary edges for $1\le t\le4$. For the second start the same way with $RC$ and a zero edge, then use $2t$ ordinary edges for $0\le t\le3$. For the third use the opposite exceptional vertex or $2,4,6$ ordinary edges. For the fourth use $1,3,5,7$ ordinary edges. All the indicated paths fit among four ordinary vertices on each side, with the target reserved until the end.

Suppose there is an external row-row path $P$ and an external column-column path $Q$. If either has an exceptional end and the paths intersect, their union gives an external path from that exceptional end to an ordinary opposite end. This is forbidden by the first row of the table. If all four ends are ordinary and the paths intersect, take a spanning tree of their union. The four ends are leaves. Replace $P,Q$ by the two unique tree paths joining the same pairs. If these are disjoint, proceed to the disjoint case. Otherwise they share a segment, possibly one vertex. Re-pair the ends across the two parts so both new paths traverse that segment. This preserves the edge multiset, including the shared segment twice. The old weights sum to $2+2$ and the new ones to $1+1$, a contradiction modulo five.

For disjoint paths, relabel the ordinary vertices. In the following cycles $P,Q$ stand for the whole external paths. The sums use the forced weights just computed.

| Types | Simple cycle | Sum of chosen representatives |
|---|---|---|
| Both with exceptional ends | $R\,P\,r_1 c_1 r_2 c_2 r_3 c_3 r_4 c_4\,Q\,C R$ | $1+7+1+1=10$ |
| One with exceptional end, up to transposition | $R\,P\,r_1 c_1\,Q\,c_2 r_2 c_3 r_3 c_4 r_4 C R$ | $1+1+2+5+0+1=10$ |
| Neither with exceptional ends | $r_1\,P\,r_2 c_3 r_3 c_1\,Q\,c_2 r_4 c_4 r_1$ | $2+3+2+3=10$ |

In each row reduction modulo five contradicts zero-freeness. At least one same-part family of external paths is empty. Deleting the other part gives the claimed separation.

### 6.3 Excluding the copy in a smallest counterexample

Suppose $G$ is a minimum-order zero-free graph with $\delta\ge6$. In a $K_{5,5}$ choose the separating part $S$ and call the vertices on the other side hubs. In the first two forms choose the identical-vector side as hubs. In the third form the description is symmetric under interchanging parts and relabeling. In either orientation each ordinary hub has incident vector $a=(0,1,1,1,1)$ on $S$, after ordering the exceptional coordinate first. There are five ordinary hubs in the identical-vector case and four ordinary plus one exceptional in the third case.

Keep $S$ and just two components of $G-S$ containing hubs, retaining the exceptional hub if present. Keep their internal edges and all their edges to $S$. Discard all original edges inside $S$ and make $S$ a clique with labels $a_s+a_t$ on edges $st$. The new graph is strictly smaller, since at least three hub components were omitted. Retained vertices outside $S$ lose no neighbors. Each vertex of $S$ now has four clique neighbors and at least two hubs. The new graph still has minimum degree at least six.

A simple cycle using no new edge already existed in $G$. For a cycle using $t>0$ new edges, decompose the other portions between consecutive vertices of $S$ into $l$ excursions with nonempty interior outside $S$. Then $t+l\le5$. Each excursion lies in a single component apart from its ends and contains at most one hub. If there are at least $t$ ordinary hubs off the cycle, replace each new edge $st$ by a two-edge path through a different unused ordinary hub. This lifts to a simple cycle of the same weight in $G$. The identical-vector case always permits this, since at least $5-l$ hubs are unused.

In the exceptional case, let $q$ be the number of ordinary hubs on the cycle. Failure of the replacement requires $t>4-q$. Since $q\le l$ and $t+l\le5$, equality forces $q=l$ and $t+l=5$. Every excursion contains an ordinary hub. Split it at that hub. Each half is either a copy edge or an external path because the component contains no other hub and the excursion has no internal vertex in $S$. The table forces its weight to equal the corresponding coordinate of $a$ when ending at an ordinary vertex of $S$. At the exceptional coordinate only the direct edge is possible, of weight zero. Every excursion thus weighs $a_s+a_t$ just like a clique edge. The cycle visits all five vertices of $S$ and weighs $2\sum a_s=8\ne0\bmod5$. This also covers the all-clique cycle.

Accordingly a zero cycle in the smaller graph is impossible. This contradicts minimality and proves the theorem. It does not exclude larger nonminimal counterexamples just from occurrence of the copy.

**Further consequences.** Separation alone settles every 6-connected graph containing $K_{5,5}$, every $K_{6,6}$ and every $K_{5,5,1}$. In the last two examples an additional vertex on the appropriate side supplies a path after either candidate deletion. It also settles every complete multipartite graph of minimum degree six or more together with section 5. Indeed, in a smallest counterexample within this family, let $r$ be the largest part. If $n-r>6$, delete any vertex. If $n-r=6$ and the largest part is unique, delete one of its vertices. Both give smaller graphs still of minimum degree six. Thus $n=r+6$ with two largest parts and $r\le6$. The cases $r\le4$ have order at most ten, and $r=5,6$ give exactly the two graphs above.

Another local restriction needs no enumeration. If an arbitrary weighted subgraph $H$ has four or more path weights between distinct $u,v$, two common neighbors $x,y$ outside $H$ cannot lie on one cycle outside $H$ in a zero-free graph. Every external $u$–$v$ path must have the same weight $c$ (or none is possible). Writing $a_z=w(uz),b_z=w(vz)$ gives $a_z+b_z=c$ for $z=x,y$. For any exterior $x$–$y$ path of weight $s$, traversing it in either direction gives $a_x+s+b_y=a_y+s+b_x=c$. Adding yields $2s=0$, hence $s=0$. The two arcs of an exterior cycle through $x,y$ would then form a zero cycle.
