# Exact 2-adic valuation and non-vanishing beyond parity

A unique lowest-valuation term in a normalized binomial expansion determines the exact power of two dividing a binary Krawtchouk coefficient. The same expansion identifies where cancellation can occur and gives a complete boundary result when the total exponent is a power of two.

## Background

Krawtchouk polynomials were introduced by Mikhail Krawtchouk in 1929 and are standard in coding theory, where they describe the weight distribution of binary codes. Their integer zeros have been studied by Krasikov and Litsyn and by Stroeker and de Weger. This note adds exact 2-adic valuations in an even-total region.

The valuation tool is Kummer's theorem (1852): the exponent of a prime p in a binomial coefficient equals the number of carries when the lower index and its complement are added in base p.

## Coefficients and valuation

For integers $A,B\ge0$, set $n=A+B$. For $k\ge0$ define

$$
K(A,B,k)=[x^k](1-x)^A(1+x)^B
=\sum_{j=0}^k(-1)^j\binom Aj\binom B{k-j}.
$$

A binomial coefficient is zero when its lower index lies outside its support. For a nonzero integer $m$, $v_2(m)$ is the exponent of two in $|m|$. Extend it to nonzero rationals by $v_2(u/v)=v_2(u)-v_2(v)$, and set $v_2(0)=+\infty$. Any nonzero rational of valuation zero can be written as a ratio of odd integers.

For a finite sum of rationals with a unique term of minimal valuation $e$, divide each term by $2^e$. Now all terms have odd denominators in lowest terms, and exactly one has odd numerator. Over a common odd denominator their sum has odd numerator, so the original sum has valuation $e$.

## Theorem

Let $r=v_2(n)\ge1$ and $1\le A\le k\le n$ with $A<2^r$; call such a triple admissible. Write $\delta=1+v_2(A)+v_2(k)-r$. The open cases are the admissible triples where at least one index is odd and $\delta=0$, and the admissible triples where both indices are even and $\delta<0$. For every other admissible triple,

$$
v_2(K(A,B,k))=v_2\binom nk+\min(0,\delta),
$$

and in particular $K(A,B,k)\ne0$. This covers three regimes: an odd index with $\delta\ne0$, both indices even with $\delta>0$, and both indices even with $\delta=0$, where the valuation equals $v_2\binom nk$ exactly.

### Normalization

The identity $(1-x)^A(1+x)^B=(1+x)^n(1-2x/(1+x))^A$ gives the degree-$k$ coefficient as $\sum_{j=0}^A(-2)^j\binom Aj\binom{n-j}{k-j}$. Here $1+x$ has constant term one, so the expression works as a formal series. Each summand before coefficient extraction is a polynomial because $j\le A\le n$.

Since $0\le j\le A\le k\le n$, the factorial formula gives $\binom{n-j}{k-j}/\binom nk=\binom kj/\binom nj$. Thus

$$
\frac{K(A,B,k)}{\binom nk}=\sum_{j=0}^A T_j,\qquad
T_j=(-2)^j\frac{\binom Aj\binom kj}{\binom nj}.
$$

All of these terms are nonzero. We have $T_0=1$ and $T_1=-2Ak/n$, of valuations $0$ and $\delta$. For $1\le j\le A$, apply $\binom mj=(m/j)\binom{m-1}{j-1}$ for $m=A,k,n$. This gives

$$
\frac{T_j}{T_1}=\frac{(-2)^{j-1}}{j}
\frac{\binom{A-1}{j-1}\binom{k-1}{j-1}}{\binom{n-1}{j-1}},
$$

and hence

$$
v_2(T_j)-v_2(T_1)
=j-1-v_2(j)+v_2\binom{A-1}{j-1}+v_2\binom{k-1}{j-1}
-v_2\binom{n-1}{j-1}.
$$

### The gap after the linear term

The last $r$ binary digits of $n-1$ are all ones. Subtracting $j-1<2^r$ causes no borrow, so adding $j-1$ and $n-j$ causes no carry. By Kummer's theorem (1852), which counts these binary carries, $\binom{n-1}{j-1}$ is odd.

The same oddness follows directly. For $1\le i\le j-1$, write $i=2^t u$ with $u$ odd. Since $i<2^r$, we have $t<r$, so $n-i=2^t(n/2^t-u)$ has valuation $t$. The factors $(n-i)/i$ in $\binom{n-1}{j-1}$ therefore all have valuation zero.

For $j=2$ the contribution $j-1-v_2(j)$ is zero. If this term occurs and either index is odd, $(A-1)(k-1)$ is positive and even. Its valuation is at least one, so $v_2(T_2)\ge v_2(T_1)+1$. When both indices are even, $A-1$ and $k-1$ are odd, so $v_2(T_2)=v_2(T_1)$ exactly. When $A=1$, the sum ends at $T_1$.

For every $j\ge3$, $2^{j-1}>j$. This holds at $j=3$ and doubling from $j$ to $j+1$ preserves the strict inequality since $2j\ge j+1$. Also $2^{v_2(j)}\le j$. Together the inequalities give $v_2(j)\le j-2$, so $j-1-v_2(j)\ge1$. The numerator binomial coefficients have nonnegative valuations, yielding $v_2(T_j)\ge v_2(T_1)+1$.

When at least one index is odd and $\delta\ne0$, the minimum is unique: $T_0$ wins if $\delta>0$ and $T_1$ wins if $\delta<0$. The sum rule gives valuation $\min(0,\delta)$ for the normalized coefficient.

When both indices are even and $\delta>0$, $T_0$ is again the unique minimum, since $T_1$ and $T_2$ sit at $\delta>0$ and later terms higher.

When both indices are even and $\delta=0$, the terms $T_0$, $T_1$, $T_2$ all have valuation $0$ and every later term has valuation at least $1$. Each tied term is a ratio of odd integers, so over a common odd denominator the three numerators are odd and sum to an odd numerator. The normalized sum therefore has valuation exactly $0$. Multiplying by $\binom nk$ proves the formula and non-vanishing in all three regimes.

## Power-of-two totals

Let $n=2^r$ and $1\le A\le k<n$ with either index odd. At most one index contributes a positive valuation. Thus $s=v_2(A)+v_2(k)=\max(v_2(A),v_2(k))\le r-1$, and $\delta=s-(r-1)\le0$.

The boundary $\delta=0$ holds exactly when $A=n/2$ or $k=n/2$. This includes $r=1$, where the only admissible pair is $A=k=1$. The strict region $\delta<0$ consists of all other admissible pairs. In that region, the oddness of $\binom{n-1}{k-1}$ and $\binom nk=(n/k)\binom{n-1}{k-1}$ give

$$
v_2(K(A,B,k))=(r-v_2(k))+(1+v_2(A)+v_2(k)-r)=1+v_2(A).
$$

In particular the coefficient is nonzero and even whenever either index is odd. The constants in $9\le A\le k$ and $2k+9\le n$ are one concrete way to force $2k<n$, which places both indices strictly below $n/2$; any hypothesis implying $2k<n$ works the same way.

On the boundary with $A=n/2$, the generating polynomial is $(1-x^2)^{n/2}$. Its odd-degree coefficients vanish, as required by the parity condition when $r>1$. For $r=1$ the degree is also odd. On the boundary with $k=n/2$, $A$ is odd and the polynomial $P(x)=(1-x)^A(1+x)^B$ satisfies $x^nP(1/x)=(-1)^AP(x)$. Its middle coefficient equals its own negative and is zero.

The theorem also includes the endpoint $k=n$ under its stated hypotheses. The leading coefficient is $(-1)^A$. At a power-of-two endpoint the parity condition forces $A$ odd and gives $\delta=1$.

## Where cancellation occurs

For general even $n$ with the cutoff and odd-index conditions, $\delta=0$ makes $T_0$ and $T_1$ odd over odd denominators. The higher terms have valuation at least one. Their sum has valuation at least one, including the possibility of a zero. Thus $v_2(K) > v_2\binom nk$ at the boundary, with the stated convention for zero. For $A=1$, the normalized coefficient is $1-2k/n$. It gives $K(1,5,1)=4$ and $K(1,5,3)=0$.

With both indices even and $A<2^r$, the cases $\delta>0$ and $\delta=0$ are settled by the theorem as described above. When $\delta<0$, the tied terms $T_1$ and $T_2$ have minimal valuation $\delta$. Their ratio is $T_2/T_1=-(A-1)(k-1)/(n-1)$, a ratio of odd integers, so $T_1+T_2=T_1\,(n-1-(A-1)(k-1))/(n-1)$ has valuation at least $\delta+1$, because $n-1-(A-1)(k-1)$ is even.

The term $T_0$ has valuation $0\ge\delta+1$ and every later term has valuation at least $\delta+1$, so $v_2(K)\ge v_2\binom nk+\delta+1$. The exact value can rise further or the coefficient can vanish, so this locus stays open.

| Condition under test | $(A,B,k)$ | $\delta$ | $v_2\binom nk$ | $K$ | $v_2(K)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Both even, tied minimum, open | $(2,14,2)$ | $-1$ | $3$ | $64$ | $6$ |
| Both even, tied minimum, open | $(2,14,6)$ | $-1$ | $3$ | $0$ | $\infty$ |
| Both even, linear terms above $T_0$ | $(2,2,2)$ | $1$ | $1$ | $-2$ | $1$ |
| Both even, $\delta=0$, exact | $(2,6,2)$ | $0$ | $2$ | $4$ | $2$ |
| Both even, $\delta=0$, exact | $(2,22,2)$ | $0$ | $2$ | $188$ | $2$ |
| General boundary, nonzero | $(1,5,1)$ | $0$ | $1$ | $4$ | $2$ |
| General boundary, zero | $(1,5,3)$ | $0$ | $2$ | $0$ | $\infty$ |
| Power-of-two boundary, exponent | $(8,8,9)$ | $0$ | $4$ | $0$ | $\infty$ |
| Power-of-two boundary, degree | $(3,5,4)$ | $0$ | $1$ | $0$ | $\infty$ |
| Cutoff fails, nonzero | $(3,31,4)$ | $2$ | $3$ | $19344$ | $4$ |
| Cutoff fails, zero | $(3,31,12)$ | $2$ | $3$ | $0$ | $\infty$ |

The both-even examples with $\delta=-1$ lie in the open locus: their normalized term valuations are $(0,-1,-1)$ and the theorem does not apply there. The polynomial for $(2,2,2)$ is $(1-x^2)^2$, so its degree-two coefficient is $-2$ and the example lies in the both-even $\delta>0$ case.

The two $\delta=0$ examples have normalized term valuations $(0,0,0)$ and valuation exactly equal to the baseline, confirming the three-odd-terms argument.

In the cutoff examples $n=34$ and $2^r=2$. At $j=3$, $\binom{n-1}{j-1}=\binom{33}{2}=528$ is even. The normalized valuations start with $(0,2,3,0)$, and the predicted valuation $3$ fails in both examples. The zero is the exact sum $141120525-254016945+133056495-20160075$.

### Offset-seven zeros and the domain

The offset is $n-2k$. The two offset-seven examples below have odd $n$, so $r=0$ and the width hypothesis also fails. Each displayed sum lists its nonzero convolution terms.

$$
\begin{aligned}
K(2,47,21)&=12551759587422-19524959358212+6973199770790=0,\\
K(3,14,5)&=2002-3003+1092-91=0.
\end{aligned}
$$

The condition $r\ge1$ specifies the even-total region. At $r=0$ the width bound would force $A=0$, which is outside the positive-index domain. At $A=0$, $K=\binom nk$ directly and $\delta$ is undefined. At $k=0$, $K=1$. For $k>n$, the polynomial has coefficient zero and normalization by $\binom nk$ is undefined.

The order $A\le k$ can be relaxed. The normalized expansion runs to $\min(A,k)$ and is symmetric in $A,k$ on $0\le A,k\le n$. Taking the smaller index as the first one gives the same proof with $\min(A,k)<2^r$. For example, $K(3,5,1)=2$ has valuation one, as the formula predicts with the indices in either order.

The open cases are exactly the admissible triples with an odd index and $\delta=0$, where the tied terms $T_0$ and $T_1$ can cancel, and the admissible triples with both indices even and $\delta<0$, where the tied terms $T_1$ and $T_2$ can cancel after their forced rise. Every other admissible triple has the exact valuation given by the theorem, so no zero occurs outside the open cases.

## Exact replay

The coefficient grid includes every $0\le n\le64$ and every $0\le A,k\le n$, with $B=n-A$. Both engines verify that every zero in this grid violates a theorem condition. The ordered subregion $n>0$ even, $1\le A\le k\le n$, $A<2^{v_2(n)}$ contains the term-by-term checks, including the full both-even $\delta\ge0$ region, where both engines confirm the exact valuation formula on every triple.

| Quantity | Count |
| --- | ---: |
| Coefficients in the grid | 93,665 |
| Zeros in the grid | 1,184 |
| Admissible triples, odd index, $\delta<0$ | 3,040 |
| Admissible triples, odd index, $\delta>0$ | 528 |
| Admissible both-even triples with $\delta\ge0$ | 668 |
| Admissible both-even triples with $\delta<0$ (open) | 484 |
| Admissible triples with even $\binom nk$ | 3,194 |
| Power-of-two boundary zeros and nonzeros | 63 and 0 |
| Other boundary zeros and nonzeros | 51 and 590 |
| Normalized terms checked in the grid | 67,632 |
| Additional qualifying witnesses with $n=128,256,384,512$ | 8 |
| Counterexamples among theorem-region triples | 0 |

The primary verifier forms the signed convolution and the normalized sum using integers and rational numbers. It tests the odd denominator and each relative valuation. The oracle starts from $K_0=1$. Logarithmic differentiation of the generating polynomial gives $(1-x^2)P'(x)=((B-A)-nx)P(x)$, yielding

$$
kK_k=(B-A)K_{k-1}-(n-k+2)K_{k-2},\qquad K_{-1}=0.
$$

The oracle checks every division in that recurrence. For valuations it uses $v_2(m!)=\sum_{i\ge1}\lfloor m/2^i\rfloor=m-s_2(m)$, where $s_2$ counts the ones in the binary expansion. The sum counts all factors of two in $m!$. A binary digit of value $2^d$ contributes $2^d-1$ to the sum, proving the second identity. Consecutive factorial valuations give $v_2(m)$.

Both engines count any theorem-region triple whose coefficient vanishes or whose valuation deviates from the formula, and require the count to be zero. The two implementations independently rebuild the same certificate of 27 witnesses and grid counts. Their finite agreement checks the examples and the algebra used in the proof. The unique-minimum and three-odd-terms arguments establish the infinite family.
