# The power-of-two dichotomy for Bessel divided differences

For the classical Bessel polynomial

$$
y_n(t)=\sum_{j=0}^n (2j-1)!!\binom{n+j}{2j} t^j,
$$

let $d\ge 2$, $n\ge d$, and write $n+d=2dq+s$ with $0\le s<2d$. The universal valuation law

$$
v_2\bigl(y_n[2u_0,\ldots,2u_d]\bigr)=v_2(q)
$$

holds for every $n\ge d$ and every tuple of integer nodes if and only if $d$ is a power of two. Divided differences include their confluent extension at repeated nodes.

For a dyadic order $d$, set $e=v_2(q)$, $a=2^{e+1}$ and fix arbitrary integers $u_1,\ldots,u_{d-1}$. The order-$(d-1)$ divided difference

$$
F(x)=y_n[2u_1,\ldots,2u_{d-1},2x],\qquad
c=(2d-3)!!\binom{n+d-1}{2d-2}
$$

has the exact slope and first congruence

$$
\begin{aligned}
v_2(F(x)-F(y))&=e+1+v_2(x-y) && (x\ne y),\\
F(x)&\equiv c+a\left(x+\sum_{i=1}^{d-1}u_i\right)\pmod{2a}.
\end{aligned}
$$

When $s=0$ or $s=2d-1$, every value of $F$ is odd. At all interior residues, $a\mid c$ and $a\mid F(x)$ for every integer $x$, with the exponent $e+1$ attained. The two cases arise from the parity of the adjacent coefficient $c$, while the slope is governed by the coefficient at order $d$.

## Constructive lifting

For every integer target $z\equiv c\pmod a$, define $r_0=0$ and

$$
r_{k+1}=\begin{cases}
r_k & a2^{k+1}\mid F(r_k)-z,\\
r_k+2^k & \text{otherwise}.
\end{cases}
$$

At each depth $k\ge0$, the entire set of integer roots at that modulus is one residue class,

$$
a2^k\mid F(x)-z \quad\Longleftrightarrow\quad x\equiv r_k\pmod{2^k}.
$$

The other class over $r_k$ is represented by $r_{k+1}+2^k$, whose exact valuation is

$$
v_2(F(r_{k+1}+2^k)-z)=e+1+k.
$$

This gives a witness of sharpness at every depth, including the universal exponent in the interior case by taking $z=0$ and $k=0$.

## Why the order matters

Let $h_j$ be the complete homogeneous symmetric polynomial of degree $j$ on the scaled-down nodes $u_i$, and set $A(n,j)=(2j-1)!!\binom{n+j}{2j}$. The divided difference of order $r$ on even nodes is the finite sum

$$
\sum_{j=0}^{n-r} 2^j A(n,r+j)h_j(u_0,\ldots,u_r).
$$

The identity follows first for pairwise distinct nodes by the divided-difference recursion on monomials. The polynomial expression extends to all repeated nodes, giving the confluent values. In the formalisation this expression is `D`, built from `A` and `H`. The initial value `start` and the difference identity `diffD` connect it to the polynomial and its successive divided differences.

The binomial relation $i\binom mi=m\binom{m-1}{i-1}$, together with Pascal's rule and cancellation of odd factors, controls the coefficients across a band of length $2d$. At dyadic $d$ the leading coefficient has exact valuation $e$, and every scaled tail coefficient is divisible by $2^{e+1}$. This gives `Band.unit` on arbitrary integer node lists. The same calculation at orders immediately below a dyadic band yields `Band.gap`.

For any non-dyadic $d$, let $b$ be the next power of two greater than $d$ and choose $n=2b-d$. Since $d<b<2d$, we have $q=1$. Applying `Band.gap` with band order $b$, `prev = 2*b-1` and `e = 0` gives evenness of every order-$d$ divided difference on even nodes. Thus the universal valuation law fails at every non-dyadic order.

## Formalisation and verification

- `BesselPowerOfTwoDichotomy.lean` contains 22 theorem declarations using `Init` alone. `Band.unit` and `Band.gap` give the two sides of the dichotomy through the finite sum above. `Band.slope`, `Band.jet`, `Band.base`, and `Band.edge` give the adjacent-order congruences. `hensel`, `Band.law`, and `Band.sharp` establish the all-depth lifting law and sharpness.
- `verify.py` independently evaluates Bessel polynomials via their three-term recurrence and computes confluent divided differences using exact fractions. It covers 486 degree/order pairs with $d\in\{2,4,8,16\}$ and $d\le n\le128$, checking unique residues and sharp witnesses through eight lifting steps, plus 26 non-dyadic order controls.
- Compilation under Lean 4.36.0 with warnings treated as errors succeeds, as do both kernel replay modes. All 22 theorem declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. Three isolated exact-arithmetic runs produce byte-identical output (`ok`).
