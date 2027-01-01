# Which estimate gives a usable denominator?

For $\alpha=\sqrt[3]{2}$ the first denominator where Voutier's lower bound
strictly exceeds $q^{-5/2}$ is **830,629,362**. The last denominator where
the approximation error itself can fail this test is **4**. Continued fractions
close the gap. Classical Roth alone gives no numerical last exception to
compare with either figure.

## Two cubic families

Take $p,q>0$ integral and write the bound as
$|p/q-\sqrt[3]{r}|>Cq^{-\mu}$. These are inputs to the computation.

| Source | $r$ | $C$ | $\mu$ |
|---|---:|---:|---:|
| [Baker](https://doi.org/10.1093/qmath/15.1.375) | 2 | $10^{-6}$ | $591/200$ |
| [Easton](https://doi.org/10.1090/S0025-5718-1986-0829632-4) | 2 | $11/500000000$ | $559/200$ |
| [Bennett, end of §1](https://personal.math.ubc.ca/~bennett/paper8.pdf) | 2 | $1/4$ | $49/20$ |
| [Voutier, Corollary 2.2](https://arxiv.org/pdf/0802.1266) | 2 | $1/4$ | $973/400$ |
| [Padé, seed 5/4](../stepanov/RESULTS.md) | 2 | $1/(56623104\cdot10^{46})$ | $609/250$ |
| [Padé, seed 18/7](../stepanov/RESULTS.md) | 17 | $1/(88864962084864\cdot10^{44})$ | $2201/1000$ |

[Voutier's introduction](https://arxiv.org/pdf/0802.1266#page=2) also gives the
four published constants together. For the last two rows the script reruns
the [construction and independent Taylor checks](../stepanov/README.md).
These use published hypergeometric estimates. The Stepanov part of that
study counts points over finite fields and supplies no real irrationality measure.

For $\mu<\nu$, the inequality $Cq^{-\mu}>Bq^{-\nu}$ reduces to
$q^a y>x$ where $a/b=\nu-\mu$ and $x/y=(B/C)^b$.
The code checks both adjacent integers at each crossing.

| Comparison | Strict test | First $q$ |
|---|---|---:|
| Easton over Baker | $11^{25}q^4>500^{25}$ | 22,901,200,281 |
| Voutier over $q^{-5/2}$ | $q^{27}>2^{800}$ | 830,629,362 |
| Bennett over $q^{-5/2}$ | $q>2^{40}$ | 1,099,511,627,777 |

The JSON also gives the first strict improvements by the two seed estimates
over the corresponding Liouville bounds $1/(27q^3)$ and $1/(972q^3)$.

## A height test

Put $u=|p^3-rq^3|$. Factoring the difference of cubes gives
$u>Cq^{3-\mu}$, since $r>1$. Hence $u\le H$ excludes every denominator
from the first $q$ with $q^{3-\mu}\ge H/C$ onwards. Equality now suffices.
At $r=2$ and $H=1000$, Baker gives $q<10^{200}$, Bennett gives
$q<3,541,604$ and Voutier gives $q<2,224,551$. These are sufficient bounds.
They need no enumeration of the solutions.

## The exact last exceptions

Voutier gives a tail for $r=2$ and the seed $18/7$ gives one for $r=17$.
Take the first strict crossing of $q^{-5/2}$ in each case. Below these
cutoffs there are respectively 19 and 379 convergents. For $q>4$ every
reduced exception must be among them by
[Legendre's criterion](https://crypto.stanford.edu/pbc/notes/contfrac/converge.html),
since $q^{-5/2}<1/(2q^2)$. The checker verifies each partial quotient by
showing the next mediant crosses the root. For $q\le4$ it checks every
positive $p<4q$. Larger numerators are too far away.

To test $|p/q-\sqrt[3]r|\le q^{-5/2}$, cube both endpoints of the interval
$p\pm q^{-3/2}$ containing $q\sqrt[3]r$. Writing $t=q^3$, this is exactly

$$
t(p^3t+3p-rt^2)^2\le(3p^2t+1)^2.
$$

Any unreduced exception reduces to an exception. For each surviving fraction
the checker tests its multiples up to the first failure, since the error stays
fixed as the target decreases.

| $r$ | Reduced exceptions | Additional pairs $(p,q)$ | First $q$ after all exceptions |
|---|---|---|---:|
| 2 | $1/1,2/1,5/4$ | None | 5 |
| 17 | $2/1,3/1,5/2,18/7$ | $(36,14),(54,21),(72,28)$ | 29 |

This distinction affects the formal statement, which allows unreduced pairs.
For reduced fractions alone the second threshold is 8. The first row
recovers [Korobov's denominator result as reported by Voutier](https://arxiv.org/pdf/0802.1266#page=3).

### Tightening the exponent to $7/3$ for $\sqrt[3]{17}$

The same seed beats $q^{-7/3}$ once
$q^{397}>(88864962084864\cdot10^{44})^{3000}$. There are 852 convergents
before the first such denominator. Legendre now applies for $q>8$.
Three pairs join the previous list, $(90,35)$, $(108,42)$ and
$(314892,122465)$. Thus the sharp threshold for both reduced and arbitrary
pairs is **122,466**.

For the exact test write $n=q^4$, $z=\sqrt[3]n$ and $h=p^3-17q^3$.
The condition $|p-q\sqrt[3]{17}|\le1/z$ is equivalent to
$Az^2+Bz+C\ge0$, by cubing the endpoint towards the root, with

$$
A=3p^2,\qquad B=-3p\operatorname{sgn}(h),\qquad C=1-n|h|.
$$

Multiply by the two complex conjugate values at the other cube roots of $n$.
Their product is positive, since simultaneous vanishing would require
$C=Az^2>0$ whereas $C\le0$. Hence the integer
$C^3+B^3n+A^3n^2-3ABCn$ has the required sign.

## From the radical to the same approximation error

Assume $c\le K\operatorname{rad}(abc)^{7/6}$ for primitive positive sums,
with an integer $K\ge1$. At $\varepsilon=1/6$ the three candidate multipliers are the
three-storey tower at $12\cdot5+90=150$, the four-storey cutoff with
$\eta=1/8$ and the six-storey tower at $7\cdot10^{15}$. The calculation
below is conditional on the chosen inequality.

Reduce $p/q$ to lowest terms. Divide the smaller of $p^3,rq^3$, their
difference $u$ and the larger by $g=\gcd(p^3,rq^3)$. This gives a primitive
sum with $c\ge q^3$ because $g\mid r$. The JSON records the first twelve
convergents for each root as $[p,q,a,b,c,\operatorname{rad}(abc)]$, including $125+3=128$ and
$17\cdot7^3+1=18^3$.

Let $(M,D)=(3/2,32)$ for $r=2$ and $(3,2048)$ for $r=17$.
Writing $x=p/q$ and $\alpha=\sqrt[3]r$, for $x\le M$ we have

$$
\operatorname{rad}(abc)\le rpqu
\le 3rM^3q^5|x-\alpha|<Dq^5|x-\alpha|.
$$

Consequently $q^3\le K\operatorname{rad}(abc)^{7/6}$ gives

$$
|x-\alpha|>A_K(q)=\frac{1}{D K^{6/7} q^{17/7}}.
$$

For $x>M$ the same bound follows from $M-\alpha>1/D$.
In particular $u\le H$ now gives $q<(DH)^{7/4}K^{3/2}$.

For $r=2$ the ratio of Bennett's estimate to $A_K(q)$ is
$8K^{6/7}q^{-3/140}$. The two values tie at **$q=2^{140}K^{40}$**.
The first integer where this $abc$ consequence wins is exactly one larger.
For $r=17$ the seed exponent is already smaller than $17/7$, so the
initial advantage proved below persists for every $q$.

The distinction between a multiplier and a threshold matters here. For
$q^3>K$, the six-storey maximum forces $c\le\operatorname{rad}(abc)^{7/6}$.
The four-storey strict cutoff gives the same conclusion since the ratio at
$(1,1,2)$ is $2^{-1/6}$. In those regimes we can use $A_1(q)$ immediately.
The tie above only compares the uniform multiplicative consequences.

For an explicit finite range put $L=10^{30}$. Every multiplier here is at
least $2^{2^{2^{90}}}$, so $\log_{10} K>2^{128}/4$ by $2^4>10$.
Each direct estimate has $C\ge10^{-58}$ and $\mu-17/7<1$. Thus throughout
$1\le q\le10^L$ the base-ten logarithm of its ratio to $A_K(q)$ exceeds
$(6/7)2^{128}/4-L-58>L$. This quantifies the loss for these particular
bounds and this denominator range.

## The proposed effective Roth threshold

For $f=X^3-r$ the [statement](https://github.com/Foundation-0/math0/blob/2e8a9f6a9c2e280b448530402d148d9451bfcdba/statements_only/EffectiveRoth.lean#L12-L20)
requires $\log q\ge 2^E(1+\log(1+r))$ before supplying $q^{-2-1/(n+1)}$, with

$$
E=2^{64}(n+1)^6(\lfloor\log_2(3(n+1))\rfloor+2)^5.
$$

For both $n=1$ and $n=2$ the checker obtains $128<E$ and $E+3<2^{102}$.
No $q\le10^L$ meets the hypothesis since $\log q\le L\log 10<3L<2^{128}$.
Yet $q=2^{2^{E+3}}$ suffices and lies below the three-storey tower at 102,
because $8\log 2>4>1+\log18$. At $n=2$ the proposed $q^{-7/3}$ would
then exceed all five direct estimates for $r=2$. This argument compares the
threshold in a statement with an open proof slot. The exact exception
sets above use the older approximation bounds alone.
