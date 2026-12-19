# Channels and exact logarithmic comparisons

There are five channel records, three Fano records, four Pinsker records
and two Markov chains. Probabilities and matrices are rationals with
stochastic rows. Matrices are serialized by rows. Information is in bits.

## How the logarithms are bounded

For a positive rational $x$, write $x=2^e m$ with $1\le m<2$.
When $m=1$ the result is exactly $e$. Otherwise use the following
calculation both on $m$ and on 2. For $1\le u\le2$ take
$t=(u-1)/(u+1)$, so $0\le t\le 1/3$. Integrating the geometric series
for $2/(1-t^2)$ gives

$$
 \ln u=2\sum_{j=0}^{15}\frac{t^{2j+1}}{2j+1}+R,\qquad
 0\le R\le\frac{2t^{33}}{33(1-t^2)} < 2^{-48}.
$$

Equivalently, combine the alternating Taylor expansion of $\ln(1+t)$
through degree 32 with the positive series for $-\ln(1-t)$ through
the same degree. The even powers cancel. Pairing the two remainders
leaves only the odd powers starting at degree 33, bounded above by
the displayed geometric tail.

Round $t$ down and up to multiples of $2^{-48}$. Square those endpoints
with outward rounding. Start the odd powers at the endpoints for $t$
and multiply by the corresponding squared endpoints, again rounding
outward. All terms are nonnegative. Round each doubled odd power divided
by its degree outward before summing, and add one grid unit to the upper
sum for the tail. Divide the lower sum for $m$ by the upper sum for 2
and conversely for the upper bound. Round these ratios outward to
multiples of $2^{-32}$ and add $e$. Neither implementation calls a
transcendental function.

For integer $b$ with $bp_i$ integral and $q_i>0$, both programs form

$$
 R_b(p,q)=\prod_{i:p_i>0}(p_i/q_i)^{bp_i}=2^{b D_2(p\Vert q)}.
$$

Here $D_2$ denotes **KL divergence in bits**, with logarithm base two.
The rational product is exact even when its logarithm is irrational.

## Finite channel duality

A `dmc` record contains mode, output size $m$, scale $b$, two positive
input masses $p$, two channel rows $W_x$ of length $m$, the positive
output law $q=pW$, both row products $R_b(W_x,q)$, then the lower and
upper capacity bounds. The row counts $bW_{xy}$ must be integral and
$1\le b\le32$.

For any other input law $r$, expanding the logarithms gives

$$
 I_r(X;Y)+D_2(rW\Vert q)
 =\sum_x r_x D_2(W_x\Vert q)\le\max_x D_2(W_x\Vert q).
$$

Nonnegative KL makes the right endpoint an upper bound for capacity.
At $r=p$ the second term vanishes. Thus weighting the lower row bounds
by $p$ gives an achievable lower bound. If both row products agree,
the bounds before numerical enclosure coincide, which proves the
Kuhn–Tucker condition for a full-support optimum. Modes 0 through 2
require that equality. All records require a certified width below
$1/10^9$ bit.

| Mode | Channel | Input mass on second symbol | Result in bits per use |
| --- | --- | --- | --- |
| 0 | BSC with crossover $1/4$ | $1/2$ | $\log_2(27/16)/4$ |
| 0 | Noiseless binary | $1/2$ | $1$ |
| 1 | BEC with erasure $1/3$ | $1/2$ | $2/3$ |
| 2 | Z with crossover $1/2$ | $2/5$ | $\log_2(5/4)$ |
| 3 | Z with crossover $1/3$ | $413403/991637$ | interval below |

A BSC has reversed rows. A BEC has reversed rows on the ordered outputs
$0,?,1$ with zero substitution probability. The Z rows are $(1,0)$
and $(r,1-r)$. For the last record, the verified interval is

$$
 \frac{3026547449}{6442450944}\le C
 \le\frac{6053094899}{12884901888}.
$$

The width is $1/12884901888$ bit. Equating the row divergences suggests
the input mass $3/(2+3\sqrt3)$. The generator approximates this expression
by integer square root and continued fractions. The verifier needs only
the rational input, and makes no claim that the approximation is optimal.

## Fano and Pinsker witnesses

A `fano` body gives the alphabet size $2\le m\le5$, an $m$ by $m$
nonnegative integer joint count table $N$ with positive column totals
$c_y$ and total $T\le32$, then a maximum-count decoder for each column.
The next fields are the decoder error probability $e/T$, products $A,B$,
a lower bound on $\log_2 A/T$ and an upper bound on $\log_2 B/T$.
With $0<e<T$ the exact comparison is

$$
 A=\prod_{N_{xy}>0}(c_y/N_{xy})^{N_{xy}}
 \le B=\left(\frac{T}{T-e}\right)^{T-e}
       \left(\frac{T(m-1)}{e}\right)^e .
$$

Taking logs and dividing by $T$ recovers
$H(X\mid Y)\le h_2(e/T)+(e/T)\log_2(m-1)$.
The ordinary proof adjoins the indicator of decoder error, which is
determined by $X,Y$. Its conditional entropy is at most $h_2(e/T)$.
When the indicator is zero the answer is known, and otherwise there are
at most $m-1$ possible answers. The binary symmetric case at error $1/4$
therefore brackets $h_2(1/4)$ itself. The ternary symmetric case gives
exactly $3/2$ bits and the remaining table has strict slack.

A `pinsker` record gives alphabet size $2\le m\le8$, scale $1\le b\le64$,
$p,q$, the product $R_b$, the distance $\delta=\sum_i |p_i-q_i|$,
both KL endpoints and both natural-log endpoints for $\ln 2$.
It verifies the product of the two lower endpoints is at least
$\delta^2/2$. This proves

$$
 D_2(p\Vert q)\ge \frac{\|p-q\|_1^2}{2\ln 2}
$$

for the given law. The ternary example even has rational KL of $3/5$ bit.
Other cases include $p=q$, a zero source mass, and a binary law close
to equality. These are finite checks. A general argument first groups
the outcomes according to $p_i\ge q_i$ by log-sum, preserving $\delta$.
Binary KL in nats as a function of its first probability has minimum zero
at the reference and second derivative $1/(x(1-x))\ge4$. The distance
between binary probabilities is $\delta/2$, giving the bound by integration
and continuity.

## Two consecutive data-processing steps

A `dpi` record starts with three alphabet sizes (1 through 8), two
positive initial laws $p,q$ and both transition matrices for
$X\to Y\to Z$. Each law at later stages must also be positive.
The initial proof contains positive roots $u_i=\sqrt{p_i/q_i}$ followed
by three values in this order

$$
 V=\tfrac12\sum_i |p_i-q_i|,\quad
 X^2=\sum_i (p_i-q_i)^2/q_i,\quad
 H^2=1-\sum_i q_i u_i .
$$

Each subsequent proof contains the two output laws, their roots and
three values, then the three drops from the previous stage. C validates
the roots by squaring and Python uses integer square roots. This format
requires rational likelihood roots.

For a transition $W$, let $v_j$ be the output roots, $w_{ij}=q_i W_{ij}$
and $a_{ij}=(p_i-q_i)W_{ij}$. The programs compute the drops independently
of the endpoint subtractions as

$$
\begin{aligned}
 \Delta V &=\sum_j\min\left(\sum_i [a_{ij}]_+,\sum_i [-a_{ij}]_+\right),\\
 \Delta X^2&=\sum_{ij} w_{ij}(u_i^2-v_j^2)^2,\\
 \Delta H^2&=\sum_{ij} w_{ij}(u_i-v_j)^2/(2v_j).
\end{aligned}
$$

The first expression counts cancellation. Expanding the two squares
and using $\sum_i w_{ij}u_i^2=v_j^2\sum_i w_{ij}$ gives the other
identities. Every term is nonnegative. Two erasures halve all three
quantities at each step, and the identity chain preserves all three.
