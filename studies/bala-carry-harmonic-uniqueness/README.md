# Carry harmonics and the two uniform lifts

Ahraz Arifuddin

At step three the first uniform lift occurs at 3109. At step four it occurs
at 7. These are the only hits for those two steps among the 1,752 primes
from 5 through 15,000. Both zeros are simple.

Write

$$
V(N)=\sum_{k=0}^N {N\choose k}(-4)^{N-k}{2k\choose k}{mN+sk\choose sk},
\qquad \Delta_r=V(np^r)-V(np^{r-1}).
$$

I take $n=1$ for the first difference and use falling binomials at negative
upper indices. Put $h=(p-1)/2$, $a_k=\lfloor sk/p\rfloor$ and
$w_k={2k\choose k}/(k4^{k-1})$. All half sums run from 1 to $h$.

## The carry polynomial

$$
P_{s,p}(X)=\sum_k w_k\left({X+a_k\choose a_k}-1\right),\qquad
B_v=\sum_{a_k=v}w_k,\qquad W=-\tfrac14\sum_k a_k w_k.
$$

The constant vanishes. For $j>0$ the coefficient is

$$
[X^j]P=\sum_{v\ge j}\frac{\left[{v+1\atop j+1}\right]}{v!} B_v.
$$

The brackets denote unsigned Stirling numbers of the first kind. Multiply
$(X+1)\cdots(X+v)$ by $X$ to see the index shift. Lean proves the shift
and the coefficient identity term by term. Reduction uses unit denominators
($v<p$ throughout the polynomial grid). The bound $sk/p<s/2$ gives
degree at most $\lfloor(s-1)/2\rfloor$.

For $0<s,k<p$, primality rules out $p\mid sk$. The two complementary
products add to $pk$, so their floors add to $k-1$. This gives
$a_k(p-s,p)=k-1-a_k(s,p)$. Equal carry lists give equal coefficients
in every degree. At 11, steps 9 and 10 both give $(0,1,2,3,4)$.

For $s=3,4$ we have $sk<2p$. Only bucket 1 survives subtraction of the
constant, so $P=B_1 X$. One zero at a nonzero argument settles every
argument. Lean checks primality of 3109 by trial division and proves
coefficientwise vanishing at both hits. The square residues are

$$
B_1(3,3109)\equiv 3805416=1224\cdot3109\pmod{3109^2},\qquad
B_1(4,7)\equiv42=6\cdot7\pmod{49}.
$$

The full half sum supplies a separate check on the normalization.
Tauraso's congruence reads $\sum_k w_k/4=2q_p(2)\pmod p$ with
$q_p(2)=(2^{p-1}-1)/p$. Lean checks the primes from 5 through 100.
The scan checks it at every prime and subtracts the prefix through
$\lfloor p/s\rfloor$ to recover $B_1$.

## Finite classification

On the 160 pairs with $3\le s\le12$ and $5\le p\le61$, Lean checks
the polynomial against the binomial sum at every residue and verifies
$P(1)=-4W$ modulo $p$. Exactly six pairs vanish at 1.

| Step | Prime | Nonzero roots |
|---:|---:|:---|
| 4 | 7 | 1, 2, 3, 4, 5, 6 |
| 5 | 23 | 1 |
| 6 | 13 | 1 |
| 9 | 11 | 1, 7 |
| 10 | 11 | 1, 7 |
| 12 | 19 | 1, 5 |

Only $(4,7)$ is uniform on this grid. Here $W=-7/24$.
Across the 506 pairs with $3\le s\le24$ and $5\le p\le97$ the maximum
valuation of $W$ is 1. No pair lifts twice.

Python independently checks $\Delta_1\equiv pP(m)\pmod{p^2}$ by integer
evaluation at every grid residue. It also runs the 15,000 scan. At 3109
the valuation of $\Delta_1$ is 2 for $m=-2,-1,1,2,7,137,2026$. Both
controls, 3089 and 3119, give 1 throughout that list. At zero all three
give at least 3. The certificate records the residues modulo the cube.

## Two stages

Let $L$ shift back one place and $Q_t=1-ap^tL+p^{2t+1}L^2$. Then

$$
Q_2Q_1=1-a(p+p^2)L+(p^3+p^5+a^2p^3)L^2-a(p^5+p^6)L^3+p^8L^4.
$$

Lean multiplies signed monomials in $a,p,L$. With $A=Q_1\Delta$ and
$B_r=A_r-ap^2A_{r-1}$ this gives
$(Q_2Q_1\Delta)_r=B_r+p^5A_{r-2}$.

Take $(s,p,m,n,r)=(3,5,1,1,1)$. The first difference is 18460,
divisible by 5 exactly once. The trace of $y^2=x^3+1$ at 5 is zero,
so $B=A$. At depth 5 both summands have valuation 10 and the sum has
valuation 11. At depth 6 the corresponding orders are 13, 13 and 14.
The leading units cancel. Python computes the differences modulo
$5^{16}$ and Lean checks these orders from the listed residues.
The operator identity is general. These valuation checks cover the two
stated depths.

## Replay

Use Lean 4.36.0 and Python 3 with the standard library. Run in this directory.

```sh
lake build
lake env leanchecker --fresh CarryHarmonic
python3 -I -B verify_bala_carry_harmonic_uniqueness.py
sha256sum -c SHA256SUMS
```

The Lean module imports only Init and prints the dependencies of each theorem.
The verifier writes the JSON certificate beside the script. Polynomial rows
give step, prime, coefficients in ascending order and nonzero roots.
