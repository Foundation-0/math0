# Bounded increases of the reduced numerators: a third backward congruence

Assume throughout that a counterexample exists, and write the reduced rational tail as $u_i/v_i$.
This note extends the local argument of the [forcing-local-strides note](https://github.com/1337isnot1337/solved-conjectures/blob/734945a95ab4e6595afb7a172b0f3d309f714f33/research/erdos-graham-reciprocal-sum/forcing-local-strides.md), in the solved-conjectures research branch, whose equal-step conclusion covers $K\le8$. The first two congruences and the construction of the crossing are from that argument. Here we add finite pruning and a third congruence.

**Conditional theorem.** Suppose that $u_{i+1}-u_i\le K$ eventually, with $1\le K\le80$, allowing arbitrary decreases. For any sufficiently large fixed even integer $L$, one can prescribe a residue class of $H$ modulo a fixed odd integer $Q$ so that any sufficiently late crossing of $[H,H+L)$ from below, taken from the last visit below $H$ to the first visit at or above $H+L$, has constant positive jumps after deleting the first and last six jumps. In particular the step through the middle of this interval is constant, and the interval may be chosen arbitrarily long.

**Proof.** Write $h_i$ for the cancellation factor at step $i$. We use $u_i\to\infty$ and $h_i u_{i+1}/u_i\to1$ from the tail reduction of [TAIL.md](TAIL.md). The heights during a crossing all lie in $[H-K,H+L+K]$, so all $h_i=1$ there for sufficiently large $H$. No jump is zero by absorption. Thus
$$
v_i(v_i+u_{i+1})=u_i v_{i+1}.
$$
At each internal height $u_i=H+j$ we can prescribe divisibility by any finite list of distinct odd primes, chosen separately at every offset. These conditions are compatible by CRT. All prime choices below can avoid any finite set by the usual quadratic character form of Dirichlet's theorem, or by Chebotarev in a multiquadratic extension. In particular a list of independent nontrivial rational square classes can be made simultaneous nonresidues, as can a pair of equal nontrivial classes.

Let $x=u_i-u_{i-1}$ and $y=u_{i+1}-u_i$. Modulo any such prime the identity gives
$$
v_i=-y,\qquad v_{i-1}^2=xy.
$$
Impose a prime excluding each nonsquare $xy$ with $0<|x|,|y|\le L+2K$. The first jump is positive, so the jumps are positive throughout and have a common squarefree part $s$. For three consecutive jumps $sa^2,sb^2,sc^2$ ending with $y=sc^2$, we have $1\le a,b,c\le8$. For primes avoiding $2s$, put $t_j=v_j/s$ in the residue field. Then
$$
t_{i-1}=\pm bc,\qquad t_{i-2}^2-b^2t_{i-2}+(a^2+b^2)t_{i-1}=0.
$$
Whenever both $b^4\pm4bc(a^2+b^2)$ are nonsquares, impose a prime at the offset making both nonresidues. Only triples admitting at least one square discriminant remain.

Here is the finite enumeration. Starting with all $8^3$ triples, retain those passing the discriminant test. Twice delete every triple whose initial pair is absent as a final pair, or whose final pair is absent as an initial pair, in the preceding table. This does not affect triples with at least two jumps on each side. All three tables contain the eight diagonal triples. Their remaining elements, with digits denoting $abc$, are

```
initial   113 116 126 133 188 214 216 226 241 266 312 313 428 482
          516 517 624 626 741 843 847 881 883
once      113 126 133 226 266
twice     113 133 226 266
```

The exact computation is [local/graph.py](local/graph.py).

Thus any change deep enough inside the crossing has four consecutive jumps $d,d,d,9d$. Indeed the only changed pairs are $13,26$, and each must be preceded by two copies of its smaller entry. Work at the height $u_i$ just before the $9d$ jump. Scale this time by $d$, writing $z_j=v_j/d$. The preceding equations and one more backward step give
$$
z_{i-1}=\pm3,\quad z_{i-2}^2-z_{i-2}+2z_{i-1}=0,\quad
z_{i-3}^2-2z_{i-3}+3z_{i-2}=0.
$$
For $z_{i-1}=3$ the first discriminant is $-23$. For $z_{i-1}=-3$ the possibilities are $z_{i-2}=3,-2$, giving the final discriminants $-32,28$. Prescribe at each offset one further prime greater than $80$ making $-23,-2,7$ simultaneous nonresidues. These classes are independent by their respective prime divisors. This excludes any such change and proves the assertion. All prescriptions are finite and independent of $H$.

**Implication for three-unit rises.** For $K\le3$ there must be arbitrarily long intervals with all jumps equal to three and $3\mid v_i$. In particular $K\le2$ is impossible, which is already known.

To see this, fix $L$ large and choose odd $H+L/2$ divisible by a large prime $p\mid v_j$ with $p>u_j$, and $H>u_j$ in the progression just constructed. For $p\nmid Q$ this costs $H\le u_j+2pQ$. Such choices of $(j,p)$ exist with $p,j$ arbitrarily large. Indeed $u_j\le3j+O(1)$. The product of the first $N$ selected denominators divided by their LCM has logarithm $o(N)$ by the standard LCM estimate. Hence $N-o(N)$ terms are coprime to the preceding product and the fixed rational sum denominator. Choose one prime from each, all distinct. Only $o(N)$ are at most $4N$, and a fresh prime in $a_{j-1}$ enters $v_j$ without cancellation.

The prime $p$ persists through the crossing. Loss requires $p^2\mid h_i$, whereas $h_i\le2u_i$ eventually and $u_i<H+L$ before the first passage to $H+L$. For the loss condition, if $p\mid v_i$ then $p\nmid u_i$ and the valuations of $a_i$ and $v_i$ must agree for the valuation in $v_{i+1}$ to decrease. When both valuations are $f>0$, this requires $v_p(h_i)>f$.

The central progression must miss the odd center since $p$ persists. Step one hits it. Step two also hits it because adjacent numerators are coprime and would have to be odd. Only step three remains. All central heights are then units modulo three. On this interval $v_i/u_i$ evolves modulo three by $t\mapsto t(t+1)$, which reaches zero in at most two steps and stays there. This proves the implication.

This argument permits persistence of the prime three. For $K=3$ one cannot directly combine the ordinary two-prime CRT proof with the prime three itself, since imposing $H\equiv1\pmod3$ leaves both $H$ and $H+1$ prime to three. None of the arguments here handles unrestricted upward jumps.

## Scope of the kernel check

[lean/Backward.lean](lean/Backward.lean) imports only core Lean and is compiled with Lean 4.36.0. The theorem `finite_table` checks the entire enumeration and two deletions. The theorem `test_square` proves correctness of the integer square test. The theorem `switch_pattern` checks that two overlapping surviving triples ending with a change have digits $b,b,b,3b$. The scaled equations at such a change have no solution modulo the concrete prime $157$, as checked by `prime_test_157` and `no_switch_mod_157`. This gives one example of the third prime prescription. Choosing distinct primes at every offset still uses the paper argument. The passage from a rational tail to the congruences and the crossing argument remain informal.

[lean/run.sh](lean/run.sh) compiles it with warnings as errors; the Lean section of [logs/replay.txt](logs/replay.txt) records the axioms of these declarations, at most `propext`, `Classical.choice` and `Quot.sound`. The two digit tables are also recomputed in Python by [local/graph.py](local/graph.py) under [replay.sh](replay.sh).
