# Record gaps and the endpoint-window method

A set of integers is Sidon when all its positive differences are distinct (a Golomb ruler; $a+a$ is allowed). Let $L_t$ be the least length $\max-\min$ of a $t$-element Sidon set, so $L_1,L_2,L_3,\ldots=0,1,3,6,11,\ldots$ is [A003022](https://oeis.org/A003022), and let $G_t=L_{t+1}-L_t$ be the record gap. Translation invariance gives

$$
F(N)=\max\{t: L_t\le N-1\}.
$$

## Theorem 1: exact reformulation

For $N\ge1$, $k\ge1$ and $s=F(N)$,

$$
F(N+k)\ge F(N)+2\iff L_{s+1}\ge N\ \text{and}\ L_{s+2}\le N+k-1 .
$$

Consequently, for each fixed $k$, "$F(N+k)\le F(N)+1$ for all large $N$" holds if and only if $G_t\ge k$ for all large $t$. The whole problem is equivalent to $G_t\to\infty$, and since $F(N)\sim\sqrt N$ the $\varepsilon\sqrt N$ strengthening amounts to $\liminf G_t/t>0$.

*Proof.* $F(N+k)\ge s+2$ iff $L_{s+2}\le N+k-1$, and $L_{s+1}\ge N$ by the definition of $s$. Conversely, if $G_t\le k-1$ then $N=L_t$ gives $F(N)=t-1$ and $F(N+k)\ge t+1$; $N\to\infty$ exactly when $t\to\infty$. ∎

## Theorem 2: k = 1 and 2 (Lean)

$F(N+1)\le F(N)+1$ for all $N$, and $F(N+2)\le F(N)+1$ for all $N\ge1$; the second fails at $N=0$ since $F(2)=2$. So #155 holds for $k\le2$. In [Erdos155Partial.lean](lean/Erdos155Partial.lean) this is `erdos_155_k_le_two`, stated in the shape of the formal-conjectures `erdos_155` restricted to $k\le2$.

**Window deletion (Lean).** For any Sidon $A$ and any $i$, $|A|\le F(N)+|A\cap([1,i]\cup(N+i,\infty))|$. Hence if every Sidon $A\subseteq[1,N+k]$ has a split $i\le k$ with at most $m$ elements in its two end windows, then $F(N+k)\le F(N)+m$ (`card_le_F_add_window`, `F_add_le_of_windows`).

## Theorem 3: sharp endpoint-local bounds

**Definition.** $\mathrm{Local}(m,h)$ holds if there are $P,Q\subseteq[0,h]$ with $0\in P\cap Q$, both Sidon with disjoint positive-difference sets, and for every $i\in[0,h+1]$

$$
|P\cap[0,i-1]|+|Q\cap[0,h-i]|\ge m+1 .
$$

Let $c_m$ be the least $h$ with $\mathrm{Local}(m,h)$. Then for all $m\ge1$, $k\le c_m$ and $N\ge k$,

$$
F(N+k)\le F(N)+m,
$$

equivalently $L_{t+m}-L_t\ge c_m$ whenever $L_t\ge c_m$.

*Proof.* Suppose $F(N+k)\ge F(N)+m+1$ and put $s=F(N)$, $t=s+1$, $h=L_{t+m}-L_t$. The argument of Theorem 1 gives $h\le k-1<c_m$ and $L_t\ge N\ge k>h$. Take an optimal $(t+m)$-ruler $R\subseteq[0,L]$, $L=L_{t+m}>2h$, and set $P=R\cap[0,h]$, $Q=L-(R\cap[L-h,L])$; the two end pieces are disjoint because $L>2h$. Both are Sidon, and a common difference would give two distinct pairs of $R$ with the same difference. For a fixed $i$ let $j=h+1-i$. The marks of $R$ in $[i,L-j]$ form a ruler of length at most $L_t-1$, so there are at most $t-1$ of them, and at least $m+1$ marks lie in $[0,i-1]\cup[L-j+1,L]$, which is the split inequality. So $\mathrm{Local}(m,h)$ holds with $h<c_m$, a contradiction. ∎

$\mathrm{Local}(m,h)$ implies $\mathrm{Local}(m,h+1)$, which lets the $m=5,6$ searches start at a higher $h$, and a witness can always be truncated to $|P|=|Q|=m+1$.

The bound in the [forum thread](https://www.erdosproblems.com/forum/thread/155) (comment by DesmondWeisenberg, 29 August 2025), $F(N+k)\le F(N)+g(k)$ for $N+1\ge k$, uses $g(k)$, the largest common size of two Sidon sets in $\{1,\ldots,k\}$ whose difference sets meet only in $0$. Write $w_m$ for the width of the same search without the split constraints, so that $g(k)\le m$ exactly for $k\le w_m$.

| $m$ | $c_m$ | $w_m$ (forum $g$-bound) | Witness at $h=c_m$ ($P$ ; $Q$) |
|---|---|---|---|
| 1 | 2 | 2 | $\{0,1\}$ ; $\{0,2\}$ |
| 2 | 7 | 7 | $\{0,1,4\}$ ; $\{0,2,7\}$ |
| 3 | 13 | 13 | $\{0,2,7,13\}$ ; $\{0,3,4,12\}$ |
| 4 | **23** | 22 | $\{0,1,13,20,22\}$ ; $\{0,3,8,14,18\}$ |
| 5 | **36** | 34 | $\{0,1,9,19,32,35\}$ ; $\{0,4,6,21,28,33\}$ |
| 6 | **52** | 51 | $\{0,1,14,19,30,40,52\}$ ; $\{0,3,7,27,35,44,50\}$ |

Rows $m\le4$ are computed by both independent oracles. For $m=5,6$ the $c_m$ values come from two searches that agree: the C search [local_gap.c](endpoint/local_gap.c) ([transcript](logs/local_gap.txt)), which builds all of $P$ and then all of $Q$, and [local_gap2.cpp](endpoint/local_gap2.cpp) ([transcript](logs/local_gap2.txt)), which builds $P$ and $Q'=h-Q$ level by level. The second search uses the equivalent form of the split inequalities $p_j\le h-q_{m-j}$ (the $j$-th smallest element of $P$ is at most the $j$-th smallest of $h-Q$) and prunes with the minimal Sidon lengths $0,1,3,6,11,17,25,34$ for up to 8 marks; both programs are in the replay. [local_gap2.py](endpoint/local_gap2.py) is the same second search in Python and is run for $m=5$ only ([transcript](logs/local_gap2_py.txt)); $m=6$ is too slow in Python. Both searches find $h=35$ infeasible and $h=36$ feasible for $m=5$, and $h=51$ infeasible and $h=52$ feasible for $m=6$; $w_5=34$ is also confirmed by both, while $w_6=51$ has only the first search. Infeasibility at one $h$ covers all smaller $h$ because $\mathrm{Local}(m,h)$ implies $\mathrm{Local}(m,h+1)$.

For $N\ge k$ this gives $F(N+23)\le F(N)+4$, where the forum bound gives $+5$ since $g(23)=5$; $F(N+k)\le F(N)+5$ for $k=35,36$; and $F(N+52)\le F(N)+6$. Each witness shows that no endpoint-only argument proves $L_{t+m}-L_t>c_m$.

## Theorem 4: structure of k = 3 violations

For $N\ge3$,

$$
F(N+3)\ge F(N)+2\iff N=L_t\ \text{for some $t$ with}\ L_{t+1}=L_t+2 .
$$

In that case every optimal $(t+1)$-ruler $R$ on $[0,L]$ has end pattern $R\cap([0,2]\cup[L-2,L])=\{0,1,L-2,L\}$ or its mirror $\{0,2,L-1,L\}$; both oracles enumerate exactly these two $\mathrm{Local}(1,2)$ patterns. Therefore #155 for $k=3$ is equivalent to $L_{t+1}-L_t=2$ for only finitely many $t$. By A003022, $G_t\ge3$ for $3\le t\le27$, so in the known range the only $k=3$ violation is $N=1$.

## Theorem 5: the exceptional set is thin

Let $E_k(X)=\#\{N\le X:F(N+k)\ge F(N)+2\}$. For $k\ge2$, $E_k(X)\le(k-2)(F(X)+1)=O(k\sqrt X)$: each bad $N$ with $s=F(N)$ lies in $[L_{s+2}-k+1,L_{s+1}]$, an interval of $k-G_{s+1}\le k-2$ points since $G\ge2$ by Theorem 2. ∎

## Barrier: why k ≥ 3 is out of reach of local methods

$\mathrm{Local}(1,h)$ holds for every $h\ge2$, with $P=\{0,1\}$ and $Q=\{0,2\}$. So no argument that looks only at $O(1)$ marks near the two ends of an optimal ruler can exclude $G_t=2$, and $k=3$ needs global information about optimal rulers at infinitely many $t$, while only $t\le28$ is known. The best unconditional asymptotics are $L_t\ge t^2-O(t^{3/2})$ (Erdős–Turán, Lindström) and $L_t\le t^2+O(t^{1.525})$ (Singer with prime gaps). $G_t$ is a second-order difference of these and both error terms are far larger than $G_t$ itself; a disproof faces the same obstacle, needing infinitely many exact optimal lengths.

If $L_t=t^2+o(t)$ then $G_t=2t+1+o(t)$, which would give #155 and the $\varepsilon\sqrt N$ form for every $\varepsilon<2$. That hypothesis is far beyond current knowledge.

Violations at moderate $N$ are real: $L_{25}=480$ and $L_{26}=492$ (distributed.net OGR-25/26, A003022) give $G_{25}=12$, so $F(493)=F(480)+2$, a $k=13$ violation at $N=480$ ($13/\sqrt{480}\approx0.59$). The conjecture concerns only eventual behaviour.

## Checks

[endpoint/oracle_a.c](endpoint/oracle_a.c) computes $L_t$ by iterative deepening, reads $F$ off $L$, and decides $\mathrm{Local}(m,h)$ by difference-table depth-first search. [endpoint/oracle_b.py](endpoint/oracle_b.py) computes $F(N)$ directly by an end-anchored incremental Sidon search, reads $L_t$ off $F$, and tests $\mathrm{Local}(m,h)$ on an explicit two-ended configuration $P\cup(\mathrm{BIG}-Q)$. They share no code. Both check $L_1,\ldots,L_{11}$ against A003022, $F(1),\ldots,F(73)$, Theorem 1 for every $N$ and $k\le23$ in range, $c_m$ and $w_m$ for $m\le4$, the two $k=3$ patterns, the Theorem 3 bound for $k\le23$, $N\ge k$, Theorem 5, and the 40 claims in [claims.txt](endpoint/claims.txt): 10 true and 30 negative controls (non-Sidon sets, wrong $L$ and $F$ values, $\mathrm{Local}$ feasibility at $h=c_m-1$ including the forum-width witness at $h=22$ for $m=4$, witnesses with shared differences, and false increments such as $F(N+3)\le F(N)+1$ from $N=1$). All 30 are rejected.

Lean formalizes Theorem 2, the window lemma and its transfer corollary, and the $N=0$ failure for $k=2$. Theorems 1, 3, 4 and 5 are paper proofs backed by the two-oracle computation.
