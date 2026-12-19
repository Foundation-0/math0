# Nonintegral orders of growth

This obstruction applies even when the jumps grow as an arbitrarily high fixed power. All logarithms are natural unless indicated. Use the notation of [RISES.md](RISES.md).

**Theorem 3.** Let $1\le a_1<a_2<\cdots$ be integers. For every noninteger real $\alpha>1$, the condition
$$
 \frac{a_n^2}{a_{n+1}}=1+\frac{\alpha}{n}
       +o\left(\frac{\log\log n}{n^\alpha}\right)
 \tag{1}
$$
implies $\sum_n 1/a_n$ is irrational.

For example, this includes an $O(n^{-\alpha})$ remainder. A more general obstruction is that for a rational orbit satisfying the limit of #243, there is no fixed function
$$
 f(t)=t^\theta\sum_{j=0}^{\lfloor\theta\rfloor} b_j t^{-j},
 \qquad \theta>0,\quad \theta\notin\mathbb Z,\quad b_0\ne0
$$
with real coefficients for which
$$
 \limsup_{n\to\infty}
 \frac{|d_n-f(n)|}{\log_2(\log n)}<\frac12.
 \tag{2}
$$
The choice of $Q$ in the product-cleared coordinates is held fixed in (2). The leading coefficient may have either sign.

## A modular constraint on the actual jumps

By the LCM estimate in [Section 1](RISES.md), a set of indices of natural density one gives multipliers $a_i>1$ coprime to the entire preceding product and $Q$. For an integer $k$ take the first $k$ such indices beyond $\lceil\sqrt{k}\rceil$. Their maximum is $k+o(k)$, and their multipliers $m_1,\ldots,m_k$ are pairwise coprime and all exceed $k$ for large $k$ by eventual quadratic growth. Put $M=\prod_i m_i$. Then
$$
 \log M=O(2^{k+o(k)}).
$$

After all these multipliers enter the clearing denominator, it is impossible that **$2M$ consecutive jumps all have residues in $[1,k]$ modulo $M$**. Indeed if $C_j\equiv0\bmod m_i$, then $d_j=(a_j-1)C_j-D_j$ is divisible by $m_i$, impossible at any such step. CRT provides $k$ consecutive residues modulo $M$ whose successive members are divisible by $m_1,\ldots,m_k$ respectively. Lift the initial $C_j$ to an integer and add the positive representatives of the jumps. This walk has steps in $[1,k]$ and cannot start a step inside any copy of the forbidden block. A copy starts within the next $M$ units, and the walk reaches its start or higher within $M$ steps. It cannot skip all $k$ positions. The landing is still a starting height for one of the $2M$ steps. This proves the constraint.

The walk concerns only residues. In particular the actual signed jumps on such a hypothetical segment need not be bounded or even positive.

## Forcing the forbidden residues

Suppose (2) holds. For large $N$ choose $k=\lfloor\lambda\log_2(\log N)\rfloor$ where $\lambda<1$ exceeds twice the limsup in (2). Throughout $[N,2N]$ we have $|d_n-f(n)|<k/2-2$ for large $N$. The preceding $M$ satisfies $M=N^{o(1)}$, and all its factors have already entered $D_N$.

We prove that $f(n)$ stays in $[k/2,k/2+1]$ modulo $M$ for $2M$ successive indices in $[N,2N]$, meaning membership in the union of the integer translates by $M$ of that real interval. This forces exactly the prohibited residue condition.

Let $\Delta g(n)=g(n+1)-g(n)$, $s=\lfloor\theta\rfloor$ and $\sigma=\theta-s$. Uniformly on $[N,2N]$,
$$
 \Delta^s f(n)\sim c n^\sigma,\qquad
 \Delta^{s+1} f(n)\sim c\sigma n^{\sigma-1},
 \qquad c=b_0\theta(\theta-1)\cdots(\theta-s+1)\ne0,
$$
with the empty product interpreted as one. These estimates follow by integrating the corresponding derivatives over unit cubes. Thus the top difference is strictly monotone, changes by $\gg N^\sigma$ in total, and has individual movements $O(N^{\sigma-1})$.

Use target lengths $L_0=2M$, widths $\epsilon_0=1$, and recursively for $1\le j\le s$ set
$$
 \epsilon_j=\frac{\epsilon_{j-1}}{10L_{j-1}},\qquad
 L_j=\left\lceil\frac{4M}{\epsilon_j}\right\rceil+2L_{j-1}+2.
$$
All these lengths and reciprocal widths are bounded by fixed powers of $M$, hence $N^{o(1)}$. For $j\ge1$ the target interval for $\Delta^j f$ is $[\epsilon_j,2\epsilon_j]$ modulo $M$. For $j=0$ it is $[k/2,k/2+1]$ modulo $M$.

The top difference traverses a whole translated target in the interior of the range since $M=o(N^\sigma)$. The mesh times $L_s+1$ is $o(\epsilon_s)$, so it spends at least $L_s$ consecutive indices in that target, for either sign of $c$. This also resolves the case $s=0$.

For the downward induction, on $L_j$ successive indices where $\Delta^j f$ meets its target, lift $\Delta^{j-1} f$ to a real walk by adding the representatives in $[\epsilon_j,2\epsilon_j]$. It reaches the start of a translated target from below within $\lceil 2M/\epsilon_j\rceil$ steps, choosing the next start strictly above the initial point. The overshoot and the next $L_{j-1}-1$ steps total at most $2\epsilon_j L_{j-1}<\epsilon_{j-1}$. The required length fits inside the original interval. Descend to $j=0$ to get the contradiction.

## Extracting the jump profile from (1)

Suppose the sum were rational. The estimate after Lemma 1 of [TAIL.md](TAIL.md) yields
$$
 C_{n+1}/C_n=a_n^2/a_{n+1}+O(1/a_n).
$$
Here $1/a_n$ decays faster than any power of $1/n$. Take $F_n=\Gamma(n+\alpha)/\Gamma(n)$, so $F_{n+1}/F_n=1+\alpha/n$. The differences of $\log(C_n/F_n)$ are $o(n^{-\alpha}\log\log n)$, summable since $\alpha>1$. Summing the remaining tail and exponentiating gives
$$
 C_n=A F_n\big(1+o(n^{1-\alpha}\log\log n)\big),\qquad A>0.
$$
By the [gamma ratio expansion, DLMF 5.11.13](https://dlmf.nist.gov/5.11#E13), $F_n$ has an expansion $n^\alpha(1+c_1/n+\cdots+c_j/n^j+O(n^{-j-1}))$ for each fixed $j$. Consequently
$$
 d_n=A\alpha F_n/n+o(\log\log n).
$$
Truncating at $j=\lfloor\alpha-1\rfloor$ gives (2) with $\theta=\alpha-1$ and limsup zero, a contradiction.

The argument requires a smoothly varying highest difference with exponent strictly between zero and one. It does not exclude arbitrary oscillations, or extend by continuity to integral $\alpha$.

The integral case $\alpha=3$ with remainder $o(n^{-3})$ is treated by Cook ([forum post 8971](https://www.erdosproblems.com/forum/thread/243#post-8971) and the linked [notes](https://github.com/wcook04/plectis-erdos/tree/main/paper/243)) with a number-field argument and a modulo-seven obstruction; Theorem 3 is complementary to it and uses a different mechanism.
