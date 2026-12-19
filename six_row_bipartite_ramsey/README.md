# Exact six-row bipartite Ramsey multiplicity

## Statement

Write $n=5q+r$ with $0\leq r<5$. For every $n\geq0$ and $t\geq2$, the minimum number of monochromatic copies of $K_{2,t}$ over red–blue edge-colourings of $K_{6,n}$, with the two-vertex part on the six-vertex side, is

$$
30\binom qt+6r\binom q{t-1}+
\begin{cases}
4\binom{q-1}{t-2}& n\equiv5\pmod{10},\\
0&\text{otherwise}.
\end{cases}
$$

In particular, the minimum for $K_{6,15}$ is 38 monochromatic $K_{2,3}$ and four monochromatic $K_{2,4}$. The theorem holds more generally for every nondecreasing discrete convex cost $f\colon\mathbb N\to\mathbb N$ summed over the 30 pair-and-colour codegrees. One colouring for each $n$ attains every such minimum simultaneously. Outside $n\equiv5\pmod{10}$ its codegrees are $q$ with multiplicity $30-6r$ and $q+1$ with multiplicity $6r$. In the exceptional residue they are $q-1,q,q+1$ with multiplicities $4,22,4$.

## Proof

For each pair of rows, count the common red neighbours and the common blue neighbours, giving 30 codegrees $x$ in all. Put $M=\sum x$ and $Z=\sum(x-q)_+$. A column with $a$ red entries contributes $\binom a2+\binom{6-a}2$ to $M$, which is at least six and equals six precisely for a balanced column. Consequently $M\geq6n$ and $Z\geq6r$.

When $n=5q$ with $q$ odd, partition the six rows by parity of their red degrees. Each pair within a parity class has an odd sum of its two codegrees. At least six pairs lie within the classes, so $\sum|x-q|=2Z+30q-M\geq6$. If $Z\leq3$, every inequality must be tight. This forces balanced columns, a partition into triples and both codegrees equal to $q$ on all nine crossing pairs. The sum of the crossing red codegrees would then be $9q$, which is odd. Each balanced column contributes zero or two to that sum, a contradiction. Thus $Z\geq4$ in the exceptional residue.

The supporting slopes of $f$ at $q$ give the lower bound from $M$ and $Z$. To attain it, use the following ten-column block, written as the sets of red row indices (numbered from zero).

```text
012 035 145 234 013 024 045 125 134 235
```

Every block adds two to each of the 30 codegrees. For the remainder $s=n\bmod10$, take the first $s$ columns when $s<5$ and the last $s$ columns when $s>5$. At $s=5$ use `012 013 024 145 235`. These remainders realise the stated codegree multiplicities. Specialising to $f(x)=\binom xt$ and using Pascal's identity yields the displayed formula.

## Verification

The standalone formalisation in `SixRowBipartiteRamsey.lean` uses `Init` alone in Lean 4.36.0. `sharp` proves simultaneous convex minimisation, including an explicit attaining colouring, and `ramsey` specialises the result to binomial costs. All 15 theorems compile with warnings treated as errors and pass ordinary and fresh kernel replay. Their axiom dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.

`verify.py` independently checks 2,323 parameter pairs by exact integer dual bounds and construction scores. A direct search over column multisets checks the four rectangle minima for $5\leq n\leq8$, and negative controls check the exceptional correction and a damaged block. All three isolated execution modes produce byte-identical output.
