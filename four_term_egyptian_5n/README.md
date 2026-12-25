# Sharp four-term $5/n$ Egyptian fraction thresholds with a rigidity gap

## Statement

For integers $t\ge0$ and $1\le d\le4$, define

$$
\begin{aligned}
N&=d(5t+4)(15t+11),\\
X&=d(4t+3)(15t+11),\\
M&=d(4t+3)(15t+12).
\end{aligned}
$$

Among representations of $5/N$ as a sum of four positive unit fractions, allowing repeated denominators, the minimum possible largest denominator is exactly $M$, attained by

$$
\frac5N=\frac1X+\frac1M+\frac1M+\frac1M.
$$

There is a growing rigidity gap. For every integer $h\ge0$ with $h(h+1)\le dt$, every sorted representation whose largest denominator is at most $M+h$ is $(X,M,M,M)$. In particular, the optimum is unique up to permutation. The family covers the four nonzero residue classes modulo 5 because $N\equiv4d\pmod5$. At $d=5$, the four equal denominators $4(5t+4)(15t+11)$ give a strictly smaller cap than $M$.

| $t$ | $d$ | $N$ | Optimal denominators |
|---:|---:|---:|---|
| 0 | 1 | 44 | 33, 36, 36, 36 |
| 1 | 1 | 234 | 182, 189, 189, 189 |
| 2 | 1 | 574 | 451, 462, 462, 462 |
| 2 | 3 | 1722 | 1353, 1386, 1386, 1386 |

## Proof

If $S$ is the sum of the four denominators, Cauchy's inequality gives $5S\ge16N$. The arithmetic identity $5(X+3M)=16N+d$ then forces $S\ge X+3M$ by integrality for $1\le d\le4$. When the cap is $M$, each denominator $v$ lies in $[X,M]$, so

$$
v+\frac{XM}{v}\le X+M.
$$

Summing this inequality and using $5XM=N(M+3X)$ gives $S\le X+3M$. Equality can hold only when every denominator is an endpoint, and the fixed sum forces one $X$ and three $M$'s.

The rigidity proof extends the argument beyond the cap $M$. With $U=M+h$, the bound on $S$ first forces $x\ge X-3h$ for the smallest denominator $x$. A secant inequality on $[X-3h,U]$ and a strict polynomial inequality rule out $S>X+3M$. Once the sum is fixed, tangency at $M$ gives equality when $x\le X$. A second secant inequality for the other three denominators, together with a second strict polynomial inequality, rules out $x\ge X+1$. The assumption $h(h+1)\le dt$ provides the nonnegative coefficients in the polynomial certificates.

## Verification

`FourTermEgyptian5n.lean` formalises sorted positive denominators with a natural-number equation obtained by clearing fractions. Its four public theorems `witness`, `rigidity`, `threshold` and `boundary` establish the decomposition, rigidity gap, sharp existence threshold and the scale-five counterexample. All 16 theorems, including the twelve private supporting lemmas, compile on Lean 4.36.0 using `Init` alone with warnings treated as errors and pass ordinary and fresh kernel replay. Their axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.

The independent exact verifier `verify.py` enumerates sorted quadruples using only bounds from the residual fraction and the denominator cap. It checks all 104 instances with $0\le t\le25$ and $1\le d\le4$ for the threshold and rigidity gap, 104 mutations of their witnesses, and 26 scale-five controls. Three isolated execution modes produce identical successful output.

Publication priority remains unconfirmed.
