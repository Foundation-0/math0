# Exact six-weight Davenport constants

## Statement

Let $A=\{-5,-4,-1,1,4,5\}$ and $R_t=5(3^t-1)/2$. Write $D_A(C_n)$ for the least length at which every sequence in the cyclic group of order $n$ has a nonempty subsequence whose sum, with a coefficient in $A$ on each selected term, is zero modulo $n$.

For integers $j,t\geq 0$ and $m>0$ with $\gcd(m,10)=1$ and $R_t<m<3^{t+1}$,

$$
D_A(C_{3^j m})=t+j+1.
$$

The extremal sequence of length $t+j$ is $T_{t+j}=(1,3,\ldots,3^{t+j-1})$, with $T_0$ empty. An explicit infinite subfamily is $m=3^{t+1}-10$ for every $t\geq 3$ and $j\geq 0$.

The same sequence admits an exact criterion beyond the range of the Davenport formula. For $m>0$, if $3\nmid m$ or $t=0$, then $T_{t+j}$ is free of nonempty $A$-weighted zero sums modulo $3^j m$ precisely when $m>R_t$.

## Proof

Every difference between two distinct digits of $\{0,1,5\}$ is in $A$. The $3^\ell$ digit assignments to a sequence of length $\ell$ therefore force a nonempty weighted zero sum whenever $3^\ell>n$, by a collision modulo $n$.

The least power of three in any nonempty weighted sum of $T_t$ occurs with a coefficient coprime to three, so the integer sum is nonzero. Its absolute value is bounded by $R_t$, and the bound excludes all multiples of $m$ when $m>R_t$. Divisibility by three removes the first term of the tower and reduces the modulus by three, giving the equivalent condition for $3^j m$.

For the converse criterion, a digit induction represents every positive integer at most $R_t$ that is coprime to three, except possibly $2$. The exceptional modulus $2$ divides the attainable sum $4$ whenever $t>0$.

## Verification

- `SixWeightDavenport.lean` formalises the argument with `Init` alone in Lean 4.36.0. `sharp` expresses the matching universal upper bound and the tower witness, `family` gives the explicit infinite subfamily, and `spectrum` gives the exact tower criterion. The theorem `formula` identifies the recursive radius with the closed form above. All 18 theorems compile with warnings treated as errors and pass ordinary and fresh kernel replay. Their axiom dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.
- `verify.py` independently checks 2,100 modulus and tower-length pairs, 12 members of the infinite subfamily and six small exact thresholds by exhaustive multiset search. It also checks the upper endpoint, examples below the lower endpoint, and the effect of adding two weights. Its three isolated execution modes agree byte for byte.
