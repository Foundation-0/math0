# An isolated peak in the interval-weighted Davenport spectrum

## Statement

Let $D_q(G)$ denote the least sequence length that guarantees a nonempty weighted zero sum in $G$, with allowed weights $\{\pm1,\ldots,\pm(q-1)\}$. For integers $R,m\geq2$, put $q=(m-1)m^{R-1}$. Then

$$
D_q(C_n^R)=
\begin{cases}
R+1& q\leq n<mq,\\
R+2& n=mq,\quad m^R<q^2.
\end{cases}
$$

In particular, for every $R\geq3$ set $q=2^{R-1}$. The three consecutive moduli have exact values

$$
\bigl(D_q(C_{2q-1}^R),D_q(C_{2q}^R),D_q(C_{2q+1}^R)\bigr)
=(R+1,R+2,R+1).
$$

The extremal sequences are the standard basis at moduli below the peak and the basis augmented by $(m-1)(1,m,\ldots,m^{R-1})$ at the peak. The standard basis is also extremal at $n=2q+1$ whenever $R+1<q$ or $n$ has a divisor $d$ with $1<d\leq q$.

## Proof

A sequence of length $k$ is free of nonempty weighted zero sums precisely when the map from its $q^k$ digit assignments in $\{0,\ldots,q-1\}^k$ to $C_n^R$ is injective. This follows because every allowed coefficient, including zero for an omitted term, is a difference of two digits. The standard basis is free whenever $q\leq n$.

For a free sequence, extend the range of the first digit to $\{0,\ldots,n-1\}$ while keeping all other digits in their original range. In every fibre of the resulting map the first digits are cyclically separated by at least $q$, so there are at most $\lfloor n/q\rfloor$ elements in each fibre. Counting gives

$$
q^{k-1}\leq\left\lfloor\frac nq\right\rfloor n^{R-1}.
$$

For $n<mq$ this excludes free sequences of length $R+1$. At $n=mq$, the inequality excludes length $R+2$ under the stated condition $m^R<q^2$. The augmented basis is free there because its last coordinate determines the last basis digit and the extra term's contribution modulo $n$. Working backwards through the powers of $m$ determines each preceding basis digit, then the extra digit itself.

At $n=2q+1$, a hypothetical free sequence of length $R+1$ would have a nonzero kernel vector modulo $n$, by counting all $n^{R+1}$ full residue assignments. For the sequence to be free, every nonzero multiple of this vector must have some coordinate with residue $q$ or $q+1$. These two residues are opposites and coprime to $n$. The vector therefore has a unit coordinate, so its multiples by $1,\ldots,q$ are all nonzero. A coordinate can take one of the two obstructing residues for at most one of these multipliers. Hence $q\leq R+1$. If $d\mid n$ with $1<d\leq q$, the multiple by $d$ cannot have an obstructing residue at any coordinate, giving the second contradiction. For $m=2$ and $R\geq4$, $2^{R-1}>R+1$. At $R=3$ the divisor $3$ of $9$ supplies the other case, establishing the isolated peak for every $R\geq3$.

## Verification

`IntervalWeightedDavenportPeak.lean` formalises digit injectivity in Lean 4.36.0 with `Init` alone. The theorem `orbit` gives the cyclic packing bound, and `below`, `peak` and `dip` prove the respective sharp bounds and witnesses. All 14 theorems compile with warnings treated as errors and pass ordinary and fresh kernel replay. Their axiom dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.

`verify.py` independently checks six rank-and-base families, including the candidate witnesses, upper bounds at neighbouring moduli by exhaustive kernel-vector enumeration up to coordinate signs and permutations, and negative controls on damaged witnesses and sharpness hypotheses. All three isolated execution modes produce byte-identical output.
