# Tropical total nonnegativity and dominant cancellation

Two principal minors can have the same tropical weight and contribute opposite coefficients. Total nonnegativity rules this out. It still allows the leading terms **within** each minor to cancel.

Use the max-plus convention, so the valuation of a nonzero Laurent polynomial is its largest exponent. At order $k$, let $m_k$ be the largest tropical permanent of a principal submatrix. For each principal index set $I$ attaining it, write $\Delta_I$ for the coefficient of $t^{m_k}$ in the lifted minor, taking zero if its degree has dropped. Then

$$D_k=\sum_{I\text{ attaining }m_k}\Delta_I.$$

For a totally nonnegative lift with the leading-coefficient order, each minor is zero or has positive leading coefficient. Hence every $\Delta_I$ is nonnegative. The Lean theorems `sumZero` and `sumPositive` prove the resulting assertion for arbitrary finite lists of integers. The sum vanishes precisely when every summand vanishes.

Consider the lift

$$
B=\begin{pmatrix}
2&1&t^5\\
1&1&t^5\\
t^5&2t^5&t^{10}
\end{pmatrix}.
$$

All its entries are positive. Its valuation matrix is weakly Monge, but its principal minors on $\{0,2\}$ and $\{1,2\}$ are $t^{10}$ and $-t^{10}$. These are the only two attaining $m_2=10$. Thus $D_2=0$ and the second minor witnesses the failure of total nonnegativity.

## The cost of vertex disjointness

Take unit lower and upper bidiagonal factors with off-diagonal entries $t^c$ and $t^b$, and diagonal factor $\operatorname{diag}(t^a,t^{d'})$. The bottom right entry of their LDU product is $t^{a+b+c}+t^{d'}$. The first path uses the same intermediate vertex as the top left path. The Lindström–Gessel–Viennot determinant counts the vertex-disjoint family, whose weight is $a+d'$. The tropical permanent allows the shared path, giving

$$
\operatorname{per}_{\max}(A)-(a+d')
=a+\max(a+b+c,d')-(a+d')
=\max(0,a+b+c-d').
$$

The gap is positive precisely when $d'<a+b+c$. At equality both bottom right paths attain the maximum and the gap is zero. This distinguishes a tie of permutation weights from cancellation of their coefficients.

For both bidiagonal factors with off-diagonal entries $t$, the full determinants and tropical permanents give the following checks.

| Diagonal exponents | Tropical permanent | Determinant | Gap |
| --- | ---: | ---: | ---: |
| 3, 2 | 8 | $t^5$ | 3 |
| 4, 2, 0 | 14 | $t^6$ | 8 |
| 5, 3, 1, 0 | 20 | $t^9$ | 11 |

Lean retains signed monomials in the tridiagonal determinant recurrence. Python multiplies the factors and expands the minors by permutations. A separate two-by-two example has bottom right entry $1+\tfrac12t^{-1}$ and first row $(t^2,t)$ with bottom left entry $t$. Its determinant is $t/2$, a drop of one.

## Four adjacent inequalities

Write $p,q,r,s$ for the four adjacent diagonal sums minus their opposite sums, in row order. For a weakly Monge matrix these slacks are nonnegative. Subtracting each permutation weight from the identity weight gives

| Permutation in row order | Deficit |
| --- | --- |
| 102 | $p$ |
| 021 | $s$ |
| 120 | $p+r+s$ |
| 201 | $p+q+s$ |
| 210 | $p+q+r+s$ |

The adjacent principal pairs tie exactly when $p=0$ or $s=0$, respectively. The outside pair ties only when **all four** slacks vanish, and then it necessarily ties. Cumulative sums realise any four binary slacks. Lean checks all sixteen choices and the certificate gives representatives with entries in $\{0,1,2\}$.

Strict positivity of the slacks leaves the identity as the unique maximiser in every principal minor. Singletons have just one term. For pairs and the full matrix, `diagonalProducts` evaluates the signed dominant coefficient as the diagonal product. With positive integer diagonal coefficients, `dominantPositive` gives $D_k>0$ for all three orders, even when several index sets attain the maximum.

## Scope and prior work

Mohammadrahim Saeidi Dahaki and Seyed Mahmoud Manjegani give the pointwise criterion for spectral equality through agreement of Newton polygons at the diagonal breakpoints in [Spectral Equality for Tropical Totally Nonnegative Matrices](https://arxiv.org/abs/2610.06887). The results here concern the coefficients entering that criterion. The Lean proofs work with integer weights and coefficients and take nonnegativity as a hypothesis in the list argument. The general valued-field theory, the network lemma and the spectral criterion remain outside the formalisation. The verifier checks the concrete lifts over rational Laurent polynomials.

## Reproduction

Run from this directory with Python 3 and Lean 4.36.0. The proof module imports only `Init`. Each of its 59 theorems has a `#print axioms` check.

```sh
python3 -I -B verify_tropical_tn_cancellation.py
python3 -I -O -B verify_tropical_tn_cancellation.py
python3 -I -B -W error verify_tropical_tn_cancellation.py
cd lean
flock /tmp/lean_build.lock bash -c 'lake build && lake env leanchecker --fresh TropicalTNCancellation'
```

Each Python run performs 100 checks and writes `TROPICAL_TN_CANCELLATION_CERT.json` beside the script. Its SHA-256 is `fe2fd16b952a021155b0c73df34dca0a06060e7703fb471c3d8f9fc7a4668c2f`.
