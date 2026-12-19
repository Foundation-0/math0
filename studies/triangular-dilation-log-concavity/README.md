# Arbitrary rational log-concavity thresholds under triangular dilation

## Statement

Given $n\geq 1$ and integers $0\leq q_i<p_i$ for $0\leq i<n$, there is a polynomial

$$
W(x)=\sum_{i=0}^{2n}w_i x^i,\qquad
0<w_0<w_1<\cdots<w_n,\qquad w_{2n-i}=w_i,
$$

with positive integer coefficients, for which the dilations

$$
F_m(x)=(1+x+\cdots+x^{m-1})^2W(x^m),\qquad m\geq 1,
$$

satisfy the exact equivalence

$$
\boxed{F_m\text{ is log-concave}\ \Longleftrightarrow\
       mq_i\leq p_i\ \text{ for every }0\leq i<n.}
$$

Consequently the sharp largest integer dilation is $\min_{i:q_i>0}\lfloor p_i/q_i\rfloor$, with no finite upper bound if every $q_i$ is zero. Each left knot has its own prescribed rational boundary.

## Proof

Extend the coefficients $w_i$ by zero outside $[0,2n]$. If $0\leq r<m$, the coefficient of degree $(i+1)m-1+r$ in $F_m$ is

$$
(m-r)w_i+rw_{i+1}.
$$

This follows by multiplying by the square of the geometric sum, as the two possible contributions from $W(x^m)$ have respective triangular multiplicities $m-r$ and $r$. Between knots the log-concavity determinant $a_j^2-a_{j-1}a_{j+1}$ is the square of the difference of the adjacent weights. At a knot with consecutive weights $x,y,z$ it is

$$
D_m(x,y,z)=y^2-xz+(m-1)y(2y-x-z).
$$

This linear dependence on $m$ allows the boundary at each new knot to be set while preserving those already constructed. Begin with $w_{-1}=0$ and $w_0=1$. Suppose the last two weights are $x<y$ and write $d=y-x$. For the next prescribed pair $(q,p)$ put $k=py-qd>0$. Multiply every weight already constructed by $k$ and append $ky+pyd$. At the new knot the determinant factors as

$$
D_m(kx,ky,ky+pyd)=kyd^2(p-mq).
$$

Earlier determinants are multiplied by $k^2$, so their signs and zeroes are preserved. Iterating produces strictly increasing positive integer weights up to $w_n$. Reflecting them about $n$ preserves the left-hand determinants and gives the same determinants at the reflected knots. The central determinant is positive because $w_n>w_{n-1}$ and its two adjacent weights are equal. Outside the support the knot determinants vanish. This yields the equivalence for every positive integer $m$.

## Verification

[TriangularDilationLogConcavity.lean](TriangularDilationLogConcavity.lean) establishes the interpolation and knot identities in `block`, `onGrid` and `inside`, reduces all grid determinants to the knot condition in `criterion`, constructs the increasing half in `build` and proves the reflected threshold equivalence in `spectrum`. Any finite list of prescribed pairs may be extended to all integer indices by taking $(q,p)=(0,1)$ elsewhere. The coefficient identity above connects the formal integer grid (shifted by $m-1$) to the polynomial product.

All seven theorems compile with warnings treated as errors under Lean 4.36.0 with only `Init` imported. They depend only on `propext`, `Classical.choice` and `Quot.sound`. Ordinary and fresh kernel replay verify the module.

[verify.py](verify.py) uses a separate rational construction based on the inverse relative gap $w_i/(w_i-w_{i-1})$. It clears denominators once, multiplies the polynomials directly and computes the determinant of every coefficient. It checks the interpolation squares, exact signed factors at individual knots, symmetry and the global inequality. The tests cover 1,652 prescribed vectors and 23,224 dilation cases, including 1,564 sharp finite boundaries, 88 vectors with no finite threshold, 19,198 rejected dilations and four explicit negative controls. All three execution modes return identical output using exact arithmetic.

The directory pins `lean-toolchain` to `leanprover/lean4:v4.36.0`; `axioms_audit.txt` is the output of `lean -DwarningAsError=true CheckAxioms.lean` under that toolchain, and `SHA256SUMS` covers the committed files.

Run from this directory (elan selects 4.36.0 from `lean-toolchain`):

```sh
lean -DwarningAsError=true -o TriangularDilationLogConcavity.olean TriangularDilationLogConcavity.lean
LEAN_PATH="$PWD" leanchecker -v TriangularDilationLogConcavity
LEAN_PATH="$PWD" leanchecker --fresh TriangularDilationLogConcavity
LEAN_PATH="$PWD" lean -DwarningAsError=true CheckAxioms.lean   # reproduces axioms_audit.txt
python3 -I -B verify.py
sha256sum -c SHA256SUMS
```

Publication priority remains unconfirmed.
