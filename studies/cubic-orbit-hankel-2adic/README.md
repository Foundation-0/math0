# Exact 2-adic law for lacunary cubic-orbit Hankel minors

Let $a,b,c,d,u\in\mathbb Z$ with $bcdu\ne0$, and define

$$
r_0=0,\qquad r_{n+1}=ar_n^3+br_n^2+cr_n+d,\qquad x_n=u+r_n.
$$

Write $m=v_2(d)$, $s=v_2(c)$, $t=v_2(b)$ and $w=v_2(u)$. If $0<s<m+t$, $t<m$ and $w<m$, then for all $0\le i<j<k$ the minor

$$
D_{ijk}=\det\begin{pmatrix}
x_i & x_{i+1} & x_{i+2}\\
x_j & x_{j+1} & x_{j+2}\\
x_k & x_{k+1} & x_{k+2}
\end{pmatrix}
$$

has exact valuation

$$
\boxed{v_2(D_{ijk})=3m+(2i+j)s+t+w.}
$$

Consequently every such minor is nonzero, with a valuation independent of both the final row index $k$ and the cubic coefficient $a$. For consecutive rows this becomes $v_2(D_{n,n+1,n+2})=3m+(3n+1)s+t+w$.

## Proof

All orbit points are divisible by $2^m$. The divided difference of the cubic at two orbit points has exact valuation $s$, while the second divided difference has valuation $t$. It follows inductively that $v_2(r_j-r_i)=m+is$ for every $i<j$. The determinant factors into $(r_j-r_i)(r_k-r_i)(r_k-r_j)$ and a residual whose leading term has valuation $w+t$. The remaining term is divisible by $2^{w+t+1}$ because $s>0$, giving the valuation of the residual and therefore the formula for arbitrary row spacings.

Each strict inequality is individually necessary for the universal law. The following examples satisfy the other three inequalities, with the predicted valuation computed from the displayed formula.

| Equality at the boundary | $(a,b,c,d,u)$ | $(i,j,k)$ | Predicted | Actual |
| --- | --- | --- | ---: | ---: |
| $t=m$ | $(1,2,2,2,1)$ | $(1,2,3)$ | 8 | 10 |
| $s=m+t$ | $(1,1,2,2,1)$ | $(0,1,2)$ | 4 | 6 |
| $s=0$ | $(1,1,1,2,1)$ | $(0,1,2)$ | 3 | 10 |
| $w=m$ | $(1,1,2,4,4)$ | $(0,1,2)$ | 9 | 11 |

## Formalisation and exact checks

- [CubicOrbitHankel2Adic.lean](CubicOrbitHankel2Adic.lean) represents exact valuation $n$ by divisibility by $2^n$ and failure of divisibility by $2^{n+1}$. `Cubic.law` proves the minor valuation and `Cubic.V.ne` gives nonvanishing. `Cubic.boundaries` verifies the four displayed failures of the formula. The module contains 15 named theorems and imports only `Init` in Lean 4.36.0.
- [verify.py](verify.py) computes cubic orbits using signed integers and forms the determinant by the six-term Leibniz expansion, independently of the factorisation. It checks 15,300 cases across the specified valuation inequalities with all triples of row indices in $\{0,\ldots,5\}$, and four boundary controls.

The axiom audit of all 15 theorems uses only subsets of `[propext, Classical.choice, Quot.sound]`. Compilation with warnings as errors and ordinary and fresh kernel replay pass. The three verifier runs produce byte-identical output.

The directory pins `lean-toolchain` to `leanprover/lean4:v4.36.0`; `axioms_audit.txt` is the output of `lean -DwarningAsError=true CheckAxioms.lean` under that toolchain, and `SHA256SUMS` covers the committed files.

Run from this directory (elan selects 4.36.0 from `lean-toolchain`).

```sh
lean -DwarningAsError=true -o CubicOrbitHankel2Adic.olean CubicOrbitHankel2Adic.lean
LEAN_PATH="$PWD" leanchecker -v CubicOrbitHankel2Adic
LEAN_PATH="$PWD" leanchecker --fresh CubicOrbitHankel2Adic
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify.py
LEAN_PATH="$PWD" lean -DwarningAsError=true CheckAxioms.lean   # reproduces axioms_audit.txt
sha256sum -c SHA256SUMS
```

Publication priority remains unverified.
