# The last exceptions for Hilbert–Book matrices

At rank 36 the centred matrix needs 76 rows. At rank 41 the Hilbert–Book star needs 86 arms. The difference comes from the coefficient of the shift.

Write $N_e(r)$ for the least $n$ admitting a nonnegative integer matrix $A$ with $r$ columns, row norms at most $D>0$, and

$$
\|Ax-t\mathbf 1\|^2 > 2D^2\|x\|^2+e t^2
\qquad ((x,t)\ne0).
$$

Minimising over $t$ subtracts $(\mathbf 1^\top Ax)^2/(n-e)$ from $\|Ax\|^2$. Ordinary centring has $e=0$. The signed star residual in [the geometric study](https://github.com/Foundation-0/math0/pull/203) has $e=2$. Already at rank one, four ones and five zeros give $N_0(1)=9$, whereas $N_2(1)=11$.

| Rank $r$ | $N_0(r)$ | $N_2(r)$ |
|---|---|---|
| 1–7 | 9, 12, 14, 17, 18, 20, 22 | 11, 14, 16, 19, 20, 22, 24 |
| 8 | 23 | 25 |
| 9 | 25 | 27 |
| 10 | 26 | 28 |
| 11 | 28 | 29 |
| 12–14 | $2r+5$ | $2r+6$ |
| 15–16 | $2r+5$ | $2r+5$ |
| 17–19 | $2r+4$ | $2r+5$ |
| 20–36 | $2r+4$ | $2r+4$ |
| 37–41 | $2r+3$ | $2r+4$ |
| 42 onwards | $2r+3$ | $2r+3$ |

`centered_spectrum` proves the first column through rank 36. `book_spectrum` proves the second for every positive rank. Both results are integer certificates in Lean 4.36.0 with only `Init` as an external import. The short argument for the centred tail below explains how the finite result joins the threshold at 37. The passage to real vectors and the application to signed geometry are given below as mathematical arguments.

## How one extra direction gives the lower bound

The coordinate tests see the trace. The all-ones test sees how much of it is spent in the direction in which the row sums accumulate.

For a row with sum $S$ and squared norm $Q$, choose positive integers $u,v$ with $u^2\ge rv^2$. Then

$$
uQ+vS^2\le (u+v)DS .
$$

When $S\le D$, use $Q\le S^2$. When $S\ge D$, use $Q\le D^2$ and $(S-D)(uD-vS)\ge0$, since $S^2\le rQ$.

Take $a\ge u$, $K=2(a+vr)$ and $J=u+v$. Weight the $r$ tests $(K e_j,JD)$ by $a$ and the single test $(K\mathbf1,rJD)$ by $v$. The chord above cancels the linear term in $S$ because $K(u+v)=2J(a+vr)$. Each row contributes at most $D^2 B$, where

$$
B=K^2(a-u)+r(a+vr)J^2.
$$

Strictness therefore forces

$$
n B > 2r(a+v)K^2+e\,r(a+vr)J^2.
$$

`exclude` in [BookLower.lean](BookLower.lean) proves this obstruction in the equivalent form of an excluded row budget. At $b=N_e(r)-1$ we take $v=10^4$, $u=\lceil v\sqrt r\rceil$ and

$$
a=\max\left(u,\left\lfloor\frac{1}{2}
  \left(\frac{2rv+bu}{b-2r}-rv\right)\right\rfloor\right).
$$

[BookSpectrum.lean](BookSpectrum.lean) checks all 77 finite certificates by kernel reduction. Equality in a lower test excludes the budget. This matters at $r=36$, $e=0$, $b=75$.

## Two varying rows suffice

Let $m=\min(n-2r,\lceil2\sqrt r\rceil)$ and index the columns from zero. Set

$$
w=\lfloor1000\sqrt r\rfloor+2,\quad D=10^{13}wr^6,\quad
C=10^{16}r^6,\quad d=10^{10}r^4,\quad L=10^6.
$$

Stack the following blocks in order.

* $D I_r$.
* $M_{ij}=(D+1)\delta_{ij}+2(i-j)^2-2$.
* The two rows $C+dj$ and $C-dj$.
* $m-2$ copies of the constant row $C$ and $n-2r-m$ zero rows.

The second block retains the squared distances of the [three-moment construction](https://github.com/Foundation-0/math0/pull/212). Its diagonal is $D-1$, and each off-diagonal entry is nonnegative. [BookRows.lean](BookRows.lean) proves the row bounds for the resulting matrix.

Write $S=\sum x_j$, $T=\sum jx_j$, $U=\sum j^2 x_j$ and $Q=\|x\|^2$. The displacement $b=Mx-Dx$ has entries

$$
b_i=x_i+(2i^2-2)S-4iT+2U .
$$

The term $2D\sum x_i b_i$ contains $8DSU$. Completing the square $\sum_i (x_i+4i^2S)^2$ absorbs this term at a cost of at most $DQ+16Dr^5 S^2$. The gain $2DQ$ from the diagonal covers the first cost, and the dense rows cover the second. Only the first moment $T$ needs a varying pair of rows, whose squares contribute $2d^2T^2$.

In detail, $b_i^2\le4r^5 Q$ and $(Lb_i-t)^2\ge0$. With $P=mC^2-D(16r^5+4)$ and $d^2\ge4D$, [BookEnergy.lean](BookEnergy.lean) obtains

$$
L\|Ax-t\mathbf1\|^2\ge
(2LD^2+LD-4L^2r^6)Q + LP S^2
 -2L(2D+mC)St+(Ln-r)t^2 .
$$

[BookUpper.lean](BookUpper.lean) verifies the remaining binary form using

$$
LD-4L^2r^6\ge1,\qquad LP>0,\qquad
L^2(2D+mC)^2\le LP\big(L(n-e)-r-1\big).
$$

This leaves a uniform margin of $(Q+t^2)/L$. For $e=2$ and $r\ge42$, [BookThreshold.lean](BookThreshold.lean) verifies these inequalities symbolically with $m=3$. Its key estimate uses $(w-2-6480)^2\ge0$ to bound the linear term in $(2w+3000)^2$.

## Why the two thresholds differ

For fixed $r$, the sufficient determinant condition approaches $m(n-e)>(2\sqrt r+m)^2$ as $D/C$ tends down to $\sqrt r$ and the relative losses tend to zero. For $m=3$ and $n=2r+3$ this reads

$$
2r-12\sqrt r>3e.
$$

The first integer ranks satisfying it are 37 and 42. For the centred tail, one can apply the general `build` inequality directly. Let $L$ grow through the positive integers, set $C=L^4$, $d=L^3$, and take $D=\lceil\sqrt r(C+rd)\rceil$. The row constraints hold for large $L$, $d^2/D$ and $D/L$ tend to infinity, and $P/C^2\to3$. Dividing the determinant test by $L^2C^2$ gives precisely the strict limiting comparison above. The matching centred lower bound follows by summing the tests $(r e_j,D)$ and using $A_{ij}^2\le DA_{ij}$ and $\sum A_{ij}^2\le nD^2$. They give $n(r-1)>2r^2$ for $r\ge2$. This tail argument is separate from the finite centred Lean theorem.

## Scope of the certificates

`Sharp` requires a witness with a uniform margin and excludes smaller competitors satisfying even the strict integer tests. [BookSchur.lean](BookSchur.lean) evaluates the margin at $((n-e)x,\mathbf1^\top Ax)$ and proves a positive lower bound for the integer form with matrix

$$
H=(n-e)(A^\top A-2D^2I)-(A^\top\mathbf1)(A^\top\mathbf1)^\top .
$$

Homogeneity extends the margin to rational vectors by clearing denominators. Continuity extends the weak inequality with that same positive margin to real vectors. The lower tests work over the reals as written. Equivalently, a real radius can be increased slightly to a rational one by openness of strict positive definiteness, then scaled with the matrix to clear denominators.

For the geometric problem take $F=-A/D$. At $e=2$ the Schur inequality gives `Barrier.residual` strictly negative for every nonzero $x$, so `feasibleDim_of_rows` from [the signed study](https://github.com/Foundation-0/math0/pull/203) gives the upper bound. The same study proves `feasible_lower_bounds` for arbitrary signed correlations,

$$
n>2+8\sqrt r,\qquad
n>2r+\frac{2r}{r-2\sqrt r-1}\quad(r\ge12)
$$

with the first inequality valid at every positive rank. Replacing $10^4\sqrt r$ by its floor in the denominator weakens the second test. `signed_minimum` proves that these integer consequences alone force $n\ge N_2(r)$. The geometric conclusion uses those two external theorems. No geometric library is imported here.

## Reproduction

Run from this directory with the pinned toolchain.

```sh
python3 -I -B check.py
python3 -I -B verify.py --emit > matrices.jsonl
```

The first command builds in a temporary directory with warnings as errors, checks the public theorem dependencies, replays all modules and replays the final module with its imports from an empty environment. It compares twelve runs of the independent oracle across four interpreter modes.

The second command emits one JSON object per witness including the entire matrix and the leading principal minors of $H$. The oracle constructs the entries directly, uses fraction-free elimination and checks the lower bound with a separate rational optimisation. It covers all 77 finite cases and geometric ranks 42, 43 and 49. Each case includes row deletion, norm, sign and dimension controls. Three small determinant examples check positive, singular and indefinite outcomes.
