# Four sign obstructions at order 23

Each matrix below is positive definite with determinant $(703125000·2^{22})^2$. **None can equal $X^T X$ for a sign matrix.** This claim is invariant under signed permutations. Its proof uses no classification of the opposite Gram $XX^T$.

Start with $G=20I+4\operatorname{diag}(J_{w_i})-J$ where $w_i$ are the cell sizes. In case 3 change two pairs from $-1$ to $3$ so that the final three singleton coordinates form a path with center first. In the table $a,b,c$ are the last three individual signs of a row in cases 0, 2 and 3. In case 1 let $S$ denote the sum of the last four signs.

| Case | Cell sizes | $d$ | Row score | Allowed sum over 23 rows | Required sum |
|---:|---|---:|---|---:|---:|
| 0 | 5,5,5,5,1,1,1 | 270 | $bc$ | 23 | $-1$ |
| 1 | 5,5,5,4,1,1,1,1 | 750 | $S^2$ | 92 to 368 | 80 |
| 2 | 5,5,5,3,2,1,1,1 | 6750 | $bc$ | 23 | $-1$ |
| 3 | 5,5,5,5,1,1,1 with path | 540 | $(a-b)(a-c)$ | 0 | 16 |

## One-row condition

Write $Z$ for the cell incidence matrix, $W=Z^TZ=\operatorname{diag}(w_i)$ and $G=20I+ZBZ^T$. Thus $B=4I-J$ with the two symmetric path edits in case 3. Let
$$
 C=-d(20I+BW)^{-1}B.
$$
Multiplication gives $d(20G^{-1}-I)=ZCZ^T$. For square nonsingular $X$ with the prescribed Gram, $XG^{-1}X^T=I$. Each row $v$ must therefore have cell sums $s=Z^Tv^T$ satisfying
$$
 s^TCs=-3d,\qquad s_i\in\{-w_i,-w_i+2,\ldots,w_i\}.
$$
For any score $(vu)(vt)$ with fixed vectors $u,t$, summing over the rows gives $u^TGt$. This is how the prescribed Gram forces the last column of the table.

## Short arithmetic contradictions

In the first three cases one can compute $C$ directly by taking $b_i=20+4w_i$, $h=1-\sum_i w_i/b_i$ and
$$
 C_{ij}=\frac{20d}{h b_i b_j}-\frac{4d}{b_i}[i=j].
$$
The displayed choices of $d$ make every entry integral.

* Cases 0 and 2 give $s^TCs\equiv(a+b+c)^2\pmod3$. The right side must vanish. Three signs summing to a multiple of three are identical.
* In case 1 let $z$ be the sum on the size-four cell. The congruence is $z^2-2zS+4\equiv0\pmod3$. A square cannot be $-1$ modulo three, so $S\ne0$. Evenness gives $S^2\ge4$. The required total is $4·23-12=80$.
* In case 3 the leading four-by-four part of $C$ is $17J-54I$. Each of its four rows has remaining entries $(20,25,25)$. The last three diagonal entries are $-40$, with center-to-leaf entries $-50$ and leaf-to-leaf entry $50$. These entries can be checked by multiplying by $20I+BW$.

For case 3 suppose the center differs from both leaves. Negate the row if necessary to obtain $(a,b,c)=(1,-1,-1)$. Put $T=\sum_{i=1}^4 s_i$ and $Q=\sum_{i=1}^4 s_i^2$. The row condition becomes
$$
54Q=17T^2-60T+1800.
$$
Reduction modulo three gives $T=3t$, so $6Q=17t^2-20t+200$. Reduction modulo three again forces $t\equiv-1\pmod3$. Since $T$ is even with $|T|\le20$, only $T=-12$ and $T=6$ remain. They require $Q=92$ and $Q=38$ respectively. Four squares from $\{1,9,25\}$ sum to at most 84 unless all four are 25, and always sum to 4 modulo 8. Both alternatives fail. Hence $(a-b)(a-c)=0$ in every row, whereas the Gram requires $23-3-3-1=16$.

## Finite check

Run `python -I -B obstruction.py`. It computes the full rational inverse, checks the squared determinant and block compression, and enumerates all possible signed cell sums after a row switch to even negative weight. Such a switch preserves $G$ and each score because all scores are quadratic. The numbers of surviving profiles are 37, 46, 13 and 85 respectively. Each output line gives order, case, denominator, profile count, lower and upper totals, and the required total. The displayed totals use independent extrema over rows, which already suffice for separation.
