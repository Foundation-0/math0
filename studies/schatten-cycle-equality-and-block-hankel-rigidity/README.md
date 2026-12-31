# Equality in dyadic Schatten power locks and block Hankel kernels

For a rational square matrix $A$ and $q=2^{m+1}$, put $S_q(A)=\operatorname{tr}\big((A^\top A)^{q/2}\big)$. The power lock

$$
\operatorname{tr}(A^q)\le S_q(A)
$$

follows from the dyadic cycle lock in [#245](https://github.com/Foundation-0/math0/pull/245) with every factor equal to $A$. That study decides equality in the $q$-th power form by a recursive test on contracted cycles. For the signed diagonal case there is a closed form:

$$
\operatorname{tr}(A^q)=S_q(A)\iff A^\top A=AA^\top\ \text{and}\ A^{q/2}\ \text{is symmetric.}
$$

At $q=2$ the right side says that $A$ is symmetric. From $q=4$ on it admits non-symmetric matrices, and once equality holds it persists under doubling. Neither condition implies the other.

The proof uses no eigenvalues. It runs a second inequality alongside the first, for pairs of symmetric matrices, and closes the equality cases with a square-root uniqueness lemma for Gram matrices. The same lemma drives the second half of the study, which characterises the kernel of a block Hankel matrix of a realised matrix moment sequence.

## The ladder

Write $Y,W$ for symmetric matrices and call $Y$ a Gram matrix if $Y=X^\top X$ for a square $X$. For $p=2^m$ consider

$$
\mathrm P_m:\ \operatorname{tr}(A^{2p})\le\operatorname{tr}\big((A^\top A)^p\big),\qquad
\mathrm Q_m:\ 2\operatorname{tr}\big((YW)^p\big)\le\operatorname{tr}(Y^{2p})+\operatorname{tr}(W^{2p}).
$$

At $m=0$ both are sums of squares:

$$
2\big(\operatorname{tr}(A^\top A)-\operatorname{tr}(A^2)\big)=\|A-A^\top\|_F^2,\qquad
\operatorname{tr}(Y^2)-2\operatorname{tr}(YW)+\operatorname{tr}(W^2)=\|Y-W\|_F^2 .
$$

Each step uses the other inequality once. With $N=A^\top A$ and $M=AA^\top$, cyclic rotation gives $\operatorname{tr}\big(((A^2)^\top A^2)^p\big)=\operatorname{tr}\big((NM)^p\big)$ and $\operatorname{tr}(M^k)=\operatorname{tr}(N^k)$, so

$$
\operatorname{tr}(A^{4p})\ \overset{\mathrm P_m(A^2)}{\le}\ \operatorname{tr}\big((NM)^p\big)\ \overset{\mathrm Q_m(N,M)}{\le}\ \operatorname{tr}(N^{2p}).
$$

For symmetric $Y,W$ the matrix $(YW)^\top(YW)=WY^2W$ rotates to $Y^2W^2$, so

$$
2\operatorname{tr}\big((YW)^{2p}\big)\ \overset{\mathrm P_m(YW)}{\le}\ 2\operatorname{tr}\big((Y^2W^2)^p\big)\ \overset{\mathrm Q_m(Y^2,W^2)}{\le}\ \operatorname{tr}(Y^{4p})+\operatorname{tr}(W^{4p}).
$$

Equality at depth $m+1$ holds iff both steps are tight. Two facts then finish the induction.

**Gram roots.** If $U,V$ are Gram matrices with $U^2=V^2$, then $U=V$. Put $D=U-V$. Expanding $\operatorname{tr}(DUD)+\operatorname{tr}(DVD)$ in words of length three and using $U^2=V^2$ with cyclic rotation, all eight terms cancel. For $U=X^\top X$ and $V=Z^\top Z$ the two terms are $\|XD\|_F^2$ and $\|ZD\|_F^2$. So $XD=0$ and $ZD=0$, which gives $UD=VD=0$ and $D^2=0$. As $D$ is symmetric, $\|D\|_F^2=\operatorname{tr}(D^2)=0$. Iterating, Gram matrices with equal $2^m$-th powers are equal.

**Squares of normal matrices.** If $A$ is normal then so is $A^2$, since both $(A^2)^\top A^2$ and $A^2(A^2)^\top$ reduce to $(A^\top A)^2$.

In the first chain, tightness of $\mathrm Q_m(N,M)$ forces $N=M$ by induction and the root lemma, so $A$ is normal. Tightness of $\mathrm P_m(A^2)$ then reads $A^{2p}$ symmetric. In the second chain, tightness of $\mathrm Q_m(Y^2,W^2)$ for Gram $Y,W$ gives $Y^2=W^2$, hence $Y=W$.

## Results

All statements are over $\mathbb Q$ for every size $n$ and every depth $m$. In Lean, `pw A k` is $A^{k+1}$ and `dy m` $=2^m-1$, so `pw A (dy (m+1))` is $A^q$ for $q=2^{m+1}$.

| Statement | Lean |
|---|---|
| $\operatorname{tr}(A^q)\le S_q(A)$ | `power_lock` |
| equality iff $A$ normal and $A^{q/2}$ symmetric | `power_equality` |
| strict gap iff one of the two conditions fails | `power_gap` |
| equality at depth $m$ implies equality at depth $m+1$ | `equality_monotone` |
| $2\operatorname{tr}((YW)^{q/2})\le\operatorname{tr}(Y^q)+\operatorname{tr}(W^q)$ for symmetric $Y,W$ | `pair_lock` |
| for Gram $Y,W$, equality iff $Y=W$ | `pair_equality` |
| Gram $U,V$ with $U^2=V^2$ are equal; likewise for $2^m$-th powers | `gram_root`, `dyadic_root` |

### Sharpness

| Matrix | Behaviour | Lean |
|---|---|---|
| $J=\begin{pmatrix}0&1\\0&0\end{pmatrix}$ | $J^{q/2}=0$ is symmetric for $q\ge4$, yet $\operatorname{tr}(J^q)=0<1=S_q(J)$ at every depth | `J_power_sym`, `J_gap`, `J_not_normal` |
| $R=\begin{pmatrix}1&-1\\1&1\end{pmatrix}$ | normal; strict at $q=2,4$; equality for every $q\ge8$ | `R_normal`, `R_depth` |
| $Y=\operatorname{diag}(1,-1)$, $W=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ | symmetric, not Gram, $YW\ne WY$; pair equality exactly for $q\ge8$ | `signed_pair_depth`, `Ys_ne_Ws` |

$J$ shows that normality is needed at every $q\ge4$, and $R$ that symmetry of $A$ itself is too strong. The pair $Y,W$ shows that the Gram hypothesis in `pair_equality` is needed from $q=4$ on. At $q=2$ symmetry suffices.

Over $\mathbb C$ the conditions say that $A$ is normal and every eigenvalue satisfies $\lambda^q\ge0$. This spectral reading is a remark and is not formalised. The negacyclic shift of size $2^j$ (ones below the diagonal and $-1$ in the corner) is orthogonal with $C^{2^j}=-I$. Its first equality is at $q=2^{j+1}$. Across all sizes the equality sets therefore strictly increase at every depth, and the symmetry condition on $A^{q/2}$ is needed at every depth. The verifier checks this for sizes up to $32$. The Lean files prove the depth law for $R$, which has the same first equality depth as the size-four shift.

## Block Hankel kernels

Let $s_k$ be $r\times r$ blocks realised by a symmetric $Y\in\mathbb Q^{n\times n}$ and columns $B_1,\ldots,B_r\in\mathbb Q^n$, meaning $s_k(a,b)=\langle B_a,Y^kB_b\rangle$. For a coefficient array $v=(v_0,\ldots,v_d)$ with $v_j\in\mathbb Q^r$, let $H_d=(s_{i+j})_{i,j\le d}$ and define the Krylov vector

$$
\kappa(v)=\sum_{j\le d}Y^j\sum_b v_{j,b}B_b .
$$

Symmetry of $Y$ gives $s_{i+j}(a,b)=\langle Y^iB_a,Y^jB_b\rangle$, hence $(H_dv)_{i,a}=\langle Y^iB_a,\kappa(v)\rangle$ and $v^\top H_dv=\|\kappa(v)\|^2$.

| Statement | Lean |
|---|---|
| $v^\top H_dv=\|\kappa(v)\|^2\ge0$ | `quad_eq`, `hankel_psd` |
| $H_dv=0\iff\kappa(v)=0\iff v^\top H_dv=0$ | `kernel_law`, `quad_zero_iff` |
| if $H_dv=0$ then $H_{d+1}$ annihilates $(0,v_0,\ldots,v_d)$ | `recursively_generated` |
| if $Y=X^\top X$, then $(s_{k+1})$ is realised by $XX^\top$ and $XB$ | `stieltjes_shift`, `shifted_hankel_psd` |

The kernel is therefore the space of matrix polynomials that annihilate the Krylov data. Multiplying a kernel element by the variable gives a kernel element of the next Hankel matrix.

Each hypothesis is needed.

* The moments $1,0,0,0,1$ have $H_2=\operatorname{diag}(1,0,1)\succeq0$. The vector $x$ lies in $\ker H_1$, but $x^2$ does not lie in $\ker H_2$ because $s_4=1$. No symmetric rational matrix realises them (`flat_psd_nonneg`, `flat_obstruction`). Positivity of the Hankel matrix is not enough.
* The moments $1,-1,1,\ldots$ are realised by $Y=(-1)$, but $\langle b,X^\top Xb\rangle=\|Xb\|^2\ge0$ rules out every Gram realisation (`sign_realized`, `sign_not_gram`). This separates the symmetric case from the Gram case.
* The quarter turn $K=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ gives $\langle e_1,K^ke_1\rangle=1,0,-1,\ldots$, and the Hankel form at $v=x$ is $-1$ (`quarter_turn_indefinite`). Without symmetry positivity fails.

The results are necessary conditions for realisability together with an exact description of the kernel for realised sequences. Sufficiency of positivity plus recursive generation for truncated sequences is not claimed here.

## Files

* [Algebra.lean](Algebra.lean) defines finite sums over `Fin n`, rational matrices, transposes, traces, powers, the Frobenius inner product and vectors.
* [DyadicRigidity.lean](DyadicRigidity.lean) contains the ladder and the equality laws.
* [Witnesses.lean](Witnesses.lean) proves the two by two sharpness statements.
* [KrylovHankel.lean](KrylovHankel.lean) contains the block Hankel kernel law and its boundary cases.
* [CheckAxioms.lean](CheckAxioms.lean) prints the axioms of every theorem.
* [verify.py](verify.py) is the exact arithmetic companion.
* [manifest.json](manifest.json) records theorem counts, check counts and file hashes.

## Verification

The study uses Lean 4.36.0 and only `Init`. Run `./verify.sh` from this directory. It compiles the four proof modules and the axiom file with warnings as errors, checks that the 122 theorems are exactly those printed and that each depends on at most `propext`, `Classical.choice` and `Quot.sound`, replays every module through the kernel checker in verbose and fresh modes, and runs the verifier three times. There is no `sorry`, `axiom`, `partial` or `native_decide`. Set `LEAN_CHECKER` to the checker executable if it is not on the path.

`verify.py` uses integers and fractions only and raises `RuntimeError` on any mismatch. It checks the power lock and its equality law on all 625 two by two matrices with entries in $\{-2,\ldots,2\}$ up to $q=16$ and all 19,683 three by three matrices with entries in $\{-1,0,1\}$ up to $q=8$. It checks the pair lock and Gram equality on 14,625 Gram pairs and 532,170 symmetric pairs, and the negacyclic hierarchy for sizes $1$ to $32$. For the Hankel part it compares exact null spaces of $H_d$ and of the Krylov matrix on 4,860 realised sequences, checks recursive generation on every kernel vector, and checks the Stieltjes shift on 324 Gram realisations. The output reports 1,302,712 checks, among them 32 negative controls. These include strict normal gaps at $q=2$, strict gaps with symmetric $A^{q/2}$ at each $q\ge4$, symmetric non-Gram pairs attaining the pair lock, and the three boundary sequences above. The outputs under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` are byte-identical.
