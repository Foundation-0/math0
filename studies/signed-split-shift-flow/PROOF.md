# Periodicity and contraction in the signed split-shift flow

The signed split-shift flow preserves the total and never lowers the smallest entry. A common denominator then confines a rational orbit to a finite set. On seven sites, entries involving $\sqrt{17}$ allow a positive displacement to shrink indefinitely.

## Two ways to follow the flow

Number the $d \ge 2$ sites from zero, taking indices modulo $d$. Write $(Rx)_i=x_{i-1}$ for rotation to the right. Site $i$ sends $u_i$ left and $v_i$ right, where

$$
u_i=\min(x_i,x_{i+1}),\qquad v_i=\max(x_i-x_{i+1},0),\qquad
(Tx)_i=u_{i+1}+v_{i-1}.
$$

Since $u_i+v_i=x_i$, summing over the ring proves `Flow.mass`. The rule commutes with rotations, addition of a constant to every entry and scaling by a non-negative integer. A rotation after each step gives two useful formulas.

$$
(Fx)_i=(RTx)_i=x_i-v_i+v_{i-2},\qquad
(Ax)_i=(R^{-1}Tx)_i=v_i+u_{i+2}.
$$

On seven sites, $A^n=R^{-n}T^n$. A return after $p$ steps in either frame gives a return after $7p$ steps in the other, since seven copies of the rotation cancel. Thus both frames first enter a cycle at the same time (`Flow.periodic_frame`).

## Minimum sums over independent sets

An independent set contains no two adjacent sites. The first and last sites count as neighbours. Write $x(S)$ for the sum over $S$. For integer $x$, let $L_j(x)$ and $U_j(x)$ be the minimum and maximum of $x(S)$ over independent sets of size $j$. Lean assigns both values zero if there are no such sets.

For a fixed independent set $S$, put $D=\{i\in S\mid i+2\notin S\}$. An excess leaving $i$ in the formula for $F$ cancels within the sum if both $i$ and $i+2$ belong to $S$. Hence

$$
(Fx)(S)=x(S)-\sum_{i\in D}v_i+
\sum_{\substack{i\notin S\\ i+2\in S}}v_i.
$$

Move each $i\in D$ with $v_i>0$ to $i+1$. Both $i+1$ and $i+2$ were free, so these simultaneous moves preserve independence and cardinality. Each move saves $x_i-x_{i+1}=v_i$. The resulting set costs at most $(Fx)(S)$ because the last sum is non-negative.

Rotating the selected sites gives the same bound for $T$ (`Flow.T_pullback`). Starting with a minimiser for $Tx$ now gives $L_j(x)\le L_j(Tx)$ (`Flow.Lj_mono`). A strict increase would prevent a return, so equality holds throughout a cycle (`Flow.Lj_periodic`).

For $d=5$ and $j=2$, Lean checks the following changes in one step.

| Initial state | Change | Theorem in `Flow` |
| --- | --- | --- |
| $(0,0,3,2,1)$ | $L_2$ rises from 1 to 2 | `strict_L` |
| $(1,1,0,0,0)$ | $U_2$ rises from 1 to 2 | `U_increases` |
| $(2,1,1,0,0)$ | $U_2$ falls from 3 to 2 | `U_decreases` |

In [Lemma 5, equation (20) of arXiv:1401.3395](https://arxiv.org/pdf/1401.3395#page=7), Taichiro Takagi gives the same independent-set minima as conserved quantities for the tropical periodic Toda lattice on $2N$ sites. The argument above proves monotonicity for the split-shift rule on both odd and even rings.

## Why rational orbits enter a cycle

Let $m=\min_i x_i=L_1(x)$ and $M=\sum_i x_i$. Every later entry is at least $m$. The other $d-1$ entries therefore leave at most $M-(d-1)m$ for any one site. Only finitely many integer vectors fit these bounds. Once a state repeats, the deterministic rule repeats all subsequent steps (`Flow.integer_periodic`).

Each rational entry may have its own positive denominator. Their product gives one scale for the initial vector. The operations in $T$ commute with that scale at every step (`Flow.rational_orbit_scaled`). Lean compares fractions by cross multiplication, so `Flow.rational_periodic` proves repetition of values even when the stored fractions are unreduced.

## First periodic step on seven sites

Take $X(P,Q)=(a,P,b,Q,e,0,H)$ with $0<e\le a$, $b\ge a+2e$, $P\ge 2b$, $Q\ge b$ and $H\ge a+b$. Substitution into the formula for $A$ gives

$$
\begin{aligned}
AX &= (b,P-b+e,0,Q-e,a+e,a,H-a+b),\\
A^2X &= (0,P-b+a+2e,a,Q-2e,b+e,b,H-a),\\
A^3X &= X(P+\delta,Q-\delta),\qquad \delta=\min(3e,Q-b).
\end{aligned}
$$

Each group of three steps preserves the hypotheses. After $k$ groups the total transfer from $Q$ to $P$ is $c_k=\min(3ke,Q-b)$. Put $K=\lceil (Q-b)/(3e)\rceil$. At time $3K$ the value at site 3 has reached $b$, so three more steps in this frame restore the state.

Suppose a period $p>0$ began at $n<3K$. For $k=\lfloor n/3\rfloor$, site 1 at time $3k+2$ holds $P+c_k-b+a+2e$. Three periods later it holds strictly more, since $k<K$ gives $c_{k+p}>c_k$. This contradicts periodicity.

Thus the first periodic time is $3K$, including time zero when $Q=b$. The frame argument gives `Flow.siphon_transient_T`. Clearing denominators leaves the ratio $(Q-b)/(3e)$ unchanged, giving `Flow.rational_siphon_transient`.

## A contracting orbit on seven sites

Set $h=(\sqrt{17}-3)/2$. Then $0<h<1$ and $h^2=2-3h$. For $0<q\le 1/4$, write $X_r(q)=b_r+q w_r$. The last column gives the signs of the seven differences $x_i-x_{i+1}$ in order.

| $r$ | $b_r$ | $w_r$ | Signs |
| --- | --- | --- | --- |
| 0 | $(1,1,0,2,2,2,2)$ | $(1,h,-2,-1-h,0,0,2)$ | `++--0-+` |
| 1 | $(0,3,2,2,1,1,1)$ | $(-1-h,1,0,0,1,h,-1)$ | `-+0++++` |
| 2 | $(2,2,1,2,0,0,3)$ | $(0,2,h,-2,-2h,0,h)$ | `-+-+--+` |

These signs determine each minimum. Substituting in $A$ gives $AX_0(q)=X_1(q)$, $AX_1(q)=X_2(q)$ and $AX_2(q)=X_0(hq)$. Thus at time $3n+r$ the state in the rotating frame is $b_r+h^n q w_r$. At $q=0$ the three base states cycle through $b_0,b_1,b_2$.

Lean represents $a+b\sqrt{17}$ by the integer pair $(a,b)$. The sign follows from comparing $a^2$ with $17b^2$ and taking the sign of the larger term in absolute value. A descent rules out a non-zero tie (`Quadratic.norm_zero`).

For a scale $D$ and displacement $s$ in this ring with $0<4s\le D$, `Quadratic.start` represents $X_0(s/D)$ at scale $2D$. It starts with $z_0=2s$ and $z_1=(\sqrt{17}-3)s$. The recurrence $z_{n+2}=2z_n-3z_{n+1}$ keeps $2z_{n+1}=(\sqrt{17}-3)z_n$ without further division.

Every three steps, each coordinate's difference from its matching $b_r$ is multiplied by $h$ (`Quadratic.residual_contracts`). At least one difference is positive at every step. A period would force equality at two distinct multiples of three, where the first coordinate strictly decreases. Even a return up to rotation would give an ordinary return after seven repetitions (`Quadratic.no_shifted_return`).

For $D=4$ and $s=1$, `Quadratic.endpoint_nonlocking` uses the numerators of

$$
X_0(1/4)=(10,5+\sqrt{17},-4,17-\sqrt{17},16,16,20)/8.
$$

## Open rational rotation-band conjecture

Does every rational orbit reach a state $y$ for which some integer $k$ satisfies

$$
\lceil d/3\rceil\le k\le\lfloor d/2\rfloor,\qquad
T^k y=R^k y\quad\text{or}\quad T^k y=R^{-2k}y\,?
$$

Eventual periodicity gives a return time without this restriction. The verifier checks the proposed rotations on the cycles reached from every ternary input for $2\le d\le 8$. The general conjecture remains open.
