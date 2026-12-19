# Forced tail dynamics, finite unit-rise runs and bounded rises

This note fixes the integer coordinates used throughout the folder, proves that the late tail of a rational orbit is a deterministic function of one integer pair, and gives the two elementary obstructions to an orbit whose numerator keeps rising by small amounts. The reduction is that of Tao ([forum post 438](https://www.erdosproblems.com/forum/thread/243#post-438)) and Koizumi ([arXiv:2504.05933](https://arxiv.org/abs/2504.05933)); Theorem A is W. Cook's ([forum post 8971](https://www.erdosproblems.com/forum/thread/243#post-8971)), re-proved here in self-contained form. Lemma 3 is a special case of the mechanism behind Theorem A, stated separately because it needs no growth hypothesis and is checked in Lean.

## 1. Integer tail states

Let $(a_n)$ satisfy the hypotheses of #243 with $\sum_{n\ge1}1/a_n=P/Q$, $P,Q\ge1$. Put $r_n=\sum_{k\ge n}1/a_k$ and
$$
D_1=Q,\qquad D_{n+1}=a_nD_n,\qquad C_n=D_nr_n .
$$
Then $C_1=P$ and $C_{n+1}=a_nC_n-D_n$, so every $C_n$ is a positive integer. Put $E_n=C_n-C_{n+1}$ and $G_n=\gcd(C_n,D_n)$. Since $G_n$ divides both $C_{n+1}$ and $D_{n+1}$, we have $G_n\mid G_{n+1}$. In lowest terms $r_n=p_n/q_n$ with $p_n=C_n/G_n$ and $q_n=D_n/G_n$. The other notes write $d_n=C_{n+1}-C_n=-E_n$ for the signed jump.

**Lemma 1.** $E_n/C_n\to0$.

*Proof.* We have $a_n\ge n$ and $a_{n+1}=(1+o(1))a_n^2$, so $a_{n+1}\ge a_n^2/2\ge2a_n$ for $n\ge n_0$, hence $r_m\le2/a_m$ for $m\ge n_0$. Write
$$
a_nr_n=1+\frac{a_n}{a_{n+1}}+a_nr_{n+2}=1+\frac{\eta_n}{a_n},\qquad
\eta_n=\frac{a_n^2}{a_{n+1}}+a_n^2r_{n+2}.
$$
Here $a_n^2r_{n+2}\le2a_n^2/a_{n+2}\le16/a_n^2$, so $\eta_n\to1$, and
$$
\frac{E_n}{C_n}=1-a_n+\frac1{r_n}=1-\eta_n+\frac{\eta_n^2}{a_n+\eta_n}\to0.\qquad\blacksquare
$$

The same computation gives $C_{n+1}/C_n=a_n^2/a_{n+1}+O(1/a_n)$, which [ORDERS.md](ORDERS.md) uses.

**Lemma 2 (the step is forced).** $E_n=D_n-(a_n-1)C_n\equiv D_n\pmod{C_n}$. Choose $n_1$ with $|E_n|<C_n/2$ for $n\ge n_1$. For such $n$, $E_n$ is the centred residue of $D_n$ modulo $C_n$, and
$$
a_n=1+\frac{D_n-E_n}{C_n},\qquad (C_{n+1},D_{n+1})=(C_n-E_n,\ a_nD_n).
$$
So from $n_1$ on the whole sequence is determined by the single pair $(C_{n_1},D_{n_1})$. In reduced form, $\Delta_n:=p_na_n-q_n=C_{n+1}/G_n=p_n-e_n$, where $e_n=E_n/G_n$ is the centred residue of $q_n$ modulo $p_n$. In particular $\Delta_n=p_n+1$ holds exactly when $q_n\equiv-1\pmod{p_n}$: it is a property of the current state, not a free choice. A proposed counterexample that "chooses $\Delta_n=p_n+1$ for every $n$", so that $p_n\to\infty$ and $a_{n+1}/a_n^2\approx p_n/(p_n+1)\to1$, has to be realised by an actual state, and Lemma 3 shows that no state realises it for long.

This proposal is not excluded by Duverney's criterion. With $p_n\approx n$ one gets $\sum(a_{n+1}/a_n^2-1)\approx-\sum1/n=-\infty$, so the series in [Du01, Cor. 3.2] diverges and the obstruction has to be arithmetic.

**Lemma 4 (absorption).** Let $m\ge n_1$. If $E_m=0$ then $E_n=0$ and $a_{n+1}=a_n^2-a_n+1$ for all $n\ge m$. Conversely, the Sylvester recurrence from some index on forces $E_n=0$ from that index on. So #243 is equivalent to $E_n=0$ eventually.

*Proof.* If $E_m=0$ then $C_{m+1}=C_m=:C$ and $D_m=(a_m-1)C$. Thus $D_{m+1}=a_m(a_m-1)C\equiv0\pmod{C_{m+1}}$, so $E_{m+1}\equiv0\pmod C$, and $|E_{m+1}|<C/2$ gives $E_{m+1}=0$ (Lean: `zero_error_absorbing`). By induction $C_n=C$ and $D_n=(a_n-1)C$ for $n\ge m$, and $D_{n+1}=a_nD_n$ gives $a_{n+1}-1=a_n(a_n-1)$ (Lean: `sylvester_of_zero_error`). Conversely, Sylvester from $m$ on telescopes through $\frac1{a-1}-\frac1a=\frac1{a^2-a}$ to $r_m=1/(a_m-1)$, so $D_m=(a_m-1)C_m$ and $E_m=0$. $\blacksquare$

## 2. Unit-rise runs are short

**Lemma 3 (Lean: `plus_one_run_lt`, `no_infinite_plus_one_run`).** Let $(p_n,q_n)$ be coprime positive integers and $a_N\ge2$. Suppose that for $N\le n<N+L$
$$
p_{n+1}=p_n+1,\qquad q_{n+1}=q_na_n,
$$
that is, $\Delta_n=p_n+1$ with no cancellation. Then $L<\ell$ for every prime $\ell\mid a_N$. More generally $L-(j-N)<P^-(a_j)$ for each $N\le j<N+L$, where $P^-$ is the least prime factor. In particular the pattern cannot hold for all $n\ge N$.

*Proof.* For $N<n\le N+L$ we have $a_N\mid q_n$, so $\ell\nmid p_n$ by coprimality. But $p_{N+1},\dots,p_{N+L}$ are $L$ consecutive integers, so $L\ge\ell$ would put a multiple of $\ell$ among them. $\blacksquare$

The bound is not vacuous: long runs do occur, and always end as predicted. The table lists maximal runs found in the survey below; the first column is the starting fraction $c/d=r_0$.

| Start | Run of "+1, no cancellation" steps | Prime factor of $a_N$ |
|---|---|---|
| $3/179$ | 14 from $N=0$, $p$: $3\to17$ | $a_0=61$ is prime, $14<61$ |
| $149/278$ | 12 from $N=2$ | 29 |
| $96/181$ | 9 from $N=3$ | 13 |
| $32/377$ | 9 from $N=1$ | 127 |
| $3/2879$ | 19 from $N=0$, $p$: $3\to22$ | 31 divides $a_0$; 23 divides $a_8$ and $19-8<23$ |

The run from $3/179$ breaks with $e=8$ at $p=17$, an error ratio near $1/2$ rather than near $0$, and the orbit reaches numerator 1 at step 17. The run from $3/2879$ ends at step 19 when the numerator $22+1=23$ meets the factor 23 already in the denominator, so the cancellation is $g=23$ and the reduced numerator collapses to 1.

## 3. Bounded rises force Sylvester (Cook's theorem)

**Theorem A (W. Cook, forum post 8971).** Let $(a_n)$ satisfy the hypotheses of #243 and suppose that some $B\ge0$ has $C_{n+1}-C_n\le B$, i.e. $E_n\ge-B$, for all large $n$. Then $a_{n+1}=a_n^2-a_n+1$ for all large $n$.

Only upward increments are bounded; downward jumps are unrestricted. Cook's forum post states this theorem, sketches the proof below and links a Lean proof of the integer-state form. The version here is a self-contained re-proof.

*Proof.* By Lemma 4, assume for contradiction that $E_n\ne0$ for all $n\ge n_1$.

1. *$C_n\to\infty$.* Since $|E_n|\ge1$ and $|E_n|/C_n\to0$.
2. *$G_n$ stabilises.* By step 1, rises $C_{n+1}>C_n$ occur infinitely often, so $B\ge1$. At a rise $G_n\mid C_n$ and $G_n\mid G_{n+1}\mid C_{n+1}$, so $G_n\mid C_{n+1}-C_n\in[1,B]$. A divisibility chain that is at most $B$ infinitely often is eventually constant: $G_n=G$ for $n\ge M$, where $M\ge\max(n_1,2)$ is also beyond the point from which rises are at most $B$. Put $u_n=C_n/G$, so $\gcd(u_n,D_n/G)=1$.
3. *Sieve.* If $M\le j<n$ and a prime $\ell$ divides $a_j$, then $v_\ell(D_n)\ge v_\ell(D_M)+v_\ell(a_j)\ge v_\ell(G)+1$, so $\ell\mid D_n/G$ and $\ell\nmid u_n$.
4. *Pairwise coprimality.* If $\ell\mid a_j$ and $\ell\mid a_k$ with $M\le j<k$, then in $a_kC_k=D_k+C_{k+1}$ both $a_kC_k$ and $D_k$ have $\ell$-adic valuation at least $v_\ell(G)+1$, hence so does $C_{k+1}$, i.e. $\ell\mid u_{k+1}$, contradicting step 3. Since $a_j\ge j\ge2$, the least prime factors $P^-(a_j)$, $j\ge M$, are pairwise distinct.
5. *A forbidden block.* Let $\ell_i=P^-(a_{M+i-1})$ for $1\le i\le B$ and $J=M+B$. By the Chinese remainder theorem choose $X>\max_{M\le n\le J}u_n$ with $X\equiv-i\pmod{\ell_i}$ for every $i$. By step 3, $u_n\notin[X+1,X+B]$ for $n\ge J$. Let $n^*$ be the least $n\ge J$ with $u_n>X+B$; it exists by step 1. Then $n^*>J$ and $u_{n^*-1}\le X$, so $u_{n^*}-u_{n^*-1}\ge B+1$, while $u_{n+1}-u_n=(C_{n+1}-C_n)/G\le B$. $\blacksquare$

**Corollary B.** The "$\Delta_n=p_n+1$ with no cancellation for all $n\ge N$" pattern fails Theorem A with $B=1$ after re-basing at $N$, and already fails Lemma 3. More generally any counterexample to #243 has $\liminf_n E_n=-\infty$: its upward jumps $C_{n+1}-C_n$ are unbounded, while still $o(C_n)$ by Lemma 1.

Theorem A is stated for the unreduced numerators $C_n$. The analogous statement with the reduced numerators $p_n$ in place of $C_n$ is not proved here; [BACKWARD.md](BACKWARD.md) treats bounded increases of $p_n$ up to 80 conditionally.

## 4. Small starts

The forced step of Lemma 2 can be run from any reduced $c/d$: take $e$ the centred residue of $d$ modulo $c$, $a=(d-e)/c+1$, and replace $c/d$ by $(c-e)/(da)$ in lowest terms; the orbit terminates when the numerator reaches 1. This is Koizumi's pseudo-greedy expansion. The C/GMP program [survey/orbit_survey.c](survey/orbit_survey.c) runs it from every reduced $c/d$ with $1\le c<d\le D_{\max}$, with a cap of 60 steps and $2^{22}$ denominator bits, and checks Lemma 3 on every maximal unit-rise run; [survey/orbit_survey.py](survey/orbit_survey.py) is an independent Python implementation with identical counts at $D_{\max}=300$.

| $D_{\max}$ | Orbits | Terminated within the caps | Longest transient | Longest unit-rise run | Lemma 3 violations |
|---|---|---|---|---|---|
| 300 | 27,397 | all | 17 ($3/179$) | 14 ($3/179$) | 0 |
| 1000 | 304,191 | all | 19 ($185/358$) | 14 | 0 |
| 3000 | 2,736,187 | all but $3/2879$ | 20 ($1277/1432$) | 19 ($3/2879$) | 0 |

The orbit counts equal $\sum_{2\le d\le D_{\max}}\varphi(d)$. The one orbit stopped by the bit cap, $3/2879$, was followed to the end by [survey/single_orbit.c](survey/single_orbit.c) ([transcript](survey/orbit_3_2879.txt)): it terminates at step 20, after the 19-step run in the table above, with a final multiplier of about $5\times10^6$ bits. So all 2,736,187 starts with $d\le3000$ terminate. This range is far below Koizumi's check of all $p,q\le10^5$, and termination of finitely many orbits carries no weight for #243.

## 5. What a resolution needs

A proof has to exclude orbits whose error ratio $e_n/p_n$ tends to zero while the jumps $-E_n$ are unbounded, the behaviour Tao describes as $c_n/b_n$ being "inexplicably close to an integer for all sufficiently large $n$". [RISES.md](RISES.md) allows unbounded rises of polylogarithmic size with bounded acceleration. A disproof needs one explicit pair $(C,D)$ with a proof that its forced orbit has $E_n/C_n\to0$ and never terminates; finite runs, however long, do not supply one.
