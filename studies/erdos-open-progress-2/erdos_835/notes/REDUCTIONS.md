# Reductions and the standard bounds

Throughout, the ground set has $2k$ points, a *block* is a $k$-subset, a *star* is a $(k-1)$-subset and a *top* is a $(k+1)$-subset. Write $N=\binom{2k}{k}$ and $p=k+1$. These reductions are known or follow quickly from known arguments; they are collected here because every other note uses them.

## Proper colouring of $J(2k,k)$

Two distinct blocks lie in a common top exactly when they meet in $k-1$ points, that is, when they are adjacent in the Johnson graph $J(2k,k)$. A top contains exactly $k+1$ blocks, so it displays all $k+1$ colours precisely when its blocks have distinct colours. The question therefore asks whether $\chi(J(2k,k))=k+1$ for some $k>2$. Disjoint blocks are allowed to share a colour, and in the surviving cases complements are in fact forced to share it (below).

The $k+1$ blocks through a fixed star also form a clique. Hence each colour class meets every star exactly once and is a Steiner system $S(k-1,k,2k)$, and a colouring is the same thing as a partition of all blocks into $p$ disjoint such systems. Each system has $N/p=C_k$ blocks, the Catalan number. At $k=16$ this is $35{,}357{,}670$ of $601{,}080{,}390$ blocks.

## Integrality and the composite exclusion

The colour classes are constant-weight codes of length $2k$, weight $k$ and minimum distance $4$. Each codeword contains $k$ stars and a star lies in at most one codeword, so
$$A(2k,4,k)\le \frac1k\binom{2k}{k-1}=\frac{N}{p}.$$
Equality for one code is equivalent to a Steiner system $S(k-1,k,2k)$. In a single system the number of blocks through a fixed $(k-r)$-set is
$$\lambda_r=\frac1r\binom{k+r}{r-1}=\frac1p\binom{p-1+r}{r}\qquad(1\le r\le k),$$
by counting stars between that set and its blocks. If $p$ is composite, take a prime $r\mid p$: the $r$-adic valuation of $\binom{p-1+r}{r}=p(p+1)\cdots(p+r-1)/r!$ is one less than that of $p$, so $\lambda_r$ is not an integer and even a single system is impossible. For $p$ prime the whole sequence is integral because $r<p$. This is the condition of [Ma and Tang](https://github.com/QuanyuTang/erdos-problem-835/blob/7f131832bab5abfc903014ddb61efff21d56ae01/On_Problem_835.pdf) ([forum post 2641](https://www.erdosproblems.com/forum/thread/835#post-2641)). It also explains why the recursive Johnson bound stops at prime $p$: the successive unrounded multipliers $(k+r)/r$ starting from $\lambda_1=1$ give exactly $\lambda_r$, so floors lose nothing when $p$ is prime, while a strict loss at an intermediate step would persist.

Equality for one code does occur for $k>2$. At $k=4$ the zero-sum four-subsets of $\mathbb F_2^3$ form an $S(3,4,8)$, so $A(8,4,4)=14$; at $k=6$ the small Witt design gives $A(12,4,6)=132$. [Brouwer's table](https://aeb.win.tue.nl/graphs/Johnson.html) nevertheless gives $\chi(J(8,4))=6$ and $\chi(J(12,6))\ge8$. A single maximum code is therefore far from the required partition. [`check_syndromes.py`](../checks/check_syndromes.py) constructs both systems and checks every star.

Since $k$ odd makes $p$ even, only even $k$ survive.

## Complement closure

For a colour $i$ let $d_i(U)$ be the number of blocks of colour $i$ containing $U$. For $|U|=s<k$, double counting stars gives $(k-s)d_i(U)=\binom{2k-s}{k-1-s}$, independent of $i$. By inclusion-exclusion, the indicator that $B^c$ has colour $i$ is $\sum_{U\subseteq B}(-1)^{|U|}d_i(U)$. The proper-subset terms do not depend on $i$ and, $k$ being even, the last term is the indicator for $B$ itself with positive sign. Summing over colours shows the constant difference is zero, so **every block has the colour of its complement**. This is the result of [posts 4769](https://www.erdosproblems.com/forum/thread/835#post-4769) and [6746](https://www.erdosproblems.com/forum/thread/835#post-6746).

## The first open case

Fixing $k-5$ points and deleting them from the blocks of one class that contain them leaves an $S(4,5,k+5)$. For $k=10,12$ these would be $S(4,5,15)$ and $S(4,5,17)$, which [do not exist](https://pottonen.kapsi.fi/nonexistence.pdf#page=6) ([post 6580](https://www.erdosproblems.com/forum/thread/835#post-6580)). The problem page records $3\le k\le8$ as excluded. Together with the composite exclusion every $3\le k\le15$ is disposed of, and the remaining parameters are $k=p-1$ with $p\ge17$ prime. At $k=16$ one class would already induce an $S(4,5,21)$ at each fixed 11-set, and the 17 classes would partition all five-subsets of those 21 points into 17 such systems. This derivation is a necessary condition, not a lifting theorem.

## Why the theta and Delsarte bounds stop at equality

Let $D$ be the inclusion matrix from blocks to stars and $A$ the Johnson adjacency matrix. Then $D^{T}D=kI+A$, whose kernel is nonzero, so the least eigenvalue of $A$ is $-k$ and the degree is $k^2$. The centred indicator of an equality code lies in $\ker D$.

For even $k$ there is a feasible matrix for the Lovász theta bound matching $N/p$, even with entrywise nonnegativity. Let $R$ be the orthogonal projector onto $\ker D$ divided by its common diagonal entry. It annihilates constants and its entries depend only on the Johnson distance $d$; the zero-sum equation at a star with $k-1-d$ points of a fixed block gives $(d+1)R_d+(k-d)R_{d+1}=0$, so $R_d=(-1)^d/\binom kd$. With $J$ the all-ones matrix,
$$Z=\frac{J+kR}{pN}$$
is positive semidefinite, has trace one, vanishes on edges, is entrywise nonnegative because $\binom kd\ge k$ for odd $d$, and has total sum $N/p$. Conversely $A+kI-(k^2+k)J/N$ is positive semidefinite, which gives the matching upper bound. $Z$ lies in the Bose–Mesner algebra, so the two-point Delsarte linear programming bound is also exactly $N/p$. The [three-point SDP comparison](https://github.com/1337isnot1337/solved-conjectures/blob/7c2602b564c79f0c412bf220cbe8dc68d382169c/research/bounty-continuation-2026-11-21/erdos835/erdos835-three-point-sdp-comparison.md) in the 1337isnot1337/solved-conjectures notes reports the same optimum for the Schrijver relaxation at even $k\ge14$; that result is cited, not reproduced here.
