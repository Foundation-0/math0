# An exact test for components with arbitrary low-degree attachments

Let $G$ be a finite, nonempty connected simple graph with $|E(G)|\le 2|V(G)|$.
Call vertices of degree at least four **active** and let $L$ be the other vertices.
The degree here is the degree in $G$, measured once.
The finite search in `attachments.cpp` rules out a counterexample whenever
**each connected component of the subgraph induced by the active vertices has
at most nine vertices**. There is no bound on $|L|$ or the number of components.
This conclusion uses a numerical census of finite cases. It leaves larger components open.

## Removing the low-degree vertices

Write $p=|L|$ and $e=|E(G[L])|$. If $L$ is empty, the degree budget forces
4-regularity and the complements of 4-dominating sets are exactly the independent sets.
If every vertex lies in $L$, then $D_4(G)=1<i(G)$. Assume both parts are nonempty.

For each active component $H$ write $h=|V(H)|$, $m=|E(H)|$,
$s_v=|N_G(v)\cap L|$, and $b=\sum_{v\in H}s_v$. Then $b>0$ by connectivity,
and $s_v\ge\max(0,4-d_H(v))$. Define

$$
D(H,s)=\#\{T\subseteq V(H):\ |N_H(v)\setminus T|+s_v\ge4\text{ for all }v\in T\},
\qquad
Z(H,s)=\sum_{S\text{ independent in }H}2^{-\sum_{v\in S}s_v}.
$$

Every 4-dominating set contains $L$, so its complement is obtained independently on
each $H$. Thus $D_4(G)=\prod_H D(H,s)$. For the independent sets, first fix
the independent choices $S_H$ on the active components. These choices forbid at
most $\sum_H\sum_{v\in S_H}s_v$ vertices of $L$. Adding an edge to a graph
retains at least $3/4$ of its independent sets. Indeed, each set lost contains both
endpoints and gives three distinct retained sets by removing either or both. These
triples are disjoint, since adding back the endpoints recovers the original set.
Start with the allowed vertices of $L$ and add at most $e$ edges. Summing gives

$$
i(G)\ge 2^p(3/4)^e\prod_H Z(H,s)
\ge (3\sqrt{2}/4)^e\prod_H 2^{(m+b-2h)/2}Z(H,s),
$$

where the last step uses $\sum_H(m+b-2h)\le2p-e$. Since $3\sqrt2/4>1$, it suffices
to check for each component

$$
Q(H,s)=\frac{2^{2h+b} D(H,s)^2}{2^m z^2}<1,
\qquad z=2^b Z(H,s).
$$

In fact the first lower bound on $i(G)$ gives, without any edge budget and
when both parts are nonempty,

$$
\Phi(G) \le (8/9)^e \prod_H Q(H,s).
$$

The test is sufficient. A value above one would only identify a candidate for further
search, since the independent-set bound and the conditions on $s$ can lose information.

## Bounding the number of attachments

Raise a single $s_v=a$ to $a+1$. The multiplier of $2^{b/2}Z$ is
$\sqrt2(1-\rho_v/2)$, where $\rho_v$ is the inclusion probability under the old
weights. Deleting $v$ from independent sets containing it gives
$\rho_v\le1/(1+2^a)$. In particular the multiplier is greater than one.
For $a\ge4$, $D$ cannot change, so values above four can be discarded.

For $a<4$ put $d=d_H(v)$ and $j=d+a-3$, so $1\le j\le d$.
Consider the subsets of $H-v$ that would satisfy the requirements at all their
vertices even after inserting $v$, ignoring the requirement at $v$ itself.
This family is closed under deletion. Let $f_k$ count its members having exactly
$k$ neighbors of $v$. By deleting one such neighbor in all possible ways,

$$
k f_k\le(d-k+1) f_{k-1}.
$$

The increase in $D$ is $f_j$. The previous $D$ counts members at levels below
$j$ twice, with and without $v$, and members at level $j$ at least once.
Since $f_k/\binom{d}{k}$ is nonincreasing, the growth factor of $D$ is at most

$$
1+\frac{\binom{d}{j}}{\binom{d}{j}+2\sum_{k<j}\binom{d}{k}}.
$$

For each degree through eight, `verify_caps()` checks by squaring and integer
cross-multiplication that this is strictly less than
$\sqrt2(1-1/(2(1+2^a)))$ at every step from the stated upper limit to four.
Hence reducing any coordinate above the limit increases $Q$ and preserves $b>0$.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| Lower limit | 4 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 0 |
| Upper limit | 4 | 3 | 3 | 2 | 2 | 2 | 1 | 1 | 1 |

## Reproduction

With nauty's `geng` on PATH and a C++17 compiler supporting unsigned 128-bit integers,
run from this directory in Bash.

```bash
set -euo pipefail
g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic attachments.cpp -o attachments
for h in {1..6}; do geng -cq "$h" | ./attachments --audit; done
for h in {7..9}; do geng -cq "$h" | ./attachments; done
```

Each graph6 input represents one connected $H$ up to isomorphism.
The program enumerates all retained vectors on that representative, including
possible repetitions under automorphisms. For each subset $T$ it records the
coordinate-wise minimum requirements on $s$, and obtains all $D$ by prefix sums.
For independent $T$ its contribution to $z$ is $\prod_{v\notin T}2^{s_v}$,
computed by evaluating one coordinate at a time. The maximizing vector for
**each** graph is checked again by direct subset counting. Through order six
`--audit` additionally checks the maximum against every vector up to four using
the direct method. Completeness of graph generation relies on `geng`.

Columns give $h$, graphs, vectors up to four, retained vectors, retained vectors
with $Q\ge1$, maximum $Q$, one maximizing graph6 string, the digits of $s$ in
graph6 vertex order, $m$, $b$, $D$, and $z$. Both vector counts exclude $b=0$.
The tie representative depends on input order. The expected rows are also in [attachments.txt](attachments.txt).

```text
1 1 1 1 0 256/289 @ 4 0 4 2 17
2 1 4 1 0 18/25 A_ 33 1 6 3 80
3 2 39 10 0 6400/9409 BW 332 2 8 5 388
4 6 621 62 0 25/36 C~ 1111 6 4 5 48
5 21 13751 897 0 8/9 D^{ 11000 9 2 7 21
6 112 399163 14790 0 121/128 E]zg 000200 11 2 11 32
7 853 17460735 333052 0 162/169 FFzeo 0010010 13 2 18 52
8 11117 1379121560 13063379 0 841/882 GCxvf_ 00001100 15 2 29 84
9 261080 203767301115 869353870 0 9800/10201 HCZLazQ 002000000 17 2 35 101
```
