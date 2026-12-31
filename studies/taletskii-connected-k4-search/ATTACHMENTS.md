# An exact test for components with arbitrary low-degree attachments

Let $G$ be a finite, nonempty connected simple graph with $|E(G)|\le 2|V(G)|$.
Call vertices of degree at least four **active** and let $L$ be the other vertices.
The degree here is the degree in $G$, measured once.
The finite search in `attachments.cpp` rules out a counterexample whenever
**each connected component of the subgraph induced by the active vertices has
at most ten vertices**. There is no bound on $|L|$ or the number of components.
This conclusion uses a numerical census of finite cases. It leaves larger components open.

The census covers 11,989,764 connected graphs $H$ up to isomorphism.
The analytic limits below reduce 57,476,339,287,033 vectors with all entries
at most four to 99,359,376,525 tests. The largest $Q$ was $9800/10201$ at
order nine. The order-ten maximum was $24200/25281$.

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

For each degree through nine, `verify_caps()` checks by squaring and integer
cross-multiplication that this is strictly less than
$\sqrt2(1-1/(2(1+2^a)))$ at every step from the stated upper limit to four.
Hence reducing any coordinate above the limit increases $Q$ and preserves $b>0$.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | ≥9 |
|---|---|---|---|---|---|---|---|---|---|---|
| Lower limit | 4 | 3 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| Upper limit | 4 | 3 | 3 | 2 | 2 | 2 | 1 | 1 | 1 | 1 |

### A pruning rule independent of the component size

The upper limit one applies to **every** $d\ge6$. For a fixed step
$a\in\{0,1,2,3\}$ let $r=3-a$. In the growth factor above,

$$
\sum_{k<j}\binom{d}{k}/\binom{d}{j}
=\sum_{u=r+1}^d \binom{d}{u}/\binom{d}{r}.
$$

For fixed $u>r$, the summand increases with $d$ by its product formula.
Thus the bound on the growth factor decreases with $d$. The three
comparisons at degree six for $a=1,2,3$ cover all higher degrees.
For $a=0$ and $d=11$ the bound is $3962/3797$, whose square is less than
$9/8$, the square of the lower bound on the denominator multiplier.
So at $d\ge11$ even the first attachment decreases $Q$.
Keep one attachment if removing it would leave $b=0$.

Consequently, if the local inequality ever fails, it fails on a vector
with at most three choices per vertex by the table, and no attachments on
vertices of internal degree at least 11 except possibly a single attachment
when these are the only sites used. This reduces the weighted test at any
order. It does not automatically turn a failed local test into an actual
counterexample at the edge budget.

## Reproduction

With nauty's `geng` on PATH and a C++17 compiler supporting unsigned 128-bit integers,
run from this directory in Bash.

```bash
set -euo pipefail
g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic attachments.cpp -o attachments
for h in {1..6}; do geng -cq "$h" | ./attachments --audit; done
for h in {7..10}; do geng -cq "$h" | ./attachments; done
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
The tie representative depends on input order. The expected rows are
in [attachments.txt](attachments.txt).

### Parallel replay at order ten

For the author run, GNU `split` assigned successive graph6 lines to four
files in round-robin order. The following replaces the order-ten iteration
above. It needs four worker processes and about 120 MB of temporary disk.

```bash
set -euo pipefail
work=$(mktemp -d)
geng -cq 10 | split -n r/4 -d - "$work/graphs-"
workers=()
for part in 00 01 02 03; do
    ./attachments < "$work/graphs-$part" > "$work/row-$part" &
    workers+=("$!")
done
for pid in "${workers[@]}"; do wait "$pid"; done
cat "$work"/row-* | diff -u ten-partials.txt -
```

For each of the four [partial rows](ten-partials.txt), add the four count
columns and take the largest rational score with its data. The largest
score occurs in only one file. Command `python3 -I -B check_counts.py`
checks this aggregation and independently recounts each listed maximizer.
