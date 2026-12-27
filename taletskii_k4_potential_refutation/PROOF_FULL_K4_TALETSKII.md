# Dominating sets against independent sets at k = 4: counterexamples to the potential bound, and what remains open

## 0. Definitions and results

All graphs are finite and simple. A set \(D\subseteq V(G)\) is *k-dominating* if every vertex outside \(D\) has at least \(k\) neighbours in \(D\). Let \(D_k(G)\) be the number of such sets and \(i(G)\) the number of independent sets. Taking complements, \(D_k(G)\) counts the sets \(A\) with

\[ d_A(v)\le d_G(v)-k\qquad\text{for every }v\in A. \]

We call \(d_G(v)-k\) the *cap* of \(v\). A vertex of negative cap is never in \(A\). Put \(S=2|E|-4|V|=\sum_v(d_G(v)-4)\) and

\[ \Phi(G)=\frac{4^{|V|}D_4(G)^2}{2^{|E|}i(G)^2},\qquad \Phi(G)^2=\frac{D_4(G)^4}{2^{S}\,i(G)^4}. \]

Average degree at most 4 means \(S\le0\). Then \(\Phi\le1\) implies \(D_4\le i\), but not conversely: when \(S<0\), \(\Phi>1\) only says \(D_4>2^{S/4}i\).

**Taletskii's conjecture** (Sb. Math. 214:11, 2023, 1627–1650). If the average degree of \(G\) is at most \(k\), then \(D_k(G)\le i(G)\), with equality only for \(k\)-regular graphs. The paper proves \(k=1,2\) and makes no connectivity assumption.

| Statement | Status | Where |
|---|---|---|
| Conjecture as published, every \(k\ge4\) | false | Theorem 1(a), a family already public elsewhere |
| Connected graphs, every \(k\ge5\) | false | Theorem 1(b), (c); also reported elsewhere with other graphs |
| Connected graphs, \(k=4\): \(S\le0\Rightarrow D_4\le i\) | **not resolved here** | true for \(n\le9\), Section 6 |
| \(k=3\) | not treated here | |
| \(\Phi\le1\) for connected \(G\ne K_6\) | **false**, already with degrees 1 and 4 | Theorems 2 and 3 |
| \(\Phi(K_n)\le1\) | true exactly for \(n\ne6\) | Theorem 4 |
| \(\Phi\le1\) for degrees in \(\{4,5,6\}\), no \(K_6\) component | claimed in a separate companion note, computer assisted, not refereed | not part of this package, not checked and not used here (Section 7) |
| \(\Phi\le1\) for connected \(G\ne K_6\), minimum degree at least 4, some degree at least 7 | not resolved here | Section 4 |

Finite computations marked [V] are redone by `verify_taletskii_k4_full.py` in integers and fractions. "Separate run" means a computation with 9 vertices that is not part of that program (Section 7).

## 1. The inequality \(D_k\le i\) itself

**Theorem 1.**
(a) For \(k\ge4\) the graph \(K_{k+2}\cup K_2\) has average degree at most \(k\) and \(D_k>i\).
(b) For \(k\ge6\) the connected graph \(L_k\), obtained from \(K_{k+2}\) by deleting an edge \(xy\) and attaching one leaf to \(x\) and one to \(y\), has average degree less than \(k\) and \(D_k>i\).
(c) For \(k=5\) there is a connected graph with 10 vertices, 25 edges, average degree 5, \(D_5=37\) and \(i=35\).

*Proof.* In both (a) and (b), \(\sum_v(d(v)-k)=(k+2)+2(1-k)=4-k\).

(a) In \(K_{k+2}\) all caps are 1, so \(A\) is any set of size at most 2. In \(K_2\) only \(A=\emptyset\) is allowed. Hence \(D_k=1+(k+2)+\binom{k+2}2=\frac{k^2+5k+8}2\) and \(i=3(k+3)\), and

\[ D_k-i=\tfrac12(k^2-k-10)>0\quad(k\ge4). \]

(b) All \(k+2\) vertices of the near-clique have degree \(k+1\) and cap 1. Three of them always induce a vertex of degree 2, so again \(D_k=\frac{k^2+5k+8}2\). For independent sets, sort by the intersection with \(\{x,y\}\): empty gives \(4(k+1)\), \(\{x\}\) and \(\{y\}\) give 2 each, \(\{x,y\}\) gives 1. So \(i=4k+9\) and

\[ D_k-i=\tfrac12(k-5)(k+2)>0\quad(k\ge6). \]

(c) The edges are

`02 03 04 06 08 09 15 17 23 24 26 28 29 34 36 38 39 47 48 49 57 67 68 79 89`.

The counts come from all \(2^{10}\) subsets [V]. ∎

For \(k=4\), part (a) reads \(D_4(K_6\cup K_2)=22>21=i\) with \(S=0\). This is the smallest counterexample: among all graphs with at most 8 vertices and \(S\le0\), connected or not, it is the only one with \(D_4>i\) [V]. A separate run found no further one with 9 vertices.
For \(k=5\), \(L_5\) has \(D_5=i=29\) and average degree below 5, so the equality clause fails there too.

**Earlier work.** The family in (a) is contained in the public repository `taletskii-k-dominating-counterexamples` of M. A. Jalil, together with a connected example for \(k=6\). Pull request 354 of the repository `Foundation-0/math0` reports connected examples for all \(k\ge6\) (a clique with a pendant \(K_2\)) and one with 19 vertices for \(k=5\). It names connected \(k=4\) as unresolved. We rely on these two sources only for attribution. Parts (b) and (c) use different graphs, and (c) has 10 vertices. We claim no priority for any part of Theorem 1.

## 2. A connected graph with 61 vertices, degrees 1 and 4, and \(\Phi>1\)

If every degree is 1 or 4, then selected vertices have degree 4 and cap 0. So \(D_4(G)=i(G-V_1)\), where \(V_1\) is the set of leaves, and \(S=-3|V_1|\).

**Gadgets.**

* \(Q\), on \(0,\dots,6\): edges `01 02 05 13 14 23 24 53 54 62 63 64 65`. Vertices 0 and 1 have degree 3, the others 4. It has 18 independent sets, 8 of which avoid both 0 and 1.
* \(J\), on \(0,\dots,6\): edges `01 02 12 13 14 25 26 34 35 36 45 46 56`. Vertex 0 has degree 2, the others 4. It has 11 independent sets without 0 and 5 with it.
* The *cluster* (27 vertices): vertices \(u,y\), a leaf at \(u\), and three vertices \(w_1,w_2,w_3\), each adjacent to \(u\), to \(y\), and to vertices 0 and 1 of its own copy of \(Q\). All degrees are 1 or 4, except that \(y\) has degree 3.

**Theorem 2.** Take two clusters and one \(J\), and join vertex 0 of \(J\) to both vertices \(y\). The result \(G_{61}\) is connected with degrees 1 and 4, and

\[ n=61,\quad |E|=119,\quad S=-6,\quad D_4=16\,270\,169\,344,\quad i=46\,017\,455\,680, \]
\[ D_4^4\cdot2^{6}>i^4,\qquad \Phi(G_{61})=1.0000666\ldots>1. \]

*Proof.* Caps are always taken from the degrees in the finished graph, so \(y\) has cap 0. For a cluster let \((o,p)\) count the admissible sets with \(y\) absent and present. A vertex \(w_j\) with its \(Q\) contributes 18 if \(w_j\) is absent and 8 if present, 26 in all. If neither \(u\) nor \(y\) is selected each \(w_j\) is free, and otherwise all are absent. An absent \(u\) allows its leaf in \(i\) but not in \(D_4\). Hence

\[ (o,p)_{D}=(26^3+18^3,\;2\cdot18^3)=(23408,11664),\qquad (o,p)_{i}=(2\cdot26^3+18^3,\;3\cdot18^3)=(40984,17496). \]

For both counts the total is \(11(o+p)^2+5o^2\). This gives the stated integers, and the inequality is an integer comparison. ∎

The adjacency list (vertices 0–26 and 27–53 are the clusters in the order \(u,y\), leaf, then \(w_j\) followed by its \(Q\); 54–60 is \(J\)):

```
0:2,3,11,19   1:3,11,19,54   2:0   3:0,1,4,5
4:3,5,6,9   5:3,4,7,8   6:4,7,8,10   7:5,6,9,10
8:5,6,9,10   9:4,7,8,10   10:6,7,8,9   11:0,1,12,13
12:11,13,14,17   13:11,12,15,16   14:12,15,16,18   15:13,14,17,18
16:13,14,17,18   17:12,15,16,18   18:14,15,16,17   19:0,1,20,21
20:19,21,22,25   21:19,20,23,24   22:20,23,24,26   23:21,22,25,26
24:21,22,25,26   25:20,23,24,26   26:22,23,24,25   27:29,30,38,46
28:30,38,46,54   29:27   30:27,28,31,32   31:30,32,33,36
32:30,31,34,35   33:31,34,35,37   34:32,33,36,37   35:32,33,36,37
36:31,34,35,37   37:33,34,35,36   38:27,28,39,40   39:38,40,41,44
40:38,39,42,43   41:39,42,43,45   42:40,41,44,45   43:40,41,44,45
44:39,42,43,45   45:41,42,43,44   46:27,28,47,48   47:46,48,49,52
48:46,47,50,51   49:47,50,51,53   50:48,49,52,53   51:48,49,52,53
52:47,50,51,53   53:49,50,51,52   54:1,28,55,56   55:54,56,57,58
56:54,55,59,60   57:55,58,59,60   58:55,57,59,60   59:56,57,58,60
60:56,57,58,59
```

[V] reads the list above and the edge lists of \(Q\) and \(J\) from this file, rebuilds the graph from the gadgets, requires the two graphs to be equal, and evaluates both counts with two different algorithms.

**On minimality.** Let \(n^*\) be the least order of a connected graph other than \(K_6\) with \(\Phi>1\). Then \(9\le n^*\le61\) by [V], and \(10\le n^*\le61\) with the separate run on all 261,080 connected graphs with 9 vertices. Random local searches over graphs built from single vertices, \(Q\) and a 6-vertex variant of \(Q\) reached 61 repeatedly and nothing smaller. These searches are not reproduced by the program and we claim no coverage for them. Whether 61 is least is not known to us.

## 3. An infinite family with \(\Phi\to\infty\)

Let \(K\) be two disjoint \(K_4\) on \(a_1,\dots,a_4\) and \(b_1,\dots,b_4\) with the edges \(a_1b_1,a_2b_2,a_3b_3\). An *arm* is a cluster and a copy of \(K\) with \(y\) joined to \(a_4\). Its *port* is \(b_4\), of degree 3. An arm has 35 vertices and one leaf.

**The graph \(H_r\), \(r\ge0\).** Take \(r\) copies of \(K_4\), the \(j\)-th on \(p_j,s_j,t_j,q_j\), with the edges \(q_jp_{j+1}\). Join \(s_j\) and \(t_j\) each to the port of its own arm. Join \(p_1\) to the port of one more arm and \(q_r\) to the port of another. For \(r=0\) join the ports of two arms directly. Then \(H_r\) is connected with degrees 1 and 4, has \(2r+2\) leaves, and

\[ n=74r+70,\qquad |E|=145r+137,\qquad S=-6(r+1). \]

**Theorem 3.** For every \(r\ge0\),

\[ \Phi(H_r)>\left(\frac{100137}{100000}\right)^{r+1}. \]

So \(\Phi\) is unbounded on connected graphs with degrees in \(\{1,4\}\).

*Proof.* Let \((o,p)\) be the arm counts with the port (cap 0, as in the finished graph) absent and present, and \(C=o+p\). Combining the cluster vectors with the port table of \(K\) gives [V]

| | \(o\) | \(p\) | \(C\) |
|---|---|---|---|
| \(D_4\) | 549568 | 163696 | 713264 |
| \(i\) | 924176 | 274904 | 1199080 |

Read \(H_r\) from left to right, with the state "last port absent" or "present". At most one vertex of a \(K_4\) is selected. If \(q_j\) is selected, both arms are free, giving \(C^2\). If \(q_j\) is not selected, then no vertex of the \(K_4\) gives \(C^2\), \(p_j\) gives \(C^2\) but only after an absent port, and \(s_j\) or \(t_j\) gives \(oC\) each. The transfer matrix is therefore

\[ T=\begin{pmatrix}2C^2+2oC & C^2+2oC\\ C^2&C^2\end{pmatrix},\qquad \operatorname{tr}T=C(3C+2o),\quad \det T=C^4. \]

Start with \((o,p)^{\mathsf T}\), apply \(T^r\) and pair the result \((x_0,x_1)\) with the last arm as \(x_0C+x_1o\). Call the value \(F_r\). It equals \(D_4(H_r)\) or \(i(H_r)\) according to the row used. By Cayley–Hamilton the ratios \(R_r=F_{r+1}/F_r\) satisfy

\[ R_{r+1}=tC^2-\frac{C^4}{R_r},\qquad t=3+\frac{2o}{C}. \]

*Lower bound for \(D_4\).* Let \(\ell=4.308917\). Then \(\ell^2-t\ell+1\le0\), that is \(t-1/\ell\ge\ell\), and \(R_1\ge\ell C^2\) [V]. By induction \(R_r\ge\ell C_D^2\) for \(r\ge1\).

*Upper bound for \(i\).* Let \(m=4.309428\). Then \(m^2-tm+1\ge0\), that is \(t-1/m\le m\), and \(R_1\le mC^2\) [V]. By induction \(R_r\le mC_i^2\) for \(r\ge1\).

One step changes \(S\) by \(-6\), so for \(r\ge1\)

\[ \frac{\Phi(H_{r+1})}{\Phi(H_r)}\ge 8\left(\frac{\ell\,C_D^2}{m\,C_i^2}\right)^2\ge\frac{100137}{100000}\quad[\mathrm V]. \]

Direct evaluation gives the claim for \(r=0,1\) [V], and induction finishes the proof. ∎

The exact limiting factor is

\[ \alpha=8\left(\frac{C_D^2\,g(o_D/C_D)}{C_i^2\,g(o_i/C_i)}\right)^2=1.00137375\ldots,\qquad g(z)=\frac{3+2z+\sqrt{(1+2z)(5+2z)}}2, \]

since \(C^2g(o/C)\) is the larger eigenvalue of \(T\).

| \(r\) | \(n\) | \(S\) | \(D_4\) | \(i\) | \(\Phi\) |
|---|---|---|---|---|---|
| 0 | 70 | −6 | 481949153280 | 1362220637184 | 1.0013767… |
| 1 | 144 | −12 | 1056508702474273971830784 | 8440471861907791108608000 | 1.0027500… |
| 2 | 218 | −18 | 2316018699955458211710576237370933248 | 52297704705721257462902273525514240000 | 1.0041274… |

[V] also counts \(H_0,\dots,H_4\) directly with two algorithms.

**Corollary.** Every connected graph \(X\) is an induced subgraph of a connected graph with \(\Phi>1\).

*Proof.* Remove the last arm of \(H_r\) and join \(q_r\) to a vertex of \(X\). Let \(L_r\) be the sum of the two state counts of the part left of \(X\). Sets that avoid \(X\) give \(D_4\ge L_r^{D}\), and \(i\le L_r^{i}\,i(X)\). Both \(L_r\) grow like the \(r\)-th power of the larger eigenvalue of \(T\), which is at least \(\ell C_D^2\) and at most \(mC_i^2\) respectively. One step changes \(S\) by \(-6\), so \(\Phi\) is at least a positive constant depending on \(X\) times \((100137/100000)^r\). ∎

So excluding further small graphs besides \(K_6\) cannot rescue \(\Phi\le1\) while \(S<0\) is allowed.

## 4. Cliques and large degrees

**Theorem 4.** \(i(K_n)=n+1\), \(S(K_n)=n(n-5)\), \(D_4(K_n)=1\) for \(n\le4\), and \(D_4(K_n)=2^n-1-n-\binom n2-\binom n3\) for \(n\ge4\). Moreover \(\Phi(K_n)>1\) only for \(n=6\), \(\Phi(K_n)=1\) for \(n=1,5\), and \(\Phi(K_n)<1\) otherwise.

*Proof.* For \(n\ge4\) an admissible \(A\) is a set with \(|A|-1\le n-5\), or empty. This gives the formula. The cases \(n\le8\) are in the table. For \(n\ge9\), \(D_4<2^n\) gives \(\Phi^2<2^{4n-n(n-5)}/(n+1)^4=2^{n(9-n)}/(n+1)^4<1\). ∎

| \(n\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| \(S\) | −4 | −6 | −6 | −4 | 0 | 6 | 14 | 24 | 36 | 50 | 66 | 84 |
| \(D_4\) | 1 | 1 | 1 | 1 | 6 | 22 | 64 | 163 | 382 | 848 | 1816 | 3797 |
| \(i\) | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| \(\Phi^2\) | 1 | 64/81 | 1/4 | 16/625 | 1 | 14641/9604 | 1/4 | 705911761/110075314176 | <10⁻⁴ | <10⁻⁷ | <10⁻¹¹ | <10⁻¹⁵ |

**Proposition 5.** (a) If the average degree is at least 8, then \(\Phi(G)<1\). (b) Let \(W\) be the set of vertices of degree at least 8. The number of admissible sets is at most \(2^{|W|}\) times the number of those avoiding \(W\), and \(2^{|W|}\le2^{\frac14\sum_{v\in W}(d(v)-4)}\).

*Proof.* (a) \(S\ge4n\), so \(D_4^4\le2^{4n}\le2^S<2^Si^4\). (b) Removing vertices from an admissible set keeps it admissible, so \(A\mapsto A\setminus W\) is at most \(2^{|W|}\) to one. ∎

So a vertex of degree at least 8 pays for its own choice. What is not controlled is its neighbours: they keep their caps although the vertex may be absent. Degree 7 pays only \(\tfrac34\log2\).

*Evidence.* No connected graph with at most 8 vertices and maximum degree 7 has \(\Phi>1\) (1,044 graphs, all with 8 vertices) [V], and none of the 75,757 connected graphs with 9 vertices and maximum degree at least 7 does. Local searches with up to 13 vertices, not reproduced by the program, found no example either. We have no proof for degrees at least 7.

## 5. Why \(\Phi\le1\) fails, and what holds instead

**Attaching a leaf.** A leaf lies in *every* 4-dominating set \(D\), and in no admissible set \(A=V\setminus D\). Nevertheless adding one usually changes \(D_4\), because it raises the cap of its neighbour.

**Lemma A.** Let \(u\) be a vertex of a graph \(G'\), and let \(G\) arise by attaching a new leaf \(x\) to \(u\). Then \(S(G)=S(G')-2\) and

\[ i(G)=i(G')+i(G'-u)=i(G')\,(1+P(u\text{ absent})), \]

with \(P\) over uniform random independent sets of \(G'\). If \(d_{G'}(u)\le2\), then \(D_4(G)=D_4(G')\). If \(d_{G'}(u)=3\), then

\[ D_4(G)=D_4(G')+\#\{A\text{ admissible in }G:u\in A\}>D_4(G'). \]

If \(d_{G'}(u)\ge4\), then \(D_4(G)\ge D_4(G')\).

*Proof.* One vertex and one edge are added, so \(S\) changes by \(2-4=-2\): the leaf contributes \(-3\) and the degree of \(u\) grows by 1. An independent set of \(G\) contains \(x\) or not, and if it does, it avoids \(u\). This gives \(i(G)\). For \(D_4\), the leaf has cap \(-3\) and is never in \(A\). All caps are the same in \(G'\) and \(G\), except that the cap of \(u\) grows from \(d_{G'}(u)-4\) to \(d_{G'}(u)-3\). So the admissible sets without \(u\) are the same. Those containing \(u\) do not exist in either graph if \(d_{G'}(u)\le2\). If \(d_{G'}(u)=3\) they exist only in \(G\), and \(\{u\}\) is one. If \(d_{G'}(u)\ge4\), those of \(G'\) stay admissible. ∎

For example \(K_{1,3}\to K_{1,4}\) changes \((D_4,i)\) from \((1,9)\) to \((2,17)\). Deleting the leaf 2 from \(G_{61}\) lowers \(D_4\) from 16270169344 to 11087714176. [V] tests the lemma on every vertex of every graph with at most 6 vertices, and both examples.

**The mechanism.** Leaves should therefore be compared with the core that already has its final caps. Let \(G\ne K_2\) be connected with degrees 1 and 4, leaves \(x_1,\dots,x_{n_1}\) at \(u_1,\dots,u_{n_1}\) (repetitions allowed), and \(B=G-V_1=G[V_4]\). In \(G\) every vertex of \(B\) has cap 0, so \(D_4(G)=i(B)\) exactly. This number stays fixed below. By Lemma A it is in general larger than \(D_4\) of the graphs in which some leaves are still missing. Put the leaves back one at a time, and let \(P_j\) be the probability that \(u_j\) is absent from a uniform random independent set of \(B\) with \(x_1,\dots,x_{j-1}\) attached. The formula for \(i\) in Lemma A gives

\[ \frac{i(G)}{D_4(G)}=\prod_{j=1}^{n_1}(1+P_j),\qquad S(G)=-3n_1,\qquad \Phi(G)=\prod_{j=1}^{n_1}\frac{2^{3/2}}{(1+P_j)^2}. \]

So \(\Phi(G)\le1\) holds exactly when the geometric mean of the factors \(1+P_j\) is at least \(2^{3/4}\). For a single factor the threshold is

\[ 1+P_j\ge2^{3/4},\qquad\text{i.e. } P_j\ge0.68179\ldots \]

Theorems 2, 3, 6 and 8 use only counts with the caps of the finished graph. None of them compares \(D_4\) before and after a leaf is attached.

Nothing forces the threshold. In general only \(P_j\ge1/2\) holds. If the other three branches at \(u\) look like the infinite 4-regular tree, then \(P=0.7244\ldots\), the positive root of \(p^4+p=1\), which is safe. The cluster lowers it in two ways:

1. Each \(Q\) reduces the odds of its \(w_j\) from 1 to \(8/18=4/9\).
2. The common neighbour \(y\) removes all three \(w_j\) at once. This positive correlation makes "all \(w_j\) absent", hence "\(u\) present", more likely.

**The outside weight.** Consider one cluster at the moment before its leaf is put back. Let \(O\) be the graph induced on all vertices present outside this cluster, and \(z\) the neighbour of \(y\) in \(O\). Define \(v\) as the probability that \(z\) is absent from a uniform random independent set of \(O\) *alone*. The cluster, including \(y\), is deleted for this, and nothing is conditioned on it. Sort the independent sets by \(u\) and \(y\). If \(y\) is absent, \(O\) is unrestricted and the cluster contributes \(26^3\) (\(u\) absent) or \(18^3\) (\(u\) present). If \(y\) is present, \(z\) must be absent and the cluster contributes \(18^3\) in both cases. Hence

\[ P(u\text{ absent})=\frac{26^3+18^3v}{26^3+18^3+2\cdot18^3v}. \]

This decreases from \(0.7508\ldots\) at \(v=0\) to \(0.6674\ldots\) at \(v=1\), and equals \(2^{3/4}-1\) at \(v=0.7623\ldots\,\). A factor is below \(2^{3/4}\) exactly when \(v\) is above this value.

With two clusters the leaves go back one after the other. In the first step \(O\) contains the other cluster *without* its leaf, in the second step *with* its leaf. So the two steps have different weights [V]:

| Connection of the two \(y\) | \(v\), first and second step | \(P(u\text{ absent})\) | factors below \(2^{3/4}\) |
|---|---|---|---|
| directly (54 vertices) | 0.6674…, 0.7008… | 0.6882…, 0.6859… | neither, \(\Phi<1\) |
| through \(J\) (\(G_{61}\)) | 0.7672…, 0.7584… | 0.6814…, 0.6820… | first only, \(\Phi>1\) |
| through \(K\) (62 vertices) | 0.7704…, 0.7707… | 0.6812…, 0.6812… | both, \(\Phi>1\) |

For \(J\), with \((o,p)\) the vector of the other cluster at that moment, \(v=\frac{11(o+p)}{11(o+p)+5o}\). The first step has \((o,p)=(23408,11664)\) and the second \((40984,17496)\). Only the first of the two factors of \(G_{61}\) violates the threshold. The second satisfies it, and the violation \(\Phi>1\) is a statement about their product \(i/D_4<2^{3/2}\). The gain per leaf is tiny, but leaves in distant clusters are almost independent, so it multiplies. Theorem 3 makes this precise.

The failure concerns only the constant \(2^{1/4}\) per unit of negative surplus. If the maximum degree is at most 4, then \(D_4(G)=i(G[V_4])\le i(G)\) trivially, so none of these graphs contradicts Taletskii's inequality.

**Theorem 6.** (a) If \(\Delta(G)\le4\), then \(D_4(G)\le(5/4)^{S/2}\,i(G)\).
(b) If all degrees are 1 or 4 and there are \(n_1\) leaves, then \(D_4(G)\le\left(\frac{1241}{1970}\right)^{n_1}i(G)\).

*Proof.* (a) Now \(D_4(G)=i(G[V_4])\). Add the vertices of degree at most 3 back one at a time. Adding \(u\) with current neighbourhood \(N\) multiplies the count by \(1+P(N\text{ absent})\). Deleting \(N\) from an independent set is at most \(2^{|N|}\) to one, so this factor is at least \(1+2^{-d(u)}\). For \(d=0,1,2,3\) it is \(2,\frac32,\frac54,\frac98\), and in each case at least \((5/4)^{(4-d)/2}\) [V]. Multiply over all \(u\).

(b) A component \(K_2\) has \(D_4=1\), \(i=3>(1970/1241)^2\). Otherwise every leaf hangs on a vertex of degree 4. Add the leaves one such vertex at a time. If \(u\) carries \(k\) leaves, the factor is \(1+(2^k-1)P(u\text{ absent})\), and \(u\) has \(4-k\) other neighbours \(w\), all of degree 4. The odds of \(u\) being present equal the probability that all these \(w\) are absent once \(u\) is deleted. Expose them one after another. Given that the earlier ones are absent, \(w\) has at most 3 remaining neighbours. Replacing the selected ones among them by \(w\) is at most 8 to one, so \(w\) is present with probability at least \(1/9\). Hence \(P(u\text{ absent})\ge1/(1+(8/9)^{4-k})\), and the factor is at least

\[ 1+\frac{2^k-1}{1+(8/9)^{4-k}}\ \ge\ \Bigl(\frac{1970}{1241}\Bigr)^k,\qquad k=1,2,3,4\ [\mathrm V], \]

with equality for \(k=1\). ∎

Let \(\kappa\) be the largest constant with \(D_4\le\kappa^{-n_1}i\) on all graphs with degrees 1 and 4. Theorem 6 and the chains of Proposition 7, which have two leaves each, give

\[ 1.5874\ldots=\tfrac{1970}{1241}\ \le\ \kappa\ \le\ \beta^{1/2}=1.68121\ldots\ <\ 2^{3/4}=1.68179\ldots \]

The potential bound \(\Phi\le1\) would need \(\kappa\ge2^{3/4}\). It misses by a small amount.

**A repaired potential.** Consider, for a base \(q\), the statement

\[ D_4(G)^6\le q^{S}\,i(G)^6\quad\text{for all connected }G\ne K_6.\tag{R\(_q\)} \]

The bound \(\Phi\le1\) is \(q=2^{3/2}=2.8284\ldots\). For any \(q\ge1\), (R\(_q\)) implies \(D_4\le i\) for connected graphs with \(S\le0\).

**The chains \(C_m\).** Join the vertices \(y\) of two clusters through \(m\ge0\) copies of \(K\) in a row, entering each copy at \(a_4\) and leaving it at \(b_4\). For \(m=0\) join them directly. \(C_m\) is connected with degrees 1 and 4, \(n=54+8m\) and \(S=-6\), and \(C_2=H_0\), because exchanging \(a_j\) and \(b_j\) is a symmetry of \(K\). Put

\[ \beta=\left(\frac{22799+2187\sqrt{429}}{10306+1458\sqrt{429}}\right)^2=2.8264811342\ldots \]

**Proposition 7.** \(i(C_m)/D_4(C_m)\to\beta\) as \(m\to\infty\). If (R\(_q\)) holds for some \(q>0\), then

\[ 2.70700\ldots=\frac{425}{157}\le q\le\beta=2.8264811342\ldots \]

*Proof.* For the lower bound join the two nonadjacent vertices of \(K_6-e\) to \(a_4\) and \(b_4\) of one copy of \(K\). This connected graph has 14 vertices, \(S=6\), \(D_4=425\), \(i=157\) [V].

Since \(S(C_m)=-6\), (R\(_q\)) gives \(q\le i(C_m)/D_4(C_m)\) for every \(m\), so \(q\) is at most the limit. To find it, let \(x=(o,p)^{\mathsf T}\) be the vector of a cluster. By the port table of \(K\) (13, 4, 4, 1 independent sets for neither port, one port, the other, both), a copy of \(K\) acts on the vector by \(M\), and joining a second cluster by \(N\):

\[ M=\begin{pmatrix}17&13\\5&4\end{pmatrix},\qquad N=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad F(C_m)=x^{\mathsf T}NM^mx. \]

\(M\) has the eigenvalues \(\lambda=\frac{21+\sqrt{429}}2\) and \(3/\lambda<\lambda\). Its left eigenvector for \(\lambda\) is \(l=(5,\frac{\sqrt{429}-13}2)\). Since \(NM\) is symmetric, so is every \(NM^m\), and therefore \(NM^m=c\,\lambda^m\,l^{\mathsf T}l+O((3/\lambda)^m)\) with one constant \(c>0\) for both counts. Hence the ratio tends to \((l\,x_i/l\,x_D)^2\) with \(x_D=(23408,11664)\) and \(x_i=(40984,17496)\), which is \(\beta\) [V]. ∎

Single graphs come close to \(\beta\) but give less:

| graph | \(n\) | \(i/D_4\) |
|---|---|---|
| \(C_2=H_0\) | 70 | 2.82648206… |
| \(C_3\) | 78 | \(\frac{147972374723}{52352153564}\) = 2.82648114068… |

The ratios of \(C_0,\dots,C_{40}\) decrease and lie above \(\beta\) [V]. \(\beta\) is the best upper bound we have proved. We do not claim that it is the best possible one.

**Conjecture.** (R\(_q\)) holds with \(q=14/5\), a value inside the window of Proposition 7.

It holds for all connected graphs with at most 8 vertices [V] and with 9 vertices in the separate run, and \(K_6\) violates it. We offer it as a replacement for \(\Phi\le1\), not as a theorem. At \(S\le0\) it contains the inequality \(D_4\le i\) of the connected case \(k=4\).

## 6. Connected graphs with \(S\le0\): is \(D_4>i\) possible?

The components of \(K_6\cup K_2\) cannot simply be linked. \(K_6\) has the ratio \(D_4/i=22/7\) on surplus 6, but connecting it to anything changes the degrees of some of its vertices. How large \(D_4/i\) can be on connected graphs with \(S=6\) is not determined here. In the finite range, \(K_6\) is the only connected graph with at most 8 vertices and \(S=6\) that reaches \(22/7\), and the next value is \(13/6\) [V]. The largest value with 9 vertices is \(58/25\) (separate run). For larger graphs we prove nothing in general, and nothing below depends on it.

What we can bound is one way of opening the clique. The isolated graph \(K_6-e\) has only \(D_4/i=14/8\), since the ends of the missing edge have degree 4. If each end gets one outside neighbour, all six degrees are 5 again, and the block then contributes a ratio of at most \(22/8\):

**Theorem 8.** Let all degrees be 1, 4 or 5. Suppose the vertices of degree 5 split into \(b\) blocks, each inducing \(K_6-e\), and the outside neighbour of each end of a missing edge has degree 4. Suppose also that every leaf is attached to a vertex of degree 4. Then

\[ D_4(G)\le\Bigl(\frac{11}4\Bigr)^b\Bigl(\frac{1241}{1970}\Bigr)^{n_1}i(G). \]

In particular \(D_4(G)\le i(G)\) whenever \(S\le-\tfrac35b\).

*Proof.* Fix the selected set on \(V_4\), which must be independent. If the outside neighbour of a block end is selected, that end is blocked. Otherwise it imposes nothing. With 0, 1, 2 blocked ends a block has 22, 16, 11 admissible sets (selected degrees at most 1) and 8, 6, 5 independent sets [V]. The quotients are at most \(11/4\). Summing over the same sets on \(V_4\) gives \(D_4(G)\le(11/4)^bi(G-V_1)\).

Now add the leaves as in Theorem 6(b). A neighbour \(w\) of \(u\) may be a block end. Its other neighbours then form a \(K_4\), which has 5 independent sets, so \(w\) is present with conditional probability at least \(1/6>1/9\). The same factors follow. Finally \(S=6b-3n_1\le-\frac35b\) means \(n_1\ge\frac{11}5b\), and \((1970/1241)^{11}\ge(11/4)^5\) [V]. ∎

At \(S=0\) we have \(n_1=2b\), and the bound only gives \(D_4/i\le(16940891/15523600)^b\) with base \(1.09129\ldots\), so this class is not settled completely.

**Connected examples with \(S=0\).** Every connected 4-regular graph has \(S=0\) and \(D_4/i=1\) exactly, for example \(K_5\) with \(6/6\). So the question concerns graphs that are not 4-regular. Among connected graphs of this kind with \(S=0\), the largest \(D_4/i\) is \(22/25\) for at most 8 vertices [V] and \(33/37\) for 9 (separate run). They are attained by the first two graphs below, respectively. The others are the construction "cluster, \(m\) copies of \(K\), \(K_6-e\), \(m\) copies of \(K\), cluster" with \(60+16m\) vertices. All rows are connected, not regular, and have \(S=0\) [V]:

| \(n\) | \(D_4\) | \(i\) | \(D_4/i\) |
|---|---|---|---|
| 8 (\(K_6-e\), a leaf at each end) | 22 | 25 | 0.88 |
| 9 (both ends joined to a vertex with two leaves) | 33 | 37 | 0.8918… |
| 60 (\(m=0\)) | 22288085248 | 23572728896 | 0.9455… |
| 76 (\(m=1\)) | 9818096556800 | 10259387427136 | 0.9569… |
| 92 (\(m=2\)) | 4271027223836160 | 4462650792550656 | 0.95706059… |
| 108 (\(m=3\)) | 1857809546942904576 | 1941160848521610816 | 0.95706110… |

(The 8-vertex graph has leaves at vertices of degree 5 and is not covered by Theorem 8.) More copies of \(K\) gain almost nothing. With the notation of Proposition 7 and \(\rho=\frac{\sqrt{429}-13}{26}\), the ratio of present to absent in the right eigenvector of \(M\), the block table gives

\[ \lim_{m\to\infty}\frac{D_4}{i}=\frac1\beta\cdot\frac{22+32\rho+11\rho^2}{8+12\rho+5\rho^2}=0.957061108\ldots<1, \]

and the values for \(m\le40\) increase and stay below this limit [V]. So 0.957061108… is the limit of this one construction. It is not a bound for other graphs that are not 4-regular.

The threshold \(2.8284\ldots=\sqrt8\) applies to the chains \(C_m\) with \(S=-6\), where \(\Phi>1\) requires \(i/D_4<\sqrt8\). For the \(S=0\) construction above, \(\Phi=(D_4/i)^2\), so \(\Phi>1\) and \(D_4>i\) are equivalent: a violation requires the block gain to exceed the leaf cost. In the limit the gain is at most \(11/4=2.75<\beta=2.82648\ldots\).

**Verdict.** We found no connected graph with \(S\le0\) and \(D_4>i\). None exists with at most 8 vertices [V], nor with 9 in the separate run. Local searches over arbitrary degrees up to 15 vertices, and over fragments of up to 13 vertices placed in an idealised 4-regular surrounding, found none. They are not reproduced by the program. The connected case \(k=4\) of Taletskii's conjecture is not resolved here, and we know of no resolution elsewhere.

**Minimum degree.** If the minimum degree is at least 4 and \(S\le0\), the graph is 4-regular and \(D_4=i\). If the minimum degree is at least 4 and \(S>0\), the conjecture says nothing, and \(D_4\le i\) fails in general (\(K_6\): \(22>7\)). There the natural question is \(\Phi\le1\), which the examples of Sections 2 and 3 do not touch, since they need vertices of degree 1.

## 7. Verification and limits

```
python3 -I -B verify_taletskii_k4_full.py
python3 -I -O -B verify_taletskii_k4_full.py
python3 -I -B -W error verify_taletskii_k4_full.py
```

The program uses the standard library, integers and fractions. It takes a few seconds and needs this file and `FINDINGS.md` in its own directory.

* Counts of large graphs come from a frontier dynamic programme and from branching with component splitting. Small graphs are also counted from the definitions over all subsets.
* All graphs with at most 8 vertices are generated up to isomorphism. The numbers of graphs (12,346 for 8 vertices) and connected graphs (11,117) agree with the known values.
* Theorem 6 is also tested on 400 pseudorandom graphs, and Lemma A on all graphs with at most 6 vertices.
* The adjacency list of \(G_{61}\), the other edge lists, the tables of cliques, of \(H_r\) and of the \(S=0\) examples, and the window for \(q\) are read from this file and compared with the computation. Every decimal followed by "…" must be a truncation of one of the computed values.
* Deliberately false claims and damaged inputs, among them four damaged versions of the adjacency list, must be rejected, each for its expected reason.
* The last lines of the output count the evaluated assertions separately: mathematical statements, comparisons with the text, properties of the source file, and rejected faults. The first number counts evaluations, many of them the same statement for different graphs or indices. It is not a number of different theorems.

**Not covered by the program:** the inductions, limits and general arguments written out above, the local searches, and the separate run on 9 vertices. That run generated all 274,668 graphs with 9 vertices (261,080 connected) and found no connected graph with \(\Phi>1\) or violating (R\(_{14/5}\)), and no graph with \(S\le0\) and \(D_4>i\). Its scripts and output are in the working directory `r2/`, which is not covered by `SHA256SUMS`. Nothing here has been formalised or refereed.

**Scope of the package.** It consists of this file, `FINDINGS.md`, `verify_taletskii_k4_full.py` and `SHA256SUMS`. The companion note on degrees 4, 5 and 6 mentioned in Section 0 is `prior_456_seal/PROOF_V5V6_CLOSURE.md` in the working directory. It rests on its own program and certificate, which are not included. No statement here depends on it.

**Novelty.** Theorem 1 is essentially known, as credited above. In a brief search we found no earlier example of a connected graph other than \(K_6\) with \(\Phi>1\), and no earlier source for Theorems 2, 3, 6 and 8. This is a report on a limited search. We make no claim of historical priority.

## References

* D. S. Taletskii, On the number of independent and k-dominating sets in graphs with average vertex degree at most k, Sb. Math. 214:11 (2023), 1627–1650.
* M. A. Jalil, https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples
* A Zenodo record, 25031903, "Average degree does not bound k-dominating sets by independent sets", appeared in the search but could not be opened. Its content is not assessed here, and it may overlap with Theorem 1 or more.
* Pull request 354, https://github.com/Foundation-0/math0/pull/354
