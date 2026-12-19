# Two reductions and what the structural search tests

Throughout, $k=\chi(G)>\omega(G)$, $2\le s\le t$, $s+t=k+1$, and *nonsplit* means there are no disjoint vertex sets inducing chromatic numbers at least $s$ and $t$.

## Clique exchange

Under nonsplitting, any $s$-clique $L$ leaves a $(t-1)$-colourable graph. Each of those $t-1$ colours must occur on a vertex complete to $L$. Otherwise recolour that entire independent class by giving each vertex the colour of a non-neighbour in $L$, using fresh distinct colours on $L$. This saves a colour on $G$. In particular $L$ has at least $t-1$ common neighbours. This and the following argument are the Stiebitz clique method, also in [Longbrake and Tariq, Lemmas 2.2–2.3](https://arxiv.org/pdf/2406.15164).

Suppose a maximum clique $Q$ has size $w\ge t$, and put $b=k-w$, so $1\le b\le s-1$. Begin with $s$ members of $Q$. Replace one of them by a common neighbour outside $Q$, available since at most $w-s$ common neighbours lie in $Q$. The new vertex misses some $q\in Q$ outside the original $s$-set by maximality. Keep this new vertex and at each subsequent step replace another original member by a new common neighbour outside $Q$. With $j\ge1$ replacements so far, at most $w-s+j-1$ members of $Q$ can be common neighbours, since $q$ remains unavailable. Thus at least $b-j+1$ outside choices exist for $j\le b$. After $b+1$ replacements the resulting $s$-clique leaves $w-(s-b-1)=t$ untouched members of $Q$, a contradiction. Hence $\omega<t$.

## Odd wheel

In a $K_4$-free nonsplit $(4,t)$ instance, assume $N(v)$ is nonbipartite and take a shortest odd cycle $C$ there. It is induced and has length at least five. Every vertex of $N(v)-C$ sees at most two vertices on $C$. Otherwise successive gaps between its neighbours on $C$ are all at least two by triangle-freeness in $N(v)$. Some gap is odd, and adding the two incident edges gives a shorter odd cycle.

The wheel $C+v$ needs four colours. Colour its complement in the vertex set with $t-1$ colours and take any one class. Colour $C$ with three fresh colours and $v$ with a fourth. The chosen class is independent. Its non-neighbours of $v$ may use the fourth colour and its neighbours of $v$ have a missing cycle colour. This gives at most $4+t-2$ colours in total, impossible. Thus every neighbourhood is bipartite.

For $(4,4)$ the first reduction guarantees the hypothesis of the second. For $\alpha\le4$ and $t=5,6$, if a four-clique existed, $\omega<t$ would leave at most five as the clique number. At $t=5$ even a single common neighbour is impossible. At $t=6$ the required five common neighbours are independent, again impossible. Local bipartiteness now allows [the structural check](critical/CRITICAL.md) to give $\chi\le6$ for $\alpha\le4$ in all three cases.

## What the finite structural search tests

If $F$ is vertex-minimal needing four colours, every class $S$ of a $(t-1)$-colouring outside it must make $F\cup S$ require five colours. Otherwise we save a colour. Thus **each** proper 4-colouring of $F$ must have an outside vertex in $S$ seeing all four colours. This is a simultaneous constraint, since the same independent set must work for all colourings. The search adjoins vertices of $S$ one at a time, keeping their neighbourhoods in $F$ and testing hereditary obstructions.

Both structural programs exclude all seven locally bipartite critical types at order seven and all seven at order eight. For the 124 types at order nine they exclude every extension by up to five independent vertices. The latter bound is essential. An exploratory uncapped run encountered surviving local patterns and a capacity limit. No unrestricted conclusion about nine-vertex cores follows. Separately, the programs prove that a locally bipartite induced subgraph with $\alpha\le3$ and every seven vertices 3-colourable has at most eleven vertices. They test 112 and 108 pairs of neighbourhood and non-neighbourhood types for the two possible maximum degrees at order twelve.

These finite statements imply that every induced subgraph with $\alpha\le3$ uses at most four colours and one with $\alpha\le4$ at most six. Removing maximum independent sets successively from a hypothetical 7-chromatic counterexample therefore removes at least $5,4,4$ vertices while leaving a graph still needing four colours. The remainder has at least ten vertices unless there was a nine-vertex obstruction, which already forces order at least 27.
