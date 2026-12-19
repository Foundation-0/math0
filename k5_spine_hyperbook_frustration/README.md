# Exact frustration of K₅-spine hyperbooks

## Statement

Let $G_m=K_5\vee mK_1$ for an integer $m\geq0$. For a signing $\sigma$ of its edges, write $\ell(G_m,\sigma)$ for the minimum number of negative edges obtainable by vertex switching. Define $F(G_m)$ to be the maximum of $\ell(G_m,\sigma)$ over all signings. Then

$$
F(G_m)=\left\lfloor\frac{80+25m}{16}\right\rfloor
-\mathbf{1}_{\{m\bmod 16\in\{0,11\}\ \lor\ m\in\{4,9\}\}}.
$$

Every signing satisfies $16\ell\leq80+25m$. The loss of one unit from the averaging bound persists in residues 0 and 11 modulo 16, with two further exceptions at $m=4$ and $m=9$, where the exact values are 10 and 18. For $m\geq10$ the formula gives $F(G_{m+16})=F(G_m)+25$. A signing with $80+25m-16\ell=1$ necessarily has a balanced spine and $m\geq25$.

## Proof

Fix a distinguished spine vertex and normalise its four spine edges and its edge to each page vertex to be positive by switching. There are then 64 possible spine signings and 16 page types. A switch on the four remaining spine vertices is represented by $i\in\{0,\ldots,15\}$. If $j$ is the four-bit type of a page and $w=\operatorname{wt}(i\oplus j)$, optimising the switch at that page costs $\min(w,5-w)$. Thus for a normalised spine signing $s$ and list of page types $p$, the minimum frustration is the minimum of the 16 costs $C(s,p,i)$ used in the formalisation.

Summing these costs over all 16 switches gives $80+25m$. There is also a local identity on the five neighbours obtained by xor with 1, 2, 4, 8 and 15. Writing $B(s,i)$ for the spine cost and $n_i$ for the number of pages of type $i$, the identity is

$$
\sum_{j\in N(i)} C(s,p,j)+3n_i=20+B(s,i)+8m.
$$

If every cost is at least $t$, the excesses $d_i=C(s,p,i)-t$ are nonnegative integers of total mass $80+25m-16t$. The local identity constrains the neighbour sums of $d$ modulo three. At the forbidden averaging targets the total excess is at most four. The finite rejection procedure excludes the requisite small excess vectors, and its general soundness theorem justifies each step that subtracts a single unit of excess from a neighbour. The same argument at total excess one forces the normalised spine signing to be zero, after which the local identity at $i=0$ yields $m\geq25$.

For the lower bound, 18 finite signings attain the formula at $m=0,\ldots,15,20,25$. Adding one page of each of the 16 types increases every switch cost by 25. The two extra seeds at 20 and 25 establish the first regular values in the residue classes of the two boundary exceptions, so induction by these uniform blocks covers every $m\geq0$.

## Verification

`K5SpineHyperbookFrustration.lean` formalises the finite switching model in Lean 4.36.0 with `Init` alone. Theorems `upper` and `lower` give the two bounds and `one` gives the unit-defect rigidity. All 13 theorems compile with warnings treated as errors and pass ordinary and fresh kernel replay. Their axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.

The independent exact integer verifier `verify.py` uses full ten-edge signings of the spine. It checks 108 seed and block-lift cases, ten edge-character identities across every signing and page type, and all 4,709 excess multisets at the four forbidden targets. Each of the three isolated execution modes produces identical output.
