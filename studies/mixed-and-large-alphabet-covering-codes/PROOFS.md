# Two counting arguments for covering codes

Distance counts unequal coordinates. A list of $M$ centres covers if every word has distance at most $R$ from at least one centre. Repetitions are allowed.

## Mixed alphabets

Put $N=3^t2^b$ and $D=2t+b$. Write $m(x)$ for the number of centres covering $x$, $e(x)=m(x)-1$ for the excess, and $Af(x)$ for the sum of $f$ over the $D$ neighbours of $x$. We take $R\le D$.

A boundary point of a ball has type $i$ if $i$ of its $R$ differences from the centre occur in ternary positions. The volume of a ball and the sizes of its boundary classes are

$$
V=\sum_{i+j\le R}2^i {t\choose i}{b\choose j},
\qquad S_i=2^i {t\choose i}{b\choose R-i}.
$$

A point is active if exactly one centre covers it and that centre is at distance $R$. Let $B$ be the indicator of all other points.

### Two local counts

At an active point of type $i$, the unique centre covers $R+i$ neighbours. There are $R$ moves towards it and $i$ moves that change one wrong ternary symbol to another. A centre at distance $R+1$ covers exactly $R+1$ neighbours. Centres farther away cover none. Thus, for some nonnegative integer $j$,

$$
Ae(x)=R+i+(R+1)j-D\ \ge\ \delta_i,
\qquad \delta_i=(R+i-D)\bmod(R+1).
$$

Here the residue lies between zero and $R$.

Suppose instead that $m(x)\ge2$. For **each** boundary centre $u$ of type $i$ at $x$ we have $AB(x)\ge R+i$. Choose another covering occurrence $v$. If $v$ is strictly inside the radius, every neighbour remains covered by $v$. The $R+i$ moves that keep $u$ in range therefore suffice.

If both distances are $R$, take the $R$ moves towards $v$. These neighbours are interior points. For every ternary position where $u$ differs from $x$, take one further move. If $v$ agrees with $x$ there, move towards $u$. Otherwise use the other change in that position. It leaves both centres in range. These $i$ moves are distinct from the first $R$.

When all covering centres are interior, every neighbour is covered at least twice. In particular $AB(x)\ge R$ whenever $m(x)\ge2$. The formal proof of the two-centre count is in `duo` and `pairCount`.

### From local charges to an integer bound

Choose a nonnegative integer $k$. Charge a boundary incidence of type $i$ the amount

$$
w_i=\min(2\delta_i,k+i),\qquad
W=\sum_i w_iS_i,\qquad C=2(D+k-R).
$$

Write $P(x)$ for the total charge at $x$. Active points satisfy $P(x)\le 2Ae(x)$. A point covered only once in the interior has charge zero. At a point covered at least twice, each charge is at most $k+AB(x)-R$, a nonnegative quantity. Since $m(x)\le 2e(x)$ there, the three cases give

$$
P(x)+2Re(x)+2B(x)Ae(x)
\le 2Ae(x)+2ke(x)+2e(x)AB(x).
$$

On summing over $x$, reversal of a directed neighbour pair cancels the two terms containing $B$. Every centre contributes $W$, and $\sum_x e(x)=MV-N$. Thus `Mixed.excess` gives

$$
MW\le C(MV-N).
$$

For each selected row, $CV>W$. The bound is $\lceil CN/(CV-W)\rceil$. The proof checks the strict inequality at the preceding integer. The search tries $0\le k\le 2R$ and keeps the first maximiser. Beyond $2R$ the charges stay fixed and increasing $C$ cannot help.

For $K(12,2,2)$ the three boundary counts are $1,48,264$. With $k=2$ the charges are $0,2,4$, so $W=1152$, $V=340$ and $C=52$. The numerator $110539728$ exceeds $6688\cdot16528$ by 464. This rules out 6,688 centres.

### Earlier comparison

We also evaluate equation (10) of van Lint and van Wee, reproduced in Chapter 6 of [van Wee’s thesis](https://pure.tue.nl/ws/files/1995874/353803.pdf#page=113). Put $T_j=\sum_{\delta_i=j}S_i$. At a trial size $M$ with $E=MV-N\ge0$, set $L_j=\max(0,MT_j-E)$ and $L=\max(0,M\sum_{j>0}T_j-E)$.

Their test requires

$$
(D-R)E\ge
\max_{1\le h\le R}\left(L+\sum_{j=1}^R(\min(j,h)-1)L_j-(h-1)E\right).
$$

Increasing $h$ by one changes the expression by $\sum_{j>h}L_j-E$. This gives the same pivot as in their theorem. The column labelled `classical` is the first integer passing that test. Both arithmetic programs locate it independently. The new proof does not assume the comparison.

## Uniform alphabets

After fixing a prefix, regard each centre as a row needing $d$ further matches in $m$ remaining columns. A demand of zero suffices for every completion. A demand above $m$ cannot help. For an alphabet of size $s$, a certificate consists of a target $T$ and nonnegative costs $f(d)$ such that every covering list satisfies

$$
\sum_x f(d_x)\ge T .
$$

Each node starts with $T=f(0)$. Costs beyond the list are zero.

### Avoidance and restriction

A zero demand settles the inequality. To avoid a row needing one match, remove its symbol in every column. The remaining alphabet has size $s-1$ in each column. Relabel it separately in each position. If another row used a deleted symbol, assign it any remaining symbol there. This can only add matches on the restricted set.

Delete the avoided row and reduce the target by $f(1)$, with a floor at zero. This is `Uniform.branch`. With a single symbol the row itself pays the outstanding target. Otherwise, after $a$ deletions the alphabet size is $s=q_{\rm node}-a$ and the target is $T_a=T-af(1)$. Branches with $T_a\le0$ need no further proof.

When every demand is at least two, fix the next symbol in each of the $s$ ways. A row of demand $d$ has demand $d-1$ once and demand $d$ in the other $s-1$ cases. A certificate $(U,g)$ for one fewer column therefore proves the desired bound if

$$
sU\ge T_a,\qquad g(d-1)+(s-1)g(d)\le f(d)\quad(d\ge2).
$$

This is `Uniform.push`. Different deletion counts may use different certificates.

### Three columns

Draw an edge between two symbols in different columns when a row needing two matches contains the pair. Fix a triple of symbols. At each of its three vertices, let $x,y$ be the indicators of the two incident edges of the triple. Assign the vertex the value $3(x+y)-4xy$.

The three values sum to 6, 8 or 6 if the triple spans one, two or three edges. With no edge, a covering row must need three matches and agree with the entire triple. In this case its cost is at least $\lambda$ whenever $0\le\lambda\le f(3)$.

Fix a vertex whose degrees towards the other two columns are $u,v$. The sum of its values over triples through it is $3s(u+v)-4uv$. At least $\max(u,v)$ rows needing two matches contain that vertex. Write $b=f(2)$. For each branch the certificate supplies nonnegative integers $\lambda,t$ satisfying

$$
\lambda\{3s(u+v)-4uv\}\le 2b\max(u,v)+t
\quad(0\le u,v\le s),\qquad
2T_a+st\le2\lambda s^3.
$$

Let $H$ count the rows needing two matches and let $P$ be the total cost of the remaining rows. Summing the vertex inequality over $3s$ vertices counts each of those $H$ rows three times. Each row needing three matches can cover just one triple. Hence

$$
6\lambda s^3\le6P+6bH+3st,\qquad T_a\le P+bH .
$$

`Uniform.three` checks this argument. The formal proof enumerates both degrees. One arithmetic verifier uses the fact that the expression is affine in the smaller degree once the larger one is fixed.

### Restoring the prefix

The root has $m=R+1$ free columns. Write $p=n-m$. For a fixed centre, $\binom pj(q-1)^j$ prefixes differ from it in $j$ positions and leave demand $m-R+j$. Summing the root inequality over prefixes gives

$$
K_q(n,R)\ge\left\lceil
\frac{q^pT}{\sum_{j=0}^{p}\binom pj(q-1)^j f(m-R+j)}
\right\rceil .
$$

`Uniform.finalBound` computes the denominator by repeated restriction. A word is represented by a sequence of valid symbols. Only its first $n$ entries are inspected, so every finite word has a representative and every representative gives a finite word.

### Certificate data

In [the tree](data/tree.tsv) the path starts at `r`. Each subsequent digit is the number of rows avoided before fixing a symbol. Subtract the digit sum from $q$ to obtain the alphabet size on entry. Costs start at demand zero. For three columns the final field lists the pairs $(\lambda,t)$ in order of increasing deletion count.

A numerical linear programme suggested the weights. It fixed the root target at one and minimised the denominator using the displayed linear inequalities. We scaled the weights to integers and restored feasibility from the leaves upwards. A parent cost can be raised to pay all its children, and a target can be reduced to the smallest amount supported by its branches.

The certificates record the resulting integers. Their validity and the strict comparisons require no numerical solver or assumption of optimality.
