# Counting diamonds in the $G_3$ certificate

For a tournament $T$ on $n\ge 7$ vertices, let $d_H(T)$ be the probability that a uniform subset of order $|H|$ induces $H$ up to isomorphism. For a family of tournaments of one order, take the combined probability.

A diamond is a cyclic triangle with a fourth vertex that beats the whole triangle or loses to it. Write $d_\diamond$ for the density of this family and $p_v=d^+(v)/(n-1)$ for the fraction of vertices beaten by $v$.

With $\lambda=66534694309/829440000000$, every such $T$ satisfies
$$
d_{G_3}(T)+\lambda\,d_\diamond(T)
+\frac{144}{1000n}\sum_{v\in V(T)}(p_v-1/2)^4
\le \frac{7}{64}+O(n^{-1}).
$$
The error is uniform in $T$. The coefficient $\lambda$ is maximal for the pointwise comparison with the specified matrices. A single seven-vertex isomorphism class attains it.

## Tournaments, types and extensions

A tournament is an orientation of a complete graph with one arc on each pair. The target $G_3$ is the pivot tournament of [Sikora and Kuc, arXiv:2612.14000v3, §5.5](https://arxiv.org/abs/2612.14000v3), credited there with the $7/64$ lower bound (as recorded in #507). It has a pivot $0$ and six other vertices in the order $1,\ldots,6$, coloured alternately red and blue starting with red. Same-colour pairs point forward in that order and mixed pairs point backward. The pivot beats red and loses to blue.

The colours specify the target's arcs. Induced densities and all flags use the resulting uncoloured tournament. On vertices $0,\ldots,k-1$, the bit at $b(i,j)=j(j-1)/2+i$, for $i<j$, is one when $i$ beats $j$.

For an ordered list $u_0,\ldots,u_{k-1}$ of distinct vertices in a larger tournament, the bit at $b(i,j)$ in the induced word is the original bit at the unordered pair $\{u_i,u_j\}$, complemented if $u_i>u_j$. The canonical mask of a tournament is the least integer among its words in every vertex order. The pivot construction has canonical mask $99328$.

A seven-vertex model $M$ is one isomorphism class of tournaments of order seven, represented by its canonical mask. For $t\in\{1,3,5\}$, a type is a tournament on the labelled vertices $0,\ldots,t-1$. Take the canonical type masks in the table below. Their labels are then fixed in every extension.

A flag is a tournament on $\ell=(7+t)/2$ vertices with that labelled type on the first $t$ vertices. Its class allows permutations of the other $k=\ell-t$ vertices and fixes every root label.

| Root size $t$ | Flag order $\ell$ | Type masks | Flags per type |
| --- | --- | --- | --- |
| 1 | 4 | $0$ | 12 |
| 3 | 5 | $0,2$ | 64 |
| 5 | 6 | $0,2,8,9,64,65,66,67,72,80,81,200$ | 32 |

To recover the flag order within a block, enumerate all $\ell$-vertex words with their first $\binom t2$ bits equal to the type mask. Replace each word by the least word under the $k!$ orders fixing the root. List the distinct results in increasing order. At $t=1$ the list is $0,1,2,3,8,9,10,11,16,17,19,27$.

For a type $\sigma$, order all seven vertices of $M$ uniformly. Use the first $t$ vertices as the labelled root. Extend it by the next $k$ vertices for the first flag, then by the final $k$ vertices for the second. Let $C^\sigma_{ij}(M)$ count orders that give flags $i,j$, counted as ordered pairs.

An order with a different induced labelled root contributes zero to this block. The product is $C^\sigma_{ij}(M)/5040$. The factor $5040$ counts all orders, including orders with a root mismatch.

## Integer matrices and normalized slack

The [integer certificate](CERTIFICATES.json) contains all fifteen matrices $Z^\sigma$, given as full rows in the type and flag order above. The rational matrices are $Q^\sigma=Z^\sigma/D$, with $D=518400000000$. Let $\mathbf 1_{G_3}(M)$ indicate the target class. Define

$$
 A_M=5040D\,\mathbf 1_{G_3}(M)+\sum_{\sigma,i,j}Z^\sigma_{ij}C^\sigma_{ij}(M),
 \qquad
 r_M=7(5040D)-64A_M.
$$

The normalized slack is

$$
 s_M=\frac{r_M}{64\cdot5040D}
     =\frac7{64}-\mathbf 1_{G_3}(M)
      -\sum_{\sigma,i,j}Q^\sigma_{ij}\frac{C^\sigma_{ij}(M)}{5040}.
$$

The common slack denominator is $167215104000000000$. Each certificate record under `models` gives in order the canonical mask, the automorphism count, the diamond count $c_M$, and $r_M$.

### Exact positivity checks

A real symmetric matrix is positive semidefinite when its quadratic form is nonnegative at every real vector. With current first diagonal entry $a>0$, write the remaining column as $u$ and the remaining square as $B$. For a scalar $x$ and a vector $y$,

$$
 ax^2+2x u^\top y+y^\top B y
 =a(x+u^\top y/a)^2+y^\top(B-uu^\top/a)y.
$$

Thus the form is positive semidefinite precisely when the smaller form with matrix $B-uu^\top/a$ is. A negative diagonal produces a negative form on a coordinate vector. If $a=0$ and $u\ne 0$, choose $y$ with $u^\top y\ne 0$ and vary $x$ to obtain a negative form.

If $a=0$ and $u=0$, delete that row and column. The count of positive pivots is the rank because the change of variables in the displayed identity is invertible.

The first verifier applies this elimination by exact rational arithmetic after checking symmetry. The second verifies symmetry and uses fraction-free elimination. If the active integer matrix is $dS$, with $S$ the current Schur complement and $d>0$, write its pivot as $a$, column as $u$, and remaining square as $B$.

The new Schur complement is $B/d-uu^\top/(da)$. Multiplication by $a$ gives $(aB-uu^\top)/d$, the next active integer matrix. The verifier starts with $d=1$, checks each division for zero remainder, and takes the next $d$ to be $a$. A null row is deleted without changing $d$. This gives independent exact checks on the same forms, including their singular directions.

In type order the ranks are $8,46,46,23,32,32,32,23,32,32,32,23,32,32,23$. Dividing by $D>0$ preserves positivity. For the one-root block let $w_i=3$ if the root wins or loses all three games in flag $i$ and $w_i=-1$ otherwise. This depends only on the flag class. Both verifiers also certify the rank-eight matrix

$$
 1000Z^{(1,0)}-Dww^\top \succeq 0.
$$

Equivalently $Q^{(1,0)}\succeq ww^\top/1000$, where the order of two matrices means that their difference is positive semidefinite.

### Exhaustive rational calculation

Start with the least unvisited word in $[0,2^{21})$. Compute all $7!=5040$ images of the word. Its distinct images form its orbit, which may be marked visited because the set of orders is a group. If $a$ orders fix the word, every image occurs $a$ times.

Indeed, the orders sending the word to a fixed image are obtained by composing one such order with each of the orders fixing the word. Both verifiers check the actual multiplicities, the minimum word, disjointness of the orbits, and complete coverage.

One calculation generates each signed bit permutation explicitly, using three tables of seven bits to apply it. It counts projected two-flag words over the full list of images. The other generates a walk through all orders by adjacent swaps. When inserting the largest label into the walk on smaller labels, move it from right to left for the first smaller order, from left to right for the next, and alternate.

At the end of each traverse the next swap of smaller labels is adjacent. The second verifier checks the order walk against the full permutation set. It swaps the two sets of incident bits and flips the arc joining the swapped labels. It builds flag products from distinct images using their verified common multiplicity $a$ and projects each extension separately.

Both calculations construct their own flag tables and use only integers to accumulate $A_M$ and $r_M$. One identifies diamonds by the sorted outdegrees $(0,2,2,2)$ and $(1,1,1,3)$. In either list the vertex of degree zero or three leaves a triangle of equal remaining outdegrees, so the triangle is cyclic.

The other tests directly for a constant orientation to the three vertices of a cyclic triangle. There are 16 labelled diamond words on four vertices. Both calculations check every four-set of every canonical model.

The 456 canonical masks partition all $2097152$ labelled words. For every model the calculations check $r_M\ge 0$ and $125s_M\ge\mathbf 1_{\{c_M>0\}}$. There are ten zero slacks, and $r_M=0$ holds precisely when $c_M=0$.

A tournament is diamond free precisely when every in-neighbourhood and out-neighbourhood is transitive. A cyclic triple within either neighbourhood gives a diamond. A tournament without a cyclic triple is transitive, since $u\to v\to w$ forces $u\to w$.

The certificate includes a checksum of the ordered product counts. Its byte stream uses one compact JSON line per canonical mask in ascending order. Each line contains the mask and the list of nonzero entries $[4096b+64i+j,C_{ij}^\sigma]$ in increasing key order, where $b$ is the zero-based block number.

Both calculations build these counts from scratch. The pure mathematics modes omit the stored model and summary receipts and the product checksum. They use the matrix entries as inputs and check the mathematical claims directly.

## Uniform four-subset averaging

For fixed $M$, its induced diamond density is $c_M/\binom74=c_M/35$. Now take a uniform seven-set in $T$ and then a uniform four-set inside it. A given four-set is inside $\binom{n-4}{3}$ seven-sets. Its selection probability is

$$
 \frac{\binom{n-4}{3}}{\binom n7\binom74}=\frac{1}{\binom n4}.
$$

Consequently $\mathbb E[c_M]/35=d_\diamond(T)$. The pointwise bound $s_M\ge\lambda c_M/35$ implies $\mathbb E[s_M]\ge\lambda d_\diamond(T)$.

For all models with $c_M>0$ the verifiers check $35s_M/c_M\ge\lambda$, by rational comparison. They enumerate all classes giving equality. The only canonical mask at equality is $34961$, with automorphism count one. Its diamond sets in canonical labels are

$$
 \{0,1,2,6\},\quad\{1,2,3,6\},\quad\{1,2,4,6\},\quad\{1,2,5,6\}.
$$

The mask differs from the target mask, so the target term in $A_M$ vanishes. The table gives the nonzero contractions $\sum_{ij} Z^\sigma_{ij}C_{ij}^\sigma$.

| Root size | Type mask | Integer contraction |
| --- | --- | --- |
| 1 | 0 | $20793027200760$ |
| 3 | 0 | $-83359921112064$ |
| 3 | 2 | $71709570791424$ |
| 5 | 0 | $-83316258415872$ |
| 5 | 8 | $-30933652743936$ |
| 5 | 64 | $325273154205312$ |
| 5 | 72 | $-17192183665536$ |
| 5 | 81 | $58841773788672$ |

These terms sum to $A_M=261815510048760$, giving $r_M=1532959356879360$. The ratio is then

$$
 \frac{35}{4}\frac{1532959356879360}{167215104000000000}
 =\frac{66534694309}{829440000000}
 >\frac2{25}=\frac{10}{125}.
$$

Subtracting $2/25$ gives $179494309/829440000000>0$. A larger coefficient would fail on this model with the same matrices.

## The conditional contrast and the host inequality

Sampling a uniform seven-set followed by a uniform order is equivalent to sampling an ordered injection of seven labels into $T$. For each type $\sigma$, first condition on the ordered root. If the root matches the type, let $f_i$ be the probability of flag $i$ when an ordered injection of $k=(7-t)/2$ additional vertices is chosen uniformly from the $n-t$ nonroot vertices.

Two independent such injections have mean matrix entry $f^\top Q^\sigma f$. Conditional on the injections being disjoint, their ordered concatenation has the law used for $C^\sigma/5040$.

The independent injections meet with probability at most $k^2/(n-t)$. This is a union bound over the $k^2$ cross pairs of positions, each pair matching with probability $1/(n-t)$. Put $K_\sigma=\max_{i,j}|Q^\sigma_{ij}|$.

Removing the intersection case changes the mean by at most $2K_\sigma k^2/(n-t)$, by writing the original mean as a mixture of the means on the disjoint and intersection cases. The same bound holds after multiplying by the indicator of a matching root and averaging over roots.

Each independent mean is nonnegative, and the one-root block gives at least $(w^\top f)^2/1000$ at every root. At a root $v$, write $N=n-1$ and $a=d^+(v)$. With a single injective extension of length three the exact conditional contrast mean is

$$
 \mu_v=w^\top f
 =4\frac{\binom a3+\binom{N-a}{3}}{\binom N3}-1.
$$

The two binomial terms count triples consisting entirely of wins or entirely of losses. With three independent draws with replacement, the mean is

$$
 m_v=4\{p_v^3+(1-p_v)^3\}-1=12(p_v-1/2)^2.
$$

To see the identity, $p^3+(1-p)^3=1-3p+3p^2$, and multiplication by four and subtraction of one gives $3-12p+12p^2$.

The law without replacement is the law with replacement conditioned on distinct draws. A repeated draw has probability at most $3/N$. The contrast takes values in $[-1,3]$, so the mixture argument gives $|\mu_v-m_v|\le 12/N$. Both means have absolute value at most three, and therefore $|\mu_v^2-m_v^2|\le 72/N$.

The independent extension pair squares $\mu_v$, and $m_v^2=144(p_v-1/2)^4$. The root for $t=1$ is uniform and always matches its type, giving the factor $1/n$.

Average the slack identity over the uniform seven-set and use the lower bound on the mean slack. The mean target indicator is $d_{G_3}(T)$. The flag terms have the lower bounds just proved, so the displayed stability inequality holds with an error no greater than

$$
 \sum_\sigma \frac{2K_\sigma((7-t_\sigma)/2)^2}{n-t_\sigma}
 +\frac{72}{1000(n-1)}.
$$

Every matrix and flag size is fixed, giving the claimed uniform $O(n^{-1})$.

## Sharpness of the unpenalized density and scope

The $7/64$ lower value is credited to Sikora and Kuc above; the carousel-limit identification in the earlier report uses [Coregliano, arXiv:1503.04124v2, Lemma 3.2](https://arxiv.org/abs/1503.04124v2). For the lower value, sample $n$ independent uniform points on a circle and orient each pair from a point to those in its next open semicircle. Antipodal or coincident samples have probability zero. Order a set of seven sampled points by angle modulo a half turn. Each then has an independent fair bit for its choice of half.

Pairs of equal bits point forward in the order and pairs of opposite bits point backward. Number the binary words by reading the bit at position $i$ with weight $2^i$. The integers yielding the target orbit are

$$
 10,21,34,40,43,46,58,69,81,84,87,93,106,117.
$$

Thus the expected target density is $14/128=7/64$. At each $n$ some tournament has density at least this expectation. The upper inequality implies that the limiting maximum target density equals $7/64$.

The earlier study [merged #507, *Exact-rational flag-algebra certificates for small tournaments*, Section 1](https://github.com/Foundation-0/math0/blob/3b1e001de7378fb998bbaa77d67749af946a9642/studies/tournament-flag-algebra-certificates/REPORT.md), dated 30 December 2026, established the same unpenalized value, the contrast term, and the diamond coefficient $1/125$. Section 1 already publishes minimum nonzero slack $66534694309/7257600000000$. The minimizer (canonical mask 34961) has four diamond four-sets out of $\binom{7}{4}=35$, so multiplying that published slack by $35/4$ gives exactly $\lambda=66534694309/829440000000$. Its $G_3$ certificate file has SHA-256 `4346c0b227d4ebf6370ef0f1abdfedd22bcf9476b177bbd305917008929757e3`.

The certificate here retains its target, root and flag order, all fifteen matrices, and the normalized slack on each model.

The incremental result is the pointwise accounting by diamond incidence rather than charging an indicator of a positive diamond count. It does not introduce new matrices or a new sharp inducibility value. Maximality here concerns the pointwise slack comparison for these fixed matrices. Global optimality of the diamond coefficient and uniqueness of finite extremizers remain outside this claim.

## Reproduction

The bundle uses the Python standard library on POSIX and requires Python 3.10 or later. The bundle check runs both exact calculations, the source and certificate mutations, the scanner controls, and the crash controls. Certificate bytes and the verification receipt are checked separately from the mathematical comparisons.

~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
~~~

Passing `--root` selects the bundle directory. Use `--write` in place of `--check` to regenerate the receipt and manifest after the live checks pass. The single-verifier mathematical modes are available independently.

~~~sh
python3 -I -B verify_flag_diamond.py --pure-math
python3 -I -B independent_oracle.py --math
~~~
