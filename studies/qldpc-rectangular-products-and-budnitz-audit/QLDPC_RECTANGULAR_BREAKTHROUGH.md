# How changing the rectangular checks raises the distance

Two weight-six lifts give **[[6660,740,25]]**, with score 625/9. At weight eight, **[[6448,1616,26]]** scores 5252/31. Both distances follow from explicit logical operators and exhaustive exclusions. The key change was to double the number of rows and columns of the base matrix.

In the original weight-six family the highest score is 16928/279. A rank loss of five per sector lets **[[2790,320,23]]** attain it. A separate family of much longer cyclic products reaches 82.87277 at weight six and 171.90123 at weight eight. Neither threshold has been reached here at 1,600 qubits or fewer.

## What the numbers mean

A binary CSS code uses two check matrices, X and Z. Rows are checks and columns are qubits. The matrices satisfy $XZ^T=0$ over the two-element field. A Z logical is an element of the kernel of X outside the row space of Z. Interchanging X and Z defines the other sector. The distance in each sector is the least number of occupied qubits of such a word.

The score is $kd^2/n$, where $n$ counts physical qubits, $k=n-\operatorname{rank}X-\operatorname{rank}Z$ counts encoded qubits, and $d$ is the smaller distance. Each row below gives the common sector distance and the rank of each matrix separately. A score of 12 is the reference value.

## New constructions

| w | Period | n | k | Rank each | dX = dZ | Exact score | Score |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 155 | 2790 | 320 | 1235 | 23 | 16928/279 | 60.67384 |
| 6 | 185 | 6660 | 740 | 2960 | 25 | 625/9 | 69.44444 |
| 6 | 185 | 6660 | 740 | 2960 | 25 | 625/9 | 69.44444 |
| 8 | 403 | 6448 | 1616 | 2416 | 26 | 5252/31 | 169.41935 |
| 6 | 31 | 192200 | 1800 | 95200 | 84 | 63504/961 | 66.08117 |
| 6 | 29 | 329672 | 1568 | 164052 | 132 | 69696/841 | 82.87277 |
| 8 | 37 | 887112 | 2738 | 442187 | 224 | 12544/81 | 154.86420 |
| 8 | 37 | 887112 | 2738 | 442187 | 236 | 13924/81 | 171.90123 |

## Replay of the thirteen input codes

| w | Period | n | k | Rank each | dX = dZ | Exact score | Score |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 55 | 990 | 110 | 440 | 22 | 484/9 | 53.77778 |
| 6 | 84 | 1512 | 168 | 672 | 23 | 529/9 | 58.77778 |
| 6 | 85 | 1530 | 170 | 680 | 23 | 529/9 | 58.77778 |
| 6 | 86 | 1548 | 172 | 688 | 23 | 529/9 | 58.77778 |
| 6 | 87 | 1566 | 174 | 696 | 23 | 529/9 | 58.77778 |
| 6 | 88 | 1584 | 176 | 704 | 23 | 529/9 | 58.77778 |
| 8 | 189 | 1512 | 382 | 565 | 24 | 3056/21 | 145.52381 |
| 8 | 193 | 1544 | 390 | 577 | 24 | 28080/193 | 145.49223 |
| 8 | 194 | 1552 | 392 | 580 | 24 | 14112/97 | 145.48454 |
| 8 | 196 | 1568 | 396 | 586 | 24 | 7128/49 | 145.46939 |
| 8 | 197 | 1576 | 398 | 589 | 24 | 28656/197 | 145.46193 |
| 8 | 198 | 1584 | 400 | 592 | 24 | 1600/11 | 145.45455 |
| 8 | 200 | 1600 | 404 | 598 | 24 | 3636/25 | 145.44000 |

Every check has weight w. In the original weight-six family each sector has $6P$ columns of weight two and $12P$ of weight three. Each original weight-eight column has weight three. The two polynomial matrices have shapes $8\times18$ and $3\times8$. [All shifts and the expansion](src/python/replay.py) and [both sector witnesses](data/witnesses.json) use zero-based indices.

## The pairing condition

Entry $(j,s)$ of a base row at translate $r$ checks $jP+(r+s\bmod P)$. The Z rows are reflected X rows under $D(j,x)=(\pi(j),h_j-x)$ modulo P. Involutivity requires $\pi^2=1$ and $h_{\pi(j)}=h_j$. Then D exchanges the two kernels and the two row spaces. Since it preserves weight, $d_X=d_Z$.

For entries $(j,s)$ and $(l,t)$ of two X rows, an overlap with the reflected second row occurs when $j=\pi(l)$ and $r+u=h_l-s-t$ modulo P. Pair the matching entries by equal values of that last residue. Every translated overlap is then even. Conversely, every residue occurs as $r+u$, so even multiplicities are necessary.

Reflection by itself cannot imply commutation. At period one, take the identity permutation and rows on $\{0,1\}$ and $\{0,2\}$. Their overlap is odd. The [formal proof](lean/Pairs.lean) supplies the pairing hypothesis and proves both input families satisfy it symbolically. The construction uses the [pair-partition method](https://arxiv.org/abs/2607.14091) on the occupied columns of sparse rectangles.

## Why the three-row bound holds for cyclic lifts

Work over $R=\mathbb F_2[t]/(t^P-1)$. Use entries $t^{-s}$ for the map from qubits to checks, since a qubit at offset x fires at $x-s$. A stabiliser space is the translated row module of the other matrix, with the corresponding adjoint convention.

Choose a largest nonzero minor $\Delta$ of size r on rows I and columns J. For each other column j form the cofactor vector of the restriction to I and $J\cup\{j\}$. Each selected row kills it by expansion with a repeated row. Every other row kills it by maximality of r. The weight is at most $(r+1)!$ for monomial entries.

Projection onto the columns outside J produces the vectors $\Delta e_j$. If all these cycles were stabilisers, the projected stabiliser module, generated by at most three rows, would contain $(\Delta R)^{8-r}$. Every submodule of a three-generator module over R needs at most three generators. Pull it back to the free module of rank three over the polynomial ring, a principal ideal domain, and map a basis forward.

But $\Delta R$ is isomorphic to the polynomial ring modulo $(t^P-1)/\gcd(\Delta,t^P-1)$. Reduce this abstract module by any irreducible factor of that nonconstant polynomial. The direct sum needs at least $8-r\ge5$ generators. This contradiction proves a nontrivial logical exists in each sector, even at repeated roots.

Thus every cyclic three-by-eight monomial CSS pair has $d\le24$. With $k=2P+4$ the score is at most $144+288/P$, below 150 for $P>48$. The rate assumption matters for the score. The proof of nontriviality uses the cyclic coefficient ring. It gives no universal bound on sparse quantum codes.

The [minor scan](results/search_cofactors.jsonl) tests row-space membership separately. All 70 four-column choices are logical of weight 24 in each input of weight eight. At weight six there are 48,620 choices, 1,816 zero vectors and 45,158 logicals per input. The minimum positive permanent sum is 30, the least logical cofactor weight is 28, and a smaller logical exists.

## A stronger obstruction for the original weight-six family

The least logical cofactor of weight 28 would allow a score of $784/9$ at rate $1/9$. This bound uses only the vectors from minors. A shorter vector survives every choice of the four shifts.

The function `cap` lists 23 terms $(j,r)$ with integer linear forms in the shifts. Group the terms of each syndrome by the coefficient vector of $r-s$. Every group has even size, before any modular reduction. The word on every copy of blocks 1, 2 and 9 meets each Z check evenly and the 23 terms oddly. The 23 terms therefore give a nontrivial Z logical after cancellation at every period. D gives the X bound.

A rank drop could still raise the rate. The following calculation resolves this issue for the four-parameter family. First divide the period and shifts by their common divisor. Each residue class gives an identical component, with D possibly exchanging their labels. Repetition leaves the rate and distance unchanged. Write P for the reduced period.

For rank use $t^s$ in place of $t^{-s}$ by the automorphism $t\mapsto t^{-1}$. Call the four monomials $B,C,y,E$ in parameter order. The minor on rows 0 through 6 and columns $0,1,2,3,4,6,7$ is B, a unit. Clearing those seven pivots leaves a final row whose entries are the eleven augmented minors divided by B. The rank loss on each side equals the binary dimension of R modulo the ideal of those minors.

In that quotient put $U=By^2/C$, $f=1+y+y^2$ and $g=1+y+y^3$. Appending columns 5, 15, 13 and 10 in turn gives the equations below. The [Laurent calculation](src/python/rank_defect.py) expands the determinants independently.

$$
1+U+B^2y^2=0,\qquad U=Bf,\qquad
1+y=B y^2g,\qquad E(1+U+By)=1+Uy^2.
$$

Multiply $1+Bf+B^2y^2=0$ by $y^2g^2$ and substitute for $By^2g$. The result factors as $yf(1+y+y^3+y^4+y^5)=0$. Both y and f are units. The quintic is irreducible since it has no linear or irreducible quadratic factor. Its root has order 31.

If the quotient is nonzero it thus contains a copy of the field with 32 elements. The third equation fixes B since g is nonzero there, and $C=By^2/U$. Also $1+U+By=By(1+By)$ is a unit because $(1+By)^2=U$. This determines E. Substituting in all eleven minors gives the exponents $(25,23,1,18)$ to base y.

Normalisation expresses t as a product of powers of these four units, so the whole quotient is that field. No extra multiplicity is possible even at even P. A drop occurs precisely when $31\mid P$, the third shift is nonzero modulo 31 and the four shifts modulo 31 are proportional to the displayed vector. Sufficiency follows by sending t to the power of y inverse to the third shift modulo 31.

Consequently $k=2P$ or $2P+10$. In the second case relabel residues by a unit so that the third shift is 1 modulo 31. At periods 31 and 62, [explicit checks](results/rank_defect.txt) give logicals of weight at most 10 and 20.

At period 93 the 80 nonzero residue tuples modulo three pair under negation. Keep the tuple whose last nonzero entry is one. This negation fixes the residues modulo 31 by choosing a multiplier equal to one there and minus one modulo three. [All 40 representatives](results/defect93.txt) have logicals of weight at most 22.

At period 124 the four shifts modulo four must include an odd entry. This leaves $4^4-2^4=240$ tuples. [Each has a logical](results/defect124.txt) of weight at most 22. The program checks each listed support by elimination. The reductions modulo 31 and the coprime factor together determine each shift by the Chinese remainder theorem.

For $P\ge155$ the score is at most $(529/9)(1+5/155)=16928/279$. All four smaller exceptional periods give strictly less by the bounds above. The generic rate gives at most $529/9$.

Equality occurs for $P=155$ and $(b,c,d,e)=(25,147,1,80)$. Both ranks are 1,235. The [last search](results/defect155.txt) exhausts 169,414,365 nodes through weight 22. The [23-term logical and its reflection](data/optimal.json) attain the bound. This proves the optimum within this four-parameter cyclic family.

## Two sheets remove the weight-24 obstruction

Start from the weight-eight shifts and subtract $h_j$ in the first column of each pair. This change of coordinates absorbs the phase of the reflection. Write the new shifts as $a_{ij}$. A base edge now sends sheet t and residue r to

$$
(t\mathbin{\mathrm{xor}}s_{ij},\ r+a_{ij}+(-1)^t(u_{ij}q+v_{ij}z)).
$$

The [integer tables](src/cpp/search_twists.hpp) supply $s,u,v$. Reflection swaps paired columns, keeps the sheet and negates the residue. The [audit](src/python/search_audit.py) pairs full coefficient vectors, so the construction commutes for arbitrary integer shifts. The extra sign permits a return along a closed walk to change the residue.

The first search drew 550,000 parameter vectors for three weight-six and two weight-eight tables, including 100,000 draws with a dihedral factor. For those lifts the Chinese remainder map splits off a cyclic factor. The second cyclic coordinate changes sign on the other sheet, giving right multiplication in a dihedral group. The audit checks two noncommuting edge actions.

A repeated transition between check vertices through distinct qubits produces a four-cycle. The screen discarded these and ranked the rest by collisions of short walks. The [first search table](results/search.jsonl) records one choice per batch. Its counts describe the screen. Distance requires a separate calculation.

For each old four-column cofactor, label its 24 terms by permutations. Swapping the first slot with a row slot gives the cancelling partner in that row. Start on either sheet at residue zero. Every prescribed cancellation forces the next sheet and residue. A contradiction on a closed walk rules out that particular pattern.

Across the selected weight-eight candidates, none of the 5,600 starting patterns propagated consistently. This alone gives no distance bound. At weight six two tables admit different [symbolic 23-term logicals](data/search_obstructions.json), even though the original prescribed cancellations fail.

### Two weight-25 logicals

Use table one at period $185=5\cdot37$. The doubled base has 16 rows and 36 columns. Each sector has 2,220 columns of degree two and 4,440 of degree three. Plant a word by choosing five columns and a coset of $\langle37\rangle$ in each. A row kills the word if the incident cosets, shifted back by the edge labels, cancel in pairs modulo 37.

| Choice | Parameters $(b,c,d,e,u,v)$ | Columns | Coset representatives |
|---|---|---|---|
| [First](data/search_witness6.json) | 86,164,135,75,180,3 | 2,4,19,27,28 | 0,32,5,17,1 |
| [Second](data/search_witness6-b.json) | 78,170,98,72,126,107 | 2,9,10,27,28 | 0,13,19,4,35 |

For the first choice impose $b+d+e=c-2d+u=0$ modulo 37. The coset representatives are $(0,u,u-d-v,u+d+e-v,e)$. For the second impose $b+3d+e=c+u=0$. Now use $(0,-d,u-v,u+d+e-v,e)$.

The [second screen](src/cpp/orbits.cpp) tested 60,000 vectors in six batches with these and four other pairs of constraints. The [output](results/orbits.txt) gives batch number, count surviving the four-cycle filter, two walk counts and the six chosen shifts. Batches 2 and 3 produced the two presentations.

Each Z word has weight 25. Reflect it to get the X word. Take all residues in blocks $1,6,13,29,30$ for the first X test and in $0,7,12,28,31$ for the second. These tests kill every X stabiliser and pair oddly with the X words. Reflect the tests for Z.

The [walk count](src/python/search_witness6.py) distinguishes the presentations. Over the integers, $\operatorname{tr}((XX^T-6I)^5)$ is 2,765,750 for the first and 2,749,100 for the second. Relabelling rows and columns preserves this count. Equivalence under general changes of generators remains open.

### An exact weight-26 logical

Use table zero, period 403, and the ordered parameters $(59,66,299,330,333,176,395,96)$. In the doubled column numbering, columns 0 and 6 meet exactly the same three rows, numbered 0, 2 and 4. Their shift differences are 66, −58 and 35. Each equals 4 modulo 31.

In column 0 take the subgroup generated by 31. In column 6 take its translate by 4. Both have size 13. At each check the two sets of fired residues agree and cancel. This gives a Z word of weight 26. Its reflected X partner and the two odd-intersection tests are in the [signed lift certificate](data/search_witness.json).

The [11,440 seven-column choices](results/search_cofactor_403.json) give 48 zero and 11,392 logical cofactors. The minimum logical cofactor weight is 52. The minimum positive permanent sum is 56. The cofactor on columns $0,1,3,5,8,10,12$ pairs oddly with the X word. This proves nonmembership in the X stabilisers. Reflection supplies the other test.

### Why the distance search is exhaustive

Among minimum Z logicals choose the lexicographically first sorted support. Translation places offset zero in its earliest occupied block. Try that root in every block and forbid all earlier blocks. A proper nonempty subset cannot have zero syndrome. A logical subset contradicts minimality, while removing a stabiliser subset would give a shorter logical.

An odd check needs an available qubit. Branch on the first such qubit used by the completion and forbid earlier alternatives. Maintain a collection of odd checks with pairwise disjoint available supports. Each consumes at least one distinct future qubit. Other odd checks can wait. The excess of remaining weight budget over the collection size is the slack.

Choosing a qubit in a packed check removes that check. Its other endpoints either cancel deferred checks or become odd. New endpoints with no available contact with the remaining packing can join it together. They shared only the just-forbidden qubit, since the program checks that two rows meet at most once. Each newly packed endpoint costs one unit of slack.

The mask test treats even some blocked contacts as possible. This weakens pruning safely. With no slack both endpoints need a possible contact, cancellation or absence. With one unit at least one does. The solver also skips supports containing more than half a stabiliser row. Toggling that row would reduce weight.

At half overlap, omitting the least qubit of the stabiliser would make its toggle lexicographically earlier. Any further overlap would already make it lighter. These rules keep at least the chosen minimum. At zero syndrome, exact binary elimination checks membership.

The [thirteen exclusions](results/distance.txt) visited 6,838,477,804 nodes. Columns of weight three force even cycle weights by summing the check equations. The weight-eight searches can therefore stop at 22 for a claimed minimum of 24. The 6,448-qubit searches reached 24 with 1,349,891,955 nodes for Z and 1,255,233,631 for X. Both had zero leaves.

The two period-185 exclusions through weight 24 visited [1,867,145,418](results/search_distance6.json) and [1,791,345,793](results/search_distance6-b.json) nodes. Neither produced a leaf. Reflection carries each exclusion to the other sector. The period-403 lift has column degree three in each sector, so weight 25 is impossible by parity.

In the thirteen-row log, fields give n, k, d, period, node count, leaf count, weight limit, first logical weight and completion status. A first weight of $-1$ means no logical occurred through the limit. The exceptional-period logs give the tuple number, four shifts, node count, first weight and any resulting support.

## Longer examples from cyclic layers

Use the [hypergraph product](https://arxiv.org/abs/0903.0566) of a square sparse matrix H with itself. Let $m=LP$ and index H by a layer modulo L and a residue modulo P. A classical word consists of L binary vectors of length P. Let T rotate by one. The checks impose $x_{i+1}=A_i x_i$ cyclically, with

$$
A_i=T^{a_i}+T^{-a_i}+\epsilon I.
$$

Take $\epsilon=0$ at weight six and 1 at weight eight. The [layer lists](data/products.json) use 10 or 14 layers at weight six and 18 at weight eight. Each factor row and column has weight $3+\epsilon$. Reordering the factors preserves their product but changes the weights of intermediate states. This gives distances 224 and 236 at the same length.

### Why these are monomial pair partitions

Use two squares of $m^2$ qubits each. Label one by bit pairs and the other by check pairs. Row $(i,j)$ of X contains $(a,j)$ in the first square when $H_{ia}=1$ and $(i,b)$ in the second when $H_{bj}=1$. Transpose both squares to obtain Z. The only overlaps with Z row $(b,a)$ are the two displayed points, present together when $H_{ia}H_{bj}=1$. Each column has weight $w/2$ per sector.

Translate the first residue by r and the second by $-r$. Each block fixes the square, both layers and the residue sum s. Its offset is the first residue. Transposition swaps layer labels and sends that offset to s minus itself, exactly the desired D. Within one row, different neighbours have different layers or residue sums. Each nonempty block is therefore a single permutation.

The base dimensions are $L^2P$ by $2L^2P$. The [binary expansion](src/python/products.py) checks every difference multiplicity with an inverted list of occupied columns, expands every row, checks the logical against all rows and counts the row and column weights.

### Dimension and distance

Write a Z word as a pair of binary matrices $(U,V)$. The cycle condition is $HU=VH$. Boundaries, the sums of Z checks, have form $(WH,HW)$. Write $r=\dim\ker H$. The map from W to boundaries has kernel of dimension $r^2$ because W must factor through the cokernel of H into its kernel. Thus each check rank is $m^2-r^2$, giving $k=2r^2$.

A cycle induces a map U on the kernel and a map V on the cokernel. If both vanish, define $W(Hx)=Ux$, which is well defined because U kills the kernel. Then $HW=V$ on the image of H. On a complementary basis choose W by lifting each V value through H, possible because V maps into the image. This constructs a boundary.

A nontrivial cycle therefore has either $Uc\ne0$ for some $c\in\ker H$, or $b^TV\ne0$ for some $b\in\ker H^T$. Each output belongs to the corresponding kernel and weighs at most the original word. Hence the smaller classical distance bounds the quantum distance from below.

For a minimum classical word c, take a coordinate j in its support. Use $(ce_j^T,0)$ for the forward kernel or $(0,e_jc^T)$ for the transpose kernel. Its reflected partner intersects it only at $(j,j)$, so both logicals attain the smaller classical distance.

### Exhausting the classical kernels

The [enumerator](src/cpp/layers.cpp) applies the full product of the $A_i$ to every coordinate vector. At weight six it sends x to $x+\operatorname{parity}(x)\mathbf1$. At weight eight it fixes x. The factors commute and are symmetric, so the reverse product has the same action. The forward seed is $x_0$. For the transpose start at the last layer and apply the factors in reverse order.

Thus each kernel has dimension $P-1$ at weight six or P at weight eight. Rotation preserves total weight. At weight eight, complementing the seed complements each layer and changes weight d to $LP-d$. It suffices to enumerate one seed of each complementary pair and charge both weights. The all-ones seed gives full weight.

For completeness, consider the least rotation of a nonconstant seed. It starts with zero. Keep a period p of the current prefix, initially one. The next bit must be at least the bit p places earlier. Otherwise shifting by p yields a smaller rotation. Copying keeps the period. Increasing a zero to one resets p to the new prefix length. The recursion tries both legal extensions.

At prime length the least nonconstant rotation is strictly smaller than every other rotation. It has no nonempty proper border. Indeed, writing such a word as $uv=zu$ would give $uv<uz$, hence $v<z$, but then $vu<zu$. Any terminal period smaller than P gives a border of length $P-p$. The final divisibility test therefore retains every least rotation.

The [enumeration counts](results/layers.txt) verify $P$ times the count equals $2^{P-1}-1$ in each run. This counts all nonzero even seeds for weight six or the smaller half by weight for weight eight, omitting zero. Each line gives w, P, L, seed count, direction, winning seed as an integer and minimum weight. A negative direction denotes the transpose.

## What the certificates establish

The [reflection proof](lean/Pairs.lean) treats all shifts symbolically for the two input families and proves the 23-term obstruction. The [signed certificates](lean/Twists.lean) test the expanded base shifts exactly. These proofs establish commutation and check the stated words against the opposite checks and a separating parity test.

The [product certificates](lean/Products.lean) check the four classical words, both quantum witnesses and the score inequalities on the stated parameters. The ranks, the reduction to classical distances and the exhaustive exclusions use the arguments and computations above. The formal proofs do not establish exhaustive lower bounds.

The [small cases](tests/oracle.py) compare 288 decisions with direct subset enumeration. They also reject a deliberately stronger pruning rule that misses a logical. The [mutation tests](tests/tamper.py) check altered parameters, supports and matrix entries.
