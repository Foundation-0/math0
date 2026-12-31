# Exact maxima for binary matrices with bounded triple intersections

Write $z(m,n;3,t)$ for the most ones in an $m$ by $n$ binary matrix in which each triple of distinct rows has ones together in at most $b=t-1$ columns. Columns may repeat. The following equalities hold for every integer $q\ge0$.

| Rows | Columns | Forbidden width | Maximum ones | Lean theorem |
|---:|---:|---:|---:|---|
| 6 | $20+15q$ | $5+3q$ | $78+60q$ | `family6` |
| 7 | $12+21q$ | $5+6q$ | $61+105q$ | `family12` |
| 7 | $13+21q$ | $5+6q$ | $65+105q$ | `family13` |
| 7 | $14+21q$ | $5+6q$ | $68+105q$ | `family14` |
| 7 | $15+21q$ | $5+6q$ | $72+105q$ | `family15` |

## Constructions

The C++ search tries column masks in increasing order within each run of prescribed weights. It rejects a column when it would give some triple its fifth hit. The six-row search starts with all 15 columns of weight four. The two shortest seven-row searches start with two copies of the same column of weight six. These choices restrict only the search for witnesses.

The table counts triples by their number of common columns. Each row accounts for every triple. No triple has more than four hits.

| Shape | 0 hits | 1 hit | 2 hits | 3 hits | 4 hits | Rectangles tested |
|---|---:|---:|---:|---:|---:|---:|
| 6 × 20 | 0 | 0 | 0 | 6 | 14 | 310,080 |
| 7 × 12 | 0 | 0 | 1 | 4 | 30 | 27,720 |
| 7 × 13 | 0 | 0 | 0 | 2 | 33 | 45,045 |
| 7 × 14 | 0 | 1 | 0 | 9 | 25 | 70,070 |
| 7 × 15 | 0 | 0 | 1 | 6 | 28 | 105,105 |

Append all columns of weight $m-2$, once each, and repeat this operation $q$ times. Each triple survives precisely when both omitted rows lie outside it. Each repetition adds $\binom{m-3}{2}$ hits per triple, $\binom m2$ columns and $(m-2)\binom m2$ ones. This proves all five lower bounds.

## A universal incidence bound

Let $d$ be a column weight and $E$ the total weight. Count each triple contained in each column to obtain $\sum_d N_d\binom d3\le b\binom m3$, where $N_d$ counts the columns of weight $d$. At a fixed row each incident column uses $\binom{d-1}{2}$ pairs of other rows. In total there are at most $b\binom{m-1}{2}$ such uses.

Set $w(0)=0$ and $w(d)=\lfloor\binom{d-1}{2}/3\rfloor$ for $d\ge1$. The inequality $6d\le20+d w(d)$ follows by checking $0\le d\le7$ and using $w(d)\ge6$ thereafter. Sum the row bounds after dividing by three and rounding down separately at each row. For all $m\ge3$, $n\ge0$ and $b\ge0$ this gives

$$
E\le B(m,n,b)=\left\lfloor
\frac{20n+m\lfloor (m-1)(m-2)b/6\rfloor}{6}
\right\rfloor .
$$

Deleting each row in turn counts every one exactly $m-1$ times. Therefore $(m-1)E\le m B(m-1,n,b)$ for $m\ge4$. With seven rows, $b=4+6q$ and $n=i+21q$ for $i=12,13,14$, the six-row bounds are respectively $53,56,59$ plus $90q$. Multiplication by $7/6$ and rounding down give the three claimed maxima.

## Six rows at the design threshold

Put $n=20+15q$ and $b=4+3q$. If a matrix exceeds the claimed maximum, erase ones until $E=4n-1$. This preserves the triple restriction. Since $20b=4n$, summing $p(d)=\binom d3-3d+8$ over the columns gives at most three. For weights zero through six the penalties are $8,5,2,0,0,3,10$.

Without a column of weight five, the deficit of one forces one column of weight three and $n-1$ of weight four. With a column of weight five, it consumes the entire penalty allowance. There must then be two columns of weight three and $n-3$ of weight four.

Mark the unique column of weight three in the first case or of weight five in the second. Count only the columns of weight four. Each uses two possible third rows on any pair it contains. A pair has $4b$ slots, so it lies in at most $8+6q$ counted columns. Inside the marked column the pair loses one or three slots, reducing the bound by one or two respectively.

For each row, add the five pair bounds through it and divide by three. Outside the marked column this allows $13+10q$ counted columns. Inside, two pairs lose one each in the first case, or four pairs lose two each in the second. The resulting bounds are $12+10q$ and $10+10q$.

| Marked weight | Required incidences in columns of weight four | Maximum allowed by row bounds |
|---:|---:|---:|
| 3 | $4(n-1)=76+60q$ | $75+60q$ |
| 5 | $4(n-3)=68+60q$ | $63+60q$ |

Both cases are impossible. The theorem `cascade` formalizes the two rounds of counting for arbitrary weights assigned to column sizes. The specialization `marked` gives the restrictions used here.

## Seven rows at width 15 plus 21q

Let $H$ count columns of weight at least five. Each such column uses at least three third rows for any pair it contains. Thus each pair occurs in at most $\lfloor5b/3\rfloor=6+10q$ such columns. Adding over six pairs through a row and dividing by four gives at most $9+15q$ per row. Summing over seven rows and dividing by five yields $H\le12+21q$.

For $0\le d\le7$, direct substitution gives $10d\le36+\binom d3+4\mathbf{1}_{d\ge5}$. Consequently $10E\le36n+35b+4H\le728+1050q$. Rounding down proves the last equality.

## Independent checks

The first oracle tests every choice of three rows and five columns. Its six-row argument uses parity. With one column of weight three, ignore that column. Each column of weight four through a fixed row uses a triangle on the other five rows. Filling all but one of the $10b$ pair slots would leave two odd degrees, impossible because triangles contribute even degrees and the initial degree is $4b$.

Thus each row lies in at most $12+10q$ columns of weight four in that case. With a column of weight five, every triple is saturated. Its ten pairs receive odd contributions from that column. The two columns of weight three can change only six pair parities, whereas each pair must receive $4b$ hits.

The second oracle enumerates the submasks of each column to count triples. For an upper bound, it subtracts the line through the triple costs at weights $m-3$ and $m-2$. Every other weight has positive excess cost. The allowance at one extra edge stays constant as $q$ grows. The width and edge count determine the two remaining multiplicities.

That enumeration leaves seven profiles across the five families. The second oracle excludes each using pair capacities followed by row capacities. It keeps both columns of weight six in the shortest seven-row case. Both oracles check the changes per repetition using exact arithmetic.

## Formal scope

In `lean/Blitz.lean`, `represent` encodes every finite Boolean matrix as a list of column masks. The predicate `Exact` combines existence with a bound for every admissible list of the given length. The kernel checks the five explicit lists and both extension lists. The theorem `extend` proves the construction by induction.

The proof imports only `Init`. All twelve printed dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`. The [prior-art comparison](FINDINGS.md) and the numerical reconstruction of the published linear program are separate from the Lean equalities.
