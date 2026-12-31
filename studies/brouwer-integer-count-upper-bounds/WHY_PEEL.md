# How the pair counts constrain the triples

For length 30, weight ten and distance twelve, two different supports can share at most four positions. The table gives the interval from 101 to 159. A test of the 156 word case shows which information matters near the upper endpoint.

## 1. A fractional average loses an integer constraint

Write $e_T$ for the number of supports containing a set $T$ of coordinates. Fix its size $r$. With $m$ words, the total over all such sets is $m\binom{w}{r}$. The sum of their squared counts also has a second interpretation. Each ordered pair of words contributes $\binom{x}{r}$, where $x$ is its intersection size.

At a fixed total, moving one unit from a count to a smaller count reduces the sum of squares whenever the difference is at least two. Thus a minimum uses only the two integers on either side of the mean. If $t$ is the integer part of the mean, each integer $e$ satisfies

$$e^2 \ge (2t+1)e-t(t+1).$$

This follows from $(e-t)(e-t-1)\ge0$. It strengthens the bound obtained by allowing all counts to equal the mean whenever the mean is fractional. In an unrestricted code the same argument counts words with a given pattern on selected positions.

## 2. Separate minima can still be incompatible

At $m=156$, consider the following hypothetical counts of ordered pairs. The diagonal contributes the 156 self pairs.

| Intersection $x$ | 0 | 1 | 2 | 3 | 4 | 10 |
|---|---:|---:|---:|---:|---:|---:|
| Count | 0 | 2,800 | 4,240 | 0 | 17,140 | 156 |

They sum to $156^2$. All ten spectral sums are nonnegative. The separate integer tests for pairs and triples pass. The pair sum of squares is 114,100 and the triple sum is 87,280. The latter attains the balanced minimum. The [arithmetic check](verify/example.py) also tests every other subset size.

A triple therefore occurs four or five times. For a pair occurring $e$ times, its 28 extensions have total $8e$. Hence $112\le8e\le140$, so $14\le e\le17$. Then $e^2\le31e-238$. Summing over the 435 pairs gives at most $31\cdot7020-238\cdot435=114090$, ten below the proposed pair sum.

## 3. An inequality for every distribution

The preceding contradiction only disposes of one distribution. To cover all of them, let $h_1,\ldots,h_{28}$ denote the extension counts of any pair. Given their sum $8e$, put $t=\lfloor8e/28\rfloor$. Balancing those counts gives

$$\sum_j h_j^2 \ge (2t+1)8e-28t(t+1) \ge 2e^2+10e-84.$$

For the second inequality it suffices to test $0\le e<32$. Increasing $e$ by 28 increases the difference between the middle and right expressions by $8(2e+28)-280$, which is nonnegative from $e=4$ onwards. The [general proof](lean/Records/Linked.lean) checks a finite initial interval and proves the recurrence for the rest.

Write $(x)_k$ for the product of $k$ consecutive integers descending from $x$. Summing over ordered pairs of coordinates counts each ordered triple once. Across ordered pairs of words this yields a lower bound of $10\cdot156\cdot90-84\cdot870=67320$ on the sum of $(x)_3-2(x)_2$. The hypothetical distribution gives only 67,280.

## 4. The exact exclusion

The Johnson kernels $J_k$ used here have nonnegative sums over ordered word pairs. One proof assigns each word the product of $k$ differences between its bits on disjoint pairs of positions. The sum of products over two words is then a square. Summing over coordinate choices and removing the factor $2^k$ for orientation gives the [kernel convention](lean/Records/Johnson.lean).

Use the following score for a word pair with intersection $x$.

$$F(x)=21660912\big((x)_3-2(x)_2\big)+6048J_2(x)+725J_3(x).$$

The diagonal score is 15,474,214,080. For $x=0,1,2,3,4$ the maximum score is $-39,559,104$. Thus 156 words give a total of at most 1,457,438,261,760. The linked counts and the two nonnegative spectral sums require at least 1,458,212,595,840. The difference is 774,334,080.

## 5. What remains open

The numerical gaps in the tables have more than one source. Some earlier publications already imply better entries. In the example, separate global moments also admit counts that violate local arithmetic. The proof identifies the missing constraint in that relaxation. It says nothing about why an editor retained any particular entry.

Even after linking adjacent subset sizes, the test does not assign the same triple to all three of its constituent pairs. Counts that pass may still fail to come from a family of supports. The argument leaves open the existence of a code at 155. At lengths 48 to 63 the scan gave no further improvement over the eligible upper endpoints.
