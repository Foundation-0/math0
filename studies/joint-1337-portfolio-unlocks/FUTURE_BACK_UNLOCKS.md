# Where the bounds still separate

## How many odd exceptions are there?

For $s=2m$ the count is $(m-1)\lfloor m/2\rfloor$. At odd $s$ the last exception is known, yet even the first winning winding can be arbitrarily late. Seek a count of exceptional $k$ by taking the union of the strict intervals cut out by $F_w(u)<e_1$ within each parity class. An intersection needs to be counted once even if several windings win. The test at $(k,s)=(9,19)$ already requires winding five.

## Can the four distances attain more than 33 points per 107?

For $\{1,50,57,58\}$ the interval is $[33/107,287/920]$. The lower endpoint comes from $67x\bmod107<33$. To prove equality, seek an integer potential on legal histories with
```math
 h(v)-h(u)\ge107a-33
```
whenever appending bit $a$ takes state $u$ to $v$. Summing around a cycle makes a strict excess impossible. Conversely a positive cycle gives a periodic improvement, and in its absence the maximum weight of paths ending at a state supplies the potential. Can the eight-column deficits and the orientation of isolated ones replace most of the 58 bits of history while preserving those inequalities?

## Which period sums are indispensable?

For a primitive triple with several integral lengths $S$, determine a smallest subset of $tS$ whose exclusion forces a density drop. The possible next equality lengths depend on the ending word of the preceding block. Retain these words in a directed graph and ask which forbidden sums hit every recurrent equality path. A cycle in a graph recording only lengths can fail to lift to a packing.

## What survives in the directed Perron problem?

For nonnegative doubly stochastic $A$ and $T=J-(A-J)/(n-1)$, does $\rho(P_2(A))\ge\rho(P_2(T))$ always hold? The two quotient matrices at order three rule out the leading singular-value gain. They preserve the sign. One way to disprove the sign would be positive vectors $x,y$ with $\max_i(P_2(A)x)_i/x_i < \min_i(P_2(T)y)_i/y_i$. For the norm problem, determine the infimum of the gain after subtracting the sharp mean term and dividing by $V>0$. The coefficient $7/20$ is a lower bound.

## How much cancellation can three rows sustain?

For two rows the opposite ratios determine the exact minimum. For three rows of weight one and slack $c$, start with $c+5$ nonzero columns. Fix two columns and take their three complementary two-row permanents as a normal. Every third column giving a zero permanent lies on its kernel. Count the incidences, separating zero normals first. Can one improve the iterated covering bound, and does adding more nonzero columns ever lower the minimum?

## Which level counts allow affine permutations?

On $\{0,\ldots,n-1\}\times\{0,1\}^{n-1}$, a cover of size $n$ using every coordinate has exactly one point per member on every fibre of the first coordinate. Thus it amounts to $n$ affine functions of the bits whose values always permute the levels. The constructions give $2^a$ and $3\cdot2^a$. Test $n=5$ next. Writing the functions in centred signs, constancy of the sum forces each slope column to have zero sum. Constancy of the sum of squares makes the slope columns mutually orthogonal. If all $n-1$ bits occur, they span the zero-sum space, so the constant terms must all equal $(n-1)/2$. The values at zero and at the unit vectors leave a finite search.
