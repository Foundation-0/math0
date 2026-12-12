# Binary instrumental variables

The instrument `Z` is independent of the joint response type. Both instrument
values have positive probability. The treatment obeys `X = X(Z)` and the outcome
obeys `Y = Y(X)`. The latter equation encodes exclusion. The two responses may
be arbitrarily dependent, including through a common unmeasured cause.
Defiers are allowed.

For either response function, its code is the output at input zero plus twice
the output at input one. A latent variable with masses `q[4*rx+ry]` selects
the pair of functions. Every such simplex vector defines an SCM. Conversely,
freezing every exogenous input in a binary IV model gives one of these sixteen
pairs. Grouping equal pairs preserves the data and both intervention risks.

## Rows and witnesses

The observed vector has entries `b[4*z+2*x+y] = P(X=x,Y=y | Z=z)`.
Each of its two four-cell blocks must be a probability distribution. Column
`t = 4*rx+ry` of `A` has one entry equal to one per block, at the pair produced
by type `t` for that instrument value. All other entries are zero.
The column's objective coefficient is `c[t] = Y(1) - Y(0)`.

Each bracketed length below denotes that many consecutive rational tokens.
The two endpoint sections appear in lower, upper order.

```
IV partial  b[8] L qMin[16] lambdaMin[8] U qMax[16] lambdaMax[8]
IV positive b[8] L qMin[16] lambdaMin[8] U qMax[16] lambdaMax[8]
IV point    b[8] L qMin[16] lambdaMin[8] U qMax[16] lambdaMax[8]
```

Both verifiers check the simplex constraints, `A q = b`, and the claimed
effect `cᵀ q` for each endpoint. For any compatible mixture `p`, the lower
certificate gives

```
Aᵀ lambdaMin <= c
L = cᵀ qMin = lambdaMinᵀ b = lambdaMinᵀ A p <= cᵀ p.
```

The upper certificate reverses the inequalities. Each check includes all
sixteen types, even those assigned zero mass. Thus both extrema are attained
and no mixture can exceed either bound. Mixing the two witnesses attains
every intermediate rational effect.

| Record | Sharp lower ACE | Sharp upper ACE |
| --- | --- | --- |
| `partial` | -1/5 | 1/4 |
| `positive` | 3/10 | 3/5 |
| `point` | 1/4 | 1/4 |

In `partial`, the upper dual is `(1,2,1,2,0,-2,-1,0)`. Its product with
the observed cell counts `(10,3,3,4,4,9,4,3)` divided by 20 is exactly 1/4.
The point example has `X=Z`.

## Falsification

```
IV falsify-xy b[8] excess mu[8]
```

Here `xy` ranges over `00`, `01`, `10`, `11`. Set `i = 2*x+y` and
`j = 4+2*x+(1-y)`. No deterministic type can occupy both rows because its
outcome at a fixed treatment is single-valued. Pearl's inequality is
`b[i]+b[j] <= 1`. The verifiers check the positive excess and independently
require `muᵀ A >= 0` and `muᵀ b < 0`. If a feasible `q` existed, its
nonnegative masses would give `muᵀ A q >= 0`, a contradiction.

Each example puts mass 5/8 on both named rows and 1/8 on each other row.
The witness assigns price one to every row in the first block except
`i`, price minus one to `j`, and zero elsewhere. The pairing is -1/4.

## Generating the extrema

The Python generator uses a finite basis search. Regard each column as an
edge joining the two observation rows it occupies. Negating the second row
block turns this matrix into an oriented incidence matrix. Its connected
eight-vertex graph has rank seven, with spanning trees as bases.

For each seven-column choice that forms a tree, set the final dual price to
zero and propagate tight column equations out from that root. The price
normalization uses the single redundancy between the two block sums. Keep
trees whose prices satisfy every dual inequality for the requested sense.
Solving the primal on each tree amounts to removing leaves and subtracting
their masses at their neighbors. A nonnegative solution gives a matching
primal and dual certificate. The verifiers use only the supplied witnesses
and do not need to reproduce this search.

## Exhaustive small-grid check

Run `python3 -I -O -B -W error tests/iv_sweep.py .build/iv-sweep` after
building the C test driver. The sweep enumerates all 3,876
multisets of four equally weighted response types. The test independently
tabulates both extreme effects for each observed table it encounters.
It checks all 1,225 pairs of conditional probability blocks with entries
in quarters. For the 889 feasible pairs, both LP witnesses must verify
and attain the enumerated effects. For each of the remaining 336 pairs,
a violated instrumental inequality proves infeasibility over all
nonnegative real masses, and the basis search must reject the data.
The sweep passes the same 1,778 endpoint witnesses and 336 Farkas
certificates to the C verifier through a test driver. It calls the
endpoint routines directly so the test covers intervals of every sign.
Omit the driver argument to run the Python checks alone.
