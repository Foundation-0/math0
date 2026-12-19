# How the bounds changed

These are successive records of the calculation. Some starting results also occur in the [pentagon study](https://github.com/Foundation-0/math0/pull/140), the [connected swap and trifference study](https://github.com/Foundation-0/math0/pull/139) and the [scalar construction](https://github.com/Foundation-0/math0/pull/135). The [first six proofs](https://github.com/Foundation-0/math0/tree/ef53cfca2fdd80d08ead138bac3ef1ec9faf33be/studies/six-exact-thresholds) fix the comparison immediately preceding this revision.

| Quantity | Earlier examples | First extension | First detailed check | Second detailed check |
|---|---|---|---|---|
| Wells at exponents 1 and 2 | Three on five sites | Four on six and seven | Five on seven and eight | Six on eight, seven on nine. Two all-size ranges |
| Scalar dimension near half radius | 555–562 at order nine, then 555–558 | 556–558 at orders nine and ten | 557–558 | 558 at both. The next lower bound rises from 2050 to 2195 |
| Connected swaps | Maximum 26 on seven states | 34 on eight, six extending families | Branching ties at five and six | Unchanged |
| Fourth moment | $28/9$ in one step, then $3+o(1)$ recursively | Through $5/2$ to $43/18$ in the leading term | $190/81$ with an explicit error, conditional on one unproved step | $2+o(1)$ after separating short pairs, with a different error |
| Code sizes | Pair bounds alone allow fractions | 10, 13, 16 at lengths five to seven | 20–21 at length eight | All eight columns must split 7,7,7 for 21 |
| Carry orders | Tests at small primes, then the prefix at 7 and 17 | 26 exceptions through 199 including the lift at 29 | 49 through 1,000 | All second digits and slopes, including 36 misses above 29 |
| Hessian thresholds | Pyramid and disphenoid | Two-scale examples | Arbitrary block multiplicity and a nullity obstruction | Unchanged |

## What distinguished the last two columns

1. The eight-site row in the first certificate has five boxes. The new search used a half-turn at eight and a reflection at nine. The strip proof then replaced root searches by two signs on faces. At exponent $3/2$ one sign reverses.
2. With 555 atoms the signs on one side of the conic left integer possibilities. Boundary samples suggested eight linear combinations on the two sides together. Complete Bernstein subdivisions and the integral inverse transform settled the question. A sampled inequality on its own would have been insufficient.
3. The pair record made the exceptional part of a code small enough to remove before applying Cauchy. In the finite enumeration a first attempt at pruning a full class of five also removed all three known size-16 representatives. Restricting that pruning to the balanced size-15 target restored the three controls.
4. The first prefix has whole intervals of solutions. Expanding the two short products separated steps within each interval. Comparing with the original binomial sum at height one forced a separate linear term.
