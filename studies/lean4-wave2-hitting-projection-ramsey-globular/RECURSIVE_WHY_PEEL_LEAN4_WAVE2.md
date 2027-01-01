# T1 to T4 proof audit

Status is `uncompiled_source`. Each row identifies the argument, its necessary bridge, a plausible false inference and a test that would expose the error.

| Target | T1. What must be shown? | T2. Why does the reduction work? | T3. Which shortcut fails? | T4. What separates the claims? |
|---|---|---|---|---|
| Formula hitting | The specified rational matrices detect every eligible formula. | Scalar leaves save one state each. The nonzero output series has order at most $ns^2$. | Finite word support alone does not preclude cancellation in low rows. | $X-2Y$ first hits row 2 and $XY-YX$ first hits row 3 with coefficient $-1/24$. A triangular one-dimensional matrix misses the exceptional variable. |
| Projection | A convex body has the exact claimed ratio and strict volume excess. | Equality of brightness and support identifies the projected body. The two real volumes have explicit factorial formulas. | A good numerical ratio alone does not identify the body. A wrong exponent changes the normalization. | The computed gap is 335380, while dimension 18 with two equal blocks gives a ratio below one. Signed support tests include zero and ties. |
| Ramsey | One finite color count excludes every congruent copy of a nonspherical tuple in every dimension. | Separation yields real weights, and distances transport the unit moment. Same bins bound the scaled error by s. | Unweighted norms, or removing the division by two, can lose the obstruction. | With weights $(1/2,-1,1/2)$ the translated triple $(1/2,3/2,5/2)$ defeats the unhalved coloring. A half-integer stays at distance at least $1/2$ from every integer. |
| Globular | The cellular pushout gives bijections on components and on all based loop quotients. | For each d the reflected exact boundary test transfers at $q=\max(n,d+1)$. | A left inverse and a bounded range of bijections do not imply higher surjectivity. A cutoff at d can lose the join. | A new quotient class at n+2 survives the split test. Removing the upper lift breaks the comparison. The formal proof uses the extra dimension and cellularity. |

## Stopping conditions

1. **T1** checks the names and binder tokens against the four comparator inputs. A changed hypothesis is a different problem.

2. **T2** follows each proof to the actual supporting declarations. An imported theorem with the same target would make the check circular. Both graph scans exclude that case.

3. **T3** tests the boundary of each implication with a matched mutation. A finite positive example cannot exclude every wrong proof.

4. **T4** separates source evidence from kernel evidence. Only the latter can establish that the proposed terms elaborate and type-check. The stronger noncellular statement in degrees n and n+1 is still a paper claim in this package.

The support sources and their added headers are covered by the manifest. Its digest check certifies the reviewed bytes and has no bearing on the mathematical truth of a declaration.
