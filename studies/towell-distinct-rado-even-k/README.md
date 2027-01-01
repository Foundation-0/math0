# Exact distinct-variable Rado thresholds for even coefficients

**Status:** formalised in pure-`Init` Lean 4.36.0 with an independent exact-integer Python oracle. CI rebuilds the Lean file with warnings as errors, replays `leanchecker`, audits the axioms of all 27 theorems, and runs the oracle in three isolated modes on Python 3.11 to 3.13.

Let $R_2^{\neq}(k)$ be the least $N$ such that every two-colouring of $[1,N]$ contains four pairwise distinct monochromatic positive integers $x,y,z,w$ satisfying $x+y=z+kw$. The exact thresholds for even coefficients in the same equation family as [Towell's fourth conjecture](https://doi.org/10.5281/zenodo.19154852) — whose Conjecture 3.4 states the closed form for odd $k\ge9$ only, so these even thresholds are new results beyond that conjecture — are

$$R_2^{\neq}(4t)=4t^2+5t+2\qquad(t\ge 2),$$

$$R_2^{\neq}(4t+2)=4t^2+9t+6\qquad(t\ge 3).$$

Equivalently, $R_2^{\neq}(2m)=m^2+\lceil 5m/2\rceil+2$ for $m\ge6$. The first family also gives $R_2^{\neq}(8)=28$. The exceptional even values are

| $k$ | 2 | 4 | 6 | 10 |
| --- | ---: | ---: | ---: | ---: |
| $R_2^{\neq}(k)$ | 10 | 14 | 20 | 41 |

The cutoffs are sharp since the family expressions give 11 at $k=4$ and 40 at $k=10$.

Together with [Foundation-0/math0#213](https://github.com/Foundation-0/math0/pull/213) ($k=4t-1$), [Foundation-0/math0#222](https://github.com/Foundation-0/math0/pull/222) ($k=4t+1$, including the finite odd thresholds checked by its independent oracle), and the supplementary theorem $R_2^{\neq}(1)=11$, the three results cover every positive integer $k$ once the two odd-case PRs land. In particular, the two companion families yield $(k^2+4k+7)/4$ for odd $k\ge9$, with $R_2^{\neq}(3)=11$, $R_2^{\neq}(5)=14$ and $R_2^{\neq}(7)=22$ covered by the finite Python oracle in #222, not by Lean.

## Scope

This study formalises the even coefficients only. The coverage statement above is conditional on [Foundation-0/math0#213](https://github.com/Foundation-0/math0/pull/213) and [Foundation-0/math0#222](https://github.com/Foundation-0/math0/pull/222) being accepted. The finite odd thresholds $R_2^{\neq}(3)=11$, $R_2^{\neq}(5)=14$ and $R_2^{\neq}(7)=22$ are checked by the Python oracle in #222, not by Lean in this study. Literature priority remains unverified.

## Proof

For $k=2m$, colouring $[1,m+1]$ red and its complement in $[1,N-1]$ blue gives the lower bound. Distinctness constrains the largest red sum to $2m+1$, and the smallest blue value of $z+2mw$ is $(m+3)+2m(m+2)$, above the largest possible blue sum $2N-3$. The exceptional lower bounds use explicit red sets.

For the upper bounds, each symbolic vertex is a quadratic polynomial in $u=t-3$. The certificates use 45 and 43 vertices for the two residue classes, respectively. The formal proof checks domain bounds, all six pairwise inequalities and the equation coefficientwise. A finite binary forcing tree then certifies that every two-colouring of the vertices contains a monochromatic edge for every $u\ge0$. The finite cases use the same forcing-tree checker with constant vertices.

## Formal statements

The formal predicate `Exact k n` combines an avoiding colouring on $[1,n-1]$ with the impossibility of an avoiding colouring on $[1,n]`. The predicate `Safe` quantifies all four positive, bounded and pairwise distinct integers, and excludes monochromatic instances of the equation.

- `exact4t`, `exact4tPlus2` and `exactEven` express the three displayed formulas directly (with $(5m+1)/2$ interpreted as natural-number division).
- `k2`, `k4`, `k6`, `k8` and `k10` establish the finite even thresholds.
- `even0` and `even2` establish the two uniform polynomial families, with `low` and `upper` supplying the matching lower and upper bounds.
- `k1` supplies the remaining finite odd threshold, using the red set $\{1,3,4,5,9\}$ on $[1,10]$ and a forcing certificate on $[1,11]$.

## Verification

- Pure-`Init` Lean 4.36.0, 27 theorems, warnings treated as errors, verbose and fresh kernel replay, and an axiom audit of every theorem. Dependencies are subsets of `[propext, Classical.choice, Quot.sound]`. Zero proof placeholders, custom axioms or native decisions.
- The independent exact-integer Python oracle checks all even coefficients from 2 through 18 on the full interval, checks both one-point extensions of the lower colouring, and checks finite parametric supports for both infinite families through $t=10^{30}$, including colourability after removing the endpoint. All three isolated execution modes produce byte-identical `PASS`, including optimised mode and warnings treated as errors. The oracle has zero assertion statements, floating-point constants or true divisions.

The study contains `TowellDistinctRadoEven.lean`, `verify_towell_rado_even.py` and the pinned `lean-toolchain`.

## Reproduction

Requires Lean 4.36.0 (the pinned `lean-toolchain`) and Python 3.11 to 3.13:

```sh
cd studies/towell-distinct-rado-even-k
lean -DwarningAsError=true -o TowellDistinctRadoEven.olean TowellDistinctRadoEven.lean
LEAN_PATH=$PWD leanchecker -v TowellDistinctRadoEven
LEAN_PATH=$PWD leanchecker --fresh TowellDistinctRadoEven
python3 -I -B verify_towell_rado_even.py
python3 -I -O -B verify_towell_rado_even.py
python3 -I -B -W error verify_towell_rado_even.py
```

The same commands run in CI (`.github/workflows/towell-distinct-rado-even-k-ci.yml`), which also audits `#print axioms` for all 27 theorems and checks that every dependency list is a subset of `[propext, Classical.choice, Quot.sound]`.
