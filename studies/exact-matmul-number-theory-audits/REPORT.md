# Exact checks and boundaries

## Matrix multiplication

The inputs are [aviv-stack/matmul-explicit-schemes](https://github.com/aviv-stack/matmul-explicit-schemes) at commit `8fdaf94097014a4a09d933d3b27cc5d7c6c72627`, CC BY 4.0. The verifier checks each multiplication tensor contraction with scaled integers. It bounds intermediate operations before using SciPy sparse int64 and falls back to unbounded Python integers if necessary. It performs independent Fraction contractions on 25 selected Pareto-layer candidates and verifies that 60 coefficient corruptions are rejected by both paths. These checks establish identities for the recorded corpus, under ordinary software and hardware trust.

The recorded full sweep passed 1,245/1,245, with zero failures or skips: 158 pure integer, 646 noninteger dyadic, 441 non-dyadic. The smallest observed G/(mnp) is 803/20 = 40.15; the best effective exponent, a floating-point ranking, is 2.795563039594824, tied by two 2,328-product schemes. Of 328 eligible schemes, 29 are nondominated. Eligibility requires integer or dyadic coefficients, maximum coefficient magnitude at most 4, and a defined addition ratio. The exact objectives maximize product reduction and minimize both G/(mnp) and additions divided by mp(n−1); equal vectors remain nondominated. These are arithmetic proxies, not speed or numerical-stability results.

### Universal entrywise L1 bound

Let the exact multiplication tensor be `T = sum_r u_r ⊗ v_r ⊗ w_r` and define `G = sum_r ||u_r||_1 ||v_r||_1 ||w_r||_1`. The tensor has exactly mnp unit entries, so its entrywise L1 norm is mnp. The triangle inequality and multiplicativity of entrywise L1 on outer products yield

`mnp = ||T||_1 ≤ sum_r ||u_r ⊗ v_r ⊗ w_r||_1 = G`.

Schoolbook multiplication attains equality. This result applies to this definition of G, not an unrelated Frobenius quantity, and says nothing by itself about measured roundoff or execution time. The corpus floor 803/20 is an empirical minimum, not the universal lower bound.

## Collatz rotating cuts

At [pml777/collatz-cycle-bound](https://github.com/pml777/collatz-cycle-bound/tree/7dfd90ae7c7b3bc4edf8199f19466fdd67497181), the source defines `T(x) = x/2` for even x and `(3x+1)/2` for odd x. The cited `jump_law` is an implication in the source, and `cycle_bounds` assumes a `Grid`, a determinant identity, a permanent floor, a loop, and a strict high-slope condition. The row-2 numeral theorem checks a determinant; it does not provide a Grid witness. The pinned Mathlib dependency was unavailable during the source audit and no Lean replay or axiom output was obtained.

The rational series probe checks upper/lower bounds for log 2 and log 3 using finite atanh series and geometric tail bounds. With continued-fraction n=0 denoting the integer part, row 2 is the n=25, m=2/7 intermediate `(t,k)=(2605281674813,1643749725074)`; the next m=3/7 intermediate is `(3798934114911,2396860564955)`. They are formed using lower neighbor `(1193652440098,753110839881)` and have determinant one with it. A candidate slope alone is not a grid certificate. The claimed row-2 bound additionally depends on the external verification below 2^71, the finite row-2 sweep, and the stated theorem hypotheses; none was independently rerun here. A changed floor does not itself select row 2 or prove convergence.

## GRH source-level audit

The snapshot is the migrated tree in [binary-goldbach-chowla at ed8973cd](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/ed8973cdab5372e520a9be0f301d96791eddc615/Migrated/lsernau/grh-lean/grh_show_term), attributed upstream to [lsernau/grh-lean](https://github.com/lsernau/grh-lean). The inspected `New.grh` has the source type `DirichletLNonvanishingRightOfHalf`, with the explicitly excluded principal-character and s=1 pair. This source-type inspection does not certify its proof or all versions of GRH.

`New.Floors.IsCutBessel` combines a cut pair, real-place size hypotheses and scalar-commutant condition. `New.Floors.Size.GaugesDifferLe.of_succ` compares quotient gauges through a recursive lift and changes a size exponent from t to t+4c+12. These are distinct local operators in a much larger dependency chain; shell estimates alone do not establish the final prime remainder inequality. The source files `Statements.lean`, `OneSidedBound.lean`, `RealShells.lean`, and `TwoGauges.lean` have respective SHA-256 values `9015fcfccb1424cf8f6993667b29009212a47cdf32fba7bd9043dcf24878ac97`, `c43ca9bf9fbec0ba24fa791fca67459bf9e533847cebd1970a7e3a05a304971f`, `33d781b3fd81d2475fc705a360dae1f0fc7f46a6a82d50529d44c6f6709649b4`, and `76bf7c1816b7d7b09cc2bc8dfb85a68451859f811fc2ef891c9dd6da992645fd`. Full Lean build, closure review and axiom verification remain **OPEN**.

## K64

The starter matching comes from Yuu, [A Cyclic Perfect One-Factorization of K₆₄](https://doi.org/10.5281/zenodo.25445161), CC BY 4.0; it is transcribed from `PerfectOneFactorization.lean`, SHA-256 `a4733e0d0ca930dda01cab96c24003825240aa69510b035b4fcc420cc3b3ceaf`. The independent checker validates the involution, rotates it through 63 shifts, checks all 2,016 edges once, and traverses all 1,953 pairs of matchings. Lean compilation and the paper's other structural claims were not independently verified.

## Evidence peel

| Question | Comparison or intervention | Scoped conclusion |
|---|---|---|
| Are exact identities robust to changed input? | Fraction contraction and 60 corrupted coefficients | Selected references agree; tested corruptions rejected. |
| Can this G beat schoolbook? | Compare with L1 norm of the target tensor | No; the triangle inequality is universal for this definition. |
| Does the row-2 determinant instantiate Grid? | Compare the numeral equality with the full high/low fields | No; full numerical hypotheses remain external. |
| Do inspected Bessel shells alone prove the stated GRH result? | Trace their types against the final reduction | No such inference is established; full replay remains open. |
| Do matching pairs form Hamiltonian cycles? | Exhaustively traverse all 1,953 pairs | Yes for this published starter, under the verifier's execution model. |
