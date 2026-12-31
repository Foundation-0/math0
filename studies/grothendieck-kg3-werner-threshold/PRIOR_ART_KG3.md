# Prior art for K_G(3) and the two-qubit Werner threshold v_c = 1/K_G(3)

Sources were checked on 2026-12-30. None of the December 2026 items below is marked as peer reviewed in the copies consulted; all of them should be read as preprints. "Record" here means the best bound found in this date-limited search. It is not a proof that no better bound exists elsewhere.

## Upper bounds on K_G(3) (lower bounds on v_c), weakest first

| Bound | Source |
|---|---|
| K_G(3) < 1.44705 (v_c >= 0.69106) | Porto, Designolle and Quintino, arXiv:2612.28059, which states the strict inequality directly; quoted non-strictly (K_G(3) <= 1.44705) in arXiv:2611.22893, Márton, Bene, Diviánszky, Vértesi, its ref. 28 |
| K_G(3) <= 1.4452157418528 | Hexagon 2612.01243 |
| K_G(3) < 1.445215237167 | Pokutta, as quoted in Hexagon 2612.08251, Section 1.1 |
| K_G(3) < 1.44514021 | T. Correia, doi:10.5281/zenodo.25418786, revision `e45cab54e8306a3b2e5b89fc322f03aa332fb7c0`, as quoted in the open-physics `PRIOR.md` |
| K_G(3) <= 1.4451349 | Prospe Labs, `kg-window-bounds` revision `e8a22531146017c4fb24fffcdfc763ef281f414b`, as quoted in the open-physics `PRIOR.md` |
| v_c > 0.691985193865, K_G(3) < 1.445117625155 | N. Abdul-Hadi, *Spherical sign tests and the two-qubit Werner threshold*, Hexagon 2612.08869 v1, open-physics revision `72ef7cf4d851b868139260e4884c2f388a493253` |
| **v_c > 0.69198527604950, K_G(3) < 1.445117453523** | N. Abdul-Hadi, *A common spherical filter and Gaussian corrections for the two-qubit Werner state* (band manuscript), open-physics revision `d198d84246b39ef4d3cf6d444e370ab480f20ee1`, file `problems/werner-projective/paper/band.tex`; the paired decimals are stated in its theorem, and the visibility interval is repeated as equation (5) of Hexagon 2612.08251 v1. **This is the record improved here.** |

## Lower bounds on K_G(3) (not improved here)

| Bound | Source |
|---|---|
| K_G(3) >= 1.438746 | arXiv:2611.22893, Márton, Bene, Diviánszky, Vértesi |
| K_G(3) > 1.44063581809 | Hexagon 2612.01243 |
| K_G(3) > 1.44434386422 | Pokutta, as quoted in Hexagon 2612.08251 |
| K_G(3) > 1.444419527405 | Hexagon 2612.08869 |
| **K_G(3) > 10^6/691999 > 1.44508879 (v_c < 0.691999)** | N. Abdul-Hadi, *A Finite Bell Test for the Two-Qubit Werner State at Visibility 173/250*, Hexagon 2612.08251 v1, Theorem 1.1 |

## Methods taken from the literature

* v_c = 1/K_G(3): Acín, Gisin and Toner, arXiv:quant-ph/0606138, Theorem 1.
* K_G <= pi/(2 log(1+sqrt 2)): J.-L. Krivine (1977, 1979). A proof is included in the report.

* Averaging pairs of sign functions over rotations, followed by a positive polynomial filter whose first multiplier is a Legendre root, and charging the remaining harmonics by absolute value: the strategy of Hexagon 2612.08869 and of the band manuscript cited above.

What differs here: the responses are bounded by smooth trigonometric curves that were optimised so that the harmonics 3 <= n <= 3401 of the mixture nearly cancel, the harmonics are computed from a double boundary integral, and the check is integer arithmetic in the Python standard library, duplicated by a second verifier that shares no code with the first. 

I did not search for earlier uses of the boundary-integral formula, so no novelty is claimed for it.
