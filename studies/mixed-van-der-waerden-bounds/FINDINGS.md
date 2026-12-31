# Certified improvements

The eight witnesses rule out a forcing interval of length N.
Both bound columns give inclusive lower bounds on W. The gain is their difference.
A test counts one colour, one starting position and one positive step.

| Forbidden lengths | Published | Certified | Gain | N | AP tests | Source row |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| [4,4,5](witnesses/445.txt) | 294 | 313 | 19 | 312 | 44,148 | Derived |
| [4,5,5](witnesses/455.txt) | 295 | 410 | 115 | 409 | 69,088 | Derived |
| [3,3,4,4](witnesses/3344.txt) | 167 | 202 | 35 | 201 | 33,266 | Starred |
| [3,4,4,4](witnesses/3444.txt) | 295 | 331 | 36 | 330 | 81,015 | Derived |
| [3,3,3,3,4](witnesses/33334.txt) | 197 | 198 | 1 | 197 | 44,786 | Starred |
| [3,3,3,4,4](witnesses/33344.txt) | 253 | 312 | 59 | 311 | 104,005 | Starred |
| [3,3,4,4,4](witnesses/33444.txt) | 297 | 428 | 131 | 427 | 181,263 | Derived |
| [3,4,4,4,4](witnesses/34444.txt) | 1,051 | 1,087 | 36 | 1,086 | 1,078,398 | Derived |

## Reading the comparison

Alexander Wagner marks three of these rows as new search results in [Table 3, page 4](https://hexagonmath.org/pdf/2612.09340v1#page=4).
The other five are consequences of earlier values that he lists in italics.
The [repository copy](https://doi.org/10.5281/zenodo.25149105) gives the same eight thresholds.

For example, the table gives W(3,3,3,4,4) > 252.
The witness has length 311, so the lower bound rises from 253 to 312.
Each row counts once even when two constructions use the same prime.

These are lower bounds only. The exact values and priority beyond the sources checked on 27 December 2026 remain open.
The comparison covers mixed interval colourings. It makes no claim for the largest size of a progression-free subset.
