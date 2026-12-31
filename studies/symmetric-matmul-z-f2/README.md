# Multiplying two symmetric 3 × 3 matrices with 15 products

These circuits compute all nine entries of AB for two independent symmetric matrices. They use **47 additions over the integers** and **44 over the binary field**. Both accept the six upper triangle entries of each matrix directly.

| Circuit | Products | Left sums | Right sums | Output sums | Total sums | Nonzero coefficients |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Published factors](data/published.txt) | 15 | 12 | 15 | 21 | 48 | 108 |
| [Integer circuit](data/integer.txt) | 15 | 13 | 13 | 21 | 47 | 115 |
| [Binary circuit](data/binary.txt) | 15 | 12 | 12 | 20 | 44 | 122 |

One sum is a binary addition or subtraction. A computed value can feed several gates. The integer circuit needs no division, and all its coefficients are 0, 1 or −1. The binary circuit uses exclusive or for addition.

## What improved

[Khoruzhii, Gelß and Pokutta](https://arxiv.org/abs/2511.10786) published the 15 products. Their fixed linear maps require exactly 48 sums even with reuse. The [counting argument](WHY_PEEL.md) gives the lower bound and the first row supplies a matching schedule. The paper reports the product count.

[Reed](https://doi.org/10.5281/zenodo.25469924) gives the matching rank lower bound over both rings and credits the same construction. The two circuits are candidate addition records at that rank, saving one and four sums respectively. The new circuits use more nonzero coefficients because some longer sums share intermediate results.

Both counts are minima in the [finite family searched](REPORT.md). Whether a different family can do better remains open. The [source audit](sources.json) records the comparison as of 27 December 2026.

## Checking the circuits

The [formulas](CIRCUITS.md) list every gate in evaluation order. The [formal proof](lean/Symmetric.lean) checks the 324 coefficients of each product tensor, the gate schedules and the costs. The [verification script](verify.sh) also checks the original factors, repeats the search and tests that changes to the data are rejected.
