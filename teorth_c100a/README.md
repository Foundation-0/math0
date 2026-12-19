# Unit equilateral triangle avoidance in the plane

A Lebesgue-measurable set in the plane containing no unit equilateral triangle has upper Banach density at most **0.546303906949**. This is a computational bound pending external review.

The useful quantity to change was the coefficient of the unit pair. For a hypermetric row whose signs sum to one, the score on the all-ones vector is zero. Consequently any linear combination of those rows leaves $K+G$ fixed. Since the floor cannot exceed the value at zero, the best possible bound from changing only the floor in [Devin Wright's certificate](https://github.com/teorth/optimizationproblems/pull/1041) is bounded below by $51089706654/93483544013$.

I kept [Nakul Tiruviluamala's three probes](https://github.com/theslyprofessor/planar-triangle-free-c100a/tree/1b563af360e710635cf1f474f2b5e21d6bea6426) and changed the finite scores. The total pair weight at distance one increases by **61,899,000**. Every other pair weight summed by distance, and the total singleton weight, are unchanged before adding auxiliaries. The cost in the sum of the three maxima is **14,534,341**. Nineteen hypermetric inequalities bring the spectral floor within one integer unit of the constant mode.

The [proof](proof.md) gives the averaging argument, finite maximisation, restricted linear programme and Bessel estimates. The final inequality is

$$
d^2+93545443012d\le 51104240995.
$$

## Replay

Run from this directory with Python 3.12, Bash, curl and sha256sum.

```sh
bash replay.sh
```

This downloads the pinned predecessor certificate and verifier, checks both digests and runs the unmodified integer verifier on the rebuilt certificate. The [patch](patch.json) contains only the changes and the data for the small rational programme. The expanded, sorted, compact JSON has SHA-256 `2bca2d3f1a31e843f0bcc3a73d41f46b14d54944222c9d8b2fc99d7ae739f344`.

For both verification paths use a C++17 compiler and Python with `python-flint==0.9.0` installed in the active environment.

```sh
bash replay.sh --both
```

* [build.py](build.py) adds signed edits to the probe scores, appends the transfer tables and replaces the auxiliary and spectral data. It also checks the exact comparison and the last decimal place.
* [basis.py](basis.py) reconstructs a 20 by 20 rational system with outward-rounded coefficients and solves it and its transpose exactly.
* [orbits.py](orbits.py) extends each new ordered matching to an isometry and checks it against the original tables.
* [second.py](second.py) and [second.cpp](second.cpp) take the expanded certificate alone. They reconstruct distances, triangles, truth tables, spectra and the polynomial independently of the predecessor verifier and the construction code. The C++ search uses both wings explicitly. Arb bounds the Bessel sum on the entire half-line.
* [mutations.py](mutations.py) checks 23 rejection cases, including a legal witness with its correct score in place of a true maximum.

The integer replay covers 34,802 intervals. Its summary prints the integer part rounded down for the worst lower bound, so the two displayed integers on either side of the strict comparison coincide. The verifier compares the full scaled integers before printing. The separate Arb replay gives a minimum secant bound above $-3836040669.524$, strictly greater than $-3836040670$.

The new code and checks were prepared with AI assistance. Both replays are automated checks on the submitter's side. The probe geometry follows [Sonny](https://github.com/SonnyChecksIn/unit-triangle-density-100a/tree/f6fcf2da04493caa564b45b05d9116cc574c9f7a), [Wright](https://github.com/d3lefts/d3lefts/tree/d74b772e98e05bcd89232a6cac1ab87b68ffdc54/research/unit-triangle-density/2026-12-15) and Tiruviluamala. The upstream files remain with their authors.
