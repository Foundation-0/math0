# Independent Exact-Arithmetic Verification

`verify.py` cross-checks every main theorem in `Challenge.lean` independently of Lean using only the Python standard library (`fractions.Fraction` and exact integers; zero floating-point arithmetic, zero bare `assert`s).

## What It Checks

- **Independent reduced-Laplacian solver:** computes harmonic potentials via exact rational Gauss–Jordan elimination, verifies Kirchhoff's current law at every free vertex, checks power equality from terminal currents, checks the Dirichlet energy gap on a nontrivial trial potential, and verifies two-terminal connectivity via independent graph flood fill.
- **Exhaustive $K_3$ all-pin-partition sweep (`2,048` cases):** exhausts all $4^3 = 64$ base/bundle support masks on three vertices (unweighted and seeded rational weights) across all four pin counts ($0, 1, 2, 3$ pinned vertices) and four contrasts ($1/3, 1, 7/5, 2$), verifying both one-interior zero defect (when $\ge 2$ vertices are pinned) and zero gain (when $\le 1$ vertex is pinned).
- **Exhaustive $K_4$ sweep (`2,187` cases):** tests all $3^6 = 729$ disjoint base/bundle edge assignments on four vertices at contrasts $1/3, 1, 2$, inverting each response directly for the four-vertex divider-and-spur conductance $k$ without reusing the convex-interpolation proof.
- **Seeded multi-pin rational networks (`64` cases):** tests networks on $3$ to $8$ vertices with $2$ and $3$ pinned boundary values at seeded rational contrasts and verifies exact four-vertex compression.
- **Extremisers, mixtures, and witnesses:** verifies the four-vertex witness $(10, 6, 4, 9)$ at $t = 2$, balanced and tilted Wheatstone bridges, floating-component gauge freedom, matched extremal pairs, and parallel convex mixtures.
- **Negative controls (`18/18` targeted mutation kills):** confirms that corrupting conductances, contrast positivity, boundary pins, Kirchhoff's law, any of the lower/upper/tangent residual identities, spur conductances, flat-case gaps, three-vertex witness responses, or forged upper defects under 1-pin and 3-pin partitions triggers its exact expected rejection.

## Running

```bash
python3 -I -B verification/verify.py
python3 -I -O -B verification/verify.py
python3 -I -B -W error verification/verify.py
```

All three invocations exit `0` and produce byte-identical output.
