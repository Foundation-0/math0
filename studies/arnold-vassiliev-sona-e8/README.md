# Chokwe Sona, Euler Curvature, Coxeter E8 Isometry, and Discriminant Strata Study

This study formalizes arithmetic identities and finite examples in Lean 4.37.1 with exact Python checks. Names in result identifiers label the mathematical models; historical attribution and novelty are not established by this study.

## Contents

- `ArnoldVassilievSonaE8Core.lean`: 27 public `import Init` Lean 4.37.1 theorems across four pillars, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` or `maxRecDepth` overrides.

- `check_axioms.lean`: `#print axioms` check over all 27 public theorems (1 zero-axiom, 2 `[propext, Classical.choice]`, 24 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_arnold_vassiliev_sona_e8.py`: independent Python verifier using exact `int` and `fractions.Fraction` arithmetic across all four pillars, with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest covering the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `24a3d298a3a85fc77b0822862c451ef87d350c0e287e000c7a932a0819412081`:

```bash
python3 -I -B verify_arnold_vassiliev_sona_e8.py > out_ib.json
python3 -I -O -B verify_arnold_vassiliev_sona_e8.py > out_iob.json
python3 -I -B -W error verify_arnold_vassiliev_sona_e8.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `ArnoldVassilievSonaE8Core.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/ArnoldVassilievSonaE8Core.olean" ArnoldVassilievSonaE8Core.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh ArnoldVassilievSonaE8Core
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/ArnoldVassilievSonaE8Core.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified results and scope

- **Grid arithmetic and finite examples.** On coprime dimensions the defined quantities given by dividing the common product by six and twenty-four obey the divisibility and fourfold identity. This is not a universal theorem about sona walks. The walk calculation matches the formula on seven grids in Lean and 43 grids in Python (1≤m≤9, m<n≤12, gcd(m,n)=1). The list identity at 2i is arithmetic for an arbitrary integer coefficient list; no knot or Kirchhoff identification is formalized. The F2 quadratic-form zero count is independent of the grid calculation. For 2x3 the walk gives seven crossings and v2=4; the hand-entered matrix determinant is 15 and the separate hand-entered coefficient list is checked independently. The knot type and v3 of the grid are not established. The two cut-grid examples are finite witnesses, not minimality claims; spanning-tree counts are Python checks.
- **Curvature expressions and finite examples.** The universal ring identity and integer sign result concern the displayed algebraic expression, not a proof equating it to sdiffK for arbitrary wavevectors. Four explicit pairs in Lean and five in Python check the implemented finite-mode curvature values, and one pair yields +17/468. There is no minimality claim. The finite Jacobi, cosine-sector, discrete-Laplacian and pairwise curvature checks, and the triad algebraic identities, have the domains stated in their theorems.
- **Coxeter and code identities.** Polynomial identities and finite monodromy checks, H8 code counts, and Walsh-Hadamard orthogonality are algebraic and finite results. The W8/4 map gives a 240-root bijection under the stated coordinate normalizations: D8+ roots are stored doubled, Lambda(H8) roots unscaled. In these stored coordinates the theorem gives 2⟨Fv1,Fv2⟩=⟨v1,v2⟩, not an ordinary inner-product isometry on both stored coordinate sets.
- **Discriminant and digit arithmetic.** The conic-pencil/Ferrari polynomial and discriminant identities are modern algebraic statements, not historical identifications. The cyclotomic moment identity and sign parity are universal with their stated hypotheses. Direct Sylvester determinant evaluations apply only to t=2 and N=2..8. The digit-sum and valuation arithmetic is separate from the finite vassilievTC64 definition: its value at N=6 is 4, and the N≤64 equivalence is a finite check. No topological complexity or braid-space lower-bound theorem is formalized.

The labels Arnold, Vassiliev, Polyak–Viro, Levine, and Zeitlin are retained in source identifiers and archived output, but the relevant original works have not been independently checked here. Classical results are not claimed as new. No historical attribution, knot ambient isotopy classification, infinite-dimensional manifold theorem, or topology identification beyond the explicit arithmetic is claimed.
