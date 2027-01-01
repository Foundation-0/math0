# Verification receipt

## Scope

The two selected alternatives are disjoint from each other and from all 52 excluded stems. Both are complete for the specified public statements. The count theorem is conditional. The ring theorem requires an existential witness with the displayed properties. It does not specify a particular cone or assert any further geometric property.

| N0 statement | Lines | SHA-256 of the public file |
|---|---|---|
| `TotientCompanionZero.lean` | 95 to 98 | `6e6e993b423efc7a30384d656956721918f9c484fca64036169715106799c878` |
| `SurfaceConeCandidateSupport.lean` | 8 to 13 | `c75e9be97bcb12a6c289b6652337fc32398064fe8bef7cd910110a9d96fae56e` |

Only the two public statement files were used for upstream provenance. The definitions needed for the totient statement are included in its standalone module. The proofs were developed independently. Both modules import only the same mathematics library.

## N1 mathematical and source checks

Both modules retain the status **uncompiled_source** pending a project build. Direct elaboration from standard input with formal toolchain 4.34.1 accepted each complete source separately against the installed mathematics library, with warnings treated as errors. No project build was run and no module objects were emitted.

Each public declaration has the exact signature in the lines above. The separate dependency checks reported only `propext`, `Classical.choice` and `Quot.sound`.

* `TotientCompanionZeroProof.lean` proves `OAI.TotientAsymptotic.companion_zero_case` by restricting `companion_zero_all`. The uniform vanishing holds before taking a limit. The converse for count windows in the mathematical report is an additional paper result.

* `SurfaceConeCandidateSupportProof.lean` proves `OAI.SmallCM.candidate_ring_properties`. Its witness is three successive power series rings over the complex numbers. Grouping coefficients identifies this with the three-variable series in the report. The formal argument proves normality directly, without requiring a formalisation of the report's stronger factoriality result.

For the latter argument let the base be a Noetherian normal domain and let its fraction field be K. An integral fraction over the series ring has a single nonzero series denominator clearing all its powers. Embed the fraction into the fraction field of K[[T]]. The same denominator works there, so the image is almost integral and hence integral over the Noetherian ring K[[T]].

This ring is integrally closed, so the image is a series g. To descend its coefficients, strip the initial power of T from the denominator by shifting the cleared products. The remaining denominator has nonzero constant term. Taking constant terms shows that the constant term c of g is almost integral over the base and thus belongs to the base.

The denominator also clears every mixed product of powers of g and g minus c by distributivity. After shifting down again it clears all powers of (g minus c) divided by T, with the division applied before exponentiation. Iteration descends every coefficient. Injectivity of the field embedding gives the required equality in the original fraction field.

The dimension proof uses the regular element T at each step and identifies the quotient by T with the coefficient ring. Reduction of nonunits to their constant terms identifies the residue map. Completeness is transported from multivariate series by identifying the image of the three variable generators with the maximal ideal.

## N2 exact finite checks

Each verifier ran as the only file in a fresh temporary directory in each of the three modes below. Each mode exited successfully with 0 B on standard error, byte-identical standard output within each verifier, and PYCACHE=0. These tests check finite consequences and mutation detection. The universal proofs are separate.

```sh
python3 -I -B verify_crown_number_packing.py
python3 -I -O -B verify_crown_number_packing.py
python3 -I -B -W error verify_crown_number_packing.py
```

The same modes apply to `verify_crown_number_packing_independent.py`.

| Verifier | Output bytes | Mutations rejected | SHA-256 of standard output |
|---|---:|---:|---|
| Primary | 177 | 6 | `3ef57954a0532711a84217239e7474846b7fb951d8872c7762c32b41168fa2cf` |
| Independent | 369 | 8 | `1f8fb0a1550feebb04da546dd9860d1f01e5faa29f3bffba6d0ddc9da1ee551d` |

Run `sha256sum -c SHA256SUMS.txt` from the packet directory to verify the listed artefacts. The manifest excludes itself, upstream inputs and assignment briefs.
