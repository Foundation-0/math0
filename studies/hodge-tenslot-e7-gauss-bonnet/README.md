# Ten-Slot Integral Hodge, Kronecker Singlet Butterfly, E7 W8/4 Anatomy, and Gauss-Bonnet Phase Transition Study

This study formalizes algebraic identities, arithmetic inequalities and explicitly defined finite data checks. No integral Hodge solution, geometric or coloring theorem, neural-network result, or measured speedup is established.

## Contents

- `HodgeTenslotE7GaussBonnetCore.lean`: 110 public `import Init` Lean 4.37.1 theorems (24 headline pillar theorems and 86 algebraic and combinatorial lemmas) across four pillars, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` or `maxRecDepth` overrides.

- `check_axioms.lean`: `#print axioms` check over all 110 public theorems (38 zero-axiom, 14 `[propext]`, 1 `[propext, Quot.sound]`, 5 `[propext, Classical.choice]`, 52 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_hodge_tenslot_e7_gauss_bonnet.py`: exact Python arithmetic checker (some checks repeat the formula rather than use an independent oracle) using exact `int` and `fractions.Fraction` arithmetic across all four pillars, with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest covering the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `0cb2c2ed57824fbd6e522e6950c991627192afba627e502c08602e74730b7d1c`:

```bash
python3 -I -B verify_hodge_tenslot_e7_gauss_bonnet.py > out_ib.json
python3 -I -O -B verify_hodge_tenslot_e7_gauss_bonnet.py > out_iob.json
python3 -I -B -W error verify_hodge_tenslot_e7_gauss_bonnet.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `HodgeTenslotE7GaussBonnetCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/HodgeTenslotE7GaussBonnetCore.olean" HodgeTenslotE7GaussBonnetCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh HodgeTenslotE7GaussBonnetCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/HodgeTenslotE7GaussBonnetCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified statements and evidence

- **Ten-slot arithmetic:** Catalan formula inequality, principal-minor and finite evaluation identities. The Lean ten-leaf configuration checks integrality, ranks 36 and 41 modulo 2 and vanishing at word 51, with a separate quartic witness nonzero at word 51. The final block-triangular rank-42 inference is a paper argument, not a separate theorem. Python examines additional finite configurations. No Hodge class, variety, cycle class, or reduction from a geometric conjecture is formalized.
- **SWAP and butterfly algebra:** the stated ring identities and the integer matrix factorization obstruction. The two arithmetic formulas have ratios 6,241 and 233,016 at the listed inputs. These are not measured performance or demonstrated implemented operation counts, and the factorization obstruction says nothing about empirical neural-network recall or attention.
- **Root and determinant checks:** the finite W8/4 image and root-subsystem enumerations, transpose/conjugation identities and finite F3² checks. The labeled exponent check evaluates the two supplied formulas 2j(28−j)/2 and 2j(59−j)/4 against their literal values; it does not independently determine determinant degrees, asymptotics or verify any external formula. The separate finite determinant test checks vanishing imaginary parts on one input for j≤5.
- **Euler-counting and triangle data:** conditional counting inequalities and rational angle arithmetic, triangle list lengths, local degree and neighbour checks, and J−P algebra. The Lean checker does not verify each vertex link is a single cycle or connectedness; the stated Euler values use literal counts. These checks do not certify that the examples are closed manifolds, spheres, or tori. The general L-family arithmetic is not a topological construction theorem.

## Attribution and limits

The original verifier identified the following antecedents. Credit is retained here whether or not the source claims can be independently verified. The original author did not record source revisions, so none of these is presented as a pinned version used in this study.

- Tavis Rudd, [elliptic-integral-hodge](https://github.com/tavisrudd/elliptic-integral-hodge), *The Integral Hodge Conjecture in Codimension at Most Four for Products of Elliptic Curves*: named for the principal-minor, Bruhat-Tits and ten-slot questions, including the original label prob:ten-slots. The current public README is accessible; the version used and the designated problem text are not established.
- [Stratum Research Group / TensorSAT](https://github.com/Stratum-Research-Group/TensorSAT): named for the SWAP, butterfly and rank comparisons. Current public README accessible; original revision and source statements not independently checked.
- [ContinuumCoder / Exceptional-Cases](https://github.com/ContinuumCoder/Exceptional-Cases): named for the root-subsystem, Toeplitz and F3² material. This repository identifier was recorded in the original verifier; its README was not accessible here, and the version used is unknown.
- OpenAI Hadwiger–Nelson note, described as chrom7 in the original verifier: named for the degree-counting and triangle-list examples. Exact note, author list, URL and version are not identified.
- Serre II, KNS Q-system and FPP: original labels associated with the third suite; exact works or paper versions have not been identified.

The source statements themselves have not been independently checked against these antecedents. The preceding arithmetic scope is all that is certified; no novelty or priority is asserted. The formula self-check is intentionally reported as such, rather than an independently derived external theorem.
