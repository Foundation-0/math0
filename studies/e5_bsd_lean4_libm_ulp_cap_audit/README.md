# BSD `E_5` Lean 4 Formalization + Exact-`Q` Transcendental `ulp` Porting-Hazard Audit

This study packages two verified artifacts:

1. **`e5_bsd_lean/`**: a standalone, pure-`Init` Lean 4.36.0 formalization of the
   Tier-A arithmetic core of the Birch–Swinnerton-Dyer benchmark curve
   `E_5 : y^2 = x^3 - 25x` (after Roy Herbert, *Continuity and the
   Birch–Swinnerton-Dyer Problem*, Zenodo 25838980), plus a sharp 5-adic
   obstruction asymmetry for the quartic descent family
   `d·u^4 + (100/d)·v^4 = w^2` (`d` dividing `100`): `d = 10` dies already at `mod 25`
   (a 25x smaller modulus than the classical `mod 125` obstruction), while
   `d = 2` survives `mod 25` and dies sharply at `mod 125`.
   - **13 public theorems, 0 Mathlib, 0 `sorry`, 0 `native_decide`, 0 custom axioms.**
   - Universal over all integers `u v w : Int` (finite `Fin 125` enumeration does not suffice) `mod 25` `d = 10`
     insolubility and `mod 125` `d = 2` insolubility, with explicit non-vacuous
     witnesses (`d = 2` soluble mod 25 at `(u,v,w) = (5,1,0)`; valid Selmer
     `d = 5` at `5·1^4 + 20·1^4 = 5^2`).
   - Cleared-denominator duplication `2P = (1681/144, -62279/1728)` for the
     generator `P = (-4, 6)`, the congruent-number-5 right triangle
     `(3/2, 20/3, 41/6)`, and CM-inert `#E_5(F_p) = p + 1` for
     `p in {3, 7, 11, 19, 23}`.
   - Axiom audit (`CheckAxioms.lean`): every theorem depends only on standard
     Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) or none at all.

2. **`verify_e5_libm_ulp_cap.py`**: a pure-Python-stdlib (zero floats, zero
   bare `assert`s, exact `int`/`Fraction` arithmetic only) verification suite
   auditing transcendental-function `ulp` bounds as a porting hazard for
   validated numerics (CAP ball arithmetic à la the Navier–Stokes certificate
   projects) against Paul Zimmermann et al., *Accuracy of Mathematical
   Functions* (glibc 2.44, Table 3/4):
   - All `4/4` CUDA Group A and `8/8` Group B functions pass their assumed
     relative-error bounds under CUDA 13.3.1 (`log1p` at `3.00u` holds only a
     `0.1u` margin), while porting the same assumptions unaudited to
     **OpenLibm 0.8.7 `pow` (636 ulp = 424x over the 3u bound)**,
     **glibc 2.44 `sinh` (1.94e19 ulp)**, or **AMD LibM `sin/cos` (10.1 ulp)**
     shatters enclosure soundness.
   - Exact `Fraction` proof that glibc 2.44's worst-case `cosh(2^-26)` input
     hits the Table-Maker's Dilemma midpoint: naive 2-term Taylor rounds to
     `1`, while the true value rounds to `RN = 1 + 2^-52`.
   - Exact binary64 cancellation failure `(2^54 + 1) - 2^54 = 0` versus
     Mandelbaum–Watson `[257, 263]` redundant-residue (RRNS) exact recovery,
     including live single-channel fault repair via 1-drop consistency.
   - Reports `6/6` pillar checks PASS and `6/6` adversarial traps CAUGHT.

See `DISCOVERY_MAP.md` for the full technical map.

## Reproduce

### Python verification suite (3 modes, byte-identical output)

```sh
cd studies/e5_bsd_lean4_libm_ulp_cap_audit
python3 -I -B verify_e5_libm_ulp_cap.py
python3 -I -O -B verify_e5_libm_ulp_cap.py
python3 -I -B -W error verify_e5_libm_ulp_cap.py
```

All three exit `0`, emit `0` bytes on stderr, report `6/6` PASS and `6/6`
TRAPS, and produce byte-identical stdout
(SHA-256 `de85907faa4510c51d0d223b8f24829ced806973adf7eb6af97fda12dd47ba55`).

### Lean formalization

```sh
cd studies/e5_bsd_lean4_libm_ulp_cap_audit/e5_bsd_lean
lake build --wfail        # builds E5BsdTierA with zero warnings
lake env lean CheckAxioms.lean   # prints the axiom dependencies of all 13 theorems
```

Requires the Lean 4.36.0 toolchain pinned in `lean-toolchain`
(`leanprover/lean4:v4.36.0`); no Mathlib or other dependencies
(`lake-manifest.json` has an empty package list). `CheckAxioms.lean` must show
only `propext`, `Quot.sound`, `Classical.choice` (standard axioms) or
"does not depend on any axioms"; never `sorryAx` or any custom axiom.
