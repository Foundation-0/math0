# Effective Multiplicative Unlikely Intersections on G_m^n

This study formalises exact results around the Zilber-Pink unlikely
intersection programme on split tori `G_m^n`. It covers multiplicative
relation lattices with Hermite normal form witnesses, codimension
excess, and the `V^oa` (open anomalous) necessity condition.

It also gives an unbounded `{2, 3}`-unit classification of `x + y = 1`,
Skolem order-3 vanishing as a one-dimensional unlikely intersection,
and an exact equivalence between bare-operator coercivity and
`P1 + P2 + P4` defect trapping.

Everything is proved inside the Lean 4.37.1 kernel over exact integer,
rational, and finite-place structures. The general Zilber-Pink conjecture
for arbitrary mixed Shimura varieties is not claimed; see the scope
boundary below and in the monograph.

## Files

- `ZilberPinkUnlikelyIntersectionBridge.lean` proves 154 theorems with
  `import Std` only. Zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`. Every theorem reduces to the standard kernel
  foundations (`propext`, `Classical.choice`, `Quot.sound`) or to zero
  axioms where purely constructive.

- `ZILBER_PINK_BRIDGE_MONOGRAPH.md` gives the deductive architecture,
  the flagship theorem inventory, and the scope boundary for each
  pillar.

- `verify_zilber_pink_bridge.py` is the primary exact verifier. It uses
  `fractions.Fraction` and `int` only, with zero floating point and zero
  bare `assert` statements. It reports 2739 exact checks and kills 12 of
  12 negative controls.

- `verify_zilber_pink_bridge_independent.py` is a zero-shared-code
  independent verifier. It builds its own coprime integer quotient ring
  and valuation unit group from pure `int` Euclidean GCD, and certifies
  lattice rank through Plucker minors instead of row HNF traversal. It
  reports 423 checks and kills 14 of 14 tamper mutations.

- `SHA256SUMS.txt` seals every file in this directory except itself.

## Theorem inventory

- Pillar I.A: multiplicative relation lattices in `Z^n`, `L^1` and
  `L^inf` norms, Holder duality, Hermite normal form pivot witnesses
  with kernel-proved linear independence, unimodular saturation.

- Pillar I.B: codimension excess `(codim V + codim T) - n`, the
  torsion-coset infinite intersection obstruction, `V^oa` necessity, and
  concrete counterexamples on `x * y = 1` in `G_m^3` against the open
  anomalous line `x + y = 1` in `G_m^2`.

- Pillar II.A: finite-place valuation coordinates, heights, and
  Minkowski-Siegel short relations by constructive pigeonhole.

- Pillar II.B: unconditional unbounded `{2, 3}`-unit descent on
  `x + y = 1` (7 positive and 21 signed solutions) and 2-relation
  certificates on the non-anomalous curve `C_6` in `G_m^3`.

- Pillar III: exact reduction of Skolem order-3 vanishing to
  one-dimensional unlikely intersections, with companion-matrix
  certification.

- Pillar IV: bare-operator equivalence to `P1 + P2 + P4`
  coercivity-defect trapping, with boundary sharpness.

## Run the checks

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_zilber_pink_bridge.py
python3 -I -O -B verify_zilber_pink_bridge.py
python3 -I -B -W error verify_zilber_pink_bridge.py
python3 -I -B verify_zilber_pink_bridge_independent.py
python3 -I -O -B verify_zilber_pink_bridge_independent.py
python3 -I -B -W error verify_zilber_pink_bridge_independent.py
sha256sum -c SHA256SUMS.txt
lean -o ZilberPinkUnlikelyIntersectionBridge.olean ZilberPinkUnlikelyIntersectionBridge.lean
LEAN_PATH="." leanchecker --fresh ZilberPinkUnlikelyIntersectionBridge
```

Both verifiers print byte-identical stdout across the three interpreter
modes and exit 0. Each refuses to pass when a negative control or
tamper mutation escapes.

## Scope boundary

Proved unconditionally in the kernel:

- HNF linear independence and `GL_3(Z)` saturation witnesses.

- Codimension excess and the `G_m^2` / `G_m^3` anomalous counterexamples.

- Valuation height isolation and Minkowski-Siegel short relations.

- The unbounded `{2, 3}`-unit classification of `x + y = 1` and `C_6`
  in `G_m^3`.

- Skolem order-3 certification and the `P1 + P2 + P4` equivalence.

Not claimed: general Zilber-Pink for arbitrary mixed Shimura varieties
or abelian varieties, transcendental Baker-Wustholz logarithmic forms
over general number fields (taken as explicit positive hypotheses
outside `S = {2, 3}`), and an unconditional general Skolem decision
algorithm for arbitrary order `m >= 5`.
