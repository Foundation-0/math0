# Navier-Stokes and motives bare-operator bridge

This study compares finite certificates for three-dimensional Navier-Stokes flow with algebraic models of Grothendieck motives. It gives seven theorems across five investigations, exact rational checks, and explicit limits on each comparison.

## Investigations

1. **Observable quotients.** Theorem 1 identifies the minimal quotient that preserves all readouts and continuations. This supplies a precise test for comparisons between certificate records and realisation theories, without asserting that a geometric motive exists.

2. **Dilation and dissipation.** Theorem 2 classifies finite shtuka flags and their oriented jumps. Theorem 3 records `NO_FORCED_LINK` obstructions: viscous energy loss excludes an energy-preserving reversible comparison, a non-expanding inverse, and a bounded inverse on the full shear space. Reversible Frobenius or dilation models therefore do not follow from Navier-Stokes scaling.

3. **Schur elimination and primitive coercivity.** Theorems 4 and 5 connect the Stage 13 negative-direction elimination architecture and weighted coercivity with positive graphs, radical removal, primitive Hodge-Riemann signs, and a converse graded-algebra construction. The selected section and its Schur complement remain essential.

4. **Forced-flow bilinear structure.** Theorem 6 separates tensor rank from arithmetic error. It covers the forced Navier-Stokes transport bilinear form, sharp product-error envelopes, the zero-error clause, and exact Ozaki style integer splitting.

5. **Finite determination.** Theorem 7 gives quantitative fibre uncertainty, resolution thresholds, and conditional contraction bounds. A forced-flow counterexample shows when identical observations cannot establish absence of forcing.

The unforced blow-up certificate is context for these finite operator results. This study does not rerun its numerical certificate, prove a new singularity result, construct a geometric cycle, or establish general non-integrability.

## Formal verification scope

`MotivicCoercivityRealizationBridge.lean` was directly checked with Lean 4.34.1. It contains 23 public theorems and one private helper, with zero `sorry`, zero `native_decide`, and zero custom axioms. Dependency inspection found only `Quot.sound`, `propext`, and `Classical.choice`.

The module proves abstract quotient, Schur slicing, scalar coercivity, and dissipation results. It does not formalise the graded-algebra construction, continuum estimates, numerical certificate, or general tensor-rank argument.

## Standalone exact verifiers

Run both scripts from this directory. They use only exact `int` and `Fraction` arithmetic and need no reference directory or third-party package.

```sh
python3 -I -B verify_ns_motives_bridge.py
python3 -I -B verify_ns_motives_bridge_independent.py
```

Each script also supports optimisation and warnings-as-errors checks:

```sh
python3 -I -O -B verify_ns_motives_bridge.py
python3 -I -O -B verify_ns_motives_bridge_independent.py
python3 -I -B -W error verify_ns_motives_bridge.py
python3 -I -B -W error verify_ns_motives_bridge_independent.py
```

`SHA256SUMS.txt` covers the seven source files and this README. Check it with:

```sh
sha256sum -c SHA256SUMS.txt
```
