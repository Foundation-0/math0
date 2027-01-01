# Finite Gestalten, Weil and SKI obstructions

This study provides three Lean 4 source modules and two independent static verifiers. It lets reviewers inspect finite filtration, reciprocal polynomial and term rewriting arguments, then replay their exact arithmetic checks.

## Status

| Module | Status |
| --- | --- |
| `IntegralSpectralGestalten.lean` | `uncompiled_source` |
| `WeilLiPolyaObstructions.lean` | `uncompiled_source` |
| `NonErasingSKICube.lean` | `uncompiled_source` |

All 40 theorem declarations remain uncompiled. Serialized `lake build` and `leanchecker --fresh` have not run. No elaboration or kernel acceptance is claimed.

**NO_FORCED_LINK.** These finite results prove neither global RH nor global Weil positivity. They give no physical heat or energy bound.

## Guides

- [Original theorems report](LEAN4_WAVE5_ORIGINAL_THEOREMS_REPORT.md): statements, witnesses and scope.
- [Recursive why peel](RECURSIVE_WHY_PEEL_LEAN4_WAVE5.md): assumptions and failure tests.
- [Adversarial audit](LEAN4_WAVE5_ADVERSARIAL_AUDIT.md): source review and limits.
- [Verification receipt](LEAN4_WAVE5_RECEIPT.md): exact checks and output digests.

## Replay

Run these commands from this directory:

```sh
sha256sum -c SHA256SUMS.txt
for script in verify_lean4_wave5_static.py verify_lean4_wave5_independent.py
do
  python3 -I -B "$script"
  python3 -I -O -B "$script"
  python3 -I -B -W error "$script"
done
```

The verifiers resolve the three sources beside each script. No `refs/` directory is needed. Each mode must return exit code 0, with byte-identical standard output, empty standard error and no bytecode cache.
