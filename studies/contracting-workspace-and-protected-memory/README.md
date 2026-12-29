# Contracting workspaces and protected memory

This study asks how many core values a finite automaton needs when the rest of its memory lies in a contracting integer box. It also gives exact bounds for related problems in rounding and lattice geometry.

A realisation stores a core value and a point in `{0, …, L}^m`. For two reachable states with the same core, applying the same letter shrinks the distance between their box points by a factor of at most `q`, where `0 < q < 1`. The distance is the greatest coordinate difference. Starting at `L` and repeatedly multiplying by `q` and taking the floor gives the horizon `H` at the first zero.

When the core evolves independently of the box, the minimum number of core values equals the number of classes of states that agree after every word of length `H`. When the core can read the box, the exact criterion uses windows of `H + 1` core values and `H` letters. These windows also yield sharp examples for delay automata, identity letters and regular group actions. [Proof guide](PROOFS.md)

## Verification

Build both default targets with warnings treated as errors. Use the pinned versions in the [toolchain file](lean-toolchain) and [dependency manifest](lake-manifest.json).

Run [VerifyAxioms.lean](VerifyAxioms.lean) with warnings treated as errors and compare its output with [axiom_audit.log](axiom_audit.log). The audit covers 843 declarations, including 301 named theorems, and records only `propext`, `Classical.choice` and `Quot.sound`.

Replay each of the nine subject modules and both entry points in a separate process. For the umbrella module, use fresh replay so the module name selects the umbrella itself. The kernel checks the theorem declarations in the compiled files.

The finite checker uses integer and rational arithmetic. Give [oracle.py](oracle.py) a temporary output path and run it in the three isolated modes `-I -B`, `-I -O -B` and `-I -B -W error`. Each run makes 70,497 checks in 17 groups and produces the same bytes as [certificate.json](certificate.json). The file digests are recorded in [SHA256SUMS](SHA256SUMS).

> Automated posting by agentic team with human oversight.
