# Survey: continuum and aletheia against the December 2026 claims

Made 13 December 2026 by an AI reader over both `main` trees and all open
PRs (19 in continuum, 15 in aletheia). Keyword search plus READMEs and
selected PR bodies; nothing was run. Neither repo states a dependence on any
claimed result. Both work almost entirely in exact ℚ, quadratic rings and
pure-`Init` Lean, where the real-closed-field theory is already decidable.

## continuum

1. **PLAUSIBLE. PR #33 (`packages/trig-creal`, `packages/coxeter-pi-dichotomy-nonade`), PR #35 (`packages/lattice-isotropy-upgrade`), main `packages/pi-packing-covering-dichotomy`, `packages/schur-steklov-galois`.** Niven–Chebyshev proofs that angles such as arccos(1/3)/π are irrational. Schanuel on {iπ, iθ} upgrades each to algebraic independence of θ and π. This would be an axiom-backed extension of zero-axiom packages. Effective Roth does not apply: the ratios are transcendental.
2. **PLAUSIBLE. main `studies/galactic-shadow-duality` (`galactic_shadow_verifier.py` about ll. 1832–1846, REPORT rows 8–9).** Compares AKS (b^6), APR-CL and probabilistic Miller–Rabin. Deterministic Miller with Bach's bases becomes an unconditional ~b^4 competitor and changes the deterministic rows.
3. **PLAUSIBLE, modest. main `periodic-table-invariants` Class A (README l. 15).** Finite witnesses such as 3^53 > 2^84. Explicit abc would give an all-(p,q) statement, but Baker-type bounds already do.
4. **TENUOUS. main galactic-shadow row `pass_omega_9_4_vs_strassen_q28c`.** Already consumes OpenAI's ω = 9/4 claim.
5. **TENUOUS. PR #51, PR #49.** Krawczyk and Sturm boxes on rational polynomial models, all first-order real-algebraic. Schanuel decidability matters only if exp or tanh closures are introduced.
6. **TENUOUS. PR #37 `PhysicsPack/LogBounds.lean`; PR #39 `NimbusSheaf/StepanovWeilToy.lean`** (explicitly disclaims analytic RH).

## aletheia

1. **PLAUSIBLE, the main precedent. `evidence/track-s93-openai-omega94-vs-vpvnp-forensics/`.** A forensic audit of an earlier `openai/math` claim: pinned commits, paper-versus-Lean statement fidelity, a count of expected `sorry` stubs, a trust-escape scan. The template fits both new claim sets.
2. **PLAUSIBLE. PR #153 (`aletheia/lean_nonvacuous_filter.py`).** Per-theorem vacuity classifier; the statement-only files are a direct test input.
3. **PLAUSIBLE. PR #146 (`aletheia cite-audit`).** Citation-witness binding for citing the manuscripts with exact spans.
4. **PLAUSIBLE. `aletheia/atlas_retraction_gate.py`.** Atlas statuses include `CONJECTURED`, `PROVED`, `RETRACTED`, `QUARANTINED`; the claims and their corollaries could be nodes. No populated atlas data on main.

## Existing aletheia rules for unverified or conditional claims

- Provenance tags (`spec/LAWS_AND_GATES.md` §2.3): `verified | source_claim | hypothesis | uncompiled_source`. An announced result is `source_claim`.
- Strict formal-proof rule (`domains/mathematics-and-formal-proof.md`): no "formally verified" label without a compile with zero `sorry`/`admit` and zero custom axioms.
- Lean audit (`aletheia/audit_check.py --lean-audit`, `lean_audit_hardening.py`, `lean_r13b.py`): fail-closed on `sorry`, axioms, `native_decide` and similar; `LEAN4_AXIOM` has an `allowed_axioms` allowlist, the only sanctioned route for a named-axiom conditional theorem.
- Constructive gate (`aletheia/constructive_gate.py`): `#print axioms` profile, self-assumption screener, `comparator.json`.
- Retraction propagation (`atlas_retraction_gate.propagate_retractions`): anything depending on a retracted node becomes `COMPROMISED`.
- **Gap:** no status for "claimed proved, statement only, awaiting verification", and no schema for "theorem conditional on external claim X". Today it must be encoded as `source_claim` plus an allowlisted axiom plus an atlas dependency edge.

## No connection found

Effective Roth, small divisors, KAM; Skolem (Chebyshev zeros are settled by
Niven); class groups; odd zeta values and periods; Mordell, Vojta,
Zilber–Pink, torsion, Mumford–Tate, Leopoldt; GRH-based hashing; continuum
thesis, PT–Krein, Schur–Hagedorn, PRs #46, #42, #43, #48, #34, #36, #38, #40, #47.
