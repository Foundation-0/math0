import CoreCertKernelV2.K9
import CoreCertKernelV2.K11a
import CoreCertKernelV2.GapRows

/-!
# CoreCertKernelV2 — Tier-1 pure-`Init` surface (Lean 4.37.1)

Modules (all import only `Init`):
* `CoreCertKernelV2.K9`      — K-9 QuotientBlindness / integer certificate family.
* `CoreCertKernelV2.K11a`    — K-11a F_q norm-one obstruction and F₄ Hermitian coset-parity bounds.
* `CoreCertKernelV2.GapRows` — K-11a gap-row verifier: `famG q y > 0` for `q ≥ 2, y ≥ 1`
  via 107 kernel-checked SLP shards.

K-10 (Landau) is staged in `scratch/K10.lean`: it is not imported here because its four
`d = 540` cap decides exceed the 1.5 GB kernel memory budget (see OPUS_STRIKE05_REPORT.md).
-/
