# Verification receipt

Four complete files cover 23 mathematical obligations. `DirectCrouzeix.uniform_sharpness` adds one.
The primary files are `HilbertCrouzeix`, `PartialPermutation` and `TraceIdealTransportSupport`.
`HadamardCubeFiber` is the fourth. The universal Crouzeix upper bound is outside the claim.
Six literal blocks match `openai/math` sources. Lean 4 blueprints are `uncompiled_source`.
The proof packet, T1–T4 sieve, independent audit, two verifiers and this receipt are in `SHA256SUMS.txt`.
Run `sha256sum -c SHA256SUMS.txt` from the workspace root.

Both verifiers passed `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
Each produced identical stdout in all modes, exit 0, stderr 0 B, PYCACHE=0.

|Verifier|Stdout bytes|Stdout SHA-256|
|---|---:|---|
|`verify_comparator_wave5.py`|671|`79e4842fe3673e036a2a76b9fd42aab1401903e068697dd24c9afd2402ecb142`|
|`verify_comparator_wave5_independent.py`|434|`7a6c62b7c206258af877b9c6f92cefb48e034e6f9710aaabc21bff989dcdf1a0`|

`NO_FORCED_LINK` Finite checks test the proofs and controls. They supply no kernel certificate.
