# Three exact proofs · verification receipt

The mathematical proofs cover all three quoted goals. Lean blueprints remain `uncompiled_source`.
* Finite entropy regularization holds from dimension 3, with a 4,096-cell obstruction in dimension 2.
* Seven independent circle parameters already exclude monochromatic copies with 16⁷ colors.
* The finite graph criterion holds at fixed carrier size, with a unary algebra in the converse.

The proofs cite 25 source lines in three blocks from `openai/math` (upstream provenance only; source files not redistributed here). The T1-T4 review and independent audit record scope limits and negative controls.
Run both scripts from this directory with `PYTHONDONTWRITEBYTECODE=1` using `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
All six runs passed with 0 B stderr, PYCACHE=0 and byte-identical stdout per script. Both verifiers run standalone; upstream source line-pin checks skip gracefully when `refs/` is absent.
* `verify_comparator_wave2.py` produced 509 B, SHA-256 `14d5d0bb030a700bec0addaa4ccf1e9dcf175855a4379c3ce4d98ad0b1778d00`.
* `verify_comparator_wave2_independent.py` produced 394 B, SHA-256 `636c40051860cac60daffd1d9f11c72117d4bc088912e4222f08b69f484a4795`.

Verify the deliverables with `sha256sum -c SHA256SUMS.txt`.
