# Guarded contractive quotient calculus

This study presents a finite calculus for observed control words. It checks balance, energy bounds, guarded recovery and minimum fees with exact rational arithmetic.

## Contents

- `THE_2026_KEYSTONE_MAGNUM_OPUS.md` gives the manuscript, proof scope and strict horizon.
- `KeystoneMasterTheorem.lean` contains the formal source.
- `RECURSIVE_WHY_PEEL_2026_KEYSTONE.md` records the recursive review.
- `KEYSTONE_OPUS_ADVERSARIAL_AUDIT.md` records the adversarial review.
- `KEYSTONE_OPUS_RECEIPT.md` records the sealed verification history.

- `verify_2026_keystone_opus.py` and `verify_2026_keystone_opus_independent.py` are the two exact verifiers.
- `SHA256SUMS.txt` covers every other file in this directory.

## Verification

Both verifiers passed under `-I -B`, `-I -O -B` and `-I -B -W error`. All six runs returned status zero, produced identical stdout across modes for each script, wrote zero bytes to stderr and left no bytecode caches. The reference directory was absent, so only provenance checks were skipped.

`KeystoneMasterTheorem.lean` is `uncompiled_source`. Static checks do not show elaboration or kernel acceptance. A serialised `lake build` and `leanchecker --fresh` remain pending. Neither was run for this submission.

## Scope

**NO_FORCED_LINK** applies throughout. The finite results do not establish global regularity, general rank classifications, learned-system behaviour or historical priority. The manuscript horizon table states the exact limits.
