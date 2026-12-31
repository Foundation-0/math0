# Retracing and feedback · verification receipt

These SHA-256 digests cover the original sealed files before public editorial changes and the listed output streams. The current file digests are in `SHA256SUMS.txt`.

- `ns_ratchet_and_feedback_engine.py` `e0261810d97ab8153681ac29cd4225435cb7b20b9dfad9e0ac646c2417a55a0d`

- Standard output from `ns_ratchet_and_feedback_engine.py` `b6e2c4c94f0adbea2b65e0baf81358fdbdc3a6d2dc63c700ad3016a524f22277`

- `verify_ns_ratchet_independent.py` `0a1ecb7dbce6d210d7066ea276abe8716b25453894bbd99a283639b8ef662b20`

- Standard output from `verify_ns_ratchet_independent.py` `f19c4e2115b6d98d162928c932928a2dd3f263151efb3ad4ee567aecdf04726c`

- `NON_NORMAL_RATCHET_REPORT.md` `b09d345b9c4814843ab99f616f51409da0302451fd04ee384700172916c61463`

- `RECURSIVE_WHY_PEEL_RATCHET.md` `138689b54d8493aaabea354d8e6ab7cc822d88621b8bc0af90e7acf50af861fe`

- `NS_DEC31_BARE_OPERATOR_SPEC.md` `c944d160e7111d36d758c90bc38892fdd9b193dc1f9227c41f36154a94b2848f`

- `NS_RATCHET_INDEPENDENT_AUDIT.md` `96db4c3cb330aace67d4d2ed6fefc3c6d519b2e25a379e064a856273059a0d72`

Modes `-I -B`, `-I -O -B` and `-I -B -W error` produced identical bytes per program, zero exit status, 0 B stderr and no bytecode cache.
Independent replay passed. The scope is finite exact checks and source review. No formal build was run.
