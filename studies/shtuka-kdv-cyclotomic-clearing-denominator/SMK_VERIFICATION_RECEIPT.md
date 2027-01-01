# Verification receipt

The independent audit passed. Each of four programs produced identical stdout under `-I -B`, `-I -O -B` and `-I -B -W error`, with 0 B stderr and no bytecode cache.

Run `sha256sum -c SHA256SUMS.txt` for all staged files and `python3 -I -B replay_smk.py` to reproduce the output hashes.

## SHA-256 of staged source and text

- `README.md`  `f388a27a10a19b3ba77ddbe5d43650418987270d2dc776dfd4541214331b0715`

- `RELATIONAL_SMK_SPEC.md`  `57ebefe9aac0519e9ee843815dcb60cfc384e37414f39e0e5a15f658a4cb4f22`

- `SMK_ADVERSARIAL_AUDIT.md`  `fd88311cd8431065dd4af7d0630fe7ded44b25c36cff2bfd9135b828541174e6`

- `RECURSIVE_WHY_PEEL_SMK_BRAID.md`  `0a4b94c2f820085ef3a6b21852152bc83073bb7b50b2eb253bfd6cd737d4bce8`

- `RECURSIVE_WHY_PEEL_SMK_RELATIONAL.md`  `688c02a1799ab451dac1b9a854e7916fcb2f94d75ca2c5f3ee51d49f27bfd02f`

- `SMK_RELATIONAL_REPORT.md`  `60854a4f259b1b87b12987e50635d449cb149cefb0c1f0e8ff03cb9cec16f8bd`

- `replay_smk.py`  `8b009920b9d2ec1b30ce5e4939ef04201d8c99a5dd877f4d8608197cfb31bf47`

- `smk_relational_engine.py`  `99c41ee4b261d1c09d55976cf33d82a6f2a9c396f1fb5d336f5c52f1cbb36d98`

- `trace_class_depth.py`  `c19914e220c7ad815fb6cb65aeff64f1ecb5a786b5f39dd3a4904db4b32fb2fd`

- `verify_cyclotomic_depth.py`  `ef03387cc74678a6769b491c639e43d905104c9317583264c74785d76f2809eb`

- `verify_smk_independent.py`  `571b40ccc624965fe32b18548177088f246be128e5c8e7b8a51d57c143349e1f`

## SHA-256 of standard output

- `smk_relational_engine.py`  `3f7d6c142725446c00ef60f2dbad25f4dfb229af81abf74aaa36af0e9ad0d3fe`

- `verify_smk_independent.py`  `fb0885b1ade255425468d66aa73a9b6ebc801430989d3e00773302cb20336727`

- `trace_class_depth.py`  `964f7d29612ad8d03a36ac8ad2eb004fb07d5addc6dfb203d040ef7c3a5dcaae`

- `verify_cyclotomic_depth.py`  `0740255e701f771e1354f018d8697e7532e22969a1ba9dbf3f26cfd74d171111`
