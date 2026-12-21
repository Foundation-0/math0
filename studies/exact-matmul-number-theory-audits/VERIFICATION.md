# Verification receipt

All three modes are `-I -B`, `-I -O -B`, and `-I -B -W error`. Output hashes below are SHA-256 and refer to raw output bytes. Collatz and K64 were run with Python 3.14.8. The matrix verifier used Python 3.12.16, NumPy 2.5.5, SciPy 1.18.1, and four workers per mode. The upstream snapshot's 1,245 files matched the fingerprint in the README.

| Check | Output SHA-256 (all three modes) | Result |
|---|---|---|
| Collatz rational probe | `63a4d4d745f0bbd57238a052e631f5ffd4d2cda2bdec0ef63fffbebfeed56ae4` | 3/3 identical; [output](collatz_result.json) |
| K64 finite checker | `279e9dbba2b110794f426f7c49eb93ff5849efd11354455400e4e1092e25379c` | 3/3 identical; 63 matchings, 2,016 edges, 1,953 cycles |

The original retained matrix output files from three modes have the same SHA-256 `4f5d8e2c2292b1635cd8d069f9e34d167e3cc79766bade74675f906c35a97a33`. They contain 1,245 passes, 25 independent reference passes, and 60 corruption rejections by both implementations. A separate comparison of all 328 eligible exact objective vectors reproduces the 29-member frontier. The original verifier SHA-256 was `497c17fb20857be65620ea295b196567c5d99b31e9cbc24db5747784c71fea3c`; the packaged verifier changes the corpus location to an environment variable.

Packaged script SHA-256 values:

- `collatz_probe.py`: `98e0cd045560519355ecf095260ccd8eb83bf677a62c0764ea06a4e805631021`
- `verify_k64.py`: `9eadec1674713da9bb4882ecb5f91428d3a6e29a810ecb02ac905abc94a18c21`
- `verify_matmul.py`: `213365e4d6e3f141eb1842f768ab44d6bcfb3b5cf4d99ae560537b024e015cfb`

All three Python files passed syntax compilation and an AST check for bare assertions. Full Lean replay, independent verification of the Collatz floor and grid sweep, matrix runtime benchmarks, and K64 automorphism claims remain open.

## Fresh standalone checks

The packaged Collatz, K64, Budnitz and adapted DAZE checks were each run in the three modes above. Their respective raw-output SHA-256 values were identical across modes:

| Check | SHA-256 |
|---|---|
| Collatz | `63a4d4d745f0bbd57238a052e631f5ffd4d2cda2bdec0ef63fffbebfeed56ae4` |
| K64 | `279e9dbba2b110794f426f7c49eb93ff5849efd11354455400e4e1092e25379c` |
| Budnitz | `5047b974bb8f63c6adab0639a3234326be7975162261e558509eded0f62fd271` |
| DAZE | `bf4576c5ac34699f26debfa2dd5c38773db310bf6df444409b7a25cbbef9aebb` |

DAZE checks use SymPy 1.14.0 and mpmath 1.3.0. The adapted verifier does not perform the original private-source or numerical audits. Matrix corpus verification is prior recorded evidence; the full sweep was not rerun for this packaging. Lean replay and independent external-corpus reproduction remain **OPEN**.
