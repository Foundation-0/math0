# Source release receipt

Status is `uncompiled_source`. Serialized `lake build` and `leanchecker --fresh` checks remain pending.

The package adapts Apache-2.0 sources from [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean) at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`.

Four files contain 23 primary proof bodies and one conditional sharpness proof. No universal upper bound is claimed.

Both scans matched all 24 signatures and 85 supporting declarations. The four sources contain zero proof holes or added axioms.

Both verifiers passed with and without references under `-I -B`, `-I -O -B` and `-I -B -W error` in the source record. The standalone package repeated all six no-reference runs. Every run exited zero with 0 B stderr and `PYCACHE=0`. Outputs were byte-identical across modes for each verifier.

| Verifier | References | Bytes | SHA-256 of stdout |
| --- | --- | ---: | --- |
| Static | Either | 490 | `1f480186f1983b3a067d34a169c64511b92fd03da830f5e3378d66f8d8800bd5` |
| Independent | Present | 720 | `5adf7ba5be29a52465cac5d8f149655358590ba8bccddd0f3cfccc0495a7a69c` |
| Independent | Absent | 742 | `2fb6026d7e158108846b45779f7f04a614cb5b8e509c70d7c09d04d0036e6865` |

`SHA256SUMS.txt` covers the four proofs, two verifiers, five documents including this receipt and `README.md`, and the licence.
