# Verification receipt

The two independent exact verifiers passed. The primary ran 3,916 checks.
Run each script with `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
Each had byte-identical stdout across its three modes. All six runs exited 0 with 0 B stderr and PYCACHE=0.

| Script | Bytes | SHA-256 of stdout |
|---|---:|---|
| `verify_motives_hodge_razor.py` | 326 | `9cfcabdadae1404fa2d2dc2922e354545f303a1b081c9d8cfe4a29dfd72f37b7` |
| `verify_motives_hodge_razor_independent.py` | 542 | `27925d414affbd913998f59fbf83cbbb692338a14bb89dcb3e0a0df3cea74da5` |

Run `sha256sum -c SHA256SUMS.txt` from this directory for the six deliverables and five quoted sources.
The five Lean and twelve manuscript excerpts match the sources byte for byte.
The paper proof reaches $\pi_{n+1}$ with higher injectivity. Higher surjectivity and formal verification remain open here.
The rank bounds use connected even algebras with the polarization in the image. **NO_FORCED_LINK** to geometric algebraicity.
