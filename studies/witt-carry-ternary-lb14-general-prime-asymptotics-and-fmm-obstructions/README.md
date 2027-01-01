# Ternary Witt carries, prime-dependent thresholds and matrix multiplication

Exact-arithmetic certificates for the zero-target lifting thresholds $L_p^*$ and for fixed matrix multiplication schemes. `MANUSCRIPT.md` carries the full proofs; this folder carries the executable verifiers.

## Results

- $14 \le L_3^* \le 32$. The lower bound rests on 653,310 rank-checked systems across four streams of rank-nine hyperplane extensions. The remaining length-14 shapes are $(3,5,5;9)$, $(4,4,4;10)$ and $(4,5,5;9)$.

- $L_p^* \le (5+o(1)) \log p / \log \log p$ for every prime $p$, with constant $4$ when $p \equiv 1 \pmod 3$.

- Diagonalizable minima $28, 32, 36, 30$ at $p = 2, 3, 5, 7$.

- Fixed matrix multiplication: binary $\langle3,3,3\rangle$ at length 43 and ternary $\langle3,3,4\rangle$ at length 56. Of 970 distinct two-term replacements, 524 are obstructed and 446 lift through the first step.

## Files

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full proofs and enumeration tables |
| `verify_ultra_witt_fmm.py` | Main exact-arithmetic verifier |
| `prime_family.py` | Projective plane diagonal certificates |
| `projective_chain.py` | Addition-chain bound certificates |
| `fmm_family.py` | Matrix multiplication seed data |
| `ternary_flats.py` | Rank-nine hyperplane streams |
| `ternary_attachments.py` | Smaller ternary boxes and attachments |
| `SHA256SUMS.txt` | Checksums of all shipped files |

## Reproduction

Requires Python 3.10 or later with the `fork` multiprocessing context. Run each command from this directory.

```sh
python3 -I -B verify_ultra_witt_fmm.py
python3 -I -B prime_family.py
python3 -I -B projective_chain.py
python3 -I -B fmm_family.py
sha256sum -c SHA256SUMS.txt
```

## Integrity

The sealed source archive has SHA-256 `b891871e7b46af22430d26585681c5df1674ec026acb410a85f546bbc8111c4b`. `SHA256SUMS.txt` covers every file in this folder except itself.
