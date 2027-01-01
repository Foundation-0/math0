# Finite positivity verification receipt

[Proofs](WEIL_LI_POLYA_SPECTRAL_OBSTRUCTIONS.md) · [T1-T4 sieve](RECURSIVE_WHY_PEEL_WEIL_LI_POLYA.md) · [Independent audit](WEIL_LI_POLYA_ADVERSARIAL_AUDIT.md)

- The finite coordinate is $1-1/\rho=\alpha^2/q$. The raw polynomial zero gives $-3$ at index one on the elliptic example.
- For the four quartets in §1.4 the first negative Li indices are 7, 17, 10 and 5. The first bad lags are 7, 17, 10 and 4.
- The integer sequence $(11,25,29,25,11)$ passes all quadratic and cubic windows and fails degree four.

The box in §2.3 has sharp radius $1/16$.
- The finite completion is negative at the center and $\xi(1/2)>17/36$. **NO_FORCED_LINK** to global RH.

Both standalone verifiers passed under `-I -B`, `-I -O -B` and `-I -B -W error`. Within each row stdout was byte-identical across modes. Each run had 0 B stderr and PYCACHE=0.

| Program | Bytes | SHA-256 of stdout |
|---|---|---|
| [Newton and Hermite](verify_weil_li_polya.py) | 2468 | `a6998649d415775700249ca33c7a8f63c4e05cffbc08537ff4f8fca81e867edc` |
| [Quotient traces and Sturm](verify_weil_li_polya_independent.py) | 2680 | `d41b5077e2cea39c1fb411da51c0860aac3633cf4d91d606cca3eeca01b0bad5` |

Run `sha256sum -c SHA256SUMS.txt` in this directory to verify the six files.
