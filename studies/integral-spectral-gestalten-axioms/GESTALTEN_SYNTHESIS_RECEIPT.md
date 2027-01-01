# Finite integral spectral geometry · verification receipt

The synthesis and T1-T4 sieve use one measured square for I-IV. The primary verifier compares the marked nilradical with an iterated Frobenius kernel. It checks the four edge maps at infinity and counts markings at fixed Wronskian for primes 3, 5 and 7. The earlier source ledger checked 56 verbatim fragments in 20 external TeX manuscripts.

Those files are optional context and are not included. Both standalone verifiers use only standard-library integer and rational arithmetic. Each ran under `-I -B`, `-I -O -B` and `-I -B -W error`. Each returned 0 with byte-identical stdout across modes, stderr 0 B and PYCACHE=0. Syntax scans found no bare assertions or floating-point literals.

| Verifier | stdout bytes | SHA-256 of stdout |
|---|---:|---|
| `verify_integral_spectral_gestalten.py` | 537 | `041593fd9c3b1b6691d24e724720ca2501dcd30b4203ecf6af7e351916bcf4f1` |
| `verify_integral_spectral_gestalten_independent.py` | 605 | `3136f392a895b4771fec70930f06bcbf948806491cee231c77286bd12876c615` |

The manifest covers the synthesis, sieve, independent audit, both verifiers, this receipt and the README. Check the seven file digests with `sha256sum -c SHA256SUMS.txt`. `NO_FORCED_LINK` applies to global conjectures and categorical comparisons.
