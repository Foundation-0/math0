# All-Prime Witt Carry Obstruction

This bundle proves and checks when a cancelling tuple of three-factor tensors can lift from modulo $p$ to modulo $p^2$. It gives an explicit tuple that fails to lift for every prime. The Fano plane gives 28 terms at $p=2$, and the odd-prime family uses $10p+2$ terms.

The obstruction is the quotient class $[K]=K+T\in V/T$. The lift-dependent tensor $K$ represents the class, and $T$ is the image of the differential of the ordered sum-of-pure-tensors map at the fixed tuple. The tangent space of the secant variety is a separate object.

For each witness $T$ has codimension one and a dual form detects $[K]\ne0$. The two global loci, formed by taking the unions of $T_C$ and $K_C+T_C$ over cancelling tuples within the same budget, both fill the ambient space. The tuple of terms $(e_i,e_j,0)$ gives zero carry and a full differential image.

The manuscript proves vanishing in any shape when one factor span has dimension at most two, and at any shape through length seven.

## Verify the sealed bundle

Run from the bundle directory with Python 3.8 or later and the standard library.

```sh
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS.txt
python3 -I -B run_r4.py --check
python3 -I -O -B run_r4.py --check
python3 -I -B -W error run_r4.py --check
```

Each check recomputes the certificate and the complete receipt. It compares stdout across interpreter modes, requires empty stderr, and compares the full bundle inventory, modification times and digests before and after replay. The manifest covers every file in the bundle, including the receipt, apart from the manifest itself.

## Finite checks

| Check | Result |
|---|---|
| Binary Fano witness | Differential rank 146/147, pairing 1 modulo 2, canonical representative of weight 90, coordinate fiber counts 135 and 12 |
| Odd-prime witnesses | Codimension one and pairing $-1$ at $p\in\{3,5,7,11,13,17\}$, with the signed incidence at the cyclic wraparound verified |
| Global loci | Full differential rank and zero carry for the $3m$-term tuple at all seven primes |
| Length-seven support lemma | 139 disconnected patterns, 132 admissible pairs and 52 admissible triples |
| Binary pencil check | 2,048 normalised pencils, 36,480 null-pair equations, 984 nonzero carry bits and 487 pencils requiring corrections |
| Mutations | 14 semantic kills, 2 prose kills, 10 classifier controls, 0 crashes counted as kills, 0 survivors and 0 skipped |

The independent checker uses sparse modular cross-multiplication on the full differential lists. It tests the binary fibers on coordinate vectors, verifies the signed odd-prime incidences and checks short support patterns by cuts. Its pencil search lifts right kernels directly modulo four.

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Definitions, constructions and general proofs |
| `verify_witt_carry.py` | Primary witness and finite verifier |
| `independent_checks.py` | Independent finite reconstruction and checks |
| `mutate_witt_carry.py` | Computational mutations and failure classification |
| `run_r4.py` | Replay and sealing across interpreter modes |
| `witt_carry_certificates.json` | Recomputed witness data and coverage counts |
| `R4_RECEIPT.json` | Complete mode records, file hashes and mutation results |
| `SHA256SUMS.txt` | Detached integrity manifest |

## Maintainer regeneration

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B run_r4.py --write
python3 -I -B run_r4.py --check
```
