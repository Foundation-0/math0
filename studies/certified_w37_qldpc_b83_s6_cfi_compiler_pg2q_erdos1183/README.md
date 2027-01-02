# Certified W37 QLDPB [[72,8,8,8]], B83 Sextic, CFI Compiler, and Erdos 1183 Rank Colorings

A four-pillar zero-shared-code certified proof and independent verification study. A single standalone Python verifier (`verify_w37_ibm72_2adic_b83_s6_sp_compiler_pg2q_erdos_certified.py`, stdlib only: `fractions`, `functools`, `itertools`, `math`) independently recomputes every finite certificate with exact integer and rational arithmetic. No target program was executed or imported; no stored result file is used as an oracle.

## The Four Certified Pillars

| Pillar | Certified Result | Repair or Refutation |
|---|---|---|
| 1. CSS codes and Brandt construction | Mixed W37 code is exactly [[72,8,8,8]], improving on IBM [[72,12,6,6]] in distance and kd^2/n at matched check weights and girths. Both free-action examples are IBM permutation-equivalent (length-72 relabeling; length-144 two-copy direct sum). | The two free codes are IBM and its two-copy direct sum up to permutation. The mixed code trades four logical qubits for distance. The 97 bounds are analytic; only two hits are negatives of primes. |
| 2. Hecke fields and central values | Exact integral modulus, unconditional simultaneous obstruction, one-orbit nonvanishing, 17 and 41 tests, 83 sextic with maximal-order index 8 (discriminant 9059636 = 2^2 * 197 * 11497, group S6). Counterexample (p,D)=(73,-31) rules out constituent-by-constituent nonvanishing. | A single orbit can vanish at 73 even with positive twist sign and prime discriminant. The 41 sample of 63 primes omits -3. Level 83 is outside Ogg's list. |
| 3. CFI pinning and compiler | Both compact counterexamples, both repairs on those examples, pinning boundaries, and a general colored extension theorem. Named-fiber CFI compiler scope verified across 482 pins. | Bare uncolored equality with the treewidth deletion number is false. The compiler uses named base fibers. Even pins must be extendible. The octahedral tie is possible without open-neighborhood twins. |
| 4. Arcs and rank colorings | Exact minimum t_2(2,17)=10 (unpruned), all ten larger witnesses, five MDS and spectral tests, rank minima prk(38,39)=(47,48), F_7(38)=0, and the periodic theorem. Eight cyclic examples certified. | The order-17 deletion range is 8 to 14. Both quartic annihilators need centering. The Erdos calculation concerns rank colorings. |

## Key Certified Values

- **W37 mixed code:** [[72,8,8,8]], kd^2/n = 64/9 (vs IBM [[72,12,6,6]] at kd^2/n = 6)
- **B83 sextic field:** discriminant 9059636, Galois group S6, maximal-order index 8
- **Counterexample:** (p,D) = (73,-31) with Tv = v != 0 on the quadratic factor
- **CFI compiler:** 482 pin evaluations, 129 of 241 even assignments and 0 of 241 odd assignments accepted
- **Order-17 arcs:** t_2(2,17) = 10, deletion counts (9,13,10,9,8,14,12,11,11,11), range 8 to 14
- **Rank colorings:** F_7(38) = 0, prk(38) = 47, prk(39) = 48, f_rank(38) = f_rank(39) = 24
- **Cyclic examples:** 8 certified (1 Singer group at q=29, 7 diagonal maps)

## Reproduction

From the repository root:

```sh
v=studies/certified_w37_qldpc_b83_s6_cfi_compiler_pg2q_erdos1183/verify_w37_ibm72_2adic_b83_s6_sp_compiler_pg2q_erdos_certified.py
python3 -I -B "$v" > normal.out 2> normal.err
python3 -I -O -B "$v" > opt.out 2> opt.err
python3 -I -B -W error "$v" > warning.out 2> warning.err
cmp normal.out opt.out
cmp normal.out warning.out
wc -c normal.err opt.err warning.err
sha256sum "$v" normal.out opt.out warning.out
```

## 3-Mode Replay SHA256

All three modes exit 0 with 0 bytes stderr and byte-identical stdout (13,546 bytes):

| Artifact | SHA256 |
|---|---|
| Verifier `.py` | `2a91fd90689da78427bca06e5bab37235d85371d1d3346107527d813f40f8fe7` |
| stdout (all 3 modes) | `0f9a75dbe8f41435cef6210c1dd7469625b5c6520f8db790737781183d81c02e` |
| stderr (all 3 modes) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

## Files

- `verify_w37_ibm72_2adic_b83_s6_sp_compiler_pg2q_erdos_certified.py` - standalone exact-arithmetic verifier (0 bare asserts, 0 floats, stdlib only)
- `CERTIFIED_PROOF_AND_AUDIT.md` - full mathematical proof and audit report with all theorems, proof steps, repairs, and counterexamples
- `README.md` - this file
