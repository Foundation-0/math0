# Public T-count comparisons for the Feynman circuits

Checked 2026-12-29. The lowest comparable figures I located were **131 T on 36 wires** for `qcla_adder_10` in [Wang and Cong, GTO, Table I](https://arxiv.org/pdf/2612.06602v1#page=5) and **86 T on 24 wires** for `qcla_com_7` in the [Tokens for Progress verification](https://www.tokensforprogress.org/verifications/vrn_csewk886tp). The former is a reported preprint result. The latter is a software-checked platform result. Neither establishes a minimum. A search of public records cannot establish that no lower circuit exists.

## Reference matching

[The source snapshot](literature/snapshot.tsv) records SHA-256 digests for the 13 Feynman QC and QASM pairs, 13 optimized PyZX QC files and direct links to the 13 external verification receipts and revision-specific reference files. The [optional collection script](literature/collect.py) expanded the Feynman QC body for each row, mapped names to indices by `.v` order and matched every emitted instruction to Feynman's QASM. Both `Z` and `Zd` on three wires denote the same involutory CCZ, with opposite phase decompositions in the [Feynman parser](https://github.com/meamy/feynman/blob/cbf70f6ba1dd743c929f838cf1482f83407ee170/src/Feynman/Frontend/DotQC.hs#L249-L254). Each CCZ expands as H, CCX, H on the third wire. Every corresponding platform reference was byte-identical to the Feynman QASM. QASM treats all wires as inputs for unitary comparison. QC input declarations can specify a much smaller domain.

| Benchmark | Wires | Original | T-par | TODD-part | PyZX file | PyZX + TODD | TMerge | FastTODD | MCRC | GTO | TfP | Lowest located |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| qcla_adder_10 | 36 | 238 | 162 | 184 | 162 | 158 | 162 | 161 | 162 | 131 | [132](https://www.tokensforprogress.org/problems/prb_euad78pqmp) | 131 |
| qcla_com_7 | 24 | 203 | 95 | 135 | 95 | 91 | 95 | 95 | 95 | 91 | [86](https://www.tokensforprogress.org/problems/prb_emtkkuknwm) | 86 |
| qcla_mod_7 | 26 | 413 | 249 | 305 | 237 | 216 | 237 | 237 | 237 | 204 | [202](https://www.tokensforprogress.org/problems/prb_2jg7707zmb) | 202 |
| csla_mux_3 | 15 | 70 | 62 | - | 62 | 45 | 62 | 49 | 62 | 40 | [40](https://www.tokensforprogress.org/problems/prb_faw21mbata) | 40 |
| adder_8 | 24 | 399 | 215 | 283 | 173 | 167 | 173 | 170 | 173 | 153 | [156](https://www.tokensforprogress.org/problems/prb_3aq0ssfqdc) | 153 |
| gf2^8_mult | 24 | 448 | 264 | 216 | 264 | 214 | 264 | 205 / 135 | - | - | [154](https://www.tokensforprogress.org/problems/prb_tkfpfz775a) | [99](https://qarena.ai/b/tcount/leaderboard?i=mult-8)¹ |
| gf2^16_mult | 48 | 1792 | 1040 | 922 | 1040 | - | 1040 | 797 / 425 | - | - | [1040](https://www.tokensforprogress.org/problems/prb_ksrv4afya2) | [261](https://qarena.ai/b/tcount/leaderboard?i=mult-16)¹ |
| mod_mult_55 | 9 | 49 | 37 | 28 | 35 | 20 | 35 | 28 | 35 | 20 | [18](https://www.tokensforprogress.org/problems/prb_ge2o5n633f) | 18 |
| rc_adder_6 | 14 | 77 | 63 | 59 | 47 | 47 | 47 | 47 | 47 | 47 | [47](https://www.tokensforprogress.org/problems/prb_un4tpun8pw) | 47 |
| hwb6 | 7 | 105 | 71 | 82 | 75 | 72 | 75 | 75 | 73 | 66 | [63](https://www.tokensforprogress.org/problems/prb_bmuc636n5m) | 63 |
| ham15-low | 17 | 161 | 97 | 113 | 97 | 97 | 97 | 94 | 89 | 93 | [88](https://www.tokensforprogress.org/problems/prb_xyxvz80x4m) | 88 |
| ham15-med | 17 | 574 | 230 | 322 | 212 | 212 | 212 | 212 | 208 | 193 | [184](https://www.tokensforprogress.org/problems/prb_ni9zkuxrln) | 184 |
| ham15-high | 20 | 2457 | 1019 | 1505 | 1019 | 1013 | 1019 | 1019 | 1013 | 936 | [1001](https://www.tokensforprogress.org/problems/prb_y0b6sfuh70) | 936 |

¹ [QArena](https://qarena.ai/b/tcount) scores the diagonal multiplication tensor up to free Clifford corrections. Its 99 and 261 are conservative thresholds when evaluating novelty. To transfer such a result to a particular multiplier one must account for the field basis, output linear transformation, wire ordering and both layers of H. No independent equivalence claim for those submissions is made here. The two FastTODD figures describe its ordinary and subquadratic starting circuits. [Fisher et al., Table I](https://arxiv.org/pdf/2603.29894v2#page=5) give 123 and 383. [AlphaTensor-Quantum, Table 2](https://arxiv.org/pdf/2402.14396v2#page=9) gives 123 for the 24-wire case. A dash means the comparison was absent or incompatible.

## Sources and interpretation

- [Amy, Maslov and Mosca, Table 1](https://arxiv.org/pdf/1303.2042v2#page=19) report T-par at original width. [Amy and Mosca, Table II](https://arxiv.org/pdf/1601.07363v2) also report T-par for HWB and Hamming. Their Reed–Muller results include 94 for the comparator and 238 for QCLA modular addition. [Heyfron and Campbell, Table II](https://arxiv.org/pdf/1712.01557v3) use Hadamard-bounded partitions in TODD-part. Their CSLA circuit lists 16 wires and is excluded.
- The PyZX file column counts standalone `T` and `T*` instructions in [the repository outputs](https://github.com/Quantomatic/pyzx/tree/ded8379b438fb1f8431154cd4f49276bfef2d709/circuits/optimized). [Kissinger and van de Wetering, Table 1](https://arxiv.org/pdf/1903.10477v3#page=4) supply the combined PyZX + TODD column. Their table lists 589 original T gates for the QCLA adder, inconsistent with the 34 CCZs in the pinned file. It flags the [Nam et al.](https://arxiv.org/pdf/1710.07345v2) heavy QCLA modular result of 235 as inequivalent. The 23-wire “Adder8” row also differs from the 24-wire benchmark.
- [Vandaele, Perdrix and Vuillot, Table 1](https://arxiv.org/pdf/2407.07846v1) give TMerge and FastTMerge, which agree on these rows. [Vandaele, Tables 2 and 3](https://arxiv.org/pdf/2407.08695v2#page=22) give original-width FastTODD. [GTO, Table I](https://arxiv.org/pdf/2612.06602v1#page=5) supplies MCRC and GTO-∞. GTO's FastTODD reruns differ on some rows. The [GTO source](https://github.com/Nozidoali/GTO/tree/30c73cd4a9397ed3bf68a1876c7a14d2a1e84a0c) documents simulation checks up to 20 qubits and distributes TEKO examples. The 36-wire figure comes from the paper. I did not independently verify its output vector or circuit.
- [Tokens for Progress](https://www.tokensforprogress.org/campaigns/clifford-t-records) requires fixed width, permits global phase, uses MQT QCEC and imposes a fourfold CX cap. Local results require exact phase and are not platform submissions. The optional replay command is `CUDA_VISIBLE_DEVICES="" python3 -I -B -W error literature/collect.py > /tmp/tcount-current.tsv` with Python 3.10+ and curl. It reads the verified rows displayed on each public overview. The sites can change after the snapshot.
- [Qubit reuse](https://qarena.ai/b/qreuse) optimizes a different resource. The [Qiskit qubit reuse plugin](https://github.com/qiskit-community/qiskit-qubit-reuse/tree/57231666d8870083ef41bc341e8d5fd708d2cded) permits measurement and reset. The phrase “Qubit-Reuse / t-count GitHub” did not resolve to a unique canonical cross-suite table. Repository and paper searches used the exact identifiers, alternate hyphenated names, T-count, FastTODD, qubit reuse and Clifford+T keywords. The [qoptct table](https://github.com/seglovmaksim695-creator/qopt/blob/f50346142a217a7633463944c12576f63660d403/results/table.csv) separates unitary, strict and clean outputs. Its 59 T comparator uses 37 extra qubits. The [100 T adder changelog](https://github.com/seglovmaksim695-creator/qopt/blob/f50346142a217a7633463944c12576f63660d403/CHANGELOG.md#L510-L523) concerns measurement-based optimization. Its [40 T adder, 32 T comparator and 100 T modular tests](https://github.com/seglovmaksim695-creator/qopt/blob/f50346142a217a7633463944c12576f63660d403/tests/test_arith.py#L105-L120) use clean arithmetic inputs.

## Smaller values in expanded models

The dimensions in parentheses are phase-block widths where reported. An asterisk denotes splitting by AlphaTensor. These optimizations can add workspace for internal H gates. Counts for a single phase tensor do not automatically supply a unitary at the original wire count.

| Circuit | AlphaTensor without Toffoli/CS gadgets | FastTODD with H gadgets | Polytof | VarTODD + GigaEvo |
|---|---:|---:|---:|---:|
| qcla_adder_10 | 135* | 109 (61) | 107 (61) | 107 (61) |
| qcla_com_7 | 59 (42) | 59 (42) | 59 (42) | 59 (42) |
| qcla_mod_7 | 199* | 159 (84) | 153 (84) | 153 (84) |
| csla_mux_3 | 39 (21) | 39 (21) | 39 (21) | 39 (21) |
| adder_8 | 139* | 119 (61) | 117 (61) | 117 (61) |
| mod_mult_55 | 17 (11) | 17 (12) | 17 (11) | 17 (11) |
| rc_adder_6 | 37 (24) | 37 (24) | 37 (24) | 37 (24) |
| hwb6 | 51 (27) | 51 (27) | 51 (27) | - |
| ham15-low | 73 (42) | 77 (46) | 73 (42) | 73 (97 as printed) |
| ham15-med | 156* | 137 (71) | 137 (71) | 135 (71) |
| ham15-high | 773* | 643 (351) | 643 (351) | 631 (351) |

[Ruiz et al., Table 2](https://arxiv.org/pdf/2402.14396v2#page=9) also give 94 for the adder and 24 for the comparator using a measurement-based gadget accounting convention. [Heyfron and Campbell, Table I](https://arxiv.org/pdf/1712.01557v3) give 116 with 28 Hadamard ancillas for the adder and 59 with 19 for the comparator. The adder output in the [TOpt repository log](https://github.com/Luke-Heyfron/TOpt/blob/60a65dfcd6e3bfce182dca55802abfc94bb9544a/benchmarks/TODD/qcla_adder_10.log) has 64 wires even though its data width is 36.

The other columns come from [Vandaele, Table 1](https://arxiv.org/pdf/2407.08695v2#page=21), [Khoruzhii et al., Table 1](https://arxiv.org/pdf/2602.15285v2#page=5) and [Fisher et al., Table II](https://arxiv.org/pdf/2603.29894v2#page=6). [Wang, Table 2](https://arxiv.org/pdf/2612.03497v1#page=6) reports 107 on the 61-coordinate adder. A 100-term `qcla_mod_7_block2` in the [v25 records](https://github.com/kefe15677-sketch/verified-math-physics-records/tree/d4600062261ea551ffcb2a94fdc092d132fbdc66) and [CQRMPZATCM](https://github.com/immccn123/CQRMPZATCM/tree/d136731994d9ba394dc8f6e245f17663494ef43b) is for one 59-coordinate block. The analogous 95-term `hamming_15_high_block8` is also a block.

## Reproduction pins

[Paper hashes and observed arXiv versions](literature/papers.tsv) identify the PDFs used for the tables. The repository pins below identify available source at review time. They do not imply that the papers used these exact software revisions.

| Source | Git commit |
|---|---|
| [Feynman](https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks) | `cbf70f6ba1dd743c929f838cf1482f83407ee170` |
| [T-par](https://github.com/meamy/t-par/tree/2141d1b4669b4e40e38749e1e9d5901cfcfdf948/Benchmarks) | `2141d1b4669b4e40e38749e1e9d5901cfcfdf948` |
| [TOpt](https://github.com/Luke-Heyfron/TOpt/tree/60a65dfcd6e3bfce182dca55802abfc94bb9544a) | `60a65dfcd6e3bfce182dca55802abfc94bb9544a` |
| [PyZX](https://github.com/Quantomatic/pyzx/tree/ded8379b438fb1f8431154cd4f49276bfef2d709/circuits/feyn_bench) | `ded8379b438fb1f8431154cd4f49276bfef2d709` |
| [FastTODD and FastTMerge](https://github.com/VivienVandaele/quantum-circuit-optimization/tree/231e6fe9f92d5bb1ebf7459c2a9233f5e74d148e) | `231e6fe9f92d5bb1ebf7459c2a9233f5e74d148e` |
| [AlphaTensor-Quantum](https://github.com/google-deepmind/alphatensor_quantum/tree/3def81a2a42666416a4a8041eea6e1bc98bc8e9f) | `3def81a2a42666416a4a8041eea6e1bc98bc8e9f` |
| [Polytof](https://github.com/ZIB-IOL/polytof/tree/0dcac107d15adc34dc646242d222f21ae7d32699) | `0dcac107d15adc34dc646242d222f21ae7d32699` |
| [VarTODD](https://github.com/DanilkaFish/VarTodd/tree/409788270f9b46fe8deb95fb849d5ee5e4073d51) | `409788270f9b46fe8deb95fb849d5ee5e4073d51` |
| [MCR](https://github.com/yforest-osaka/mcr/tree/4ab1e75cab0faddd58fc5c540369551ad08e5184) | `4ab1e75cab0faddd58fc5c540369551ad08e5184` |
| [Wang's post-optimizer](https://github.com/haosenwang1018/tcount-rm-lns/tree/bddc5898cdf455fd9741f4c31cc099424714bf59) | `bddc5898cdf455fd9741f4c31cc099424714bf59` |
| [GTO](https://github.com/Nozidoali/GTO/tree/30c73cd4a9397ed3bf68a1876c7a14d2a1e84a0c) | `30c73cd4a9397ed3bf68a1876c7a14d2a1e84a0c` |

The PyZX and Feynman QC copies of the adder share SHA-256 `a52d55356226f622962c7556cec0d8b4fedb0dabb7c0804e221fd752a8354bdb`. The T-par and FastTODD input copies share `9a4f5750b0e9a3693f5e792bc4a9faabbcbba30a181eec5459df808d377c63b5`. The differing CCZ signs in the decompositions preserve the CCZ action. The Feynman and TfP adder QASM digest is `67204260c5abc16cf31e2a40a276b2af6f8234c7178ec6189d7f6005d4cfd00f`.

### Two checks on apparent improvements

The [Sharqit summary](https://github.com/samn33/sharqit/blob/14a470ef60d2e7a16a5fb5402cafd20b5979ed24/benchmarks/result_sharqit_zx.csv) has small entries for QCLA adder, comparator, modular and ripple adder. A scan of the [actual rotations](https://github.com/samn33/sharqit/tree/14a470ef60d2e7a16a5fb5402cafd20b5979ed24/benchmarks/qcirc_sharqit/zx) adds 34, 23, 58 and 13 odd multiples such as 3π/4 or 5π/4 to the apparent 130, 72, 179 and 34. Each needs one T up to Cliffords, giving 164, 95, 237 and 47. Also, a [101 floor in a public bound calculation](https://github.com/NousResearch/math-and-science/blob/02a6933f28a24bd75bc6b8fbcff6107e4ed20491/primal_dual_clifford_t/results/dual_verified_report.json) concerns a particular 61-coordinate adder tensor. The new carry equations change that tensor.
