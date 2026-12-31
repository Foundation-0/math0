# Original-width Clifford+T circuits and algebraic certificates

**29 December 2026 · CPU only · Exact unitary checks · R4 passed 3/3**

The [36-wire adder](circuits/qcla_adder_10.qasm) uses **79 T** and **232 CNOTs**. The [24-wire comparator](circuits/qcla_com_7.qasm) uses **67 T** and **125 CNOTs**. Both meet the requested targets. Both match the pinned unitaries exactly, including phase and the action on arbitrary initial work-register values. All gates act on the original wires. No resets, measurements, postselection, added qubits or implicit output permutations are used.

Eight of 13 circuits improved on the lowest comparable public counts located. The most substantial reductions are 153 to 79 on `adder_8` and 131 to 79 on `qcla_adder_10`. These are **locally verified record candidates**. The search cannot certify worldwide priority, and no external leaderboard submission has been made. Six of the seven tabulated lower bounds match their witnesses within a fixed formal phase signature, with an additional at-most-one-selector support restriction for qcla_com_7, adder_8 and rc_adder_6 (mod_mult_55 matches under either support model). qcla_mod_7 remains unresolved at 185–187 in the restricted-support model. These are not general T-count lower bounds on the unitaries; general Clifford+T minimality remains open.

## Results

The original column charges seven T per reference CCZ. Local T includes T†. CX counts every emitted CNOT. The difference is local T minus the comparison count. Each link in the first column opens a complete primitive gate listing. The [file index](ARTIFACTS.md) also links every QC file, reports the T and T† split, and gives full SHA-256 digests. Every row passed both checks described below.

| Circuit | Wires | Original T | Comparison T | Local T | Difference | CX | H | Evidence |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| [qcla_adder_10](circuits/qcla_adder_10.qasm) | 36 | 238 | [131](https://arxiv.org/pdf/2612.06602v1#page=5) | **79** | −52 | 232 | 20 | N2 |
| [qcla_com_7](circuits/qcla_com_7.qasm) | 24 | 203 | [86](https://www.tokensforprogress.org/verifications/vrn_csewk886tp) | **67** | −19 | 125 | 27 | N2 |
| [qcla_mod_7](other/circuits/qcla_mod_7.qasm) | 26 | 413 | [202](https://www.tokensforprogress.org/verifications/vrn_rch6e8ud70) | **187** | −15 | 334 | 70 | N2 |
| [csla_mux_3](other/circuits/csla_mux_3.qasm) | 15 | 70 | [40](https://www.tokensforprogress.org/verifications/vrn_b0o4okwwhw) | **39** | −1 | 86 | 14 | N2 |
| [adder_8](other/circuits/adder_8.qasm) | 24 | 399 | [153](https://arxiv.org/pdf/2612.06602v1#page=5) | **79** | −74 | 136 | 30 | N2 |
| [gf2^8_mult](field/circuits/gf2%5E8_mult.qasm) | 24 | 448 | [99](https://qarena.ai/b/tcount/leaderboard?i=mult-8) | 115 | +16 | 805 | 16 | N1 |
| [gf2^16_mult](field/circuits/gf2%5E16_mult.qasm) | 48 | 1,792 | [261](https://qarena.ai/b/tcount/leaderboard?i=mult-16) | 267 | +6 | 3,915 | 32 | N1 |
| [mod_mult_55](other/circuits/mod_mult_55.qasm) | 9 | 49 | [18](https://www.tokensforprogress.org/verifications/vrn_0ak6jytmrp) | **17** | −1 | 37 | 6 | N2 |
| [rc_adder_6](other/circuits/rc_adder_6.qasm) | 14 | 77 | [47](https://arxiv.org/pdf/2612.06602v1#page=5) | 47 | 0 | 73 | 22 | N0 |
| [hwb6](hwb/hwb6.qasm) | 7 | 105 | [63](https://www.tokensforprogress.org/verifications/vrn_c1gzr23y88) | 67 | +4 | 102 | 42 | N0 |
| [ham15-low](other/circuits/ham15-low.qasm) | 17 | 161 | [88](https://www.tokensforprogress.org/verifications/vrn_dsspioldvw) | **85** | −3 | 218 | 40 | N2 |
| [ham15-med](other/circuits/ham15-med.qasm) | 17 | 574 | [184](https://www.tokensforprogress.org/verifications/vrn_dveyzb5mzz) | **180** | −4 | 330 | 86 | N2 |
| [ham15-high](other/circuits/ham15-high.qasm) | 20 | 2,457 | [936](https://arxiv.org/pdf/2612.06602v1#page=5) | 1,587 | +651 | 1,569 | 674 | N0 |

The labels are local evidence categories. **N0** means a known construction, tie or unsuccessful record attempt. **N1** means a certified improvement over a specified baseline where a stronger public result or unresolved priority limits the claim. **N2** means a strict original-width improvement over every comparable count located, with two local proofs. No label by itself establishes historical novelty. The two field comparisons conservatively use diagonal counts. Exact transfer of those external circuits to the pinned interface was not independently checked. Our counts improve on 123 and 383 in [Fisher et al., Table I](https://arxiv.org/pdf/2603.29894v2#page=5).

### Prior art and reference identity

[The detailed comparison](PRIOR_ART.md) is part of this report. It includes per-circuit tables for T-par, TODD, PyZX, TMerge, FastTODD, MCRC, GTO, AlphaTensor-Quantum, Polytof, VarTODD and the public platform results, along with repository commits, incompatible variants and search limitations. [Paper hashes](literature/papers.tsv) and the [13-row reference snapshot](literature/snapshot.tsv) pin the evidence. No unique cross-suite GitHub table could be identified from the label “Qubit-Reuse / t-count.” Measurement-based numbers and results requiring more wires are tracked separately. A complete census of all public results is unconfirmed.

The most important comparison is [Wang and Cong, GTO, Table I](https://arxiv.org/pdf/2612.06602v1#page=5) at 131 on 36 wires. The [platform adder](https://www.tokensforprogress.org/problems/prb_euad78pqmp) was at 132. The paper's 131 is a reported number, without an independently replayed candidate here. A [107-term result](https://arxiv.org/pdf/2612.03497v1#page=6) concerns 61 coordinates. The 59-term comparator results use expanded phase representations. The 39 and 17 figures for CSLA and modular multiplication were also known at expanded widths. The claim for those two concerns the physical width and exact unitary.

The benchmark source is [meamy/feynman](https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks) at commit `cbf70f6ba1dd743c929f838cf1482f83407ee170`. The verifier pins the following SHA-256 values through the snapshot.

| Local source | SHA-256 |
|---|---|
| [Adder QC](reference/qc/qcla_adder_10.qc) | `a52d55356226f622962c7556cec0d8b4fedb0dabb7c0804e221fd752a8354bdb` |
| [Adder QASM](reference/qasm/qcla_adder_10.qasm) | `67204260c5abc16cf31e2a40a276b2af6f8234c7178ec6189d7f6005d4cfd00f` |
| [Comparator QC](reference/qc/qcla_com_7.qc) | `5665bb5381f1af582a3d667a23f6719ba0acc3835f28f6404389b50e3f44c4e6` |
| [Comparator QASM](reference/qasm/qcla_com_7.qasm) | `d02717914bf21b68fd1aa24afaebf80c0fc9338ede537777cc870e25120c1905` |

## From lookahead to a full-space carry chain

The [constructor](synthesize.py) uses Boolean identities before optimizing phase polynomials. Write addition of bits as XOR. For the adder let the initial carry wires in order be

```
G = (c0, c1, d2, c3, d4, d5, d6, c7, d8, c9)
```

Let $r_j$ be the initial value on $c_j$ for $j=2,4,5,6,8$. Define $p_0=b_0$ and $p_i=a_i+b_i$ for $i>0$. The following chain gives the pre-output carry values.

$$
g_0=G_0+a_0 b_0,\qquad
g_i=G_i+a_i+(a_i+g_{i-1})p_i+J_i.
$$

The nonzero corrections are

$$
J_3=g_1r_2,\quad J_5=g_3r_4,\quad
J_7=g_5r_6+g_3r_5,\quad J_9=g_7r_8.
$$

For example, expanding the incoming carry times $r_2+p_2p_3$ gives the ordinary propagated term $g_1p_2p_3$ and the indispensable dirty-input term $g_1r_2$. At the next level set $R_4=r_4+p_4p_5$ and $R_6=r_6+p_6p_7$. If $u_5$ is the unpropagated two-bit carry, then $g_5=u_5+g_3R_4$. The lookahead contribution $u_5R_6+g_3(r_5+R_4R_6)$ is exactly $g_5R_6+g_3r_5$. This removes the temporary product computations. The initial $r_j$ values survive until the output network.

The original tail XORs $p_i$ into $g_{i-1}$ for $1≤i≤8$, but sends $p_9$ to **c8**, leaving d8 unchanged at that step. It XORs $a_0+b_0$ into the incoming e and restores the b wires. The construction retains this specific behavior. Redirecting the bit-9 update to d8 fails a negative test.

### Why the adder costs 79

Conjugating each target by H turns a product update into a CCZ on two controls and the target's Fourier bit. For parities $w,a,b,c$, use the translated finite difference

$$
-w+(w⊕a)+(w⊕b)+(w⊕c)
-(w⊕a⊕b)-(w⊕a⊕c)-(w⊕b⊕c)
+(w⊕a⊕b⊕c)\equiv4abc\pmod8.
$$

The offset only changes the sign of the unshifted difference and $-4=4$ modulo eight. Each signed parity costs one T or T†. Across nine roots, choose the next offset by XORing the prior offset with a stable control. An opposite pair disappears at every join. A leaf sharing a bit with an existing product can cancel two old terms against two of its eight terms. The net cost per leaf is four.

For carries 5 and 7 the root is $g_3r_5x_7$, with $x_i$ the Fourier bit on the target of carry i. Its $g_3$ edge connects to $g_3r_4x_5$ and then to the ordinary carry-5 product. Its other branch retains an $x_7$ edge until $g_5$ and $g_6$ are available. The full tree has nine roots and six attachments, costing $9·6+1+6·4=79$. Each parity is computed temporarily on an existing wire. The parity network restores its linear frame.

### Why the comparator costs 67

The canonical file contains an unmatched H on **c5**. Prepending H on that wire to both sides gives two reversible maps. The candidate physically includes that H. The check uses $U H_{c5}=V H_{c5}$, hence $U=V$. This handles both branches of the original work wire and preserves their coherence.

Use the same chain on c0, c1, d2, c3, d4, d5, c6 after complementing the a bits. Retain $J_3,J_5$ and set $J_6=g_3r_5$. The six temporary carry stages have product counts $1,1,1,2,1,2$. For k products on one target, keep only the $2k+2$ terms containing its Fourier bit. The omitted phase depends only on the controls. The adjoint uncomputes the stage before those control values change, canceling that phase. Compute and uncompute cost $2(4+4+4+6+4+6)=56$. The exact two-product center adds 11.

[The remaining arithmetic and Hamming derivations](other/README.md), [multiplier construction](field/README.md) and [seven-wire HWB trial](hwb/README.md) give the other synthesis procedures. In particular, the modular adder saves two T by canceling opposite c5 phases on either side of the middle transformation.

## Exact algebraic bounds

### What the 79 and 67 lower bounds mean

A formal path variable is the bit introduced by an H in a sum-over-paths representation. Freeze the phase signature on these variables and the primary input bits **before** summing the paths. The qcla_adder_10 bound allows any parity support on those variables; the matching adder_8 bound uses the restricted support model below. For the comparator remove its common input H first, then also require that an odd parity contain at most one of the bits introduced by opening an H pair. Call these opening bits selectors. The latter support condition is automatic in a sequence of isolated reversible target blocks where the Fourier bit is confined to its block. Neither result rules out shorter circuits with a different formal signature.

[The certificate](bounds.py) recovers the binary matrix $A$ with one column per T or T† from the actual affine labels in the emitted circuits. Its symmetric signature is $S=\sum_j A_j^{⊗3}$. Complementation flips a rotation sign without changing the binary tensor. Clifford terms and the $4uv$ Hadamard links have zero signature. All rows below have zero repeated-index entries, verified by $AA^T=0$. The first column of bounds uses the [isotropy argument](https://arxiv.org/pdf/2610.01024v2). If the span of contractions $S(v,·,·)$ has dimension r, then $\operatorname{rank} A≥r$ since the slices factor through $A^Tv$. The rows are self-orthogonal and even. Length $2r$ would force a self-dual row space containing the all-ones vector. Contracting with a direction producing that vector gives $AA^T=0$, contradicting slice dimension r. Thus the length is at least $2r+1$.

**Additional bound using the allowed supports.** Partition columns by their selector, with a final class for those having none. Let $V_s$ be the matrix of the remaining coordinates on class s. Its Gram matrix $B_s=V_sV_s^T$ is the selector slice restricted to the remaining coordinates, hence fixed by the tensor. If $B_s$ has positive rank $r_s$, then

1. The length $m_s$ is even by $S_{sss}=0$. All rows of $V_s$ have even weight by $S_{ssi}=0$.
2. The binary dot product on the even subspace of a positive even length has rank $m_s-2$. Therefore $m_s≥r_s+2$.
3. The ordinary columns with no selector must have Gram matrix $B_0=\sum_s B_s$, since the total Gram matrix vanishes. Its diagonal is zero. These rows are also even, so the number of ordinary columns is at least $\operatorname{rank} B_0+1$ if $B_0≠0$.

Adding the disjoint bounds gives the second floor. It has no dependence on the greedy parity routing in the constructor. The two independent rank implementations for the adder agree.

| Fixed signature | Slice rank r | All parities, lower | At most one selector, lower | Witness |
|---|---:|---:|---:|---:|
| qcla_adder_10 | 39 | **79** | - | 79 |
| qcla_com_7 | 26 | 53 | **67** | 67 |
| adder_8 | 31 | 63 | **79** | 79 |
| csla_mux_3 | 19 | **39** | - | 39 |
| mod_mult_55 | 8 | **17** | **17** | 17 |
| rc_adder_6 | 18 | 37 | **47** | 47 |
| qcla_mod_7 | 54 | 109 | 185 | 187 |

A dash indicates that this witness uses multiple selectors together. In the comparator there are eight rank-two classes and five rank-four classes. The remaining Gram rank is four. The sum is $8·4+5·6+5=67$. This is a restricted-support result. The 185 to 187 interval for modular addition is unresolved even with this support condition.

### Five pure cubics with matching upper and lower bounds

[The algebra appendix](algebra/README.md) gives each form explicitly, proofs, citations, and the exact [machine-readable parity witnesses](algebra/certificates.json). These are N1 results. The method proves a stronger floor on these instances than the general isotropy argument. Priority for the instances or their equivalence classes is unconfirmed.

| Instances | Variables | General isotropy floor | Exact symmetric rank and phase-polynomial T |
|---|---:|---:|---:|
| A8, B8, C8 | 8 | 17 | **21** |
| D9 | 9 | 19 | **23** |
| E10 | 10 | 21 | **23** |

For example A8 has monomials 013, 016, 057, 124, 235 and 467, where 013 means $x_0x_1x_3$. A direct calculation over all 255 nonzero directions finds 49 contractions of rank four and 206 of rank six. Suppose a decomposition of length at most 20 exists. Pad with zeros and adjoin the all-ones word to the row space. Every nonconstant word and its complement must have weight at least six by the restricted Gram argument. The subcode of weights divisible by four contains at least 256 words and has possible weights 0, 8, 12 and 20. Its weight variance is at most $4+192/256=4.75$, but having 20 active linear coordinates forces variance at least 5. A8 has an explicit 21-column solution. The other two eight-variable profiles differ, proving inequivalence under invertible binary substitutions. The appendix handles length 22 by additionally counting rank-four directions and testing their additive relations.

### Exact identities

The [independent algebra checker](algebra/check.py) verifies five relations, the full phase of each expansion and binary column rank one below relation length. This proves inclusion-minimality, including modulo diagonal Clifford.

- **CCZ relations of 5, 19 and 23 terms** use triples of independent linear forms. No two triples have spans intersecting in dimension two or greater. Under this condition five is shortest in every ambient dimension. The proof reduces the four-term case to enumerating 1,395 three-spaces in dimension six. Without that condition the elementary three-term identity $abc+abd+ab(c+d)=0$ applies. The 19 and 23 lengths count CCZ factors, with seven T per factor in the unreduced listings. The explicit examples are N1.
- **T identities of 15 and 23 terms** have distinct nonzero parity labels. These are N0 Reed–Muller constructions. A length-19 identity of this type is impossible by the weight gap proved in the appendix. An identity as a unitary of course needs zero gates after cancellation.

## Exact unitary verification

**First proof for the QCLA pair.** [pathcheck.py](pathcheck.py) parses both formats and requires the same ordered gate list. On the reference it expands each three-wire Z or Zd to H, CCX, H, tracks the H frame on every wire and rejects any unresolved frame. The resulting references contain 34 and 29 CCX gates. The single common input basis change for the comparator is described above.

On a candidate, each H with incoming bit u and fresh bit v contributes $2^{-1/2}ω^{4uv}$, where $ω=e^{iπ/4}$. Each phase on an XOR is expanded by inclusion-exclusion modulo eight. Its degree-d coefficient is $(-2)^{d-1}$ times the phase amount, so degrees above three vanish. For each opening Fourier variable x the verifier requires all terms containing x to sum to $4x(y+f)$ modulo eight, with a distinct closing variable y and a triangular dependence on previously defined bits. No x may remain in an output. Then

$$
\tfrac12\sum_{x=0}^1(-1)^{x(y+f)}=[y=f].
$$

Substitution gives one output bit string per basis input with unit magnitude. The code checks the remaining phase is exactly zero, including its constant. Square-free Boolean polynomials over all original inputs are compared on **every** wire. Their unique coefficients certify all $2^{36}$ and $2^{24}$ columns without enumerating those matrices. The emitted adder and comparator yield 8,522 and 4,155 total output monomials respectively.

A separate packed pass evaluates all $2^{20}$ logical adder assignments with the other inputs zero. It evaluates $2^{14}$ comparator assignments for each of the two input basis values of c5, hence 32,768 cases after the common H. The unrestricted polynomial proof covers arbitrary nonzero work inputs as well.

**Independent proof.** [independent.py](independent.py) directly reads DotQC, with separate parsing, data structures and arithmetic. The ordered decision diagrams have integer terminals modulo eight. They track a phase function and each live wire as a Boolean function. When a Fourier bit closes, all other wires and deferred H inputs must be independent of it. Restricting the phase to its two possible values gives a difference of 0 or 4, which determines the output toggle. Other differences fail. The final frame must be empty, phase identically zero and all reduced output diagrams identical. No candidate generator, ANF routine or reference simplification code is shared with the first proof. Both verifiers use exact integer operations.

**Other circuits.** [The packed verifier](other/check.py) checks all columns, up to 67,108,864 on the modular adder, with local Walsh sums or explicit branches. The decision-diagram check covers seven of these rows. The high Hamming row instead has a second full packed path-polynomial check. The field circuits use formal path sums and a separate [degree-three interpolation proof](field/VERIFY.md) covering all 24 or 48 inputs. For HWB, [integer cyclotomic simulation](hwb/check.py) and an independent path check both enumerate all 128 columns. Exact equality on basis columns including phase implies equality on arbitrary superpositions by linearity.

## Replay and receipts

Use the standard library from this directory. All test runs used Python 3.14.8 and an empty CUDA device list. No network connection is required. The main verifier regenerates every gate listing in temporary storage, compares bytes and exercises the semantic checks on the saved files. The optional export writes all 23 pairs to a directory of your choice and refuses to overwrite different content.

```bash
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_tcount.py
python3 -I -O -B verify_tcount.py
python3 -I -B -W error verify_tcount.py
python3 -I -B verify_tcount.py --emit /tmp/tcount-export
sha256sum --check SHA256SUMS
```

[run_r4.sh](run_r4.sh) recreates the three receipts. All three runs ended in `ALL EXACT CHECKS PASS`. The body after the two mode-specific lines is byte-identical, with SHA-256 `fe9a9d299d8ec290e91e903bc2427c885af62e576a9e009e4852e1bb73d7a435`.

| Mode | Outcome | SHA-256 of receipt |
|---|---|---|
| [Isolated](receipts/isolated.txt) | PASS | `ef01d71a18e54de4be126d1bf8fcc6c6b842c9d40377b5c3bd61c33562a63a2d` |
| [Optimized](receipts/optimized.txt) | PASS | `95fec55765f69267fc172ceea3a2c292d14da612aa33d4eb187cd092ec248db9` |
| [Warnings as errors](receipts/warnings.txt) | PASS | `d74a33853b0ed4541d5c55bb20597262c7685fcbf1d54d9ebb4fc4b246c01146` |

**Adversarial checks passed 12/12** in the main harness, plus six multiplier corruptions and a changed algebraic target. The main mutations bypass cost checks, byte comparisons and hashes. They drop, conjugate or redirect a T, redirect a CX, leak into a work bit, change only dirty inputs, delete a cubic gate, add a relative sign, add a global minus sign, leave an H open, redirect the unusual bit-9 sum and hide a live Fourier dependency in a deferred value. Every mutation was rejected. The verifier also parses the Python sources and rejects bare assertion statements so checks remain active under optimization.

The [manifest](SHA256SUMS) covers the report, appendices, code, references, circuits, certificates and receipts. The parent process's live log is outside the deliverables.
