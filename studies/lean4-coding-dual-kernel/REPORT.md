# Exact linear-code dimensions in pure Init

**Status: compiled and kernel-verified on Lean 4.37.1.** The standalone Python replay passed for ten upper bounds and ten explicit constructions. All three Python modes produced identical output. The Lean sources compile with zero warnings and pass fresh kernel verification. The results below distinguish the numerical replay from the proof obligations in the source.

## The ten targets

Distance means at least the requested value. The last two numerical columns give the actual minimum weight and its multiplicity in the constructed code, computed by Python. Three ternary constructions exceed the requested distance.

| Field | Length | Distance | Maximum k | Excluded k | Witness minimum | Multiplicity | Declaration |
|---|---:|---:|---:|---:|---:|---:|---|
| GF(2) | 124 | 5 | 110 | 111 | 5 | 14,308 | `k2_124` |
| GF(2) | 125 | 6 | 110 | 111 | 6 | 297,838 | `k2_125` |
| GF(3) | 57 | 35 | 6 | 7 | 36 | 616 | `k3_57` |
| GF(3) | 99 | 62 | 7 | 8 | 62 | 616 | `k3_99` |
| GF(3) | 108 | 68 | 7 | 8 | 69 | 1,368 | `k3_108` |
| GF(3) | 111 | 70 | 7 | 8 | 71 | 1,032 | `k3_111` |
| GF(4) | 59 | 5 | 51 | 52 | 5 | 7,941 | `k4_59` |
| GF(4) | 81 | 58 | 5 | 6 | 58 | 342 | `k4_81` |
| GF(4) | 119 | 5 | 110 | 111 | 5 | 17,310 | `k4_119` |
| GF(5) | 59 | 44 | 5 | 6 | 44 | 1,060 | `k5_59` |

## What the statements mean

[NewOptimalCodesCert.lean](NewOptimalCodesCert.lean) ends with ten instances of `Maximum P k`. Each asks for a witness of `P k` and a proof that every feasible index is at most k. The source uses two standard descriptions of linear codes.

* For six small dimensions, `Generates` accepts two consecutive blocks of generator rows. Every nonzero message must have weight at least d under their linear combination. Either block may be empty. `Realization.realize_code` builds the finite message space and coordinate forms for any requested number of leading rows up to k. This turns any larger generator into a candidate at the excluded dimension.
* For four high dimensions, `Checks` accepts n packed columns in at most n minus k check rows with no dependency on fewer than d distinct positions. A candidate at a larger dimension also fits in the excluded width by padding with zero check rows. The quaternary implementation handles up to nine check rows, covering both witnesses and every larger candidate dimension. The binary implementation handles arbitrary bit widths.

The parity-check interpretation of k uses the usual rank-nullity correspondence between a check matrix and its kernel. The Lean statements optimize the width criterion directly. A general rank-nullity theorem converting every parity-check representation into the generator representation is outside this source. The unextended witnesses include identity blocks. Python also computes all four check ranks, including the extension, and checks independent shifted generator rows against each matrix.

## General kernel

[CodingDualKernel.lean](CodingDualKernel.lean) contains the reusable mathematics in `CodingDualKernel`. Both modules import only `Init`. To keep the certificate file independently checkable, it includes the same kernel text under `OptimalCodeCerts`. The verifier compares the shared block and checks both complete source digests. Its static counts of 133 and 290 theorem declarations overlap.

* `Alphabet` supplies field operations on `Fin q` and the finite identities used by the proofs. GF(4) uses the polynomial basis with X squared equal to X plus one. `Messages` supplies a duplicate-free exhaustive enumeration and invariance of finite sums under translation by a scalar multiple. `Form` requires the coordinate linearity equation. `Code` records length, message count, unique zero and separation from zero.
* `K` constructs the coefficients of $(1+(q-1)z)^{n-i}(1-z)^i$. The source derives the three-term degree recurrence in `kraw_recurrence` and the Newton identities through degree four in `fast_eq`. All certificate coefficients have their denominators cleared.
* `sphere` enumerates coefficient vectors of fixed weight by their resulting linear form, retaining multiplicity. The dual count B counts forms vanishing on every message. Scalar balance and a translation average give orthogonality. Interchanging finite sums yields $\sum_i A_i K_j(i)=|M|B_j$ and the analogous product identity on two coordinate blocks. The dual counts are nonnegative integers.
* `delsarte` combines nonnegative moment coefficients with a separate constant term. With nonpositive columns from d through n and one zero word, the conclusion is $q^k y_0\le f(0)$. The multiset version keeps the zero multiplicity on the right.
* `residual_code` deletes the support of a word of positive weight w when $(q-1)w<qd$. A line through that word contains at most one zero. Summing its weights gives residual distance at least $d-\lfloor(q-1)w/q\rfloor=d-w+\lceil w/q\rceil$. The original messages are retained and the zero multiplicity grows by q, recording the one-dimension loss without choosing a basis. `residual_absent` converts an impossible child into $A_w=0$. The normalization argument successively zeros coordinates to attain an exact minimum while preserving the zero fiber.

## How the upper bounds close

### Ternary residue prices

The quadratic form given by weight modulo three is a sum of coordinate squares. Translating along a nonzero pivot completes a square and replaces a price p by the three-term sum $p(u)+2p(u+s)$. The finite test covers early termination and every possible remaining trit after three pivots. At length 111 it uses two price rows. The other three cases leave one exceptional form $2\ell^2$. Appending the coordinate $\ell$ raises the distance by one, and an ordinary dual row excludes the extension.

| Length | Smallest price gap in the diagonal replay | Extension size ceiling |
|---|---:|---:|
| 57 | 32,688 | 76,626 / 37 |
| 99 | 115,614 | 124,173 / 23 |
| 108 | 136,872 | 5,451 |
| 111 | 13,122 | No extension needed |

At length 57, weight 43 would yield a ternary residual of length 14, dimension 6 and distance at least 7. A second residual at the normalized minimum gives length 7, dimension 5 and distance at least 3. The embedded LP row excludes that leaf.

### Split moments on projective lines

Fix a word of minimum weight d. For off-support weight t, let x range over the on-support weights of its q translates. The excesses $z=x+t-d$ sum to $qt-d$. Residual exclusions remove excesses 7 and 8. In GF(4) a second residual also removes t equal to 17. The ordinary leaf bounds cover quaternary $[6,4,3]$ and quinary $[7,5,3]$ and $[8,5,4]$.

For each allowed t an integer table U starts at zero, is superadditive on the needed interval and bounds each split score by $c+U(z)$. This bounds the coset sum by $qc+U(qt-d)$. Summing over all translated messages counts each coset q times and avoids any assumption about chosen representatives. Python independently enumerated 696 sorted tuples for GF(4) and 604 for GF(5). The resulting strict gaps are 5,376 and 315,500.

### Signed shifts and constant-weight bounds

The source includes both the original finite rank and sign tests and a direct argument for the check matrices. The latter uses a quadratic sign f equal to $(-1)^{\binom{w}{2}}$ in binary and $(-1)^w$ over GF(4). Write $S=\sum f$ and $M$ for the message count. Polarization produces linear characters. Summing over distinct polar characters in `Walsh.Polar.divisor` gives $Sr=M$ for an integer r when S is nonzero. If every character sum against a test function g lies between zero and MJ, `Walsh.Polar.capacity` bounds twice the signed sum against g by $MJ(1+|r|)$.

The pair bound uses the expansion of $K_2^2$ through degree four. Vanishing of the first four dual counts forces each pair syndrome to occur at most once. At binary length 125, $K_1K_2=3K_3+124K_1$ and integrality give at most 41 triples per syndrome. A parity character supplies the required third-order sign. These are the constant-weight orders used here. The source makes no claim of a general Johnson recursion.

| Check space | Original branches | Smallest original gap | Required bias | Remaining absolute ratios |
|---|---:|---:|---|---|
| Binary length 125 | 21 | 159,104 | S at least 1,748 | 1, 2, 4, 8 |
| Quaternary length 59 | 8 | 101,376 | S at most -2,321 | 2, 4 |
| Quaternary length 119 | 9 | 118,272 | S at least 1,249 | 2, 4, 8, 16, 32 |

The shifted rows exclude the remaining ratios. At length 59 the zero word prevents a constant negative sign. At length 119 a constant positive sign makes the second shift zero. The direct exclusions use no rank classification hypothesis.

## Constructions and geometry

Python enumerated 11,439 messages for the six small generators. The Lean checker represents symbol locations by byte masks and counts zero coordinates modulo 255, valid because each length is below 255. Its soundness argument relates the packed count to ordinary coordinate weight.

For large dimensions, `Parity.sortedPairDistance` examines the first four possible support sizes. The bitset checker groups singletons and pairs by their largest coordinate. Disjointness between rows suffices because a sorted quadruple splits into two pairs with different largest coordinates. GF(4) also identifies simultaneous nonzero scalar multiples. Python sorts the full unquotiented syndromes and separately checks the normalized bitsets.

| Construction | Check rank | Scaled pairs | Normalized entries including zero |
|---|---:|---:|---:|
| Binary 124 | 14 | 7,626 | 7,751 |
| Binary 125 | 15 | 7,750 | 7,876 |
| Quaternary 59 | 8 | 15,399 | 5,193 |
| Quaternary 119 | 9 | 63,189 | 21,183 |

Translating a Sidon set to contain zero and removing that point gives binary distance-five columns. The converse adjoins zero. Adding a parity bit gives distance six. `Geometry.sidon13` states that a Sidon set in 13 bits has at most 124 points. `Parity.sidon14` supplies 125 points in 14 bits. These two statements settle the least width for 125 points. They leave the unrestricted maximum size in 14 bits open here. The exclusion of 125 distance-six columns in 14 bits uses projection along one pivot.

## Verification and provenance

[verify_coding_kernel_certs.py](verify_coding_kernel_certs.py) uses Python 3.11 or newer and the standard library. It reads the submitted sources and package files directly. It imports no solver, generating program or earlier verifier. The replay checks finite field identities, Krawtchouk recurrences, the dual rows, all residual paths, split tables, generator matrices and packed columns. It computes full Walsh spectra for all four check spaces and performs the complete MacWilliams transform in both directions on all ten witnesses. Static checks cover imports, disallowed tokens, balanced scopes and delimiters, package configuration, source fingerprints and endpoint signatures. Static checks cannot establish Lean type correctness.

The three runs below returned zero and produced byte-identical stdout, saved once in [R4.txt](R4.txt). Its SHA-256 is `4b84fd2d0e9712882032cf230cf95d3a88edbf46ec3e63c268ed62ec6b19cfb4`.

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_coding_kernel_certs.py > plain.out
python3 -I -O -B verify_coding_kernel_certs.py > optimized.out
python3 -I -B -W error verify_coding_kernel_certs.py > strict.out
cmp R4.txt plain.out
cmp R4.txt optimized.out
cmp R4.txt strict.out
sha256sum -c SHA256SUMS
```

Eleven negative controls were rejected. Seven directly exercised the arithmetic and construction checks with altered data, bypassing the source pins for those tests. Four exercised the source audit with an extra import, a prohibited token, an unmatched delimiter and a renamed declaration. Any later change to the Lean files requires reviewing the matching source pins and refreshing the manifest.

## Law-4 classification

Earlier reports record 485 and 3,103 strict Grassl reductions. Their combined 3,588 cells include 3,331 N0 cells with a known prior bound or implication and 257 N1 candidates beyond the sources checked in those audits. The ten cases here carry those earlier N1 labels. This work adds no new numerical records to the count. This work covers the ten equalities and their supporting bounds. It does not replay the full search or repeat the literature audit. No N2 or first-publication claim is made.
