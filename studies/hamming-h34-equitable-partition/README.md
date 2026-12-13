# Equitable Partitions of $H(3,4)$ and the Genetic-Code Block-Size Multiset

The 64-vertex Hamming graph $H(3,4) = K_4 \square K_4 \square K_4$ admits **no equitable partition** into 21 non-empty blocks with the standard genetic code's block-size multiset $(6^3, 4^5, 3^2, 2^9, 1^2)$. The obstruction is not the block count of 21, nor any peculiarity of codon assignments; it is a sharp universal 3-divisibility law forced solely by having **exactly two singleton blocks**.

## Universal Two-Singleton 3-Divisibility Theorem

Identify $V(H(3,4)) = \mathbb{Z}_4^3$, where two triples are adjacent iff they differ in exactly one coordinate. Every vertex $u$ has degree $9$, and its open neighbourhood $N(u)$ is the disjoint union of three triangles ($3 K_3$), one along each coordinate axis. A partition $\pi = \{C_1, \dots, C_r\}$ is *equitable* (regular / Markov-lumpable) if for every pair of blocks $(C_i, C_j)$ there is an integer $b_{ij}$ such that $|N(x) \cap C_j| = b_{ij}$ for all $x \in C_i$, which immediately enforces double-counting $|C_i| b_{ij} = |C_j| b_{ji}$.

Whenever $\{u\}$ is a singleton block, induction on distance forces every block to sit inside a single distance shell around $u$. With two singletons $\{u\}$ and $\{v\}$, every joint distance bi-shell
$$S_{i,j}(u, v) = \{x \in \mathbb{Z}_4^3 : d_H(x, u) = i,\; d_H(x, v) = j\}$$
is a union of blocks of $\pi$. By double-counting, if a union $U$ of 3-divisible blocks receives degree $1$ or $2$ from a vertex $x$, then $3 \mid |C(x)|$ (since $\gcd(3, 1) = \gcd(3, 2) = 1$). Because $\operatorname{Aut}(H(3,4)) \cong S_4 \wr S_3$ acts transitively on pairs of vertices at fixed Hamming distance $d_H(u,v) \in \{1, 2, 3\}$, the problem reduces cleanly to three canonical orbits:

| Orbit $d_H(u,v)$ | Forced 3-divisible vertices $S_{\equiv 0 \pmod 3}(\pi)$ | Mechanism | Sharpness witness (block sizes) | Canonical 2-singleton partitions |
| :---: | :---: | :--- | :--- | :---: |
| $1$ | $= 60$ (exact) | Triangle non-splitting on 6-vertex slices $S_{1,2}, S_{2,1}$ + 3-div transfer across $S_{2,2}, S_{2,3}, S_{3,2}, S_{3,3}$ | $[18, 12, 9, 9, 6, 6, 2, 1, 1]$ ($9$ blocks) | $45$ (all hit $60$) |
| $2$ | $\ge 48$ (sharp) | 3-vertex bi-shells $S_{1,3}, S_{3,1}$ cannot split without creating a third singleton; cascade through $S_{2,3}, S_{3,2}, S_{2,2}, S_{3,3}$ | $[12, 12, 12, 6, 4, 4, 4, 3, 3, 2, 1, 1]$ ($12$ blocks) | $2$ |
| $3$ | $\ge 54$ (sharp) | 3-vertex bi-shells $S_{1,2}, S_{2,1}$ cannot split; cascade through $S_{1,3}, S_{3,1}, S_{2,2}, S_{2,3}, S_{3,2}$ | $[12, 12, 12, 8, 6, 6, 3, 3, 1, 1]$ ($10$ blocks) | $16$ |

Hence **every** equitable partition of $H(3,4)$ with exactly two singleton blocks satisfies
$$S_{\equiv 0 \pmod 3}(\pi) := \sum_{\substack{C \in \pi \\ 3 \mid |C|}} |C| \ge 48.$$

For the genetic-code multiset $(6^3, 4^5, 3^2, 2^9, 1^2)$, there are exactly two singletons and only $3 \cdot 6 + 2 \cdot 3 = 24$ vertices in blocks whose sizes are divisible by $3$ — a deficit of at least $24$ vertices against the universal lower bound $48$. No equitable partition with this multiset can exist.

## Singleton Phase Diagram and Tightness Controls

Dropping or shifting the singleton count $k = |\{C \in \pi : |C| = 1\}|$ shows where the obstruction turns on and off:

- **$k = 1$ singleton:** Every equitable partition of $H(3,4)$ with a single singleton $\{u\}$ forces each axis triangle in $N_1(u)$ to be monochromatic (otherwise an isolated colour inside a triangle forces a second singleton in $N_2(u)$ or $N_3(u)$), which cascades to $N_2(u)$ and yields $S_{\equiv 0 \pmod 3}(\pi) \ge 36$.
- **$k = 2$ singletons:** $S_{\equiv 0 \pmod 3}(\pi) \ge 48$ universally ($= 60$ at $d=1$, $\ge 48$ at $d=2$, $\ge 54$ at $d=3$). Exhaustive 1-WL plus backtracking enumeration confirms exactly $45 + 2 + 16 = 63$ canonical two-singleton equitable partitions in total.
- **$k = 3$ singletons:** **Impossible.** Across all $186$ canonical triples $\{u, v, w\}$ (after transporting $\{u, v\}$ to a distance representative in $\{1, 2, 3\}$), there is always a fourth vertex $z \notin \{u, v, w\}$ uniquely identified by its tri-distance vector $(d_H(z, u), d_H(z, v), d_H(z, w))$, which forces a fourth singleton.
- **$k = 4$ singletons:** The 3-divisibility obstruction disappears completely. $H(3,4)$ admits an explicit 21-block equitable partition with block-size multiset $(8^2, 4^7, 2^8, 1^4)$ and **$0$** vertices in 3-divisible blocks (`witness21Blocks`).

## Exact Defect Accounting for the Standard Genetic Code

Encoding the RNA alphabet as $U=0, C=1, A=2, G=3$ and mapping all 64 codons to the 21 standard classes (20 amino acids plus Stop):

- The two singletons `AUG` (Met) and `UGG` (Trp) lie at Hamming distance $d_H(\mathrm{AUG}, \mathrm{UGG}) = 2$.
- `11/21` classes fail equitability, across `77/441` ordered class pairs.
- The total $L^1$ degree spread $\sum_{i,j} (\max_{x \in C_i} b_{x,j} - \min_{x \in C_i} b_{x,j})$ is exactly `89`.
- Iterated colour refinement (1-WL) terminates at a `48`-block coarsest equitable refinement with block-size multiset $(2^{16}, 1^{32})$.

## Verification Artifacts

Three independent verification tracks agree on every bound, witness, and defect count:

1. **Pure-`Init` Lean 4.36.0 Formalization** (`HammingH34Equitable.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `lakefile.toml`, `lean-toolchain`):
   - `188/188` kernel-verified theorems with **zero axioms** (`AXIOMS=[]`: zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`, zero Mathlib, built with `-DwarningAsError=true` and re-verified by `leanchecker --fresh`).
   - Headline theorems: `two_singleton_three_div_lower_bound`, `d1_exact_sixty_three_div`, `d2_forty_eight_three_div`, `d3_fifty_four_three_div`, `genetic_code_multiset_no_equitable_partition`, `one_singleton_three_div_lower_bound`, `no_three_singleton_equitable_partition`, `sharpness_d1_60`, `sharpness_d2_48`, `sharpness_d3_54`, `exists_21_block_equitable_4_singletons`, `std_genetic_code_not_equitable`, and `std_genetic_code_exact_defects`.
2. **Strict ISO C11 Verifier, Refuter, and Benchmark** (`src/hamming_h34_cert.c`):
   - Zero-warning build under `-std=c11 -Wall -Wextra -Werror -pedantic -O3`, clean under AddressSanitizer and UndefinedBehaviorSanitizer (`-fsanitize=address,undefined`).
   - Independently verifies the graph invariants, distance-shell cascades, complete targeted 3-orbit refuter (`57`, `28`, and `44` search nodes at $d=1, 2, 3$), all `186/186` $k=3$ canonical triples, sharpness and 21-block control witnesses, and standard genetic-code defects (`~30,660` fast verification bundles/s and `~41` full 3-orbit refutations/s at `-O3`).
3. **Exact Integer Python Oracle and Mutation Suite** (`hamming_h34_equitable_verify.py`, `certificate.json`, `test_hamming_h34_equitable.py`):
   - Standard-library integer arithmetic only (no floating-point literals, no `/` or `**`, no bare `assert` statements).
   - Byte-identical JSON certificates across `-I -B`, `-I -O -B`, and `-I -B -W error`, with `11/11` unit tests and `50/50` single-site mutants killed.

## Reproducing All Checks

Requires Python 3.11+, a C11 compiler (`gcc` or `clang`), and `leanprover/lean4:v4.36.0` (`lean`, `lake`, `leanchecker`).

```bash
cd studies/hamming-h34-equitable-partition

# 1. Pure-Init Lean 4.36.0 build, 188/188 zero-axiom check, and independent kernel replay
lake build
lake env lean VerifyAxioms.lean | diff -u axiom_audit.log -
lake env leanchecker --fresh HammingH34Equitable

# 2. Strict ISO C11 verifier, benchmark, and ASan/UBSan check (using a temporary build directory)
tmpd="$(mktemp -d)"
gcc -std=c11 -Wall -Wextra -Werror -pedantic -O3 src/hamming_h34_cert.c -o "$tmpd/hamming_h34_cert"
"$tmpd/hamming_h34_cert"
"$tmpd/hamming_h34_cert" --bench
gcc -std=c11 -Wall -Wextra -Werror -pedantic -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
  src/hamming_h34_cert.c -o "$tmpd/hamming_h34_cert_san"
"$tmpd/hamming_h34_cert_san"
rm -rf "${tmpd:?}"

# 3. 3x -I exact Python verification, unit tests, and 50 single-site mutants
PYTHONDONTWRITEBYTECODE=1 python3 -I -B hamming_h34_equitable_verify.py --check --json > /tmp/h34_1.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B hamming_h34_equitable_verify.py --check --json > /tmp/h34_2.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error hamming_h34_equitable_verify.py --check --json > /tmp/h34_3.json
cmp -s /tmp/h34_1.json /tmp/h34_2.json && cmp -s /tmp/h34_1.json /tmp/h34_3.json
rm -f /tmp/h34_1.json /tmp/h34_2.json /tmp/h34_3.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_hamming_h34_equitable.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B test_hamming_h34_equitable.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error test_hamming_h34_equitable.py
```
