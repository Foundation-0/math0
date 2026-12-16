# Disjoint-Transposition 2-SAT Dichotomy, Hall Deletion Thresholds & Spectral BEC Host Obstructions

Exact, zero-float verification in pure-`Init` Lean 4.36.0 (`63/63` theorems with empty axiom set `[]`), standalone Python, and standalone C11 covering two linked results from [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) (MIT):

1. **The 4-vs-6 Disjoint-Transposition 2-SAT Dichotomy & Anchored Contradiction** (`main@91afc9d1`, PR `#1889` / `89f19cae` and PR `#2009` / `91afc9d1`; `results/bec-matched-triangle-factors/CYCLE-LIST-DICHOTOMY.md:5`, `CYCLE-LIST-FOUR-SIX.md`, `CYCLE-LIST-COMPLEXITY.md`, `CYCLE-LIST-ANCHORED.md:25`).
2. **Matrix-Bernstein Spectral-Host BEC Criterion & Clique-Lift Obstructions** (`research@49aeaa03`, PR `#2029`; `research/bec-exact-packing-spectral-hosts.md`).

The point of keeping both pieces in one exact kernel is that the same binary-vs-ternary and exact-vs-asymptotic fault lines govern both: once a local constraint leaves the majority-closed 2-CNF clone, or once a host graph carries a disconnected clique lift, no local repair rescues the bound—and floating-point approximations misclassify sharp Rayleigh boundaries unless the spectral inequality is certified over $\mathbb{Z}$.

## Novelty and claim classes

**Novelty label: N0 (known).** These are results from [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures), re-checked here in a new pure-`Init` kernel. No prior-art record supports a higher label.

| Claim | Class | Scope |
|---|---|---|
| Universal Lean theorems (`DTBEC`, 63 theorems, empty axiom sets) | Exact, kernel-checked | Every statement is universal over its stated quantifiers (e.g. all $k$, all $d$, all $m \ge 2$, $b \ge 2$), including 2-SAT soundness, the Hall threshold, `maj3` closure and the clique-lift obstruction |
| 2-SAT dichotomy sweep, `30/30` | Sampled check: 4 structured gadgets plus 26 instances from the seeded LCG below | Only these 30 instances ($2 \le n \le 12$); it does not establish the dichotomy, which is the Lean theorems |
| Hall campaigns, `8/8` | Exhaustive at $d = 1, 2$; deterministic sampled patterns (4,096 each) at $d = 3, 4$ | $d \le 4$ only; the universal statement is the Lean theorem |
| Spectral hosts (6 graphs), binary64 trap, mutant battery | Finite witnesses and controls | The listed graphs and forged certificates only; `Paley(13)` bound is also a universal Lean theorem |

LCG generator: `LCG(20261213)` in `python/verify_dt_2sat_bec.py` (`s -> 6364136223846793005 s + 1442695040888963407 mod 2^64`, shared bit-for-bit with the C11 verifier).

---

## 1. Mathematical Scope & Verified Claims

### A. Disjoint-Transposition 2-SAT Soundness & Anchored Contradiction
When each block chooses between two disjoint transpositions, pairwise collisions encode directly as a 2-CNF over one Boolean variable per block.

- **Universal Lean proofs (`DTBEC`):**
  - `evalLit_neg`, `clauseHolds_swap`, `clause_force`, `implPath_truth`, `unsat_of_impl_cycle_universal`, and `unsat_of_impl_cycle` prove that any implication cycle $x \leadsto \neg x \leadsto x$ certifies unsatisfiability for every truth assignment (and empties `satAssigns`).
  - `collision_sound_complete_universal` proves for **all** $k \in \mathbb{N}$ and all assignments $a$ that `collisionClauses k` holds if and only if the chosen transpositions are pairwise disjoint (`choicesDisjoint k a`).
  - `odd_cycle_paths` / `odd_cycle_unsat_cert` certify the 3-variable odd implication cycle; `c8_anchor_unsat` and `c8_anchor_sat` certify the $C_8$ four-block anchored contradiction (`CYCLE-LIST-ANCHORED.md:25`) versus its satisfiable flip.
- **Sampled Python + C11 check (not an exhaustive sweep of $2 \le n \le 12$):** `30/30` 2-SAT instances ($2 \le n \le 12$, up to 32 clauses: the 4 structured collision/anchor gadgets plus 26 instances drawn from a deterministic 64-bit LCG, `x -> 6364136223846793005 x + 1442695040888963407 mod 2^64`, class `LCG` in `python/verify_dt_2sat_bec.py`, seed `20261213`; 28 SAT, 2 UNSAT) checked via linear-time implication-graph solving with explicit SAT/UNSAT certificates against brute-force truth tables, with `0` counterexamples.

### B. Hall Deletion Threshold on $K_{d, 2d}$ vs Sharp Boundary at $q = 2d - 1$
For a $d$-row list system where an adversary deletes at most $d$ entries per row, $q \ge 2d$ preserves a system of distinct representatives (`d ≤ q - d`), whereas $q = 2d - 1$ admits a tight counterexample with degree $2d - 1$, column multiplicity at most $d$, and Hall deficit $1$.

- **Universal Lean proofs:**
  - `hall_threshold`, `hall_of_big_rows`, `hall_campaign_complete`, and `hall_campaign_all_patterns` prove universally for every $d \in \mathbb{N}$ that every valid deletion campaign on `List.replicate d (List.range (2 * d))` with per-row budget $\le d$ retains a Hall matching. Concrete corollaries `hall_campaign_d1_exhaustive` ($3$ patterns) and `hall_campaign_d2_exhaustive` ($121$ patterns) follow directly without kernel brute force.
  - `boundary_witness_valid_universal` and `boundary_hall_fails_universal` construct and verify the explicit $q = 2d - 1$ failure family (`boundaryFull d`, `boundaryDele d`, `boundaryKept d`) for every $d \ge 1$, instantiated at $d \in \{1, 2, 3, 4\}$.
- **Python + C11 verification:** `8/8` cases pass—4 positive campaigns ($d = 1..4$: exhaustive for $d = 1, 2$ with $3$ and $121$ patterns; 4,096 deterministic patterns each for $d = 3, 4$) and 4 sharp boundary failures ($d = 1..4$, each hitting Hall deficit `1` on the full row mask).

### C. Irreducible 3-Way Conflicts (Schaefer / Post Majority Closure)
Size-6 list constraints escape 2-SAT because they generate ternary relations not closed under the coordinatewise majority polymorphism $\operatorname{maj}_3$.

- **Universal Lean proofs:** `twocnf_maj3_closed` proves every 2-CNF solution set over 3 variables is closed under `maj3`; `no_2cnf_of_maj3_violation` turns any triple $a, b, c \in R$ with $\operatorname{maj}_3(a, b, c) \notin R$ into an impossibility proof over all 2-CNF formulas `cls`.
- **Certified ternary obstructions (Lean, Python & C11, `3/3`):**
  1. `evenRel` (4 tuples, full pairwise projections, `maj3` hits `(T, T, T)`) — `even_no_2cnf`.
  2. `oneHotRel` (3 tuples, `maj3` hits `(F, F, F)`) — `onehot_no_2cnf`.
  3. `sixRel` (6 tuples, full pairwise projections, `maj3` hits `(F, F, F)`) — `six_no_2cnf`.

### D. Centered Adjacency, Paley(13) Universal SOS Spectral Bound & Clique-Lift Obstructions
For a simple $b$-regular graph $A$ on $n$ vertices, set the integer-scaled centred adjacency matrix $M = n A - b J$, so $M \mathbf{1} = 0$ and the exact Frobenius trace identity reads $\operatorname{tr}(M^\top M) = n^2 b (n - b)$. The spectral BEC host condition on $\mathbf{1}^\perp$ requires $\lambda_{\max}(A|_{\mathbf{1}^\perp})^2 < \tau^2$ with $\tau = b - 1$ (scaled by $n^2$ in $M$).

| ID | Host | $(n, b, a)$ | BEC $(a+1)(b+1) \le n+1$ | $\operatorname{tr}(M^\top M)$ | Spectral Certificate ($\mathbb{Z}$) | $\tau^2$ | Criterion | Discrepancy Checks (Equalities) |
|---:|---|---:|---:|---:|---|---:|---|---:|
| 0 | $\mathrm{Paley}(13)$ | $(13, 6, 1)$ | $14 \le 14$ | $7098$ | `minpoly2`: $5 < \lambda_{\max}^2 \le 16/3 < 6$ | $25$ | **PASS** | 49,729 (0) |
| 1 | $\mathrm{Circ}(12, \{1, 6\})$ | $(12, 3, 2)$ | $12 \le 13$ | $3888$ | `none` (Frobenius $\le 27$) | $4$ | `false` | 35,344 (0) |
| 2 | $\mathrm{Circ}(8, \{1, 4\})$ | $(8, 3, 1)$ | $8 \le 9$ | $960$ | `none` (Frobenius $\le 15$) | $4$ | `false` | 65,536 (0) |
| 3 | $2 K_4$ (`lift8`) | $(8, 3, 1)$ | $8 \le 9$ | $960$ | `basis` ($\det = 32$): $\lambda_{\max}^2 = 9$ | $4$ | **FAIL** ($9 \not< 4$) | 65,536 (**4**) |
| 4 | $3 K_4$ (`lift12`) | $(12, 3, 2)$ | $12 \le 13$ | $3888$ | `basis` ($\det = 192$): $\lambda_{\max}^2 = 9$ | $4$ | **FAIL** ($9 \not< 4$) | 35,344 (**12**) |
| 5 | $\mathrm{Circ}(11, \{1, 2\})$ | $(11, 4, 1)$ | $10 \le 12$ | $3388$ | `none` (Frobenius $\le 28$; see note) | $9$ | `false`* | 24,336 (0) |

> **Honest scope note on $\mathrm{Circ}(11, \{1, 2\})$ (`id = 5`):** Its true non-trivial eigenvalues satisfy $\lambda_{\max}^2 = (2\cos(2\pi/11) + 2\cos(4\pi/11))^2 \approx 6.317 < 9 = \tau^2$, so the graph *does* satisfy the spectral inequality over $\mathbb{R}$. In `certificate.json`, `criterion.holds` is `false` solely because `spectral.method = "none"` intentionally falls back to the integer Frobenius bound $\lambda_{\max}^2 \le b(n-b) = 28 > 9$ rather than using floating-point arithmetic or a degree-5 cyclotomic extension. Certifying it purely over $\mathbb{Z}$ would require a polynomial/SOS bracket analogous to $\mathrm{Paley}(13)$.

- **Universal Lean proofs (`DTBEC`):**
  - `trace_centered_identity` and `centered_rowsum_zero` prove $\operatorname{tr}(M^\top M) = n^2 b(n-b)$ and $M \mathbf{1} = 0$ for every symmetric $\{0, 1\}$-valued $b$-regular matrix $A$; `trace_paley13`..`trace_circ11` instantiate it on all 6 hosts without brute-force trace reduction.
  - `paley13_matrix_minpoly` proves $M^2 + 13 M = 507 I - 39 J$. From this, `paley13_sos_identity` derives the exact integer sum-of-squares identity
    $$3\|Mv\|^2 + \|Mv + 26v\|^2 = 2704\,\|v\|^2 \qquad (\forall v \in \mathbb{Z}^{13},\ \mathbf{1}^\top v = 0),$$
    yielding `paley13_spectral_criterion_universal` ($\|Mv\|^2 / (169\|v\|^2) \le 16/3 < 25$ universally on $\mathbf{1}^\perp$), paired with the explicit Rayleigh lower bound `paley13_rayleigh_lower_witness` ($> 53/10$).
  - `linear_indep_of_right_inv` proves full linear independence from any nonzero scaled right-inverse $B C = k I_n$; `lift8_eigen_basis_complete` ($k = 8$) and `lift12_eigen_basis_complete` ($k = 12$) certify complete integer eigenbases for $2K_4$ and $3K_4$.
  - `lift_obstruction`, `clique_lift_eigen_obstruction_universal`, and `clique_lift_discrepancy_tight_universal` prove universally for **all** $m \ge 2$ and $b \ge 2$ that the disjoint clique lift $m K_{b+1}$ has a non-constant eigenvector in $\mathbf{1}^\perp$ with eigenvalue $b$ (violating $\tau = b - 1$ since $(b-1)^2 < b^2$) and hits exact equality in the integer expander-mixing / discrepancy bound on single-clique cuts.

### E. IEEE-754 Binary64 Boundary Trap & 90-Mutant Adversarial Battery
- **Binary64 misclassification witness (`trap`):** Using the exact Rayleigh vector on $\mathrm{Paley}(13)$ with quotient $22/13$ against the rational threshold $7621476292473147 / 2^{52}$, exact integer cross-multiplication proves $22 \cdot 2^{52} > 13 \cdot 7621476292473147$, whereas IEEE-754 `binary64` rounds $22/13$ down to bit pattern `4610300295465120059` (`0x3ffb13b13b13b13b`), matching the threshold and flipping `>` to `<=` (`misclassified = true`).
- **Adversarial mutant battery:** `90/90` forged certificates killed (`0` false accepts) identically in Python and C11 across 9 classes (10 mutants each): forged SAT assignments (`kind 0`), single-path mutated UNSAT cycles (`kind 1`), fake Hall claims on sharp $q=2d-1$ witnesses (`kind 2`), non-regular matrices claiming centred orthogonality (`kind 3`), off-by-one discrepancy violations on exact $2K_4$ equality cuts (`kind 4`), off-by-one BEC boundary violations (`kind 5`), forged eigenpairs (`kind 6`), forged Frobenius traces (`kind 7`), and forged SAT verdicts on UNSAT instances (`kind 8`).

---

## 2. Independent Verification & Reproducibility

Run the full verification suite (Python AST check, 3 isolated Python modes, C11 `-O3` parity + benchmark, C11 ASan/UBSan parity, Lean 4.36.0 build, 63-theorem `#print axioms` audit, and `leanchecker --fresh` replay when installed):

```bash
./studies/disjoint-transposition-2sat-spectral-bec/check.sh
```

### Verified Artifacts & Measured Results

| Check | Result |
|---|---|
| `dt_bec_input.txt` SHA-256 | `9eff9102bb457fc99b4ff9897c5f76615757bcd2afc8e9332a27ba7b9e0a6e12` |
| `certificate.json` SHA-256 | `dcb606ddb33635a52207f7d284187b675c712d560ecbc78e49e9662a48f24769` (11,287 bytes) |
| Python `-I -B`, `-I -O -B`, `-I -B -W error` | `PASS` (0 bare `assert`s, 0 float literals, byte-identical JSON, `90/90` mutants killed) |
| C11 `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` | `PASS`, byte-identical JSON, `73,951,871 checks/s` (224 iters, 148,041,824 checks in 2.002 s) |
| C11 `-std=c11 -O1 -g -fsanitize=address,undefined` | `PASS`, byte-identical JSON, 0 sanitizer errors |
| Lean 4.36.0 (`prelude` + targeted `Init.*` only) | `lake build` `RC=0` (0 errors, 0 warnings); `63/63` public theorems `#print axioms` = `[]` |
| `leanchecker --fresh DisjointTranspositionBecCert` | `RC=0`, `3.13 s` wall time, `187.51 MiB` peak RSS |

### Directory Layout

- `python/verify_dt_2sat_bec.py` — independent pure-integer Python verifier & input/certificate emitter.
- `src/dt_2sat_bec_cert.c` — standalone C11 recomputing verifier (`__int128` widening, strict bounds checking, `--bench` harness).
- `lean/DisjointTranspositionBecCert.lean` — pure-`Init` Lean 4.36.0 formalisation (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`).
- `dt_bec_input.txt` — deterministic plain-text test suite consumed by the C11 verifier.
- `certificate.json` — canonical sorted-key JSON certificate matched byte-for-byte by Python and C11.
- `check.sh` — end-to-end verification script.
