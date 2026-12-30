# Report: exact-rational higher-distance and qutrit quantum-code bounds

**Bottom line.** 23 exact-rational nonexistence certificates for general (non-stabilizer, impure allowed) quantum codes ((n,K,d))_q all verify with zero floats (q = 2: d = 3, 4, 5; q = 3: d = 2, 3, 4). All 23 carry a conservative N0 tag.

Two are rational G1 re-proofs of bounds already certified exactly over Q(sqrt 3) by Angles Munne and Huber (arXiv:2603.19901, sections 4.1-4.2 and Table 4.1). The negative solver scans in section 1 describe this search only and prove nothing about semidefinite feasibility.

## 1. The three LP-feasible boundary points

The Terwilliger SDP was also run at three points where the LP plus shadow inequalities still admit a feasible point: ((7,3,3))_2, ((9,13,3))_2 and ((11,7,4))_2. Those scans were inconclusive.

A near-zero dual optimum, a failed interior search and an unsuccessful rationalisation do not certify a feasible primal, so semidefinite feasibility at these three points remains unproved. What is proved is the weaker LP statement: all three points are LP-feasible with exact rational witnesses, verified by the independent cross-check:

* ((7,3,3))_2: A = (1,0,0,0,7,14,56/3,2)
* ((9,13,3))_2: A = (1,0,0,0,0,4/13,136/13,252/13,107/13,0)
* ((11,7,4))_2: A = (1,0,0,0,0,0,1122/49,3300/49,4455/49,2200/49,330/7,900/49)

This agrees with the literature: Rigby, Olivier and Jarvis, Table III, still list ((7,3,3))_2 as open (2-3) and ((11,K,4))_2 as 4-7. The LP points do not settle semidefinite feasibility.

Defects found and fixed during development, each of which would have undermined a claim:

| Defect | Effect | Fix |
|---|---|---|
| K = 1 rows had no purity A_j = 0 (1 <= j < d) and no A = B | ((7,1,4)) could not be refuted at all; ((n,1,d)) codes are pure by definition | added PU_j and PS_j rows to the LP and SDP models and the verifier |
| shadow coefficient (q-1)^(n-i-j+s) with a negative exponent | for q = 2 it evaluated 1^(-k) = 1.0, a float inside "exact" rows (value correct, type wrong) | summation restricted to s >= i+j-n; the verifier checks at runtime that every row coefficient is an int |
| least-norm exactification via (AA^T)^-1 | every Y entry gained thousand-digit rationals: 7 MB for 3 certificates | solver/sdpexact.py rounds in normalised psi-space (denominator 2^46), maps back by an exact rational diagonal congruence and cancels the residual on a pivoted subset; certificates total 380 KB |
| full G1-G4 dual nearly singular (margin about 6e-9 for ((8,9,3))) | rationalised Y not PSD | certificates use the G1-only dual (margins 2.5e-5, 2.2e-6, 1.4e-4), which needs fewer model assumptions |
| certificate field `implies` for K = 1 | claimed K_max <= 0, but a 1-dimensional subspace of a larger code need not be pure | text corrected: no pure state with all (d-1)-body marginals maximally mixed; says nothing about K >= 2 |
| solver/gtilde.py (stabilizer control) | KeyError from mislabelled pairs | abandoned; replaced by exact stabilizer controls in the verifier and by the independent cross-check |

## 2. Theory (all statements for general codes; any restriction is stated explicitly)

**2.1 Enumerators.** For a projector P of rank K on (C^q)^n and a nice error basis {E} (Paulis for q = 2, Heisenberg-Weyl X^a Z^b for q = 3): A_j = K^-2 sum over weight-j E of |Tr EP|^2, B_j = K^-1 sum over weight-j E of Tr(E P E^dagger P), so A_0 = B_0 = 1 and 0 <= A_j <= B_j.

MacWilliams: B_j = (K/q^n) sum_i K_j(i; n, q^2) A_i with K_j(i; n, Q) = sum_s (-1)^s (Q-1)^(j-s) C(i,s) C(n-i,j-s). Knill-Laflamme: B_j = A_j for 1 <= j < d. For K = 1, A = B holds identically and A_j = 0 for 1 <= j < d by definition.

**2.2 Monotonicity in K (K0 >= 2).** If a ((n,K,d)) code with projector P exists and K' < K, take any K'-dimensional subspace with projector P' <= P. Then P'EP' = P'(PEP)P' = c_E P', so a ((n,K',d)) code exists.

Refuting ((n,K0,d)) therefore gives K_max <= K0 - 1 for K0 >= 2. For K0 = 1 this argument fails because purity is not inherited.

**2.3 General-q shadow (re-derived).** On two copies, SWAP = q^-1 sum over single-site E of E (x) E^dagger, and Tr[(E (x) E^dagger)(P (x) P)] = |Tr EP|^2. The site operators Pi_+- = (I +- SWAP)/2 are PSD, so the trace of any tensor product of marked site projectors against P (x) P is nonnegative.

Expanding each site, a weight-0 letter contributes ((q-1)x + (q+1)y)/(2q) and a weight-1 letter contributes (y - x)/(2q), where x marks Pi_- and y marks Pi_+. Summing over subsets of size n-j gives S_j := sum_i R_j(i) A_i >= 0 with R_j(i) = [y^j x^(n-j)] ((q-1)x+(q+1)y)^(n-i) (y-x)^i. For q = 2 this is the Rains shadow enumerator.

Checked three ways: numerically in solver/check_conventions.py on random projectors; exactly in the verifier on ten explicit stabilizer codes; and exactly as a polynomial identity against a second implementation.

**2.4 LP certificate (Farkas).** Rows: KL_j (equality), BA_j >= 0 (j >= d), SH_j >= 0, plus PU_j and PS_j for K = 1, with A_i >= 0 implicit.

A certificate is a set of exact multipliers y, with y_r >= 0 on inequality rows, such that sum_r y_r row_r = c_0 + sum_{i>=1} c_i A_i where c_i <= 0 and c_0 < 0. Any feasible A then gives 0 <= c_0 + sum c_i A_i <= c_0 < 0, a contradiction.

**2.5 SDP certificate (Terwilliger).** Munne, Nemec and Huber (arXiv:2408.10323, Theorem 22, Eq. 141; Eq. 150 is an appendix template) symmetrise the moment matrix Gamma_{a,b} = Re(x_a x_b w_{ab} x_{ab}), with x_a = Tr(rho sigma_a), rho = P/K and sigma_a sigma_b = w_{ab} sigma_{a+b}, over the automorphisms of the Pauli basis that fix the identity.

The result lies in the Terwilliger algebra of the Hamming scheme H(n,4) and block-diagonalises (Gijswijt, Schrijver, Tanaka 2006) into blocks (a,k) of size n+a-2k+1. Constraints used by the certificates: G1 blocks are PSD; row sums sum_b Gamma_{a,b} = (2^n/K) x_a^2 (rows RS_k); A_i = 3^i C(n,i) x_{(i,0,0,0)} >= 0; and all LP rows of section 2.4.

A certificate is exact PSD matrices Y_b and multipliers nu with sum_b <Y_b, M_b(x)> + sum_r nu_r row_r(x) = c x_0 identically and c < 0. With x_0 = 1, weak duality gives 0 <= c < 0.

The block coefficient maps are not taken on trust. independent_audit_qec_hd.py re-derives them from first principles: it contracts local integer tensors, restores norm factors rationally, and checks every coefficient against Boolean polynomial identities and binomial moments, including the full weighted orthogonality relation on every ordered orbit. It shares no code with the verifier or the solver.

The verifier itself checks the Krawtchouk involution, the shadow polynomial identity, Terwilliger block counts and dimensions, and exact LDL unit tests.

**2.6 Qutrit SDP: not attempted, deliberately.** The qutrit local Clifford group acts on the 8 non-identity Heisenberg-Weyl letters as a proper subgroup of S_8 (it preserves the symplectic structure of F_3^2). Symmetrising over the full H(n,9) Terwilliger algebra is therefore not justified.

A qutrit extension would need a separate proof of the symmetries it uses. Regime C is LP-only.

## 3. Master table (generated from `certificates/`; every row verified exactly)

| # | Regime | Refuted code | Method | Implies K_max | Comparison lower | Comparison upper | LP-feasible witness | Tag |
|---|---|---|---|---|---|---|---|---|
| 1 | A | ((4,1,3))_2 | LP Farkas (KL0, KL1, PU1, PU2, SH0) | no pure state | none (K_max(4,3)_2 = 0) | LP+shadow (Rains 1999); MNH Example 11 | none | N0 |
| 2 | A | ((5,3,3))_2 | LP Farkas (KL0, KL2) | <= 2 | 2: [[5,1,3]] | 2 (LP; Laflamme et al./Rains) | none | N0 |
| 3 | A | ((6,3,3))_2 | LP Farkas (KL0, KL1, KL2) | <= 2 | 2: [[6,1,3]] | 2 (Rigby-Olivier-Jarvis Table III, row n=6) | none | N0 |
| 4 | A | ((7,4,3))_2 | LP Farkas (KL0, KL1, KL2, SH0, SH1) | <= 3 | 2: Steane [[7,1,3]] | 3 (Rigby-Olivier-Jarvis Table III, row n=7: "2-3") | none | N0 |
| 5 | A | ((8,9,3))_2 | Terwilliger SDP dual (G1, 25 blocks) | <= 8 | 8: [[8,3,3]] | 8 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1) | A = (1,0,0,0,0,0,196/9,16/3,1/3) | N0 |
| 6 | A | ((8,10,3))_2 | LP Farkas (KL0, KL1, KL2) | <= 9 | 8: [[8,3,3]] | 9 (LP), 8 (MNH SDP) | none | N0 |
| 7 | A | ((9,14,3))_2 | LP Farkas (KL0, KL1, KL2, SH0) | <= 13 | 12: Yu-Chen-Lai-Oh ((9,12,3)) | 13 (LP) | none | N0 |
| 8 | A | ((10,25,3))_2 | LP Farkas (KL0, KL1, KL2, SH1) | <= 24 | 24: Yu-Chen-Oh ((10,24,3)) | 24 (Rigby-Olivier-Jarvis Table III, row n=10) | none | N0 |
| 9 | A | ((11,54,3))_2 | LP Farkas (KL0, KL1, KL2) | <= 53 | 32 | 42 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1); historical LP bound 53 | none | N0 |
| 10 | B | ((6,2,4))_2 | LP Farkas (KL0, KL1, KL2, KL3) | <= 1 | 1: hexacode state [[6,0,4]] | 1 (LP) | none | N0 |
| 11 | B | ((7,1,4))_2 | Terwilliger SDP dual (G1, 20 blocks) | no pure state | none | no ((7,1,4))_2: Huber-Gühne-Siewert PRL 118, 200502 (2017); MNH Sec. 9.1 and App. B | A = (1,0,0,0,35,42,28,22) | N0 |
| 12 | B | ((7,2,4))_2 | LP Farkas (KL0, KL1, KL2, KL3) | <= 1 | none | LP | none | N0 |
| 13 | B | ((10,5,4))_2 | Terwilliger SDP dual (G1, 36 blocks) | <= 4 | 4: [[10,2,4]] | 4 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1) | A = (1,0,0,0,0,0,54,48,63,16,114/5) | N0 |
| 14 | B | ((10,6,4))_2 | LP Farkas (KL0, KL1, KL2, KL3, SH0, SH1) | <= 5 | 4: [[10,2,4]] | 5 (LP) / 4 (MNH) | none | N0 |
| 15 | B | ((11,8,4))_2 | LP Farkas (KL0, KL1, KL2, KL3, SH0, SH1, SH2) | <= 7 | 4: [[11,2,4]] | 7 (Rigby-Olivier-Jarvis Table III, row n=11: "4-7") | none | N0 |
| 16 | B | ((12,3,5))_2 | LP Farkas (KL0, KL1, KL2, KL3, KL4, SH0, SH1, SH2) | <= 2 | 2: [[12,1,5]] (codetables.de) | 2 (LP) | none | N0 |
| 17 | C | ((3,4,2))_3 | LP Farkas (KL0, KL1) | <= 3 | 3: [[3,1,2]]_3 | 3 (quantum Singleton, Rains 1999 nonbinary) | none | N0 |
| 18 | C | ((5,28,2))_3 | LP Farkas (KL0, KL1) | <= 27 | 27: [[5,3,2]]_3 | 27 (quantum Singleton) | none | N0 |
| 19 | C | ((4,2,3))_3 | LP Farkas (KL0, KL1, KL2) | <= 1 | 1: AME(4,3) [[4,0,3]]_3 | 1 (Singleton) | none | N0 |
| 20 | C | ((5,4,3))_3 | LP Farkas (KL0, KL1, KL2) | <= 3 | 3: [[5,1,3]]_3 | 3 (Singleton) | none | N0 |
| 21 | C | ((6,10,3))_3 | LP Farkas (KL0, KL1, KL2) | <= 9 | 9: [[6,2,3]]_3 | 9 (Singleton; Huber-Grassl 2020 Table 2 lists [[6,2,3]]_3) | none | N0 |
| 22 | C | ((7,2,4))_3 | LP Farkas (KL0, KL1, KL2, KL3, SH0) | <= 1 | 1 not established here | <= 1 by LP+shadow (Singleton gives 3) | none | N0 |
| 23 | C | ((9,16,4))_3 | LP Farkas (KL0, KL1, KL2, KL3, SH0) | <= 15 | not established here | <= 15 by LP+shadow (Singleton gives 27) | none | N0 |

Terms. "LP" means Shor-Laflamme + MacWilliams + Knill-Laflamme + Rains shadow, as in section 2.4. "LP-feasible witness" is an exact rational A satisfying every LP row at the same (n,K,d); the verifier checks it. It proves that LP+shadow cannot reproduce that SDP refutation.

The 19 LP exclusions with K > 1 have LP-feasible neighbours at K - 1, independently checked by a rational phase-I simplex in the cross-check script. The K = 1 exclusion has no positive lower neighbour.

Regime summary. A (q=2, d=3): LP values 2, 2, 3, 9, 13, 24, 53 for n = 5 to 11, matching Rigby Table III wherever read verbatim. This scan improved only n = 8 (9 to 8). It did not improve n = 7 (3), 9 (13), 11 (53) or 12 (89).

B (q=2, d=4,5): LP values 1, 1, 1, 1, 5, 7, 20, 40 for n = 6 to 13 (d = 4). The scan improved only ((7,1,4)) (pure state) and n = 10 (5 to 4, matching [[10,2,4]]). It produced no certificate at ((11,7,4)), ((12,20,4)), ((13,40,4)) (inconclusive scans), ((13,3,5)) or ((14,10,5)).

C (q=3): d = 2 gives LP = quantum Singleton 3^(n-2) for n = 2 to 10, so there is no odd-length gap for qutrits, unlike the binary odd-n bound; explicit [[3,1,2]]_3 and [[5,3,2]]_3 controls attain it. d = 3 gives LP = Singleton for n = 4 to 10.

d = 4 gives K <= 1 at n = 7 and K <= 15 at n = 9, strictly below Singleton (3 and 27); both are tagged N0 because the literature was not verified verbatim for these general (non-QMDS) thresholds.

## 4. Positive controls (nothing known to exist is ever refuted)

Exact, in the verifier: ten explicit stabilizer codes rebuilt from generators by brute force over q^(2n) Paulis: [[5,1,3]], [[6,1,3]] (degenerate, A_2 = 1), [[7,1,3]], [[8,3,3]] (Gottesman), [[6,0,4]], [[3,1,2]]_3, [[4,2,2]]_3, [[4,0,3]]_3 (AME(4,3)), [[5,1,3]]_3, [[5,3,2]]_3.

For each, the verifier checks commutation and rank, group orders, exact MacWilliams equality between the independently counted A and B enumerators, the code distance, and feasibility of every LP row. It also checks that no certificate refutes a (q,n,d) at or below a control's K.

The independent cross-check adds two more stabilizers ([[10,2,4]]_2 from published check supports and a self-dual [[7,0,4]]_3 graph state) and two non-stabilizer projectors (the Rains-Hardin-Shor-Sloane ((5,6,2))_2 code and a rationally rotated copy), checking the Knill-Laflamme condition directly by Pauli convolution and every applicable inequality exactly.

Numerical, solver side (floating point, outside the exact claims): the Terwilliger SDP is not refuted at ((5,2,3)), ((7,2,3)), ((8,8,3)), ((9,12,3)), ((10,4,4)) or ((6,1,4)), with dual optima in [-8.7e-7, -7.6e-9] and negative interior margins in every case.

## 5. Verification engineering

`verify_qec_higher_distance.py` uses only the Python standard library. An AST self-audit confirms 0 assert statements, 0 float literals and 0 float() calls. JSON floats, bare NaN and Infinity, and duplicate keys are rejected at parse time.

Every row, Krawtchouk value, shadow value and Terwilliger coefficient is rebuilt from integers; certificates supply only multipliers. PSD is checked by exact LDL^T with reconstruction; zero pivots are allowed only with a zero column.

Beyond the mathematics, the hardened verifier binds the release: it pins the portfolio digest and the control-file digest, requires exactly 23 certificates with distinct payload digests, and checks each filename against its certificate id.

It recomputes the `implies` corollary text, accepts only the N0 tag, requires an LP-feasible witness on every SDP certificate, and enforces exactly one G1 block per index with complete coverage. Finally it checks every file in the directory against `SHA256SUMS` (61 entries).

`mutate_qec_higher_distance.py` runs 302 mutants, all killed (100 percent): 264 semantic mutants, 23 manifest mutants (digest binding) and 15 kernel mutants.

The semantic mutants re-seal the payload digest after mutation, so only content or schema checks can reject them: K lowered by one with recomputed combination, d lowered, q switched, negated or perturbed multipliers, decimal literals, Y entries perturbed by 2^-70, asymmetry, dropped or duplicated blocks, wrong block family or label, removed or corrupted LP witness, forged objective.

The kernel mutants monkey-patch the verifier's own Krawtchouk, shadow, LDL, gamma, alpha, beta, canonical-key, row and parser code; each is detected by a fixed battery. The original candidate battery of 301 mutants is contained in this set and is likewise fully killed.

`independent_audit_qec_hd.py` shares no code with the verifier or solver. It rebuilds the LP rows, the shadow polynomials, the Terwilliger block tensors (by exact integer tensor contraction with rational norm factors), all four block families G1-G4, and every scalar row from scratch.

It re-proves all 23 certificates with a fraction-free Bareiss PSD test, rebuilds all control enumerators by independent span enumeration and syndrome dynamic programming, and checks the explicit projectors of section 4.

Its optional attack phase runs 35 adversarial CLI probes against disposable copies of the verifier, all of which the hardened release rejects: duplicate keys, bare NaN and Infinity, Boolean indices, malformed matrix rows, false corollaries, swapped ids, tag promotion, deleted certificates, forged manifests, emptied controls, and source-level kernel edits.

Three-mode parity (R4): each script was run as `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` with CUDA_VISIBLE_DEVICES="" and PYTHONDONTWRITEBYTECODE=1. All runs exited 0 with 0 stderr bytes and byte-identical stdout per script. Recorded in `R4_PARITY.json`:

| Script | stdout SHA-256 (identical across all three modes) |
|---|---|
| `verify_qec_higher_distance.py` | `3af1697cfb5388cbe01362f34823f1377bbd5bcae9fc63c649081d189407e0ab` |
| `mutate_qec_higher_distance.py` | `e1552b480c2ab14bab8fcb16a3ba205ab46ba3897c37da31f3d7204ba056e263` |
| `independent_audit_qec_hd.py` | `ae268fee03eacf5759abed676e36e475bffcfae27e11eceac2ec736028eb5cd2` |

Verifier portfolio digest: `84711a5f68c4b8ec6580734efca88676bd677e46eea2f0346def9fefde05ccf6`. `SHA256SUMS` covers all 61 files (LC_ALL=C sorted); `sha256sum -c SHA256SUMS` passes for every entry.

## 6. Novelty accounting

The classification is N0 = 23, N1 = 0, N2 = 0. These are replication and implementation results.

Two earlier "first exact proof" claims, on ((8,9,3))_2 and ((10,5,4))_2, are withdrawn: Angles Munne and Huber (arXiv:2603.19901, sections 4.1-4.2 and Table 4.1) already supply exact algebraic certificates for both, and their Table 4.1 also gives the published binary n = 11, d = 3 upper bound of 42 alongside the historical LP bound of 53.

What this release adds is a pure-rational zero-float representation, a compact standalone verifier, attached exact LP-feasible separation witnesses, and a first-principles cross-check of the block algebra. No priority is claimed for that representation.

Huber-Grassl (arXiv:1907.07733) treat qutrit QMDS families in Table 2 (Table 3 covers ququarts); neither table states the two general qutrit d = 4 thresholds verbatim, so those certificates keep the conservative N0 default.

Citation corrections applied throughout: MNH Theorem 22 is Eq. 141 (Eq. 150 is an appendix template), and the nonadditive constructions are attributed to Yu, Chen, Lai, Oh for ((9,12,3))_2 (arXiv:0704.2122) and Yu, Chen, Oh for ((10,24,3))_2 (arXiv:0709.1780).

## 7. Scope and limitations

* No qutrit SDP (section 2.6). Regime C is LP-only.

* The solver scripts use floating point and external packages; they are search tooling and are outside the exact claims. Only the three check scripts are exact.

* The three boundary points of section 1 are LP-feasible with exact witnesses, but their semidefinite scans were inconclusive; no primal SDP feasibility is claimed there or anywhere else.

* solver/gtilde.py is abandoned and kept only as history; nothing depends on it.

* The literature search cannot certify the absence of every unpublished construction, and no first use of a particular serialization is claimed.

## 8. Reproduction

See [REPRODUCE.md](REPRODUCE.md). Short version:

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_qec_higher_distance.py         # 23/23 certificates, 10/10 controls
python3 -I -B mutate_qec_higher_distance.py         # 302/302 killed
python3 -I -B independent_audit_qec_hd.py           # independent rebuild, PASS
python3 -I -B independent_audit_qec_hd.py --attacks # 35/35 probes rejected
sha256sum -c SHA256SUMS
```

## References

* Munne, Nemec, Huber, *SDP bounds on quantum codes*, arXiv:2408.10323: https://arxiv.org/abs/2408.10323

* Angles Munne, Huber, exact rational certificates follow-up, arXiv:2603.19901: https://arxiv.org/abs/2603.19901

* Rigby, Olivier, Jarvis, *Heuristic construction of codeword stabilized codes*, PRA 100, 062303 (2019), arXiv:1907.04537: https://arxiv.org/abs/1907.04537

* Huber, Grassl, *Quantum codes of maximal distance and highly entangled subspaces*, Quantum 4, 284 (2020), arXiv:1907.07733: https://arxiv.org/abs/1907.07733

* Rains, *Quantum shadow enumerators*, IEEE TIT 45, 2361 (1999), quant-ph/9611001: https://arxiv.org/abs/quant-ph/9611001

* Rains, *Nonbinary quantum codes*, IEEE TIT 45, 1827 (1999), quant-ph/9703048: https://arxiv.org/abs/quant-ph/9703048

* Huber, Gühne, Siewert, *AME states of seven qubits do not exist*, PRL 118, 200502 (2017), arXiv:1608.06228: https://arxiv.org/abs/1608.06228

* Yu, Chen, Lai, Oh, *Nonadditive quantum error-correcting code*, PRL 101, 090501 (2008), arXiv:0704.2122: https://arxiv.org/abs/0704.2122

* Yu, Chen, Oh, *Graphical quantum error-correcting codes*, arXiv:0709.1780: https://arxiv.org/abs/0709.1780

* Gijswijt, Schrijver, Tanaka, JCTA 113, 1719 (2006): https://doi.org/10.1016/j.jcta.2006.03.010

* Rains, Hardin, Shor, Sloane, quant-ph/9703002: https://arxiv.org/abs/quant-ph/9703002
