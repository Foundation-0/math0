# Prior-art ledger for the higher-distance and qutrit QEC certificates

Reading-status legend: **V** = text read verbatim while preparing this study (fetched page text, or a file in a public repository); **S** = seen only through a summary of a fetched page (secondhand); **R** = recalled bibliographic fact, not re-fetched. Novelty tags in the certificates follow this ledger: anything not backed by a **V** entry defaults to `N0`.

| Source | Status | What it establishes for this study |
|---|---|---|
| A. G. Munne, A. Nemec, F. Huber, *SDP bounds on quantum codes*, arXiv:2408.10323v2 | **V**: abstract, Sec. 1-8 up to Theorem 22 (Eq. 141); the introduction's roadmap and contributions paragraph. **Not read**: Sec. 9 body, App. B | Introduction (verbatim): the SDP refutes ((7,1,4))_2 (Sec. 9.1, Lovasz bound, certificate in App. B), ((8,9,3))_2 and ((10,5,4))_2 (Sec. 9.2, Obs. 25). It "can lead to tighter bounds than the 'enhanced' quantum linear programming bounds that include the shadow inequalities by Rains ... which do not recover our results." Example 11 / fn. 10: ((4,1,3))_2 is already excluded by LP+shadow. |
| MNH certificate repository `github.com/ganglesmunne/SDP_bounds_for_quantum_codes` | **V** (README.md and `certificate_8.ipynb` read through the GitHub API; pickles **not** unpickled) | The ((7,1,4)), ((8,9,3)) and ((10,5,4)) certificates are numpy **pickles** (`inf_cert_7/8/10`). The notebook checks them by floating-point residuals and `np.linalg.eigvals`. **They are float-checked, not exact-rational.** The later exact certificates (below) supersede these numerical results. |
| A. Rigby, J. C. Olivier, P. Jarvis, *Heuristic construction of codeword stabilized codes*, PRA 100, 062303 (2019), arXiv:1907.04537, **Table III** (max K of ((n,K,d)) codes, n <= 15) | **V** for rows n = 2-7, 10, 11; other rows **S** | n=6: d=3 gives 2, d=4 gives 1; n=7: d=3 gives **2-3**, d=4 gives 0-1; n=10: d=3 gives **24**, d=4 gives **4-5**; n=11: d=3 gives **32-53**, d=4 gives **4-7**, d=5 gives 2. Unmarked upper bounds are LP bounds (floating point). Also reports GA-found ((13,18,4)) and ((13,20,4)) codes. |
| codetables.de (Grassl), `QECC.php` pages | **V** (12 pages fetched: [[11,2]], [[11,3]], [[12,4]], [[12,5]], [[13,5]], [[13,6]], [[14,7]], [[14,8]], [[15,8]], [[15,9]], [[16,9]], [[16,10]]) | **Stabilizer** bounds only (e.g. [[11,2,4]] exists and is optimal). Never used as a general-code bound here. |
| Yu, Chen, Lai, Oh, *Nonadditive quantum error-correcting code*, arXiv:0704.2122 (PRL 101, 090501 (2008)) | **V** (abstract + v1 HTML) | ((9,12,3))_2 nonadditive code: K_max(9,3)_2 >= 12. |
| Yu, Chen, Oh, *Graphical quantum error-correcting codes*, arXiv:0709.1780 | **R** | ((10,24,3))_2 nonadditive code: K_max(10,3)_2 >= 24 (matches Rigby Table III row n=10 = 24, **V**). |
| E. M. Rains, *Quantum shadow enumerators*, IEEE TIT 45, 2361 (1999), quant-ph/9611001 | **V** (abstract only) | Shadow inequalities S_j >= 0 (qubits). The general-q form used here is re-derived from scratch (REPORT.md section 2.3) and machine-checked. |
| E. M. Rains, *Nonbinary quantum codes*, IEEE TIT 45, 1827 (1999), quant-ph/9703048 | **R** | Quantum Singleton bound K <= q^(n-2(d-1)) for general codes. |
| F. Huber, O. Gühne, J. Siewert, *AME states of seven qubits do not exist*, PRL 118, 200502 (2017), arXiv:1608.06228 | **R** (cited as Ref. [31] in MNH, **V** reference list) | No ((7,1,4))_2 (pure 7-qubit 3-uniform state). |
| F. Huber, M. Grassl, *Quantum codes of maximal distance and highly entangled subspaces*, Quantum 4, 284 (2020), arXiv:1907.07733 | **V** abstract; **S** Tables 2 and 3 | Table 2 covers qutrit QMDS families, Table 3 ququarts (e.g. [[4,0,3]]_3, [[6,0,4]]_3, [[6,2,3]]_3, [[8,4,3]]_3, [[10,4,4]]_3). Qutrit QMDS existence used only for lower-bound context. Neither table states the two general qutrit d = 4 thresholds ((7,2,4))_3 and ((9,16,4))_3 verbatim, so both default to `N0`. |
| D. Gottesman, PRA 54, 1862 (1996) | **R** | [[8,3,3]] generators XXXXXXXX, ZZZZZZZZ, IXIXYZYZ, IXZYIXZY, IYXZXZIY (re-checked by the verifier: distance 3, exact enumerators). |
| Gijswijt, Schrijver, Tanaka, JCTA 113, 1719 (2006) | **R** (MNH ref. [23]) | Block diagonalisation of the Terwilliger algebra of H(n,q), used for the (a,k) blocks. |

## Audit update: exact certificates already exist for the two SDP cases

Angles Munne and Huber, arXiv:2603.19901, sections 4.1-4.2 and Table 4.1 (https://arxiv.org/pdf/2603.19901#page=9), together with their general-code data (https://github.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates/tree/main/cerf/general), provide exact Q(sqrt 3) certificates for the two MNH Observation 25 cases, ((8,9,3))_2 and ((10,5,4))_2.

Their Table 4.1 gives 42 for binary n = 11, d = 3, compared with the historical LP threshold 53.

Huber-Grassl (https://arxiv.org/pdf/1907.07733#page=13) treat qutrits in Table 2 and ququarts in Table 3. Neither table gives the two general qutrit non-QMDS thresholds.

An independent rational-arithmetic check of the published ((8,9,3)) and ((10,5,4)) coefficient data confirmed both exact certificates (constant -1, zero residual, full-rank positive blocks at two rational endpoints bracketing sqrt 3).

## Consequences for novelty

No certificate in this portfolio improves any published general-code upper bound: the binary LP bounds are the Rains/Rigby LP values, the qutrit ones are Singleton or LP values not shown to be new, and the three SDP refutations reproduce published results.

The classification is therefore **N0 = 23, N1 = 0, N2 = 0**. No priority is claimed for the pure-rational representation, the standalone verifier, or the attached LP-feasible witnesses.
