# Borel–Écalle Resurgence, Alien Derivatives, Stokes Automorphism & Zagier Quantum Modularity

**Study ID:** `TRACK-S27-BOREL-ECALLE-QUANTUM-MODULARITY`  
**Schema Version:** `1.0.0`  
**Oracle Class:** `exact` (pure Python 3 standard library over exact $\mathbb{Z}/\mathbb{Q}$, zero IEEE-754 floats in the oracle and audit — the test suite adds no runtime float arithmetic either, using only exact `Fraction` values and float JSON text as fail-closed negative controls — zero bare `assert`s, zero external dependencies, zero mathematical RNG)  
**Novelty Scope:** `N1` — unified clean-room exact-arithmetic certification engine and fail-closed verifier bridging formal Borel–Écalle resurgence, nonlinear Riccati trans-series, Bernoulli/Stirling/Eisenstein asymptotics, and Zagier–Kontsevich/Habiro trefoil quantum modularity. All classical mathematical theorems (Borel, Écalle, Bernoulli, Stirling, Euler–Maclaurin, Ramanujan, Zagier, Kontsevich, Habiro, Kashaev, Garoufalidis) are quarantined as `N0`.

---

## 1. Deliverables & Architecture

| File | Role |
| :--- | :--- |
| `resurgence_quantum_modularity_oracle.py` | Pure-$\mathbb{Z}/\mathbb{Q}$ mathematical oracle certifying Pillars 1–4 (`int`, `fractions.Fraction`, `math` only). |
| `resurgence_quantum_modularity_audit.py` | Hardened fail-closed CLI (`--standalone --json`, `--write`, `--check`), atomic `dir_fd` reader/writer with macOS Darwin system-prefix normalization, strict RFC 8259 ASCII JSON parser, and deterministic certificate verifier. |
| `test_resurgence_quantum_modularity_r5.py` | 4-test comprehensive unittest suite covering exact math, helper negative controls, strict I/O hardening (including scratch `os.mkfifo` and mocked Darwin `/var`/`/tmp`/`/etc` alias normalization), multi-thread concurrent atomic-writer stress, live `renameat2(RENAME_EXCHANGE)` exchange, and hardlink races. |
| `resurgence_quantum_modularity_certificate.json` | Canonical single-line LF-only SHA-256 certificate artifact (committed git mode `100644`; `--write` creates the file with runtime mode `0o600`). |
| `RESURGENCE_QUANTUM_MODULARITY_REPORT.md` | This technical specification and verification receipt report. |

---

## 2. Mathematical Pillars (Exact Pure-$\mathbb{Z}/\mathbb{Q}$ Verification)

### Pillar 1 — Exact Formal Borel Transform, Convolution Algebra & Euler Series Resurgence

1. **Formal Borel / Inverse-Borel Pair:** On $z\mathbb{Q}[[z]]$,
   $$\mathcal{B}\!\left[\sum_{n \ge 0} a_n z^{n+1}\right](\zeta) = \sum_{n \ge 0} \frac{a_n}{n!}\zeta^n, \qquad \mathcal{B}^{-1}\!\left[\sum_{n \ge 0} b_n \zeta^n\right](z) = \sum_{n \ge 0} (n!\,b_n) z^{n+1}.$$
   Exact round-trip $\mathcal{B}^{-1}(\mathcal{B}[\hat{y}]) = \hat{y}$ is verified through order $N = 20$.
2. **Exact Beta Convolution Algebra:** Using $\zeta^j * \zeta^k = \int_0^\zeta u^j (\zeta - u)^k\,du = \frac{j!\,k!}{(j+k+1)!}\zeta^{j+k+1}$, the oracle certifies over exact $\mathbb{Q}$ through degree $8$:
   - Homomorphism: $\mathcal{B}[\hat{f}\cdot\hat{g}] = \mathcal{B}[\hat{f}] * \mathcal{B}[\hat{g}]$,
   - Commutativity: $\mathcal{B}[\hat{f}] * \mathcal{B}[\hat{g}] = \mathcal{B}[\hat{g}] * \mathcal{B}[\hat{f}]$,
   - Associativity: $(\mathcal{B}[\hat{f}] * \mathcal{B}[\hat{g}]) * \mathcal{B}[\hat{h}] = \mathcal{B}[\hat{f}] * (\mathcal{B}[\hat{g}] * \mathcal{B}[\hat{h}])$,
   - Derivative law: $\mathcal{B}[z^2 \hat{y}'](\zeta) = \zeta\,\mathcal{B}[\hat{y}](\zeta) \pmod{\zeta^{21}}$.
3. **Euler Series ODE & Borel Singularity:** For $z^2 y' + y = z$, the recurrence $a_0 = 1$, $a_n = -n a_{n-1}$ gives $a_n = (-1)^n n!$ with zero ODE residual through $N = 20$. Its Borel transform satisfies $\mathcal{B}[\hat{y}](\zeta) = \sum_{n=0}^{20} (-\zeta)^n$ and exact polynomial closure $(1 + \zeta)\,\mathcal{B}[\hat{y}](\zeta) \equiv 1 \pmod{\zeta^{21}}$, certifying the simple Borel pole at $\zeta = -1$ with residue $1$.
4. **Superasymptotic Optimal Truncation ($z = 1/10$):** With $n^* = \lfloor 1/z \rfloor = 10$, the term magnitudes $|a_n| z^{n+1}$ attain their exact rational minimum at the twin indices $n = 9, 10$:
   $$|t_8| = \frac{63}{1{,}562{,}500} > |t_9| = |t_{10}| = \frac{567}{15{,}625{,}000} < |t_{11}| = \frac{6{,}237}{156{,}250{,}000} < |t_{12}|.$$

---

### Pillar 2 — Alien Derivatives $\Delta_\omega$, Écalle Bridge Equation, Stokes Automorphism & Nonlinear Riccati Trans-Series

1. **Linear Euler Bridge & Stokes Shift (binomial consistency check, holds by construction):** On the 1-parameter trans-series $\Phi(z;\sigma) = \phi_0(z) + \sigma e^{1/z}\cdot 1$, the oracle applies the Stokes automorphism $\mathfrak{S} = \exp(S_1 \partial_\sigma)$ (bridge equation $\dot{\Delta}_{-1}\Phi = S_1 \partial_\sigma \Phi$). `stokes_shift_transseries` sums the binomial expansion of $(\sigma + S_1)^m$, and the check compares it to the closed form $\mathfrak{S}\Phi(z;\sigma) = \Phi(z;\sigma + S_1)$, i.e. weights $[1, \sigma + S_1]$, across rational test pairs $(S_1, \sigma) \in \{(1, 2), (3, -1/2), (-5/2, 7/3)\}$. This verifies the binomial theorem against the code's own definition of $\mathfrak{S}$ and therefore holds by construction; it is kept as a consistency check, not an independent certification of Écalle's bridge equation.
2. **Alien-Derivative Leibniz Rule (polynomial consistency check, holds by construction):** On the resurgent subalgebra generated by $\phi_0$ ($\Delta_{-1}\phi_0 = S_1$) and polynomial $p(z) = 1 + 2z + 3z^2$ ($\Delta_{-1}p = 0$), with $f = \phi_0$ and $g = p\phi_0$, the exact truncation through $z^8$ checks $\Delta_{-1}(fg) = (\Delta_{-1}f)g + f(\Delta_{-1}g) = 2 S_1 p \phi_0$. Both sides are assembled from the same truncated products ($2 S_1 (p f)$ vs. $S_1 (p f) + f (S_1 p)$), so the equality holds by construction and only exercises exact truncated polynomial multiplication/commutativity; it is a consistency check, not an independent proof of the Leibniz law.
3. **Nonlinear Riccati ODE ($c = 1/2$, Order $N = 30$):** Consider
   $$z^2 y' + y = z + c y^2, \qquad y(z;\sigma) = \phi_0(z) + \sigma e^{1/z} z^{2c}\psi_1(z) + \sigma^2 e^{2/z} z^{4c}\psi_2(z) + \dots$$
   At $c = 1/2$ ($2c = 1 \in \mathbb{Z}_{\ge 1}$, pure power-series sectors), the oracle computes all three sectors exactly over $\mathbb{Q}$ through $N = 30$:
   - $\phi_0(z) = z - \frac{1}{2}z^2 + \frac{1}{2}z^3 - \frac{7}{8}z^4 + \frac{19}{8}z^5 - \frac{143}{16}z^6 + \frac{689}{16}z^7 - \frac{32299}{128}z^8 + \dots$
   - $\psi_1(z) = 1 - \frac{1}{2}z + \frac{3}{8}z^2 - \frac{7}{16}z^3 + \frac{103}{128}z^4 - \frac{567}{256}z^5 + \dots$
   - $\psi_2(z) = -\frac{1}{2} - \frac{3}{4}z^2 - \frac{11}{8}z^3 - \frac{237}{32}z^4 + \dots$
   - **All 3 exact sector ODE residuals vanish identically** through $N = 30$ (the substantive 3-sector certification), plus a 3-sector Stokes binomial consistency check (by construction, as in item 1) confirming the shifted weights $[1, \sigma + S_1, (\sigma + S_1)^2]$ through $m = 2$.
   - **Resurgent Large-Order / Low-Order Correspondence:** Defining $r_n = (-1)^{n-1} a_n^{(0)} / (n - 2)!$ and $d_1(n) = (n - 2)(n - 3)\bigl(r_{n-1} - r_n\bigr) / r_n$, the perturbative sector $\phi_0$ directly predicts $-\psi_1[1] = 1/2$ with monotone convergence (toward-zero 6dp truncations):
     $$d_1(20) = 0.538088, \quad d_1(25) = 0.527473, \quad d_1(30) = 0.521527, \quad R_1(30) = 28\,d_1(30) - 27\,d_1(29) = 0.495277,$$
     with exact rational error $|R_1(30) - 1/2| < 1/200$. Dividing $r_{30}$ by the 3-term Darboux normalization $1 - \frac{\psi_1[1]}{28} + \frac{\psi_1[2]}{28\cdot 27} - \frac{\psi_1[3]}{28\cdot 27\cdot 26}$ yields the Stokes constant estimate $C_{\mathrm{est}}(30) = 0.318310$, matching the pure-$\mathbb{Q}$ 8-term Machin enclosure of $1/\pi$ (`0.318309`) within exact rational tolerance $< 10^{-5}$.
4. **Degenerate Polynomial Control ($c = 1$):** At $c = 1$, $z^2 y' + y = z + y^2$ collapses exactly to the terminating polynomial $y = z$ ($a_1^{(0)} = 1$, $a_2^{(0)} = \dots = a_8^{(0)} = 0$).

---

### Pillar 3 — Bernoulli / Stirling Factorial Divergence, Borel-Pole Lattice Bounds & Eisenstein Series Modular Bridge

1. **Exact Bernoulli & Stirling Coefficients:** Computed via the exact recurrence through $B_{24}$:
   - Odd indices $B_3 = B_5 = \dots = B_{23} = 0$,
   - Selected even values: $B_2 = 1/6$, $B_4 = -1/30$, $B_6 = 1/42$, $B_{12} = -691/2730$, $B_{24} = -236{,}364{,}091/2730$,
   - Stirling coefficients $c_k = \frac{B_{2k}}{2k(2k - 1)}$: $c_1..c_6 = \bigl[\frac{1}{12}, -\frac{1}{360}, \frac{1}{1260}, -\frac{1}{1680}, \frac{1}{1188}, -\frac{691}{360360}\bigr]$ with exact sign alternation $(-1)^{k-1} c_k > 0$ for all $k = 1..12$.
2. **Factorial Divergence & Exact Two-Sided Borel-Pole Lattice Enclosure:** Because the Borel transform of Stirling's series has simple poles on the imaginary lattice $\zeta_m = \pm 2\pi i m$ ($m \in \mathbb{Z}_{\ge 1}$), the consecutive ratios satisfy $|c_{k+1}/c_k| = \frac{2k(2k - 1)}{4\pi^2} \frac{\zeta(2k + 2)}{\zeta(2k)}$. Using $1 < \zeta(2k + 2) < \zeta(2k) < 1 + 2^{2 - 2k}$ and the pure-$\mathbb{Q}$ Machin enclosure $\pi_{\mathrm{lo}} < \pi < \pi_{\mathrm{hi}}$, the oracle proves strictly for **all 11 indices $k = 1..11$**:
   $$\frac{2k(2k - 1)}{4\pi_{\mathrm{hi}}^2\,(1 + 2^{2 - 2k})} < \left|\frac{c_{k+1}}{c_k}\right| < \frac{2k(2k - 1)}{4\pi_{\mathrm{lo}}^2}.$$
   The exact ratio crosses $1$ at $k = 4 \to 5$ with $|c_5/c_4| = 140/99 > 1$ (certified by the exact pole-lattice lower bound $1.396673 > 1$) and grows monotonically to $|c_{12}/c_{11}| = 236{,}364{,}091 / 20{,}197{,}580$.
3. **Exact Euler–Maclaurin / Faulhaber Sums:** $\sum_{j=1}^{10} j^p = \frac{1}{p + 1}\sum_{r=0}^p \binom{p + 1}{r} B_r^+ 10^{p + 1 - r}$ ($B_1^+ = +1/2$) is verified identically for all $p \in \{1, 2, 3, 4, 5\}$.
4. **Direct Eisenstein Series Modular Bridge:** The exact Bernoulli prefactors $-4k / B_{2k}$ for $k = 1, 2, 3, 4$ reproduce $[-24, 240, -504, 480]$ and certify the weight-8 modular ring identity $E_4(q)^2 \equiv E_8(q) \pmod{q^{13}}$.

---

### Pillar 4 — Zagier–Kontsevich Strange Function $F(q)$, Fishburn `OEIS A022493`, Zagier Strange Identity & Trefoil Colored Jones Bridge

1. **Exact Cyclotomic Termination:** Kontsevich's strange function $F(q) = \sum_{n \ge 0} (q; q)_n = \sum_{n \ge 0} \prod_{k=1}^n (1 - q^k)$ diverges on every open set in $\mathbb{C}$ yet terminates to exact algebraic integers at every root of unity:
   - $F(1) = 1$, $F(-1) = 3$,
   - $F(\omega) = 5 - \omega \in \mathbb{Z}[\omega]$ ($\omega^2 + \omega + 1 = 0$),
   - $F(i) = 8 - 3i \in \mathbb{Z}[i]$,
   - $F(\zeta_6) = 4 - 13\omega \in \mathbb{Z}[\omega]$ ($\zeta_6 = 1 + \omega$, $\zeta_6^2 - \zeta_6 + 1 = 0$).
2. **Fishburn Numbers (`OEIS A022493`) vs. Zagier Radial Expansion (Exact Distinction):**
   - Expanding $F(1 - x) \pmod{x^{11}}$ in exact $\mathbb{Q}[[x]]$ yields the exact Fishburn numbers `OEIS A022493`:
     $$[1,\ 1,\ 2,\ 5,\ 15,\ 53,\ 217,\ 1014,\ 5335,\ 31240,\ 201608].$$
   - Expanding along the radial limit $q = e^{-t}$ gives
     $$F(e^{-t}) = 1 + t + \frac{3}{2}t^2 + \frac{19}{6}t^3 + \frac{69}{8}t^4 + \frac{3451}{120}t^5 + \frac{27221}{240}t^6 + O(t^7),$$
     and multiplying by $q^{1/24} = e^{-t/24}$ certifies **Zagier's exact Strange Identity** identically across all **10 orders $n = 0..9$**:
     $$n!\,24^n\,[t^n]\!\left(e^{-t/24} F(e^{-t})\right) = \frac{(-1)^{n+1}}{2} L(-2n - 1, \chi_{12}),$$
     where $L(-2n - 1, \chi_{12}) = -\frac{12^{2n+1}}{2n+2}\sum_{a \in \{1,5,7,11\}} \chi_{12}(a) B_{2n+2}(a/12)$ with $\chi_{12}(1,5,7,11) = (+1,-1,-1,+1)$, producing the exact integer sequence:
     `[1, 23, 1681, 257543, 67637281, 27138236663, 15442193173681, 11828536957233383, 11735529528739490881, 14639678925928297567703]`.
3. **Habiro–Zagier Trefoil Colored Jones & $SU(2)_k$ Bridge:** Evaluating $J_N(3_1; q) = q^{N - 1}\sum_{k=0}^{N - 1} q^{kN}\prod_{j=1}^k (1 - q^{N - j})$ in exact Laurent/polynomial arithmetic certifies:
   - $J_2(3_1; q) = q + q^3 - q^4 = V_{3_1}(q)$ (exact trefoil Jones polynomial),
   - $J_3(3_1; q) = q^2 + q^5 - q^7 + q^8 - q^9 - q^{10} + q^{11}$,
   - $J_4(3_1; q) = q^3 + q^7 - q^{10} + q^{11} - q^{13} - q^{14} + q^{15} - q^{17} + q^{19} + q^{20} - q^{21}$,
   - Exact Kashaev–Zagier collapse $J_N(3_1; \zeta_N) = \zeta_N^{N - 1} F(\zeta_N^{-1})$ for all three colors $N \in \{2, 3, 4\}$: $J_2(-1) = -3$, $J_3(\omega) = -5 - 6\omega = \omega^2(6 + \omega)$, $J_4(i) = 3 - 8i = i^3(8 + 3i)$,
   - Exact $SU(2)_k$ root-of-unity evaluations of $V_{3_1}(q)$: $V_{3_1}(\omega) = 1$ ($k=1$), $V_{3_1}(i) = -1$ ($k=2$), and $V_{3_1}(\zeta_6) = 1 + 2\omega$ ($k=4$) with exact Eisenstein norm squared $|1 + 2\omega|^2 = 3$.

---

## 3. Pillar 5 — Fail-Closed I/O Hardening, Honest Threat Model & Verification Receipts

### Hardening Architecture & Honest Scope Boundaries

- **Filesystem & Concurrency Hardening:** Concrete `pathlib.Path` enforcement, NUL/lone UTF-16 surrogate rejection, deleted-CWD `OSError -> CWD_UNAVAILABLE` wrapping, verified root-owned macOS Darwin `/var`/`/tmp`/`/etc` -> `/private/*` system-alias normalization without resolving user symlinks, atomic `dir_fd` `O_DIRECTORY | O_NOFOLLOW` traversal for both `PWD` and every path ancestor (`ELOOP` & `ENOTDIR`), leaf `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `fstat S_ISREG` + `65,536`-byte streaming reads (`1 <= max_bytes <= 64 MiB`). The atomic writer validates `type(payload) is bytes` before opening any descriptor, checks target `lstat` (`SYMLINK_FORBIDDEN`, `NOT_A_REGULAR_FILE`, `st_nlink <= 1`), generates collision-free temp names under `threading.Lock()` + monotonic sequence + `secrets.token_hex(8)` with `EEXIST` retry and mode `0o600`, executes `os.fsync(fd)`, checks pre-replace `os.fstat(fd).st_nlink == 1`, atomically swaps via `os.replace(..., src_dir_fd=dfd, dst_dir_fd=dfd)`, and calls `os.fsync(dfd)`.
- **Honest Same-UID POSIX Boundary:** `0o600` temp permissions, `O_EXCL | O_NOFOLLOW`, pre-replace `fstat(fd).st_nlink == 1`, and `dir_fd` `os.replace` close unprivileged and cross-user tampering as well as accidental hardlink aliasing; however, a co-privileged same-UID local attacker racing the kernel window between `os.fstat(fd)` and `os.replace` remains a fundamental POSIX boundary unless prevented by OS user/directory/mount isolation.
- **Strict JSON, Bit-Length, Digest & Verification Scope:** Strict RFC 8259 ASCII-only integer parsing (`_parse_bounded_int` rejects Unicode digits, leading zeros, `-0`, and >1,001 digits), encoded UTF-8 byte-cap enforcement inside `parse_strict_json_text` (`1 <= max_bytes <= 64 MiB`, default `MAX_JSON_BYTES = 1 MiB` -> `JSON_TOO_LARGE`), `MAX_RATIONAL_BITS = 3,322` aligned with `MAX_INT_BITS = 3,322` inside `format_fraction` and `format_decimal_trunc` (`RATIONAL_BIT_LIMIT`, staying strictly below Python's 4,300-digit `int_max_str_digits` guard), iterative `MAX_JSON_DEPTH = 64` + `MAX_INT_BITS = 3,322` tree validation inside `canonical_json_bytes` and at entry of `secondary_audit_payload` (rejecting runtime floats and scalar/container subclasses on direct API calls), strict 64-char lowercase ASCII hex validation before `hmac.compare_digest`, `-0.00` normalization in `format_decimal_trunc`, and full-schema iterative bijective leaf/keyset validation across all `14` nested dictionaries and `158` leaves in `secondary_audit_payload`. Note honestly that `--check` performs deterministic pure-$\mathbb{Q}$ replay against the bundled oracle plus schema-safe secondary checks — it is a self-contained deterministic verifier, not a zero-shared-code independent audit; the frozen `_EXPECTED_S27_PAYLOAD` constant in the audit module is a tamper pin on the bundled oracle's own output, not independent verification.
- **Static Hygiene:** All `3/3` `.py` files contain `0` bare `assert`s, `0` AST `float` literals, `0` `float()` calls, `0` `.isdigit()` calls, `0` `os.path.islink()` calls, and no runtime float arithmetic (`test_resurgence_quantum_modularity_r5.py` uses the exact `Fraction(3, 2)` and the JSON float strings `"1.5"`/`"NaN"` solely as fail-closed negative controls, and uses scratch `os.mkfifo` inside `TemporaryDirectory` for non-regular-file write checks).

### Verification Receipts

| Gate | Command / Surface | Verified Result |
| :--- | :--- | :--- |
| **Isolated Parity** | Standard 3-mode isolated parity (`-I -B`, `-I -O -B`, `-I -B -W error`), plus `-I -O -B -W error` and `PYTHONHASHSEED=42 -B` (without `-I`) | Zero-arg & `--standalone --json` stdout SHA-256 `0bb2965f1ed3e561a82358d97db0a16f7e50e199b1d634a32caf50141c47ff7f` (×5, byte-identical to the committed certificate); `--check` stdout SHA-256 `d2ddb87dfae0a6eb7e0975e499cf53e05ad51369e311699da71715085fbd3d08` (×5); `test_resurgence_quantum_modularity_r5.py` `4/4 OK` (×5). |
| **Certificate Digests** | `resurgence_quantum_modularity_certificate.json` (committed git mode `100644`, 1 line, LF-only) | `payload_sha256`: `b44ac2d73a45d582e7182dce525aa6e425cf7e351b6888fb8a3c8051d46bda37`; `certificate_sha256`: `619c578e2f8e0ee2e9a9def6ad4c4d4acc8be85bf91a8b7cad92e1d2ed2dc2e7`. |

Receipts that depend on the external `aletheia` tool (mutation testing, AST `BoolOp` swaps, adversarial fuzzing, the exhaustive tamper sweep, live CLI probe counts, and `audit-check`) are not reproducible from this repository and are omitted here. The reproducible evidence is the in-repo test suite `test_resurgence_quantum_modularity_r5.py` (tests 01–04, including the live concurrency/race test) together with its tamper matrix (rehash-forgery, extra-key, type-confusion, and CLI negative controls in test 03).

---

## 4. Frozen File Manifest (Non-Report Files)

| File | Lines | Bytes | Mode | SHA-256 |
| :--- | ---: | ---: | :--- | :--- |
| `resurgence_quantum_modularity_oracle.py` | `850` | `38587` | `100644` | `8af0b73f7d3afa0e072d07b697b9d9991aebb346634527e47df0bfa621b47fb5` |
| `resurgence_quantum_modularity_audit.py` | `726` | `30085` | `100644` | `f7c632dd36890228c99a9582527e0facf5acdf2d6916d852bfc957069ef13054` |
| `test_resurgence_quantum_modularity_r5.py` | `748` | `49105` | `100644` | `e198a99231533c95e97e21d4373a5073d620ccede611f1a5f7704ce848b754c2` |
| `resurgence_quantum_modularity_certificate.json` | `1` | `3593` | `100644` | `0bb2965f1ed3e561a82358d97db0a16f7e50e199b1d634a32caf50141c47ff7f` |
| `RESURGENCE_QUANTUM_MODULARITY_REPORT.md` | — | — | `100644` | *(this report — verified externally)* |

All five files are committed as git mode `100644` (non-executable blobs); the certificate's `--write` path creates the file with runtime mode `0o600` (atomic `0o600` temp file + `os.replace`), which git still records as `100644`.
