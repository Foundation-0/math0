# Mirror-Prime Steelman, Multi-Radix Obstructions, Prime Records and Big-Witt/$q$-Series Unifier

Four self-contained mathematical pillars, each backed by exact pure-stdlib Python verifiers (`int` / `Fraction`, zero bare `assert` statements, zero third-party dependencies, zero external data-file or network requirements). All four verifiers pass with `rc = 0`, empty stderr and byte-identical stdout across the three isolated interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) under `WEIGHTS=0`, and leave the working tree completely clean (no CSV, bytecode or scratch outputs written).

## Pillar 1 — Mirror-Prime Structural Theorems (`270,832 PASS / 32 TRAPS`)

- **Document:** [MIRROR_PRIME_STEELMAN_THEOREMS.md](MIRROR_PRIME_STEELMAN_THEOREMS.md)
- **Verifier:** [verify_mirror_prime_steelman.py](verify_mirror_prime_steelman.py)
- **Verified results:**
  - **Unique binary `w = 4` obstruction:** among binary weights `w >= 3`, only weight four fails to fill the target Frobenius face (maximum `3` vertices); at conductor `120`, the `B ≡ 2 mod 30` classes (`B ≡ 2, 32, 62, 92 mod 120`) are precisely the four classes with unique hole `w = 4`, while `B ≡ 8 mod 30` has no blocked weights. Arbitrary modulus/radix unit-part saturation and parity-tail theorems are proved alongside the score table.
  - **Chebyshev `A_F` transfer law and exact joint binary survival limit:** reflected path-graph trace `S_-(k) = 1/2 tr(J A^k)` and exact joint transfer matrices `A_{T,u}` give the exact limiting survival density `a_k / D^k -> (1/D) prod_{i=0}^r (1 - d D_i / F_i)`, yielding the exact joint binary survival limit **`3/680`** through Fermat levels `3, 5, 17`, plus a sharp existence theorem for every finite initial level set.
  - **Exact odd-order Fermat-bowl win criterion `D >= 3T`:** for odd multiplicative order `o = ord_p(2)`, `L^+ > L^-` if and only if `D >= 3T` (unsigned vs signed three-term relation counts in `H = ⟨2⟩`), with `w(127) = 7` (refuting the buggy `w(127) = 5` fallback and NAF confusion) and `983` strict Fermat wins in the full prime census through `200,000`, of which only `66` have `w >= 4`. Greedy `s_2(p_j) = j+1` staircase exponents `(1, 2, 4, 7, 16, 53, 66, 207, 1752)` are certified through **`207` and `1752`** via elliptic-curve primality proofs verified in pure integer arithmetic.
  - **Universal reciprocal-resultant mirror-GCD theorem:** exact `G = gcd(P(B), P*(B))` criterion via order-`p` residue counts, weight-`4` antipodal pairing law, sharp four-term gcd-zero graph criterion, and Sylvester/companion resultant factorization `G | (-1)^a P(1) P(-1) D^2` (with `(G, B^2 - 1) = 1` part dividing `D` itself).
  - **`P_23` unique record extremum over `1..500`:** `P_23` (`d = 23`) uniquely maximizes the first-divisor minimum `p_min` (`p_min = 59`) on `1..500` (successive records `(1,5), (3,7), (7,13), (11,17), (23,59)`; global first `d` attaining `61` is `743`); total reality forces minimum octic multiquadratic conductor `120` (`Q(sqrt(2), sqrt(3), sqrt(5))`), and the exponential-argument non-Bateman–Horn caveat (`P_2(c) = (2^{c+1} + 1)^2`) is proved exactly.
- **Common stdout:** 682 bytes, SHA-256 `ccdfdaf2bbdee87924b94d4f041a5acc5b0378072445e4753c19af6b62b19ea5`.

## Pillar 2 — All-Bases Multi-Radix `Z[i]/(q)` Obstruction Law (`5/5 PASS / 5/5 TRAPS`)

- **Document:** [ALL_BASES_MULTIRADIX_OBSTRUCTION_LAW.md](ALL_BASES_MULTIRADIX_OBSTRUCTION_LAW.md)
- **Verifier:** [verify_all_bases_multiradix_law.py](verify_all_bases_multiradix_law.py)
- **Verified results:**
  - **Complete even-radix classification (`B = 2..250`):** all `p ≡ 1 mod 4` (`73/73` pairs) lock every `w >= 3` to `<= 2/4`; for all `220` `(B, p, q)` triples with `p ≡ 3 mod 4` and `q | B^2 + 1`, the exact `p`-independent 3-channel `Z[i]/(q)` criterion (`Ch1/Ch2/Ch3`) matches brute force with **`0` mismatches** for both `w = 3` and `w = 4`, and boundary lemmas (even floors `a ≡ 0 mod 2`, guard-violating `b_1 = 1` on `B ≡ 2 mod 4`) have `0` escapes.
  - **Exact `B ≡ 2 mod 30` vs `B ≡ 8 mod 30` split:** at `M = 120` (`p = 3, q = 5`, `q | N(3+i) = 10` kills Ch2/Ch3), `B ≡ 2 mod 30` closes Ch1 (`(1+i | 5) = (3 | 5) = -1 = (2 | 5)`) giving unique `w = 4` obstruction, whereas `B ≡ 8 mod 30` opens Ch1 (`(1+i | 5) = (4 | 5) = +1 != (2 | 5)`) giving zero blocked weights. Beyond `q = 5`, `q ≡ 5 mod 8` escapes `w = 4` via Ch2/Ch3 while `q ≡ 1 mod 8` **can invert and obstruct `w = 4`** (and simultaneously `w = 3` and `w = 4`, e.g. `B = 78, 120, 128`).
  - **New `p = 3`, `w = 5` exception and complete odd-base classification:** monochromatic triples (`e - o = ±3`) are killed uniquely by `p = 3` (`B = 62, q = 769`: `{3: 2, 4: 4, 5: 3, ...}` for `p = 3` vs `5 -> 4` for `p = 7`); for odd `B`, all even `w` are dead and **`B ≡ 3 mod 4` is a universal `(p | .)` lock** (`4p | B + 1` forces `<= 2/4` across all odd `w`), while `B ≡ 1 mod 4` has diverse spectra (`B = 21, 5, 17`, with `B = 17` obstructing both `w = 3` and `w = 5` and opening at `w = 7` on `(p, q)`).
  - **Standalone cross-checks and traps:** `C04` independently verifies the Ch1/Ch2/Ch3 character identities over all `q ≡ 1 mod 4` primes `< 1000`, the exhaustive mod-120 mod-30 split profiles, and `w(127) = 7` by exact subset enumeration; `C05` fires all `5` negative traps (including the `P_2(c) = (2^{c+1} + 1)^2` non-BH caveat).
- **Common stdout:** 3510 bytes, SHA-256 `4b2de99ca77029db596264b90bd825d2edad7d6f716f533cc4e4327579b3458d` (`payload_sha256_12 = 01ea881439d9`).

## Pillar 3 — New Certified Prime Records (`6/6 PASS / 4/4 TRAPS`)

- **Verifier:** [verify_new_40digit_quartets_and_proth.py](verify_new_40digit_quartets_and_proth.py)
- **Verified results:**
  - **Three new Pratt–Pocklington-certified Layer-2 `V_4`-`w_4` prime quartets** (all 12 primes proven by recursive `(n-1)` Pratt–Pocklington primality proofs with deterministic Miller–Rabin for small factors, zero PRP and zero `assert` reliance):
    - `a = 85`, gaps `[11, 34, 40]`: **26-digit** primes (`F_2 = 2/4`);
    - `a = 105`, gaps `[21, 54, 30]`: **32-digit** primes (`F_2 = 2/4`);
    - `a = 131`, gaps `[26, 52, 53]`: **40-digit** primes (`F_2 = 3/4`) — **5× the prior 8-digit ceiling** above the paper's `a <= 64` census.
  - **New 2,482-digit Proth prime `P_23(4110)`:** `(2^4110 + 1) * 2^4133 + 1` (**2,482 decimal digits, 8,244 bits**, Proth witness `a = 3`), the 35th `P_23(c)` prime extending the census past `c <= 3,500` to `c <= 5,000`, with composite mirror divisor `101 | R_23(4110)`.
  - **Exact mod-3 wave parity break and sieve receipt integrity:** pure `Fraction` proof that `d_3(20) = 116/138567` and `|d_3(81)/d_3(80)| = 158.51x`, plus integrity verification of the embedded GPU sieve receipt (`z = 35.14` sigma against `2/3`, max Weil reversal `+691`, shifted census and `PGL_2` group-order facts; receipt SHA-256 prefix `d9efb4da6f2e`) and all `4` live negative traps (safe under `-O`).
- **Common stdout:** 1365 bytes, SHA-256 `f0ddf4142be0e203e209db681d2ba5fed53fd2bac17484ee6e58a27dbc239f9d` (`PAYLOAD_SHA = 0be9d9e7046a`).

## Pillar 4 — Big-Witt / Quasimodular / Cyclotomic Stieltjes-CF Unifier (`59/59 PASS / 8/8 TRAPS`)

- **Document:** [BIG_WITT_QUASIMODULAR_STIELTJES_UNIFIER.md](BIG_WITT_QUASIMODULAR_STIELTJES_UNIFIER.md)
- **Verifier:** [verify_big_witt_quasimodular_stieltjes.py](verify_big_witt_quasimodular_stieltjes.py)
- **Verified results:**
  - **Universal Big-Witt norm product:** `H_p[f](q) = f(q)^p prod_{j>=1} Nm_{p^j}(f)(q^{p^j})^{p-1}` for every prime `p` and `f ∈ 1 + q Z[[q]]`, with coprime-level Hecke–Witt telescoping towers and the new `p = 2` sign-twisted `ψ(±q^{2^j})` tower for `A161800`.
  - **Jacobi-`θ_1` log-Eisenstein master Lagrange formula:** `Q_k^{(r)}(x) ∈ Q[E_2, E_4, E_6]` of exact weight bound `2 floor((k-1)/2)` for all `r ∈ Z`, with Fuss–Catalan constant term `1/k * C((r+1)k, k-1)` and exact resolution of the `k = 7` determinant-`1536` obstruction in weight `6`.
  - **Dual-bisection false-theta `{-1, 0, 1}` proof:** `G_k(X) = R_{2k+1,0}(X^2) - X^{2k+1} R_{2k+1,1}(X^2)` and global `{-1,0,1}` coefficients of `R_{2k+1,1}` for all `k <= 3`, with sharp first collision `1 + 7 = 3 + 5 = 8` striking `q^25` in `R_{9,1}` and `q^67` in `R_{9,0}`.
  - **Cyclotomic Stieltjes-CF Hankel cubic jump:** rational collapse modulo `Φ_m(q)` (`deg m`, or `deg m - 1` when `a = 0`), the `ζ_m`-free Fishburn denominator `(1-t)^m - (-t)^m`, universal recurrence `mod Φ_m(B)`, and `Φ_m(B)^3 | det H_{m+1}(B)` while `Φ_m(B) ∤ det H_m(B)` (at `B = 4, m = 4`: `17^3 = 4913 | det H_5`).
  - **Sharp odd-exponent permanent classification:** for `m = 2n + 1` composite odd, `per[i^s + d j^s]` divisibility holds at `s = 1` unconditionally except `m ∈ {9, 25}` (where it holds iff `3 | d` / `5 | d`), and for odd `s >= 3` fails precisely on `{9, 25} ∪ {3p : p >= 7 prime, gcd(s, p-1) >= 3}`.
- **Common stdout:** 1619 bytes, SHA-256 `b243d95d9bc0a3304b60d1245f10e45967f23703b036d7cc436ae192b290464a` (`payload_sha256_12 = 896a713f0b42`).

## Reproduction (all 4 verifiers, 3 isolated modes)

Run from this directory (`mirror_prime_steelman_and_qseries/`). No files are created in any of these invocations:

```sh
export WEIGHTS=0
export PYTHONDONTWRITEBYTECODE=1

for v in   verify_mirror_prime_steelman.py   verify_all_bases_multiradix_law.py   verify_new_40digit_quartets_and_proth.py   verify_big_witt_quasimodular_stieltjes.py
do
  python3 -I -B "$v" > /tmp/run_1.out
  python3 -I -O -B "$v" > /tmp/run_2.out
  python3 -I -B -W error "$v" > /tmp/run_3.out
  cmp /tmp/run_1.out /tmp/run_2.out
  cmp /tmp/run_1.out /tmp/run_3.out
done
rm -f /tmp/run_1.out /tmp/run_2.out /tmp/run_3.out
```

### Verified artifact and stdout digests (SHA-256, Python 3.14.9)

| Script | Result (`3/3` modes identical, `rc = 0`, `0 B` stderr) | Script SHA-256 | Common stdout SHA-256 |
|---|---|---|---|
| `verify_mirror_prime_steelman.py` | `270,832 PASS / 32 TRAPS` | `2b64df003b0acbbcc481e38cd0aff8cf6cc9de0b3f739ba0e10f92af384f55d1` | `ccdfdaf2bbdee87924b94d4f041a5acc5b0378072445e4753c19af6b62b19ea5` |
| `verify_all_bases_multiradix_law.py` | `5/5 PASS / 5/5 TRAPS` | `bf0ad0a179702f2ab4b8aed82f696fce9c204b868964d7964d39dc2cdfaf296f` | `4b2de99ca77029db596264b90bd825d2edad7d6f716f533cc4e4327579b3458d` |
| `verify_new_40digit_quartets_and_proth.py` | `6/6 PASS / 4/4 TRAPS` | `8ffd2939e16386133dd528d753451d19e0ab9e4b32739855ea3a9344248b1c11` | `f0ddf4142be0e203e209db681d2ba5fed53fd2bac17484ee6e58a27dbc239f9d` |
| `verify_big_witt_quasimodular_stieltjes.py` | `59/59 PASS / 8/8 TRAPS` | `0636fa1eb318afd8e3fb4696aea58e50a95a4a9cb75ee2bbe6c9ad76605f03e8` | `b243d95d9bc0a3304b60d1245f10e45967f23703b036d7cc436ae192b290464a` |

## Integrity and Hygiene

- Pure Python standard library only; no GPU, network, or external package use; the asymptotic sieve JSON receipt is embedded verbatim inside `verify_new_40digit_quartets_and_proth.py`.
- AST inspection confirms **zero `assert` statements** in all four verifiers (all negative controls are explicit boolean checks that raise `ArithmeticError`/`ValueError` or return non-zero exit codes, so `-O` cannot disable them).
- Zero secrets, zero host-directory paths, and zero internal tracking identifiers in committed files.
