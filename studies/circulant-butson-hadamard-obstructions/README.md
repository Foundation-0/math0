# Circulant Butson–Hadamard obstructions and cyclotomic constructions

**Novelty label: N0 (known results).** The $n = 16$ non-existence, Ryser's $4k^2$ condition, the $n \equiv 3 \pmod 4$ exclusion for $q = 4$, and the odd-prime quadratic-phase construction are all known. The new part is the self-contained pure-`Init` Lean proof of them. The order-36 exclusion additionally rests on Turyn's external step $6 \mid C(\zeta_{36})$ (see below), which is not formalised here.

Restricting a circulant orthogonal matrix to real signs $\{\pm 1\}$ shuts down almost every order—forcing $n = 1$ or $n = 4k^2$, killing $n = 16$ outright, and collapsing $n = 36$ against a cyclotomic coefficient ceiling (this order-36 exclusion rests on Turyn's external step $6 \mid C(\zeta_{36})$, cited and not formalised)—whereas widening the alphabet to fourth roots of unity or $p$th roots of unity immediately unlocks finite orders $2, 8, 16$ and an infinite odd-prime family with completely flat Fourier spectra.

A circulant matrix with first row $c$ has entries $C_{ak} = c_{k-a}$, indices modulo $n$. A Butson Hadamard matrix $BH(n, q)$ takes entries in the $q$th roots of unity and satisfies $CC^* = nI_n$; writing the periodic autocorrelation as $R(d) = \sum_{j=0}^{n-1} c_j \overline{c_{j+d}}$ and substituting $j = k - a$ gives $(CC^*)_{ab} = R(a - b)$, so a single zero-autocorrelation word fixes the entire matrix.

| Alphabet | Necessary condition proved here | Constructions proved here |
| --- | --- | --- |
| Real signs ($q = 2$) | $n = 1$ or $n = 4k^2$ ($k \ge 1$), and $n \ne 16$ | $n \in \{1, 4\}$ |
| Fourth roots ($q = 4$, $\mathbb{Z}[i]$) | $n = a^2 + b^2$, hence $n \not\equiv 3 \pmod 4$ | $n \in \{1, 2, 4, 8, 16\}$ |
| $p$th roots ($q = p$, odd prime $p$) | Real $q = 2$ is impossible at every odd prime $p$ | $BH(p, p)$ with constant DFT power $p$ |

The finite separations at orders $2, 8, 16$ and the infinite odd-prime separation are unconditional theorems in [the Lean module](lean/CirculantButsonHadamard.lean) (264 named theorems, pure `Init`, empty axiom sets). Only the order-36 exclusion in the census cites an external prime-ideal divisibility result; Ryser's general circulant Hadamard conjecture remains open and outside the scope of these proofs.

## Real signs and Ryser's order barrier

Summing periodic autocorrelations over shifts first gives $\sum_{d=0}^{n-1} R(d) = \left(\sum_{j=0}^{n-1} c_j\right)^2$ for any integer word. When $c \in \{\pm 1\}^n$ is orthogonal, all off-diagonal terms vanish and $R(0) = n$, forcing the row sum $S = \sum_j c_j$ to satisfy $S^2 = n$, so $n$ must be a square. Writing $P$ and $N$ for the $+1$ and $-1$ counts yields $P + N = n$, $P - N = S$, $2P = n + S$, and $4PN = n(n - 1)$.

Each adjacent pair satisfies $(1 - c_j)(1 - c_{j+1}) \in \{0, 4\}$, whose sum over $j$ is $n - 2S + R(1) \equiv 0 \pmod 4$. Whenever $n > 1$, orthogonality kills $R(1)$, so $4 \mid S(S - 2)$; an odd $S$ makes $S(S - 2)$ odd, therefore $S$ must be even and $n = 4(|S|/2)^2$. This is the classical row-sum barrier of [H. J. Ryser, *Combinatorial Mathematics* (1963)](https://doi.org/10.5948/UPO9781614440147), whose first two surviving orders are realised by $[1]$ and $[-1, 1, 1, 1]$. The upstream statement in [google-deepmind/formal-conjectures #10380](https://github.com/google-deepmind/formal-conjectures/pull/10380/files) states a broader circulant Butson existence conjecture whose $q = 2$ specialisation recovers Ryser's order prediction.

### Symbolic exclusion of order 16

Rather than enumerating binary words inside the kernel, `no_circulant_hadamard_16` splits antipodal entries into $b_r = (c_r + c_{r+8})/2$ and $d_r = (c_r - c_{r+8})/2$ for $0 \le r < 8$. At every index, one of $b_r, d_r$ is $\pm 1$ and the other is $0$. Adding and subtracting $R(k)$ and $R(k + 8)$ yields four times the cyclic autocorrelation of $b$ and four times the negacyclic autocorrelation of $d$ (where wraparound flips the sign). Both vectors have energy $4$ and vanish at shifts $1$ through $7$.

Folding once more to $a_r = b_r + b_{r+4}$ gives $\sum_{r=0}^3 a_r^2 = 4$ from $R_b(4) = 0$. Every column $(b_r, b_{r+4})$ contributes one of four energy pairs $(0,0), (1,1), (0,2), (4,2)$ to $(\sum a_r^2, \sum b_r^2)$, leaving exactly two structural regimes:

* **All four columns have $a_r^2 = 1$:** each column of $b$ holds one sign and one zero. Writing $e_r = b_r^2 \in \{0, 1\}$, the first three adjacent column couplings contribute $1 + e_r - e_{r+1} \pmod 2$ to $R_b(1)$, while the wraparound coupling swaps halves and contributes $e_3 + e_0 \pmod 2$. Their sum is $3 \equiv 1 \pmod 2$, contradicting $R_b(1) = 0$.
* **One column has $a_r^2 = 4$ and three have $a_r = 0$:** two signs of $b$ occupy that column and two cancelling signs occupy one other column, forcing the complementary support of $d$ onto $\{p, q, p+4, q+4\}$ for some $0 \le p < q < 4$. Writing its four signs in index order as $u_0, u_1, u_2, u_3$: if $q - p = 2$, the four terms in the negacyclic shift-$2$ correlation have product $-1$ and therefore cannot sum to zero; if $q - p \in \{1, 3\}$, vanishing at shifts $1$ and $3$ forces $\prod u_i = -1$ and $\prod u_i = +1$ simultaneously.

Independently, both Python and C11 scan all $2^{16} = 65{,}536$ sign words and confirm zero solutions. Across the $\binom{16}{6} = 8{,}008$ words with $S = +4$, the peak off-diagonal autocorrelation $\max_{1 \le d < 16} |R(d)|$ never falls below $4$:

| Peak $\max_{d \ne 0} |R(d)|$ | 4 | 8 | 12 | 16 |
| --- | ---: | ---: | ---: | ---: |
| Words ($S = +4$) | 3,200 | 4,608 | 144 | 56 |

### Cyclotomic ceilings and the external step at order 36

Writing $C(x) = \sum_{j=0}^{n-1} c_j x^j$, the cyclotomic factorisations proved here as exact integer polynomial identities are

$$
(x^8 - 1)(x^8 + 1) = x^{16} - 1, \qquad (x^{12} - x^6 + 1)(x^{24} + x^{18} - x^6 - 1) = x^{36} - 1.
$$

Modulo $\Phi_{16}(x) = x^8 + 1$, the reduced coefficients are $c_r - c_{r+8}$, each bounded in magnitude by $2$. Modulo $\Phi_{36}(x) = x^{12} - x^6 + 1$, setting $y = x^6$ and reducing each six-entry column by $y^2 = y - 1$ gives exact degree-$<12$ coefficients for $0 \le r < 6$:

$$
A_r = c_r - c_{r+12} - c_{r+18} + c_{r+30}, \qquad B_r = c_{r+6} + c_{r+12} - c_{r+24} - c_{r+30},
$$

each bounded in magnitude by $4$. Lean proves the factorisations, the exact column-reduction remainders and quotients, and the ceilings $2 < 4$ and $4 < 6$ for arbitrary sign words; it also proves that every reduced signed monomial $\pm 4 x^a \bmod \Phi_{16}$ and $\pm 6 x^a \bmod \Phi_{36}$ has at least one coefficient of magnitude $4$ or $6$ respectively, so no sign word can match them. Both ceilings are sharp ($2$ and $4$ are attained).

For a perfect sign word, $C(\zeta_n)\overline{C(\zeta_n)} = n$. At $n = 36$, the congruences $2^3 \equiv -1 \pmod 9$ and $3 \equiv -1 \pmod 4$ (checked in Lean) make $6$ self-conjugate modulo $36$. The step deducing $6 \mid C(\zeta_{36})$ in $\mathbb{Z}[\zeta_{36}]$—and hence $C(\zeta_{36}) = \pm 6 \zeta_{36}^a$ via Kronecker's theorem, colliding with the proved ceiling $4 < 6$—is prior art due to [R. J. Turyn, *Character sums and difference sets* (1965), p. 326](https://msp.org/pjm/1965/15-1/pjm-v15-n1-p32-s.pdf#page=8) (remark following Lemma 3; Theorem 1 on p. 325 treats multipliers). That cyclotomic-ideal step is cited externally rather than formalised inside `Init`; by contrast, `no_circulant_hadamard_16` is completely self-contained and needs no algebraic number theory.

## Gaussian and odd-prime cyclotomic families

[A. T. Butson (1962)](https://doi.org/10.1090/S0002-9939-1962-0142557-0) introduced generalized Hadamard matrices $BH(n, q)$ over $q$th roots of unity. Over the Gaussian units $\{1, i, -1, -i\}$ ($q = 4$), summing the real parts of the Hermitian autocorrelations yields $(\sum_j \Re c_j)^2 + (\sum_j \Im c_j)^2 = n$. Because integer squares modulo $4$ lie in $\{0, 1\}$, no circulant $BH(n, 4)$ can exist whenever $n \equiv 3 \pmod 4$. For orders $1 \le n \le 8$, exhaustive enumeration (counting every distinct first row across all phases and shifts) gives:

| Order $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Circulant $BH(n, 4)$ words | 4 | 8 | 0 | 32 | 0 | 0 | 0 | 128 |

Lean verifies constructive $BH(n, 4)$ witnesses for $n \in \{1, 2, 4, 8, 16\}$ (including two distinct $n = 4$ words and the $n = 16$ Frank sequence $c_{4a+b} = i^{ab}$ of [Frank, Zadoff and Heimiller (1962)](https://doi.org/10.1109/TIT.1962.1057786)), proving unconditional separations against real $q = 2$ at orders $2, 8$, and $16$—in particular, a circulant $BH(16, 4)$ exists at the exact $4k^2$ order where real $BH(16, 2)$ fails. Both Python and C11 additionally verify all sixteen DFT power bins of the Frank word in $\mathbb{Z}[x]/(x^8 + 1)$, confirming $|\widehat c_k|^2 = 16$ uniformly.

### Odd-prime quadratic-phase chirps and flat spectra

For any odd prime $p$, take the quadratic-phase word $c_j = \zeta_p^{j^2}$ (a chirp in the [Zadoff–Chu family](https://doi.org/10.1109/TIT.1972.1054840) up to linear phase) and work directly inside `CycPoly p`, storing $p$ integer coefficients modulo $x^p - 1$ with cyclic-convolution multiplication and exponent-negating conjugation. The equivalence `ModPhiEq` identifies coefficient vectors differing by a constant—precisely the ideal generated by $\Phi_p(x) = 1 + x + \dots + x^{p-1}$—with pointwise group-ring equalities avoiding function extensionality.

Because $p$ is an odd prime, every nonzero residue has an explicit multiplicative inverse (proved constructively by descent on $p \bmod a$), so for every $1 \le d < p$ the affine phase difference $j^2 - (j + d)^2 \equiv -2dj - d^2 \pmod p$ permutes $\mathbb{Z}/p\mathbb{Z}$. Hence the off-diagonal autocorrelation equals $\Phi_p(x)$ identically before reduction and vanishes modulo $\Phi_p$, while the diagonal is $p$. Setting $h = (p + 1)/2$ and $G_p = \sum_{j=0}^{p-1} \zeta_p^{j^2}$, completing the square rotates every Fourier bin to a phase-shifted Gauss sum:

$$
\widehat c_k = \zeta_p^{-(hk)^2} G_p, \qquad |G_p|^2 \equiv |\widehat c_k|^2 \equiv p, \qquad \sum_{k=0}^{p-1} |\widehat c_k|^2 \equiv p^2 \pmod{\Phi_p}.
$$

Together with the real parity barrier, this establishes `bifurcation_all_odd_primes`: for every odd prime $p$, no real circulant Hadamard matrix exists, while $c_j = \zeta_p^{j^2}$ yields a flat-spectrum circulant $BH(p, p)$. By contrast, the same naive quadratic convention fails on every even order $n = 2m$: at half-shift $d = m$, $(j + m)^2 - j^2 \equiv m^2 \pmod{2m}$ loses its dependence on $j$, forcing $|R(m)|^2 = n^2$.

Finally, `linf_coherence_lower_bound` proves that any $n$ integer weights $w_j \le B$ summing to $M$ satisfy $nB \ge M$. For positive total power, this bounds the peak-to-average power ratio below by $1$ and the squared maximum normalised entry below by $1/n$; every normalised $BH(n, q)$ row and every odd-prime quadratic-phase DFT attains equality, giving $\mathrm{PAR} = 1$ and entry coherence $1/\sqrt{p}$.

## Verification and certificate layout

Run `./check.sh` from this directory with Bash, Python 3, an ISO C11 compiler with address and undefined-behaviour sanitisers, `sha256sum`, `flock`, and Lean 4.36.0 (`leanchecker --fresh`). The script isolates all build artifacts in a temporary directory, checks three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), compiles and compares `-O3` and ASan/UBSan C11 builds byte-for-byte against Python and [certificate.json](certificate.json), runs a C11 throughput benchmark, kills 168 mutations (69 rehashed forged certificates across both readers, 98 algebraic perturbations, and 1 checksum corruption), audits every named Lean theorem against `#print axioms` (`[]`), and replays the kernel via `leanchecker --fresh` under a 250 MiB RSS guard. Integer arithmetic and the polynomial identity checker in Lean are adapted locally from the sibling Kuo condensation study.

Each line of [certificate.json](certificate.json) between the braces holds one section; binary sign masks set bit $j$ when $c_j = -1$.

| Section | Contents |
| --- | --- |
| `ryser_census_1_to_36` | $[n, \text{exists}, \text{count}, \text{reason}]$ for $1 \le n \le 36$; reason codes `0` witness, `1` $n \ne 4k^2$ barrier, `2` symbolic/exhaustive $n = 16$ exclusion, `3` Turyn $n = 36$ exclusion (conditional on Turyn's external step $6 \mid C(\zeta_{36})$, not formalised). |
| `n16_exhaustion` | Full $2^{16}$ scan totals, $S = +4$ slice ($8{,}008$ words), minimum peak ($4$), and $[\text{peak}, \text{count}]$ histogram. |
| `turyn_cyclotomic_bounds` | $\Phi_{16}$ and $\Phi_{36}$ ceilings, monomial targets, sharpness witness masks, and self-conjugacy residues $[8, 3]$. |
| `bh4_census_and_witnesses` | Exact $BH(n, 4)$ word counts for $1 \le n \le 8$, Frank $n = 16$ DFT power bins, and $[n, \text{exponents}, |S|^2]$ witnesses. |
| `odd_prime_bh_table` | All 24 odd primes $p \in [3, 97]$: order, diagonal, max reduced off-diagonal magnitude, flatness flag, Parseval sum, and exact rational PAR and coherence squared. |
| `even_naive_chirp_obstructions` | Even orders $n \in \{4, 6, 8, 10, 12\}$: half-shift $m$, constant phase residue, and non-zero $|R(m)|^2 = n^2$. |

Python packs histogram counts in base $2^{16}$ for carry-free exact convolution ($97^2 < 2^{16}$) and folds $BH(n, 4)$ phase orbits by a factor of four; C11 convolves histograms directly, scans every $BH(n, 4)$ word unreduced, and computes SHA-256 independently. Run `python3 -I -B python/verify_circulant_bh.py --write` to regenerate both certificate files; both Python and C11 accept `--emit`, and C11 `--bench` prints throughput to standard error so verified summary output remains identical.
