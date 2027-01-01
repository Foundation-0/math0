# Metallic-Clock Witt-Carry Matrix Law and Generalized Wall-Sun-Sun Equivalence

This standalone study uses exact integer arithmetic and pure-`Init` Lean 4.37.1 proofs to establish a universal mod-`p^2` carry law for the 2x2 metallic companion matrix `M_m = [[m, 1], [1, 0]]`. It proves the mod-`p^2` digit overflow (Witt carry) equals the Fermat quotient plus a harmonic Lucas sum, governing generalized Wall-Sun-Sun primes and Pisano lifts in both split and inert prime sectors.

## Contents

- `MetallicWittWallSunSunCore.lean`: 38 public `import Init` Lean 4.37.1 theorems (2,340 lines; zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `maxHeartbeats`).

- `check_axioms.lean`: `#print axioms` check across all 38 public theorems (4 zero-axiom, 2 `[propext]`, 32 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_metallic_witt_wss.py`: standard-library Python verifier using exact integers and `fractions.Fraction` across 3 suites (323 lines; zero floats, zero bare `assert` statements).

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `8290a22467af74cac7acdb845a66fcede03785faea501338d90f3e58535f37d4` and payload SHA-256 `8ad5ec04bada33fdc6bf55aeb9e6b832ddd5cf569a71575eb421da074d47576e`:

```bash
python3 -I -B verify_metallic_witt_wss.py > out_ib.json
python3 -I -O -B verify_metallic_witt_wss.py > out_iob.json
python3 -I -B -W error verify_metallic_witt_wss.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `MetallicWittWallSunSunCore.lean` with warnings treated as errors, run the fresh kernel checker, verify all axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/MetallicWittWallSunSunCore.olean" MetallicWittWallSunSunCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh MetallicWittWallSunSunCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 check_axioms.lean
rm -f "$TMPD/MetallicWittWallSunSunCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Metallic companion ring and harmonic Lucas Witt-carry law (21 theorems) | Self-contained pure-`Init` proofs of binomial absorption, Euclid's lemma, `p | C(p, j)`, the Wilson-binomial congruence `C(p - 1, j - 1) == (-1)^(j - 1) (mod p)`, integer binomial expansion, Freshman's Dream, Fermat's Little Theorem, and the Euler-Legendre sector dichotomy. For every integer `m`, `M_m = [[m, 1], [1, 0]]` satisfies Cayley-Hamilton, exact Lucas power entries, the zero-denominator decomposition `2 * M_m^n = L_n(m) * I + U_n(m) * (2 * M_m - m * I)`, Cassini's identity `L_n^2 - (m^2 + 4) * U_n^2 = 4 * (-1)^n`, and exact neighbor recurrences. In the quadratic ring `Z[theta]/(theta^2 - m*theta - 1)`, exact odd-index expansion gives `m^(2k+1) - L_(2k+1)(m) = sum_{j=1}^k (-1)^j * C(2k+1, j) * L_(2k+1-2j)(m)`, proving integrality of `S_1 = (L_p(m) - m^p) / p`, `L_p(m) - m = p * (delta_p(m) + S_1)`, and `(k!) * S_1 == sum_{j=1}^k (k! / j) * L_(p-2j)(m) (mod p)` for every odd prime `p = 2k + 1`. |
| Universal matrix Witt-carry law, Wall-Sun-Sun equivalence, and Pisano lift (12 theorems) | For every `m : Int`, every odd prime `p` not dividing `m^2 + 4`, and sector `eps in {+1, -1}` with `p | ((m^2 + 4)^((p-1)/2) - eps)` and `n = p - eps`, proves `p | U_n(m)`, the mod-`p^2` trace lock `p^2 | (L_n(m) - 2*eps)`, the scalar carry law `p^2 | ((m^2 + 4) * U_n(m) - 2 * (L_p(m) - m))`, and the matrix carry law `2 * (m^2 + 4) * M_m^n == 2 * (m^2 + 4) * eps * I + 2 * (L_p(m) - m) * (2 * M_m - m * I) (mod p^2)`. Establishes the 4-way Wall-Sun-Sun equivalence `p^2 | U_n(m) <-> M_m^n == eps * I (mod p^2) <-> p^2 | (L_p(m) - m) <-> p | (delta_p(m) + S_1)` and proves that any mod-`p` matrix period `k | 2*n` lifts to `M_m^k == I (mod p^2)` iff the carry vanishes. In the nonvanishing case `k*p` is a period and no `k*r` with `1 <= r < p` is a period. The exact minimal period is `p*k` only when `k` was minimal modulo p. Refutes the naive `(M_m - I)^p / p` lift via `det(M_m - I) = -m` for all `p` not dividing `m`. Proves soundness of fast binary modular evaluators (`powModNat_sound`, `matPowModNat_sound`, `lucasLModNat_sound`) and certifies Pell (`m = 2`) witnesses `p = 13` (inert, `6 + 7 = 13`) and `p = 31` (split, `12 + 19 = 31`) plus seven explicit witness pairs with `m in {4, 5, 7, 9, 12}` and `p <= 89`. The finite Python census finds ten hits in `m=1..12, p<200`, including `(6,191)`, which is not among the nine Lean witnesses. |
| Split and inert companion: Mersenne inertness vs Fermat-shift moduli (5 theorems) | Proves `(2^r - 1) % 4 = 3` for all `r >= 2`, proves that no prime `p == 3 (mod 4)` ever divides `a^2 + 1` for any integer `a`, and deduces that no Mersenne prime `2^r - 1` (`r >= 2`) splits in the Gaussian integers or divides `2^(2k) + 1`. Conversely, every odd prime `p` dividing `2^(2k) + 1` has exact power-of-2 shift root `a = 2^k` and satisfies `p % 4 = 1`, with certified witnesses `p in {5, 13, 17, 29, 41, 113, 241}` including `64^2 + 1 = 17 * 241`. |

## Prior work and attribution

Fibonacci period lifting and the Wall-Sun-Sun condition for `m=1` are classical, not new here. See D. D. Wall, [Fibonacci Series Modulo m](https://doi.org/10.1080/00029890.1960.11989541), *American Mathematical Monthly* 67 (1960), 525–532; Z.-H. Sun and Z.-W. Sun, [Fibonacci numbers and Fermat's last theorem](https://doi.org/10.4064/aa-60-4-371-388), *Acta Arithmetica* 60 (1992), 371–388. For generalized recurrences see Lenny Jones, [A new condition for k-Wall-Sun-Sun primes](https://arxiv.org/abs/2302.10357) (2023), which explicitly defines the generalized no-lift condition for `U_n=kU_{n-1}+U_{n-2}`. This study formalizes the companion-matrix carry and harmonic-Lucas identities alongside classical period-lift results in Lean; no priority claim is made for any mathematical identity, equivalence, or witness.

## Scope and Limits

The Lean theorems and Python verifier certify the universal algebraic laws, prime-modulus congruences, period-lift equivalences, naive-lift obstructions, and finite witness tables listed above. They do not address whether classical Fibonacci (`m = 1`) Wall-Sun-Sun primes exist or establish density asymptotics for generalized Wall-Sun-Sun primes.
