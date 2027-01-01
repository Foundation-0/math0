# Chopra ATR0 vs FRA, dsarho Schirokauer Annihilation, and PolySatElim Bounded-Occurrence Refutation

This study formalizes three mathematical and algorithmic audits in pure Lean 4.37.1 (`Init` only, with no external library imports). Every formal result is cross-checked by an independent zero-float Python verifier.

The three parts cover a finitary ordinal reflection engine, a universal rank-drop failure in a number-field discrete logarithm codebase, and exponential counterexamples to polynomial-time resolution under bounded variable occurrence.

## Results covered

| Section | Theorems | Core result proved |
| --- | ---: | --- |
| Base arithmetic | 8 | Integer square nonnegativity, natural power monotonicity, and exact modular divisibility helpers. |
| Part 1: Chopra engine (`arXiv:2612.47880v1`) | 21 | Finite ranked trees `FTree`, rank-shifted order `TreeLeNu`, universal Lemmas 8(1), 8(2), 11, and 29, principal-vs-sum separation, unfolding `depUnfold`, Ex. 16 `(4,5) -> (3,11) -> (3,10)`, Ex. 28 (`length = 8`), `225/225` `Gamma_0` linear order and `0` Thm. 30 violations, `49/105` non-order-preserving census `[0,0,5,9,4,6,7,5,0,4,3,3,2,1,0]`, witness `3 < omega`, and 20-entry Lemma 14 witness `e(omega+1)[8] <=^+ e(Ex28)`. |
| Part 2: `dsarho` Schirokauer and arithmetic (`CassOnMars/dsarho`) | 22 | Universal positivity `g(y) = (y-1)^4 + 4(y-1)^2 + 2 >= 2`, Eisenstein at `p=2` (`disc = 2^11`), `sqrt(2) = 3 - 2y + y^2`, unit `eta = 4 - 2y + y^2`, universal `Z[sqrt(2)]` closure, universal `c1 + 2*c2 + 3*c3 = 0`, universal rank-drop `P = 1` across every `q >= 2` and mod-`q^2` reduction (refuting `schirokauer.rs`'s `O(1/q)`), nonzero raw vectors on 33-bit primes `4294967311`, `4294967357`, `4294967371` and `33/35` small primes (`5 <= q <= 157`, Pell-Wieferich `{13, 31}`), `d >= 9` buffer overflow, sharp `Mont126`/`Mont190` bounds, universal Harvey-Shoup `[0, 2p)`, and CRT 10-bit headroom rounding. |
| Part 3: `PolySatElim` refutation (Zenodo `25848114`) | 18 | Universal shifted-Sylvester identity `envMIter k m + 1 = sylvesterIter k (m + 1)` and `2^(2^k)` lower bound, 168-digit `envMIter 8 4` witness, universal quadratic round bound, satisfiable `max_occ = 4` family (`2n + 2` clauses) with universal `2^(n+1)` count for `1 <= n <= 999` plus `Nodup` and non-tautology for `n = 1..6` (`4..128`), satisfiable `max_occ = 3` Tovey-cycle family (`6n + 2` clauses) with `max_occ = 3` on `n = 1..6`, counts `6, 20, 60, 180` (`n = 1..4`), universal `20 * 3^k` exceeding `2^(n+1)` for `n >= 2`, and universal `sweepFuel` undercount `2k + 2wk + 1 < k^2`. |

## Files

- `ChopraAtr0DsarhoSchirokauerPolysatelimCore.lean`: 69 public theorems (plus 30 private lemmas), pure Lean 4.37.1 `Init`, zero external imports, zero `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, or `set_option` overrides.

- `check_axioms.lean`: prints the exact axiom list for all 69 public theorems.

- `verify_chopra_atr0_dsarho_schirokauer_polysatelim.py`: standalone zero-float, zero-bare-assert Python verifier with 4 negative-control mutation traps.

- `lean-toolchain`: pins `leanprover/lean4:v4.37.1`.

- `SHA256SUMS.txt`: SHA-256 manifest for the five files above.

## Verification summary

Lean compilation (`lean -M 2048 -j 1 -DwarningAsError=true`), independent kernel checking (`leanchecker --fresh`), axiom listing (`check_axioms.lean`), and uncached transitive axiom auditing (`--all --compare-lean-cache --fail-on-cache-bug`) all pass with zero warnings.

- Public theorems audited: 69 (`13` zero-axiom, `5` `[propext]`, `8` `[propext, Classical.choice]`, `43` `[propext, Classical.choice, Quot.sound]`, `0` disallowed).

- Uncached kernel-closure audit: `859` roots audited, `3,253` exact graph nodes (`16` passes), `3,332` hardened graph nodes (`16` passes), `0` policy violations, `0` cache underreports, `0` kernel-closure extras.

- Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`): empty stderr and byte-identical stdout (`SHA-256 55f381b66c6f0c3242b05b9e7257a028b8dbdaac2e82f6f0fe856604995336f4`, payload `7667360fa9a1cfc823cfe6f52e75f67a3661ae174617318f3a1ddd89cfbe5ef3`), with `0` floats, `0` bare asserts, and `4/4` mutation traps caught.

## Replay commands

Run from inside `studies/chopra-atr0-dsarho-schirokauer-polysatelim/`:

```bash
TMPD=$(mktemp -d)
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/ChopraAtr0DsarhoSchirokauerPolysatelimCore.olean" ChopraAtr0DsarhoSchirokauerPolysatelimCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh ChopraAtr0DsarhoSchirokauerPolysatelimCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/ChopraAtr0DsarhoSchirokauerPolysatelimCore.olean" && rmdir "$TMPD"
python3 -I -B verify_chopra_atr0_dsarho_schirokauer_polysatelim.py
python3 -I -O -B verify_chopra_atr0_dsarho_schirokauer_polysatelim.py
python3 -I -B -W error verify_chopra_atr0_dsarho_schirokauer_polysatelim.py
sha256sum -c SHA256SUMS.txt
```

## Scope and limits

The Lean formalization of Chopra's ordinal engine proves the universal finitary algebraic laws (Lemmas 8, 11, 25 principal monotonicity, 29, and principal-vs-sum separation) and checks all 225 pairs of 15 canonical `Gamma_0` terms. It does not encode full second-order `ATR_0` semantics.

In `PolySatElim`, Lean proves the `2^(n + 1)` count universally for `1 <= n <= 999`, checks `Nodup` and non-tautology for `max_occ = 4` up to `n = 6` (`128` clauses), and checks `max_occ = 3` counts up to `n = 4` (`180` clauses) inside default recursion depth without option overrides.

The Python verifier extends those explicit checks to `n = 8` (`512` clauses, distinct, non-tautological, non-subsumed) for `max_occ = 4` and `n = 6` (`1,620` clauses) for `max_occ = 3`, and tests `50` odd primes (`35` small plus `15` primes above `2^32`) for `dsarho`.
