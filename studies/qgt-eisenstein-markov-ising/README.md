# QGT-Eisenstein-Markov Pure-Init Lean 4.37.1 Study

This standalone study formalizes 68 theorems in `Init`-only Lean 4.37.1 alongside an independent zero-float Python oracle. It gives machine-checked proofs for three algebraic and combinatorial results across correlated spin chains, Bloch-band quantum geometry, and hexagonal Eisenstein lattice separation.

The three pillars are the Mori-Watanabe-Takagi Markov/Ising factorization falsification, the Neupert-Chamon-Mudry quantum-geometry and hBN refutations, and the Teloscope Eisenstein / `Z^d` / `so2` lattice-separation theorems. No Mathlib and no floating-point arithmetic are used.

## Contents

- `QgtEisensteinMarkovCore.lean`: 68 public theorems in `Init`-only Lean 4.37.1 (zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero `set_option` overrides), organized as a core algebraic engine plus three pillars.

- `check_axioms.lean`: `#print axioms` audit covering all 68 theorems (45 zero-axiom, 2 `[propext]`, 14 `[propext, Classical.choice]`, 7 `[propext, Classical.choice, Quot.sound]`, zero custom or compiler axioms).

- `verify_qgt_eisenstein_markov.py`: self-contained Python 3 standard-library oracle using `int` and `fractions.Fraction` across all three pillars (zero floats, zero bare `assert`, zero `float()` calls).

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## Certified Results

| Section | Certified theorems and witnesses |
|---|---|
| Core engine (7 theorems) | Eisenstein norm `N(a+b*z)=a^2+ab+b^2`; termwise mod-3 reduction; a `Q(sqrt3)` ring `QS3` with 2x2 matrix ops; `R^3=I`; `C3` orbit cancellation `I+R+R^2=0`. |
| Pillar 1: Markov/Ising (24 theorems) | Golden-mean chain `P=[[0,1],[1/2,1/2]]`, `pi=(1/3,2/3)`: stationarity and upper-factorization constant `eta=3/2` (lower factorization fails since `P(0->0)=0`). Pure-integer witness falsifying Lemma S.13 Eq.(85) at `eps=1/25, B=23/50`: radical brackets `7/5<sqrt2<3/2`, `sqrt3<7/4`, `12/5<sqrt6`; bound `p(23/50)>13/5000>0` so `lambda_max<23/50`; and `(2/3)Q>12/25=24/50>23/50`, giving `Q/lambda_max>3/2=eta`. `F2`-linear bijection `tau_l` on `{0,1}^n`; sharp single-exponential Ising bound `eta_exact=((1+u^2)/2)^l`; disconnected-image bin-infimum theorem. |
| Pillar 2: QGT/hBN (9 theorems) | Universal `C3` Schur lemma over `Q(sqrt3)`: any symmetric `S` commuting with `R` is scalar, proving physical hBN isotropy. Eq.(26) refutation: `PXPXP=diag(9,0)` differs from `PX(1-P)XP=diag(4,0)`, with the true Schur-complement covariance. 2-band rank-1 `det Q=0` via the 3D Lagrange/Cauchy-Binet identity (two tangent-frame instances). Sublattice gauge-shift law `4(g'-g)=[t_mu V_nu+t_nu V_mu]+t_mu t_nu (1-n_z^2)`. |
| Pillar 3: Eisenstein/`Z^d`/`so2` (28 theorems) | Eisenstein `Z[w]` 2-inert theorem: `a^2+ab+b^2` is never `2 mod 3` for all integers (universal). `13/13` `D6`-orbit `(L,G^2)` injectivity. `32` Link vs `18` Edge separation: Link gives `G^2` in `{0,1}`, Edge gives `G^2` in `{3,4}`. Universal `Z^d` `G^2=L-2c` and orbit-injectivity; orbit counts `3,6,10,15` for `d=1..4`. `C8` collision (masks 19 vs 21) and 3D-FCC collision (distinct dot multisets). Cauchy-Binet, Pluecker 3-term syzygy, and `so2` radial-disk Jacobian `det=(c/(c+|u|))^3`. |

## How to Replay

Run the Python oracle across all three isolated interpreter modes. All three exit 0 with empty stderr and byte-identical stdout SHA-256 `582392a96bc1ac0c4c610395eddbea223f954bc43f3fc1f215b9c352357cb613`.

The payload SHA-256 is `14b6e50db651479671f73ea5e3461144973a362bbf302c829acabfaf32348444`.

```bash
python3 -I -B verify_qgt_eisenstein_markov.py > out_ib.json
python3 -I -O -B verify_qgt_eisenstein_markov.py > out_iob.json
python3 -I -B -W error verify_qgt_eisenstein_markov.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile the core with warnings as errors, run the fresh kernel checker, verify all axioms, and check the manifest. Each Lean invocation may be wrapped in a local `host_resource_guard.py --pool lean --exec -- ...` serializer if available.

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/QgtEisensteinMarkovCore.olean" QgtEisensteinMarkovCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh QgtEisensteinMarkovCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/QgtEisensteinMarkovCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

The uncached transitive axiom audit reports `policy_violations=0 cache_underreports=0 kernel_closure_extras=0`.

## Scope Limits

This module certifies finite combinatorial, exact rational/integer, and elementary number-theoretic theorems inside `Init`-only Lean 4.37.1.

The full exhaustive rational Markov-factorization and Ising partition-function checks are carried by the Python oracle. The Lean file certifies the universal mod-3 / `C3`-Schur / `Z^d`-injectivity theorems, the pure-integer Lemma S.13 witness chain, finite `D6`/`D8`/FCC/`Z^d` combinatorial checks, and concrete algebraic-identity instances.

Continuous quantum-information quantities and floating-point training curves remain outside this standalone file.

## Antecedents and scope of attribution

The source works (Mori-Watanabe-Takagi on correlated spin-chain work extraction; Neupert-Chamon-Mudry on measuring Bloch-band quantum geometry; Richman-Elowitz Teloscope on multicellular circuit discovery) provide the primary problem statements analyzed and verified in this study.

No priority, endorsement, or reproduction claim is made against those works. This study formalizes the displayed mathematical statements and exact counterexamples as independent machine-checked artifacts. The uncached transitive audit was replayed locally.
