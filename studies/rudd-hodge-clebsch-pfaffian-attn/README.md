# Rudd, Hodge, Clebsch, Pfaffian, and Softmax Observability: Pure Algebra and Exact Finite Checks

This study in `studies/rudd-hodge-clebsch-pfaffian-attn/` proves algebraic identities, ordered-domain inequalities and finite integer checks in Lean 4.37.1 and exact Python arithmetic. It is a standalone `Init`-only module with no Mathlib.

Complex-analytic elliptic periods, geometric Hodge cycles, transcendental `exp`, `ln` and `sqrt` functions, and empirical neural-network benchmarks are outside this module. No analytic period, geometric cycle, transcendental evaluation or measured attention performance is established.

## Contents

- `RuddHodgeClebschPfaffianAttnCore.lean`: 98 public `import Init` Lean 4.37.1 theorems (and 32 private helper theorems), with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `ofReduceBool`, and zero heartbeat or recursion-depth overrides.

- `check_axioms.lean`: `#print axioms` verification over all 98 public theorems. Axiom breakdown: 41 zero-axiom, 12 `[propext]` only, 5 `[propext, Classical.choice]`, and 40 standard `[propext, Classical.choice, Quot.sound]`, with zero custom axioms.

- `verify_rudd_hodge_clebsch_pfaffian_attn.py`: standalone Python `int` and `fractions.Fraction` verifier executing `333,408` exact checks with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest of the four study files.

## How to Replay

Run the exact Python verifier in all three interpreter modes. All three exit 0 with byte-identical stdout SHA-256 `1df7a02c9dbc3104abbbf79c76d5062baa96ad8328db33cd1a1357db0cbb70bd` and payload SHA-256 `cc032db714b43e7fe4b9c72145f988886f130f8176608842770e5195a5cca474`.

```bash
python3 -I -B verify_rudd_hodge_clebsch_pfaffian_attn.py > out_ib.json
python3 -I -O -B verify_rudd_hodge_clebsch_pfaffian_attn.py > out_iob.json
python3 -I -B -W error verify_rudd_hodge_clebsch_pfaffian_attn.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile the Lean core with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest.

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/RuddHodgeClebschPfaffianAttnCore.olean" RuddHodgeClebschPfaffianAttnCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh RuddHodgeClebschPfaffianAttnCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/RuddHodgeClebschPfaffianAttnCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified statements and evidence

### Section 1: Bruhat-Tits pendant distances and Catalan Taylor-jet matroids

The equidepth pendant-distance formula and hull-contact profiles `[2,2,2,2,2,2,2,2]` and `[2,2,2,2,1,1,1,1]` give `min_i rho_i = N - 2` for `N >= 3` on both eight-slot lists. The universal Weyl-cone nonnegative increment dominance holds over `Int`.

The Catalan Taylor-jet basis matrices are invertible over `F_19` for `m = 2..5` with sizes `2, 5, 14, 42`, and circuit ray dominance is certified for `m = 2, 3, 4`.

The Dolgachev-Ortland quartic value is `-16`, with a non-square proof over any `OrderedDomain`. A universal block-pinned `Sym^2` column equality and a `26 x 26` mod-`105` (`3 * 5 * 7`) inverse certificate cover 26 explicit primitive ten-slot six-pin kernel matrices. This extends PR `#681`, which certified rank 16 of the six-pin map and one single kernel matrix.

### Section 2: Conference commutator Pfaffian classification over ordered integral domains

A reflective commutative-ring polynomial normalizer proves `3 x 3` Gram, hollow Cayley-Hamilton, Cauchy-Binet nine-squares, and `[x_0 x_1 x_2]` commutator Pfaffian identities.

Over an ordered domain, nonzero proportionality between the commutator Pfaffian cubic and the triangle cycle cubic forces a scalar square, `(2, 2)` neighbor sign balance, equal modulus across the five matchings of a `K_6` one-factorization, and proportionality factor `+-4`.

Finite checks include a `1,024`-representative normalized sign census (`12` conference orbits, `384 = 192 + 192` full matrices), projective Jacobian rank `15` modulo `17` at `C_0`, mod-`11` golden roots and non-square `2`, Petersen Gaunt fraction `-784000 / 1247103`, and `n = 6` two-point and three-point sample kurtosis critical values `{1, 3/2, 3, 21/5}`.

### Section 3: Softmax weight-observability arithmetic

Fixed-sign pole collapse occurs when the prefix average matches the probe value. A single-stream two-step adaptive antipodal margin `M - eta > 0` and noiseless uniqueness are proved over `OrderedDomain`.

The Snir `(H + 1)`-ary tree single-copy threshold is formalized, together with `L = 16, H = 3` (`2` adaptive copies versus `5` fixed copies), three-regime crossover arithmetic, and the Lemma 2.1 rational constant `33` check.

### Section 4: Witsenhausen modular difference covers and Newton-Pade moment algebra

A universal division-remainder proof shows `F_m` covers all differences `1 .. m^2` for every `m >= 1`, forming an `(m^2 + 1)`-clique exceeding `|F_m| = 2m` for `m >= 2` while staying within factor `4` of `2m(2m - 1) + 1`.

Commutative insert-delete power-sum cancellation is proved. Universal cleared-denominator degree-2 and degree-3 root-free Newton-Pade key-locator and value-numerator identities hold over any commutative ring, along with `1 - (2z - z^2) = (1 - z)^2`.

## Attribution and limits

The upstream antecedents below are pinned to exact repository commits and Zenodo records. Credit for the originating questions belongs to Tavis Rudd. Source statements are not independently checked here, and no novelty or priority is asserted.

- Tavis Rudd, [elliptic-integral-hodge](https://github.com/tavisrudd/elliptic-integral-hodge), commit `8272fc6e6e9cff8ca06c3885f40dbed7debf6b3e`, Zenodo DOI [10.5281/zenodo.24770027](https://doi.org/10.5281/zenodo.24770027): named for the Bruhat-Tits tree distance, Catalan Taylor-jet matroid, Dolgachev-Ortland quartic, and ten-slot kernel questions.

- Tavis Rudd, [clebsch-passages](https://github.com/tavisrudd/clebsch-passages), commit `ae8943ec80f42767250d2ef548c509d6b7ef3617`, Zenodo DOI [10.5281/zenodo.21682515](https://doi.org/10.5281/zenodo.21682515): named for the conference commutator Pfaffian and Clebsch sign-orbit questions.

- Tavis Rudd, [kurtosis-monodromy](https://github.com/tavisrudd/kurtosis-monodromy), commit `17b58c627544a071d80e8325edf05278bf790681`, Zenodo DOI [10.5281/zenodo.25821550](https://doi.org/10.5281/zenodo.25821550): named for the Petersen Gaunt fraction and sample kurtosis questions.

- Tavis Rudd, [attention-observability](https://github.com/tavisrudd/attention-observability), commit `9fc2ea5b0a93a49243ab748cfd75658131b31bd0`, Zenodo DOI [10.5281/zenodo.25503335](https://doi.org/10.5281/zenodo.25503335): named for the softmax weight-observability, antipodal probe margin, and Snir tree questions.

- Tavis Rudd, [editable-softmax-attention](https://github.com/tavisrudd/editable-softmax-attention), commit `c55e6e445886e57d138577fc0fb0dc039993b051`, Zenodo DOI [10.5281/zenodo.25467633](https://doi.org/10.5281/zenodo.25467633): named for the Witsenhausen difference cover and Newton-Pade moment questions.

Certified scope is pure algebra, ordered-domain proofs and finite checks. Complex-analytic elliptic periods, geometric Hodge cycles, transcendental `exp`, `ln` and `sqrt` evaluations, and empirical neural-network benchmarks are outside this standalone `Init`-only module.
