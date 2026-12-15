# General-q Projective Incidence Spectral Bounds and Matroid Representability Certificates

A self-contained Lean `v4.36.0` (`Init` only, zero Mathlib, zero external dependencies, literal zero axioms across all 21 exported theorems and every authored local declaration) formalisation of three linked classical algebraic and combinatorial certificates, paired with exact integer Python and C11 verifiers.

Every theorem here is classical mathematics: the point-hyperplane incidence spectrum and Expander Mixing Lemma for projective spaces, the characteristic-2 / characteristic-not-2 representability dichotomy for the Fano and non-Fano matroids, and Pappus's hexagon theorem with its non-Pappus representability obstruction over commutative rings. The point of packaging them together is structural rather than claiming mathematical novelty: all three live over arbitrary integers or commutative rings without real numbers, division, or classical choice, and every algebraic elimination reduces to a reflective polynomial checker that runs inside Lean's kernel with no axioms at all.

## What is proved

The public review surface sits in [`Challenge.lean`](Challenge.lean) (`296` lines, `12 KiB`, zero imports, proof-free definitions only) and is discharged without `sorry`, `native_decide`, or `set_option` in [`Solution.lean`](Solution.lean).

### 1. Projective incidence spectrum, eigenmodes, and mixing

Let $[t]_q = \sum_{j=0}^{t-1} q^j$ (`Cert.geo q t`). For the point-hyperplane incidence matrix $N$ of a projective space $\mathrm{PG}(t+1, q)$ of order $q$, the parameter triple $(v, k, \lambda) = ([t+2]_q, [t+1]_q, [t]_q)$ satisfies $N^\top N = q^t I + [t]_q J$.

- `Cert.geoCleared` — cleared-denominator geometric sum $(q - 1)[t]_q = q^t - 1$ and recurrence $[t+1]_q - [t]_q = q^t$ for all $q \in \mathbb{Z}$, $t \in \mathbb{N}$.
- `Cert.generalGap` — exact polynomial spectral-gap identity $[t+1]_q^2 - q^t = [t]_q [t+2]_q$ for all $q \in \mathbb{Z}$, $t \in \mathbb{N}$.
- `Cert.generalPositive` — for every integer $q \ge 1$ and $m \in \mathbb{N}$, $0 < q^{m+1} < [m+2]_q^2$ and $0 < [m+2]_q^2 - q^{m+1}$.
- `Cert.projectiveModes` — for any $n \times n$ integer matrix $N$ satisfying `HasGram n N (q ^ t) (geo q t)` with $[t+2]_q = n$, on every index $i < n$ the all-ones vector is a $[t+1]_q^2$-eigenmode of $N^\top N$ and every zero-sum vector $x$ is a $q^t$-eigenmode of $N^\top N$.
- `Cert.spectralMoments` — abstract first and second spectral moment identities for a $v \times v$ Gram matrix with diagonal $d + l$ and off-diagonal $l$.
- `Cert.generalMixing` — cleared-denominator integer Expander Mixing Lemma: for any $n \times n$ projective Gram matrix $N$ with column sums $[t+1]_q$ on $i < n$ and $\{0,1\}$ indicator vectors $x, y$ on $\{0, \dots, n - 1\}$,
  $$\bigl(n \langle x, N y \rangle - [t+1]_q |x|\,|y|\bigr)^2 \le \bigl(n|x| - |x|^2\bigr)\bigl(q^t(n|y| - |y|^2)\bigr).$$
- `Cert.fanoPlaneGramWitness` — non-vacuity and boundary sharpness: constructs an explicit $7 \times 7$ $\{0, 1\}$ incidence matrix for the Fano plane $\mathrm{PG}(2, 2)$ satisfying `HasGram 7 N 2 1` and column regularity `3`, and records the boundary collapses at $t = 0$ ($[1]_q^2 - q^0 = 0$), $q = -1, t = 2$ ($[3]_{-1}^2 - (-1)^2 = 0$), and $q = 0, t = 1$ ($0^1 = 0$, $[2]_0^2 - 0^1 = 1$).

### 2. Fano and non-Fano matroid representability

Over any commutative ring $R$ (`Cert.Laws R`, carrying a ring homomorphism `lift : Int -> R`), seven vectors $(a, b, c, p, q, r, s) \in R^3$ satisfy `Six` if the six standard Fano lines vanish, and `Bases` if all 28 non-line $3 \times 3$ minors are nonzero (`Realizes test` pairs `Six`, `Bases`, and `test (det p q r)`). A ring satisfies `FieldUnits R` if $1 \ne 0$ and every nonzero element has a multiplicative inverse, and `KernelAt R p` if $\mathrm{lift}(w) = 0 \iff p \mid w$ for all $w \in \mathbb{Z}$.

- `Cert.frameMod` — ring-level frame obstruction: over any commutative ring with `KernelAt R m`, `Six`, and five invertible $3 \times 3$ frame minors, $\det(p, q, r) = 0 \iff m \mid 2$.
- `Cert.fano` and `Cert.nonFano` — over any field (`FieldUnits R`), $F_7$ is representable iff $1 + 1 = 0$ in $R$, and $F_7^-$ is representable iff $1 + 1 \ne 0$ in $R$.
- `Cert.directSumObstruction` — no field simultaneously admits rank-3 representations of both $F_7$ and $F_7^-$.
- `Cert.fanoMod`, `Cert.nonFanoMod`, `Cert.charZeroExclusion`, `Cert.oddPrimeExclusion` — kernel-modulus characterisations ($\cdot \iff p \mid 2$ and $\cdot \iff p \nmid 2$) and explicit exclusions of $F_7$ in characteristic $0$ and every integer modulus $n + 3 \ge 3$.
- `Cert.matroidFieldWitnesses` — constructs explicit finite fields `F2` ($\mathbb{F}_2$) and `F3` ($\mathbb{F}_3$) satisfying `Laws`, `FieldUnits`, `KernelAt`, and `Realizes`, together with a nonzero 7-tuple in $\mathbb{F}_3^3$ satisfying `Six` and $\det(p, q, r) = 0$ (showing that dropping the 28-basis guards falsifies the obstruction even in characteristic $3$).

### 3. Projective Pappus and non-Pappus obstruction

- `Cert.pappusPolynomial` and `Cert.pappusInt` — the universal 12-variable commutative-ring polynomial identity for two coordinate lines $x = 0$ and $y = 0$, plus its direct `Int` specialisation.
- `Cert.pappus` — coordinate-free projective Pappus theorem over any commutative ring (`Laws R`): nine vectors satisfying the six cross-join incidences and six invertible elimination minors (`Hexagon`), collinearity $\det(b, a, c) = \det(v, u, w) = 0$, and separation `Invertible (det b v u)` satisfy $\det(p, q, r) = 0$.
- `Cert.nonPappus` — algebraic obstruction excluding the non-Pappus configuration ($\det(p, q, r) \ne 0$ under the same hypotheses) over every commutative ring.
- `Cert.pappusNonvacuity` — explicit integer Pappus hexagon whose seven required $3 \times 3$ determinants are all $\pm 1$ with nonzero intersection points $p, q, r$, paired with an integer counterexample satisfying all eight collinearity equations and $\det(p, q, r) \ne 0$ once the invertible-minor guards are dropped.

## Scope and boundaries

What is **not** formalised in Lean:

1. **General finite-field projective constructions:** `Cert.projectiveModes` and `Cert.generalMixing` take an abstract integer matrix satisfying `HasGram` rather than constructing $\mathrm{PG}(t+1, q)$ over $\mathbb{F}_q$ for every prime power $q$. Lean constructs $\mathrm{PG}(2, 2)$ explicitly in `Cert.fanoPlaneGramWitness`; concrete projective-plane incidence matrices across orders $q \in \{2, 3, 4, 5, 7, 17\}$ are checked in exact integer arithmetic by [`python/verify_general_q_matroid.py`](python/verify_general_q_matroid.py) and [`src/general_q_matroid_cert.c`](src/general_q_matroid_cert.c) against [`certificate.json`](certificate.json).
2. **Rank-6 direct-sum matroid type:** `Cert.directSumObstruction` directly proves that no field simultaneously represents both rank-3 summands $F_7$ and $F_7^-$, which is the characteristic obstruction behind the non-representability of $F_7 \oplus F_7^-$; a separate 14-element rank-6 matroid type is not defined.
3. **Non-commutative rings:** Pappus's theorem relies on commutative multiplication (encoded in `Laws`); division rings are outside this formalisation.
4. **`comparator.json` `permitted_axioms` note:** every one of the 21 exported theorems and every authored declaration across all local modules (`887` kernel declarations, excluding only Lean 4's 9 compiler-synthesised `*.injEq` simp lemmas which are unused by all exported theorems and depend only on `propext`) depends on **literally zero axioms (`[]`)**, enforced strictly by [`scripts/check.sh`](scripts/check.sh). [`comparator.json`](comparator.json) lists `["propext"]` solely to work around an upstream `nanoda_bin` export quirk in `PalomarSubmission@e54accd4`, where unconditionally exporting Lean's 26 primitive bitwise targets pulls in `propext` even when user theorems use none.

## Module layout

- [`Challenge.lean`](Challenge.lean) — self-contained pure-`Init` specification (`296` lines, `12 KiB`, zero imports).
- [`Solution.lean`](Solution.lean) — discharges all 21 `Cert.*` theorems with identical elaborated signatures.
- [`QIncidenceMatroid/Defs.lean`](QIncidenceMatroid/Defs.lean) — shared pure-`Init` definitions (byte-identical to the definition block of `Challenge.lean`).
- [`QIncidenceMatroid/IntRing.lean`](QIncidenceMatroid/IntRing.lean) — constructive integer arithmetic and `Laws Int` without classical axioms.
- [`QIncidenceMatroid/PolyChecker.lean`](QIncidenceMatroid/PolyChecker.lean) — reflective commutative-ring polynomial normaliser.
- [`QIncidenceMatroid/Incidence.lean`](QIncidenceMatroid/Incidence.lean) — projective counting, spectral gap, eigenmodes, moments, and mixing proofs.
- [`QIncidenceMatroid/Matroids.lean`](QIncidenceMatroid/Matroids.lean) — Fano, non-Fano, characteristic exclusions, and Pappus / non-Pappus proofs.
- [`QIncidenceMatroid/NonVacuity.lean`](QIncidenceMatroid/NonVacuity.lean) — `PG(2, 2)` matrix witness, `F2`/`F3` field constructions, integer Pappus hexagon, and guard-necessity counterexamples.
- [`QIncidenceMatroid/Proofs.lean`](QIncidenceMatroid/Proofs.lean) — thin assembly layer bridging internal proofs to `Solution.lean`.
- [`python/verify_general_q_matroid.py`](python/verify_general_q_matroid.py), [`src/general_q_matroid_cert.c`](src/general_q_matroid_cert.c), [`certificate.json`](certificate.json) — independent exact-integer and sanitised C11 computational verification across orders $q \in \{2, 3, 4, 5, 7, 17\}$ plus mutation rejection tests.

## Reproducing all checks

Requires `elan` (toolchain pinned in [`lean-toolchain`](lean-toolchain) to `leanprover/lean4:v4.36.0`), `python3`, and a C11 compiler (`cc`):

```bash
./scripts/check.sh
```

`scripts/check.sh` runs:
1. `lake build` across `Challenge`, `Solution`, and all `QIncidenceMatroid` modules (`LAKE_SERIAL=1` builds sequentially on memory-constrained machines);
2. source hygiene (zero `sorry`, `native_decide`, `implemented_by`, `extern`, `ofReduceBool`, `axiom`, `opaque`, `unsafe`, `set_option`, zero imports in `Challenge.lean`, `module` header on every `.lean` file);
3. review-surface and alignment checks (`Challenge.lean <= 300` lines and `<= 32 KiB`, byte-identical `Defs.lean` prefix, exact alignment across `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`);
4. inline kernel-environment parity across all 21 theorem statements and every transitive local dependency, plus a **literal zero-axiom (`[]`)** audit over all 21 exported theorems and all non-`.injEq` local declarations (verifying Lean's 9 compiler-synthesised `*.injEq` lemmas use at most `propext`);
5. independent from-scratch kernel replay via `lake env leanchecker --fresh Solution`;
6. three-mode exact-integer Python verification (`-I -B`, `-I -O -B`, `-I -B -W error`) and optimised + ASan/UBSan C11 verification against `certificate.json`.

## Licence

Released under the Apache-2.0 licence. See the repository root [`LICENSE`](../../LICENSE).
