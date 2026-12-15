# Sharp Graph Response from Three Observations

Four vertices suffice to realise every feasible response gain of an arbitrary finite electrical network at a single rational contrast, and three vertices strictly fail. Given a finite undirected conductance multigraph $G$, an added conductance bundle $H$, and arbitrary fixed boundary potentials outside a finite free-vertex list $s$, three scalar observations taken at bundle scales $0$ and $1$ — $A = E_H(p)$, $B = E_{G+H}(q) - E_G(p)$, and $D = E_H(q)$ — force the response gain $F = E_{mG+nH}(r) - m E_G(p)$ at any chosen positive rational contrast $t = n/m$ into an explicit closed rational interval whose width is a single rational factorisation. Conversely, every point of that closed interval is realised up to a positive common scale on a four-vertex divider-and-spur network (`Feasible m n A B D F ↔ Realized m n A B D F`), while at contrast $t = 2$ the datum $(A, B, D, F) = (10, 6, 4, 9)$ is realised on four vertices and excludes every network with at most one active free vertex as well as every three-vertex network under any partition into free and pinned vertices.

The entire development is formalised constructively inside **pure Lean `4.36.0` (`Init` only, zero external dependencies, zero axioms)**. `Challenge.lean` states all twenty-two target theorems in 287 lines (16 KiB) using only Lean core types (`Nat`, `Int`, `List`, and functions); `Solution.lean` discharges every theorem with zero `sorry`, zero `native_decide`, and literally **no axioms** (`[]`, not even `propext`, `Classical.choice`, or `Quot.sound`) across all twenty-two exported theorems and all user declarations in all fourteen internal modules (only compiler-synthesised `*.injEq` constructor-equality helpers use `propext`, and none is referenced by `Solution`). (`comparator.json` sets `permitted_axioms: ["propext"]` solely for external kernel replay compatibility with Lean core primitive targets, while `scripts/check.sh` enforces literal `[]`.)

## Measurements and Exact Classification

For an edge list $G$ of nonnegative integer conductances $g_e$, define the bilinear Dirichlet form and energy
$$B_G(p, q) = \sum_{e = uv \in G} g_e (p_u - p_v)(q_u - q_v), \qquad E_G(p) = B_G(p, p).$$
Zero weights, loops, parallel edges, disconnected components, and any finite list $s$ of free vertices are permitted; every vertex label outside $s$ is pinned at its boundary potential. Weak Kirchhoff harmony on $s$ is the condition $B_G(p, v) = 0$ for every variation $v$ supported on $s$.

Let $p, q, r$ be harmonic potentials sharing the same pinned values on $G$, $G + H$, and $mG + nH$ respectively, for positive integers $m, n$ representing the contrast $t = n/m$. Set
$$A = E_H(p), \qquad B = E_{G+H}(q) - E_G(p), \qquad D = E_H(q), \qquad F = E_{mG+nH}(r) - m E_G(p).$$
Because denominators are cleared into integers, the physical gain at contrast $t = n/m$ is $F / m$ (the increase in effective conductance under unit terminal voltage). Define
$$X = m D + n(B - D), \qquad Y = m(B - D) + n(A - 2B + D), \qquad L = m n B^2, \qquad U = n A Y - n^2 (A - B)^2.$$
The feasibility predicate `Feasible m n A B D F` consists of the exact inequalities
$$0 \le D \le B \le A, \qquad B^2 \le A D, \qquad (B = D \implies F = n D), \qquad L \le F X, \qquad F Y \le U.$$

When $B > D$, both $X$ and $Y$ are strictly positive and the interval $[L/X, U/Y]$ has exact cleared width (`width_identity`)
$$X U - Y L \;=\; n (n - m)^2 (B - D)(A D - B^2).$$
This single factorisation locates every degeneration of the response interval:
- $n = m$ ($t = 1$): the test scale equals the observed scale, so $F = m B$.
- $B = D$: adding $H$ causes no interior redistribution ($E_G(q - p) = 0$), forcing linear response $F = n D$ at every contrast (`flat_response`).
- $A D = B^2$: Cauchy–Schwarz on $H$ is tight (in particular for any single added edge, `single_edge`), collapsing the upper and lower envelopes together.

## Why the Bounds and Four-Vertex Threshold Are Sharp

Three algebraic mechanisms drive the whole hierarchy without touching real analysis or matrices:

1. **Fraction-free elimination and Dirichlet–Rayleigh duality.** `harmonic_extension` solves the discrete Kirchhoff system over `Int` by eliminating one free vertex at a time and skipping zero-pivot residuals in the kernel of the form; `common_extension` places three networks on a common positive integer denominator. Dirichlet's identity $E_G(q) - E_G(p) = E_G(q - p)$ gives $B = E_G(q - p) + D = B_H(q, p)$ and makes Rayleigh monotonicity (`rayleigh`), exact equality (`rayleigh_eq_iff`), cross-multiplied resistance ordering (`resistance_order`, `resistance_strict_iff`), and two-terminal walk connectivity (`positive_iff_linked`) immediate consequences.
2. **Cauchy–Schwarz lower envelope and Gram-determinant upper defect.** Applying Cauchy–Schwarz in the combined bilinear form on $mG$ and $nH$ to $(r - p, r)$ and $(n(q - p), m q)$ produces $L \le F X$ for *every* trial potential $r$ matching the pins (`lower_bound`). For the upper bound, `defect_identity` proves that the cleared upper slack equals the Gram determinant of $p - r$ and $q - p$ in $mG + nH$:
   $$U - F Y \;=\; E_{mG+nH}(p - r)\,E_{mG+nH}(q - p) - B_{mG+nH}(p - r, q - p)^2 \;\ge\; 0.$$
   When at most one free vertex touches any conducting edge of $mG + nH$, the two variations $p - r$ and $q - p$ are proportional on the active support, so their Gram determinant vanishes identically (`one_interior_exact`).
3. **Divider-and-spur synthesis and unconditional three-vertex obstruction.** In the positive-width regime, the four-vertex network places base edge $2\text{--}1$ (`groundArm g`) and added edges $0\text{--}2$, $0\text{--}1$, $0\text{--}3$ (`dividerBundle h k f`) with terminals $0, 1$ pinned at $P > 0$ and $0$, free vertices $s = [2, 3]$, and isolated base vertex $3$ at gauge voltage $p_3 = 0$. Varying the direct conductance $k \in [0, (AD - B^2)/(A - 2B + D)]$ with rational conductances
   $$g = \frac{(B - k)^2}{B - D}, \qquad h = \frac{(B - k)^2}{D - k}, \qquad f = A - k - \frac{(B - k)^2}{D - k}$$
   sweeps cleanly between the lower and upper endpoints (`extremal_pair`, `four_vertex_interpolation`), yielding `Feasible m n A B D F ↔ Realized m n A B D F` (`classification`) and four-vertex scalar compression (`four_vertex_reduction`). At $m = 1, n = 2$, taking $g = 18$, $h = 9$, $k = 0$, $f = 1$ gives $(A, B, D, F) = (10, 6, 4, 9)$ with strictly positive upper defect $U - F Y = 2$ and positive gain $B = 6$. Any three-vertex network under any pin partition either pins at least two of its three vertices — leaving at most one free vertex, which forces $U - F Y = 0$ by `one_interior_exact` — or pins at most one vertex, so a constant potential matches all active pins and forces $B \le 0$. Thus neither any one-interior network (`four_vertex_threshold`) nor any three-vertex network (`no_three_vertex_realization`, where `mix 1 2 g h` has the exact same positive-weight edge support as `g` and `h` together) can realise $(10, 6, 4, 9)$ at contrast $2$ at any positive scale.

## Scope and Honest Boundaries

- **Exact integer formulation:** Rational networks are recovered from `Realized m n A B D F` by dividing potentials by the witness terminal span $P > 0$ and scaling conductances by $P^2 / S$.
- **Floating components and gauge dependence:** When a base graph $G$ has floating components, a harmonic potential $p$ is not unique on those components and $A = E_H(p)$ depends on the chosen gauge. The four-vertex sufficiency construction (`Attains` / `Realized`) explicitly uses a disconnected base graph (`groundArm g` with $E_G(p) = 0$) and sets $p_3 = 0$ on the floating vertex $3$ so the spur edge $0\text{--}3$ absorbs the slack $A - B^2/D \ge 0$ without altering $B$, $D$, or $F$. Necessity (`feasible_of_network`), one-interior saturation (`one_interior_exact`), and three-vertex impossibility (`no_three_vertex_realization`) hold for all finite multigraphs with no connectivity or base-energy restrictions.
- **Outside this formalisation:** Simultaneous realisability across multiple contrasts, preservation of base energy $E_G(p) > 0$ or the full Dirichlet-to-Neumann map, and sharpness within the subclass of connected base graphs are not proved here.
- **Prior art and attribution:** Dirichlet's principle, harmonic functions on finite electrical networks, and Rayleigh monotonicity are classical (Doyle and Snell, *Random Walks and Electric Networks*, §§1.3–1.4, arXiv:math/0001057). Two-component conductivity response bounds relate to Milton and Golden (*Thermal Conduction in Composites*, *Thermal Conductivity 18*, 1985, pp. 571–582), and finite rational network synthesis relates to Prasolov and Skopenkov (*Tiling by rectangles and alternating current*, *J. Combin. Theory Ser. A* 118 (2011), §2.5, arXiv:1002.1356). No claim of mathematical priority beyond this constructive formal presentation is made without an exhaustive literature review.

## Main Theorems

All twenty-two declarations live in namespace `GraphRayleigh`, are declared in `Challenge.lean`, proved in `Solution.lean`, and audited via `comparator.json`.

| # | Declaration | Statement |
|---|---|---|
| 1 | `dirichlet` | Exact excess energy $E_G(q) - E_G(p) = E_G(q - p)$ for every competitor $q$ agreeing with harmonic $p$ on the pins. |
| 2 | `harmonic_extension` | Fraction-free integer harmonic extension $(d > 0, q)$ matching $d \cdot p$ on the pins for any multigraph and free-vertex list. |
| 3 | `common_extension` | Simultaneous integer harmonic representatives $(d > 0, p, q, r)$ for three networks sharing the same boundary pins. |
| 4 | `positive_iff_linked` | Two-terminal strict positivity: $0 < E_G(p) \iff \mathrm{Linked}\; G\; a\; b$ for distinct terminal voltages covering $G$. |
| 5 | `rayleigh` | Rayleigh monotonicity: $E_G(p) \le E_{G+H}(q)$ for every competitor $q$ matching harmonic $p$ on the pins. |
| 6 | `rayleigh_eq_iff` | Exact Rayleigh equality characterisation: $E_{G+H}(q) = E_G(p)$ iff the new harmonic potential $q$ has zero drop on every conducting edge of $H$. |
| 7 | `resistance_order` | Homogeneous cross-multiplied effective resistance order $b^2 E_G(p) \le a^2 E_{G+H}(q)$ across differing spans. |
| 8 | `resistance_strict_iff` | Strict cross-multiplied resistance monotonicity iff some conducting added edge carries a nonzero drop in $q$. |
| 9 | `lower_bound` | Sharp lower contrast response bound $m n B^2 \le F \cdot (n(B - D) + m D)$ for every trial potential $r$ agreeing with $p$ on the pins. |
| 10 | `defect_identity` | Exact upper defect Gram identity $U - F Y = E_K(p - r) E_K(q - p) - B_K(p - r, q - p)^2$ on $K = mG + nH$. |
| 11 | `upper_bound` | Sharp upper contrast response bound $F Y \le n A Y - n^2 (A - B)^2$. |
| 12 | `width_identity` | Exact polynomial width identity $X U - Y L = n (n - m)^2 (B - D)(A D - B^2)$. |
| 13 | `single_edge` | Single-edge exactness: adding a single edge satisfies $F X = m n B^2$ identically at every contrast. |
| 14 | `flat_response` | Flat response linearity: $B = D$ forces exact linear response $F = n D$ at every contrast. |
| 15 | `extremal_pair` | Realisation of both interval endpoints at a common terminal span $P > 0$ and scale $S > 0$ on four vertices when $0 < d < b$ and $b^2 \le a d$. |
| 16 | `four_vertex_interpolation` | Four-vertex realisation of every rational convex mixture $(l \cdot L/X + r \cdot U/Y)/(l + r)$ of the sharp endpoints. |
| 17 | `feasible_of_network` | Necessity: every finite multigraph experiment satisfies `Feasible m n A B D F` with no connectivity or boundary-rank restriction. |
| 18 | `classification` | Exact four-vertex classification: `Feasible m n A B D F ↔ Realized m n A B D F` for all $m, n > 0$. |
| 19 | `four_vertex_reduction` | Four-vertex compression: the four observations of any finite multigraph at one rational contrast are realised on four vertices. |
| 20 | `one_interior_exact` | One-interior saturation: any network with at most one active free vertex has identically zero upper defect. |
| 21 | `four_vertex_threshold` | Sharp threshold witness: $(10, 6, 4, 9)$ at contrast $2$ is realised on four vertices and excludes every one-interior network at every positive scale. |
| 22 | `no_three_vertex_realization` | Unconditional three-vertex impossibility: no three-vertex network under any free/pinned partition realises $(10, 6, 4, 9)$ at contrast $2$ at any positive scale. |

## Architecture

- `Challenge.lean` — standalone pure-`Init` specification (287 lines, 16 KiB, zero imports; `sorry` strictly on the twenty-two target theorems).
- `GraphRayleigh/Defs.lean` — byte-for-byte copy of the shared definitions (zero `sorry`), imported publicly by `Solution.lean`.
- `GraphRayleigh/ZeroAxiomArith.lean` — vendored constructive pure-`Init` integer arithmetic and polynomial normaliser (zero axioms, zero external packages).
- `GraphRayleigh/Ring.lean` — reflective `iring` tactic reducing integer polynomial identities to the proved normaliser.
- `GraphRayleigh/Basic.lean`, `Dirichlet.lean`, `Extension.lean`, `Connectivity.lean`, `Rayleigh.lean` — bilinear form algebra, Dirichlet's principle, fraction-free elimination, two-terminal walk connectivity, Rayleigh monotonicity, and effective resistance ordering.
- `GraphRayleigh/Gram.lean`, `Bounds.lean`, `Sharpness.lean`, `Extremal.lean`, `Classification.lean`, `Threshold.lean` — Gram determinant defect identity, sharp contrast bounds, width/single-edge/flat identities, four-vertex divider-and-spur synthesis, exact classification, and the four-vertex threshold / three-vertex impossibility theorems.
- `GraphRayleigh.lean` — barrel module re-exporting all fourteen `GraphRayleigh.*` modules.
- `Solution.lean` — exports all twenty-two proved theorems matching `Challenge.lean`.
- `verification/` — independent standard-library Python exact rational oracle (`fractions.Fraction` only, zero floats, zero bare `assert`s) using reduced Laplacian Gauss–Jordan elimination, exhaustive $K_3$/$K_4$ scans, all three-vertex pin-partition sweeps, seeded multi-pin rational networks, and targeted mutation kills.

## Building and Checking

Requires Lean `v4.36.0` (installed via `elan`, pinned in `lean-toolchain`; zero external Lake packages to fetch) and standard `python3` for the independent exact-arithmetic cross-check:

```bash
scripts/check.sh
```

This runs:
1. `lake build` of `Challenge`, `Solution`, and `GraphRayleigh` (all fourteen internal modules);
2. a source hygiene scan for `sorry`, `native_decide`, `axiom`, `opaque`, `unsafe`, `set_option`, plus the `module` header check on every `.lean` file;
3. verification that `Challenge.lean` stays within 300 lines and 32 KiB, matches `GraphRayleigh/Defs.lean` byte-for-byte on all shared definitions, and aligns all twenty-two theorem names and full signatures across `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`;
4. a kernel-level statement-parity and zero-axiom audit verifying that all twenty-two elaborated theorem statements and their supporting definitions coincide in `Challenge` and `Solution`, that every exported theorem in `Solution` depends on **literally zero axioms** (`[]`), and that every non-`*.injEq` declaration across all fourteen `GraphRayleigh.*` modules depends on **literally zero axioms** (`[]`) while compiler-synthesised `*.injEq` helpers use at most `propext`;
5. `lake env leanchecker --fresh Solution`, an independent kernel replay of `Solution` and all its imports (skipped under `--quick`);
6. three-mode exact-arithmetic verification (`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `verification/verify.py`) checking byte-identical output across all three runs.

The same script runs on every push and pull request to this branch via `.github/workflows/graph-rayleigh-ci.yml`. Palomar preflight (`.github/workflows/palomar-preflight.yml`) additionally runs `leanprover/comparator` across all twenty-two theorems and replays the build in independent external kernels.

## Licence

Released under the Apache-2.0 licence. See the repository root `LICENSE`.
