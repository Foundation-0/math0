# Comparator Challenges Operator Atlas

**Upstream provenance:** `openai/math` (Dec 31 snapshot, commit `a2bbc6fd`), `lean/ComparatorChallenges/`
**Scope:** Complete excavation of all 504 challenge pairs (`.lean` + `.json`), `CONTENTS.md`, `overview.tex`.
**Method:** Pure static analysis. No `lake build`. All counts verified by automated parse.

---

## 1. Inventory

### 1.1 Exact Counts

| Metric | Value |
|---|---|
| `.lean` files | 504 |
| `.json` files | 504 |
| Total challenge pairs | **504** |
| Total `.lean` bytes | 5,362,435 (~5.4 MB) |
| Files containing `sorry` | 504 (100%, expected for challenge statements) |
| Files with actual `admit` tactic | **0** (12 files have "admit" only in comments/docstrings) |
| Files with custom `axiom` declarations | **0** |
| Unique `permitted_axioms` across all JSON | `["propext", "Quot.sound", "Classical.choice"]` (exactly 3, uniform) |
| Total `theorem_names` entries | 686 |
| Files with non-empty `definition_names` | 1 (`ElementaryPositivity` maps to `OAI.elementaryPositivityWitness`) |
| `enable_nanoda = true` | 27 |
| `enable_nanoda = false` | 467 |
| `enable_nanoda` missing | 10 |

### 1.2 JSON Metadata Schema

Every `.json` file has the same shape:
```json
{
  "challenge_module": "ComparatorChallenges.<Name>",
  "solution_module": "OAI.<Domain>.<Subdomain>.<...>",
  "theorem_names": ["OAI.<...>.<theorem>"],
  "definition_names": [],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "enable_nanoda": false
}
```

### 1.3 Domain Distribution (by `solution_module` prefix)

| Domain | Count | Domain | Count |
|---|---|---|---|
| Analysis | 96 | GroupTheory | 10 |
| Combinatorics | 75 | Dynamics | 8 |
| NumberTheory | 74 | RepresentationTheory | 8 |
| Probability | 60 | InformationTheory | 6 |
| Geometry | 46 | RingTheory | 6 |
| MathematicalPhysics | 33 | LinearAlgebra | 6 |
| Computability | 27 | MeasureTheory | 5 |
| AlgebraicGeometry | 14 | Topology | 4 |
| Algebra | 13 | ModelTheory / CategoryTheory / Optimization / SetTheory / GameTheory | 2 each |
| Hierarchy / Algorithms / Yamabe | 1 each | | |

### 1.4 Overview.tex Subject Categories (17)

Number theory, Algebra, Algebraic and complex geometry, Topology, Group theory, Mathematical logic, Differential geometry, Convex and metric geometry, Partial differential equations, Real and complex analysis, Functional analysis, Dynamical systems and ergodic theory, Combinatorics, Theoretical computer science, Probability and statistical mechanics, Operator algebras, Mathematical physics.

---

## 2. Structural Mechanism Clusters (Domain Labels Stripped)

The 504 challenges cluster into 7 bare mathematical operator families:

### Cluster A: Sphere/Ball Packing and Minimax LP

**Mechanism:** Symplectic embeddings, lattice coverings, density bounds, linear programming duality.

| Challenge | Core Operator |
|---|---|
| `BallPacking` | `HasPacking <-> PackingInequalities`: symplectic ball packing iff `sum r_i^n < R^n` and pairwise `r_i+r_j < R` (n>=3) |
| `BallPackingNecessity` | One direction: `HasPacking -> PackingInequalities` |
| `CoveringDensity` | `OptimalOrder`: translative/lattice covering densities share asymptotic order `Theta(n log n)` |
| `HardSphere` | Hard-sphere packing bounds |
| `PlanarPacking` | Planar circle packing |
| `SingleLatticeCovering` | Single lattice covering density |
| `LinearProgramming` | LP duality gap |
| `CylinderCovering` | Cylinder covering bounds |
| `TriangularCovering` | Triangular lattice covering |
| `RuledCovering` | Ruled surface covering |

### Cluster B: Spectral/Graph Thin Trees and Discrepancy

**Mechanism:** Graph cuts, spanning trees, thin tree conjectures, discrepancy theory, routing.

| Challenge | Core Operator |
|---|---|
| `StrongThinTree` | `∃C>0`: every k-edge-connected multigraph has spanning tree T with every cut <= (C/k)·full cut |
| `AlgorithmicThinTrees` | Deterministic poly-time construction of strong thin trees via stack machine |
| `BalancedBoxRouting` | Incompressible flow routing: divergence-free effective field delivering prescribed affine maps on disjoint boxes |
| `BalancedThreeStack` | Three-stack machine balance |
| `ThorpRouting` / `ThorpFirstReciprocal` / `ThorpRemaining` / `ThorpWeightedCompatibility` | Thorp routing family |
| `UniformSparsestCut` | Uniform sparsest cut bounds |
| `CoboundaryExpanders` | Coboundary expansion |
| `MatchingPSD` / `MatchingFPRAS` / `MatchingEntropy` | Matching theory + SDP |

### Cluster C: Quantum Amplitude Damping and Contractive Channels

**Mechanism:** Kraus operators, CPTP maps, Holevo capacity, entanglement-breaking channels.

| Challenge | Core Operator |
|---|---|
| `AmplitudeDamping` | Generalized amplitude damping channel: Holevo additivity, capacity = single-letter formula via maximizing p |
| `DimensionTenChannel` | ∃ trace-preserving PPT channel on 21 dims whose square is not entanglement-breaking |
| `SoftChannel204` | Soft channel capacity |
| `QACParity` / `RegularParity` | Quantum channel parity |
| `EntropyPhotonNumber` | Entropy-photon number inequality |
| `CourtadeKumar` | Courtade-Kumar conjecture (entropy inequality) |
| `ExactQuantumFactoring` | Exact quantum factoring |

### Cluster D: Cosmic Censorship / PDE Blowup

**Mechanism:** Lorentzian geometry, Cauchy development, naked singularities, Navier-Stokes, wave equations.

| Challenge | Core Operator |
|---|---|
| `AntiDeSitterCosmicCensorship` | Non-residuality of data without smooth future crossing near empty AdS (814 lines, full Lorentzian geometry) |
| `CosmicCensorship` | Simultaneous failure of weak+strong cosmic censorship in vacuum (737 lines) |
| `BlackHoleFormation` | Black hole formation + concealment of vacuum singularity (1246 lines) |
| `CauchyHorizonBranching` | Cauchy horizon branching |
| `NavierStokes` | Clay millennium: existence+smoothness (negated A,B; retained C,D) |
| `NavierStokesStableBlowup` / `NavierStokesPrescribedBlowup` / `NavierStokesAlternating` | NS blowup variants |
| `NavierStokesVelocity` / `NavierStokesViscosityPreparation` / `NavierStokesVorticityPreparation` | NS preparation lemmas |
| `StableNakedSingularities` | Stable naked singularities |
| `MultipleVacuumSingularities` | Multiple vacuum singularities |
| `VacuumWaveFocusing` | Vacuum wave focusing |
| `DefocusingNLS` | Defocusing NLS blowup |
| `WeakMTWGlobalSupport` | Weak MTW global support |
| `VlasovMaxwell` | Relativistic Vlasov-Maxwell |
| `YamabeFamily` | Yamabe problem family |

### Cluster E: Arithmetic Hierarchy / Computability

**Mechanism:** Algebraic complexity classes (VP/VNP/VF/VBP), choiceless polynomial time, Turing machines.

| Challenge | Core Operator |
|---|---|
| `ArithmeticHierarchy` | `VF ⊂ VBP ⊂ VP ⊂ VNP` strict inclusions over every field |
| `VPVNP` | `VP ≠ VNP` over every field |
| `ChoicelessPolynomialTime` | CPT separation: isomorphism-invariant query in P but not CPT-definable (560 lines) |
| `SubexponentialSAT` | Subexponential SAT algorithms |
| `SATComputability` / `SATSharpness` / `SATVariance` | SAT computability family |
| `OneTapeSpace` / `MultitapeWeakETH` / `LogspaceEquality` | Space complexity classes |
| `TypeSystemNormalization` | Type system normalization |
| `WitnessedChoice` | Witnessed choice principles |
| `MemoryPrecision` | Memory-precision tradeoffs |
| `TwoWayDeterminization` / `TwoWayComplementation` | Two-way automata |

### Cluster F: Algebraic Independence / Diophantine / L-functions

**Mechanism:** Transcendence degree, algebraic independence, L-function nonvanishing, Diophantine approximation.

| Challenge | Core Operator |
|---|---|
| `Schanuel` | Schanuel's conjecture: `trdeg Q(z_1..z_n, e^z_1..e^z_n) >= n` for Q-linearly independent z_i |
| `AlgebraicIndependenceExpPi` | `exp(beta)` and `pi` algebraically independent over Q-bar for nonzero algebraic beta |
| `AlgebraicIndependenceEPi` | `e + pi` and `e·pi` algebraically independent |
| `AbelianVarietyLFunctionNonvanishing` | Hasse-Weil L-function exists and is zero-free for Re(s)>1 |
| `FourExponentials` / `ComplexFourExponentials` | Four exponentials conjecture |
| `PadicSchanuel` / `PadicLogarithms` | p-adic Schanuel / logarithms |
| `EffectiveVojta` / `UnboundedVojta` / `TruncatedVojta` / `EffectiveZilberPink` | Vojta / Zilber-Pink effectiveness |
| `Beal` | Beal conjecture |
| `FermatLastTheorem` | FLT |
| `ClassicalABC` / `EffectiveABC` / `SharpHigherABC` | ABC conjecture family |
| `Catalan` | Catalan's constant irrationality |
| `PiExponent` / `PiPolynomialApproximation` | Irrationality exponent of pi |
| `ZagierMZV` | Zagier multiple zeta values |
| `RiemannZetaValues` | Riemann zeta values |
| `GrandRiemannHypothesis` / `ExtendedRiemannHypothesis` / `QuasiRiemannHypothesis` / `HeckeRiemannHypothesis` / `EllipticCurveRiemannHypothesis` | RH family |
| `BSD` / `StrongBSD` / `FCStrongBSD` / `FunctionFieldBSD` / `NumberFieldBSD` / `EquivariantBSDRank` / `ShaAV` / `ShaFiniteness` / `PrescribedSha` | BSD family |
| `BlochKato` / `KatoMainConjecture` | Bloch-Kato |
| `SatoTate` | Sato-Tate |
| `LanglandsFunctoriality` / `GlobalLanglandsGroup` / `UnramifiedFontaineMazur` | Langlands family |
| `GeneralizedRamanujan` / `StrongArtin` / `HarmonicArtin` / `HeckeArtin` / `ArtinCAT0` / `ArtinParabolicIntersections` | Artin/Ramanujan family |
| `MonodromyIndependence` / `WeightMonodromy` | Monodromy-weight |
| `DeligneDrinfeld` | Deligne-Drinfeld conjecture |
| `BogomolovPopInjectivity` | Bogomolov-Pop |
| `AbhyankarSathaye` | Abhyankar-Sathaye conjecture |
| `Nagata` | Nagata's conjecture |
| `TateDivisorsSurface` | Tate divisors on surfaces |
| `MaximalSeshadriConstants` | Seshadri constants |
| `LogKodairaFiberNegative` | Log Kodaira fiber negativity |

### Cluster G: Extremal Combinatorics / Ryser / Littlewood

**Mechanism:** Hypergraph covering, Ryser's conjecture, Littlewood polynomials, Ramsey theory, extremal set theory.

| Challenge | Core Operator |
|---|---|
| `BalancedRyser` | ∃ intersecting nonisolated (q+1)-partite hypergraph with cover number q+1 for all large primes q |
| `RyserCovering` | Ryser covering counterexample: r-partite intersecting hypergraph with matching number 1, cover number r |
| `RyserOddExtensions` | Ryser odd extensions |
| `AsymptoticallyMinimalLittlewood` | `∀η>0, ∃N₀, ∀N≥N₀, ∃ signing ε∈{-1,1}^N` with `‖∑εₖzᵏ‖∞ ≤ (1+η)√N` on `\|z\|=1` |
| `LittlewoodFiniteFlatness` | Littlewood finite flatness |
| `Sunflower` | Sunflower lemma bounds |
| `RamseyFive` / `CycleCliqueRamsey` / `SharpLogRamsey` / `EuclideanRamsey*` | Ramsey family |
| `BorsukNine` | Borsuk number in dimension 9 |
| `EuclideanFiveColor` / `PlaneColoring` | Chromatic number of the plane |
| `HalvingLines` | Halving lines problem |
| `HeilbronnTriangle` | Heilbronn triangle problem |
| `PinnedDistances` | Pinned distances |
| `PlanarUnitDistances` | Planar unit distances |
| `ErdosReciprocal` / `ThorpFirstReciprocal` | Erdos reciprocal sum |
| `EgyptianFractions` / `ShortEgyptianFractions` | Egyptian fractions |
| `ContingencyTables` | Contingency table bounds |
| `FourRowPermanent` | 4-row permanent bounds |
| `PermanentCubic` | Permanent of cubic matrices |
| `TriangleRemoval` / `TriangleFace` | Triangle removal lemma |
| `SidorenkoCounterexample` | Sidorenko counterexample |
| `Saxl` | Saxl conjecture (representation theory / combinatorics) |
| `SecondKahnKalai` | Kahn-Kalai conjecture |
| `TalagrandExpectationThreshold` / `TalagrandDiscreteConvexity` | Talagrand conjectures |
| `SensitivitySeparation` | Sensitivity conjecture separation |
| `GotsmanLinial` | Gotsman-Linial conjecture |
| `VertexCover` / `IndependentSets` / `CliqueFreeLog` | Vertex cover / independent sets |
| `BipartiteCrossing` / `CompleteCrossing` | Crossing numbers |
| `MinUncut` / `OptimalMaxCut` | Max-cut / min-uncut |
| `UniqueGamesTheorem` | Unique games conjecture |
| `QuantitativeVanDerWaerden` | Quantitative van der Waerden |
| `Jacobsthal` / `JacobsthalImproved` | Jacobsthal function |
| `PrimeGaps` | Prime gaps |
| `TotientAsymptotic` / `TotientCompanionZero` | Totient asymptotics |
| `PowerFreeValues` | Power-free values of polynomials |
| `OstmannPrimes` / `OstmannComplete` | Ostmann systems |
| `DirichletSevenEighths` / `HeckeSevenEighths` | 7/8 zero-free region |
| `SiegelZeros` | Siegel zeros |
| `CriticalStripMass` | Critical strip mass |
| `PattersonFirstMoment` | Patterson first moment |
| `DukePrimeDegree` | Duke equidistribution prime degree |
| `JointDickman` | Joint Dickman distribution |
| `BenjaminiSchramm` | Benjamini-Schramm convergence |
| `CayleyPercolation` / `CriticalPercolation` | Percolation |
| `PlanarFirstPassage` | First-passage percolation |
| `DirectionalWalk` / `DirectionalBallisticity` | Directional transience/ballisticity |
| `IrrationalRotation` | Irrational rotation |
| `StandardMapComponents` / `StandardMapEntropy` / `StandardMapLyapunov` | Standard map dynamics |
| `ThreeTorus` | Three-torus dynamics |
| `Rokhlin` | Rokhlin's conjecture |
| `SmoothObstruction` | Smooth obstruction |
| `C1EntropyCounterexample` | C1 entropy counterexample |
| `IrrationalTriangleBilliard` | Irrational triangle billiards |

---

## 3. Statement-Hygiene Subtleties

### 3.1 Quantifier Order Risks

| Challenge | Subtlety | Risk |
|---|---|---|
| `AsymptoticallyMinimalLittlewood` | `∀η>0, ∃N₀, ∀N≥N₀, ∃ε, ∀z`. The signing ε depends on N but must work for ALL z on the circle simultaneously. | **HIGH**: The `∀z` after `∃ε` means a single signing must control the entire circle. Easy to accidentally swap to `∀z, ∃ε` which is trivially true by choosing ε per z. |
| `BalancedRyser` | `∃q₀, ∀q≥q₀ prime, ∃H`. The hypergraph H depends on q. | **MEDIUM**: Standard "eventually for all primes" pattern. Ensure q₀ is explicit or at least well-defined. |
| `StrongThinTree` | `∃C>0, ∀k≥1, ∀n≥2, ∀G k-edge-connected, ∃T`. C is universal, T depends on G. | **LOW**: Standard "universal constant" pattern. Well-posed. |
| `AlgorithmicThinTrees` | `∃C>0, ∃M, ∃a,d>0, ∀x valid`. Machine M and polynomials a,d are universal. | **MEDIUM**: The machine model (CurrentKS) is custom-defined. Ensure the encoding is surjective onto valid inputs. |
| `AmplitudeDamping` | `holevo γ ν n = n * holevo γ ν 1`. Additivity claimed for ALL n>=1. | **HIGH**: Holevo additivity is a deep open problem in general. The claim that it holds for generalized amplitude damping channels is a major result. Verify the channel parameterization covers all cases. |
| `ArithmeticHierarchy` | `VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F`. Strict inclusions over EVERY field F. | **HIGH**: Strictness of VP vs VNP is open in general (equivalent to VP!=VNP). Claiming it over EVERY field is extremely strong. |

### 3.2 Vacuity Risks

| Challenge | Subtlety | Risk |
|---|---|---|
| `BallPacking` | `HasPacking n k R r <-> PackingInequalities n k R r` for n>=3, k>=1. | **MEDIUM**: The `<->` is strong. The `<-` direction (sufficiency) requires constructing symplectic embeddings. For k=1, `PackingInequalities` reduces to `r₀ < R` which is trivial. Check edge cases. |
| `DimensionTenChannel` | `∃ Θ` on `Fin 21`. Specific dimension 21. | **LOW**: Explicit dimension. No vacuity risk. |
| `ArnoldCounterexample` | `(fixedSet φ).encard = 3 ∧ (3:ℕ∞) < 4 ∧ 4 ≤ criticalNumber` | **MEDIUM**: The `(3:ℕ∞) < 4` is trivially true in ℕ∞. The real content is `4 ≤ criticalNumber` (every smooth function on Q₃ has >=4 critical points) and the existence of φ with exactly 3 fixed points. |
| `CoveringDensity` | `OptimalOrder` uses `ℝ≥0∞` (extended nonnegative reals). | **MEDIUM**: Using ENNReal means infinite densities are possible. The `orderBounds` uses `ENNReal.ofReal` which maps finite reals into ENNReal. Ensure the bounds actually force finiteness. |

### 3.3 Non-Standard Definitions

| Challenge | Subtlety |
|---|---|
| `AlgorithmicThinTrees` | Custom `CurrentKS.Machine` stack machine model. The `frame` encoding and `headsCode` are non-standard. The machine table is indexed by `3^stackCount * q + headsCode` which is a specific encoding choice. |
| `AntiDeSitterCosmicCensorship` | Uses `module` keyword (Lean 4.20+ module system) and `run_cmd Lean.modifyEnv` to clear auxiliary lemmas. Custom `Mfd` manifold definition with `OpenPartialHomeomorph` charts. |
| `AbelianVarietyLFunctionNonvanishing` | Uses `module` keyword. Custom `Points` structure for group schemes with `attribute [-instance]` directives to manage typeclass diamonds. |
| `ChoicelessPolynomialTime` | Custom `HF` (hereditarily finite sets) model with quotient-based equality. Custom `FullCPT` programming language with `Term`/`Rule` inductives. |
| `NavierStokes` | Adapted from Formal Conjectures. Uses `derivWithin` relative to `Set.Ici 0` for time derivative. Negates clauses (A) and (B) of the Clay statement. |
| `AmplitudeDamping` | `entropy` defined via `cfc Real.negMulLog` (continuous functional calculus). `holevo` uses `sSup` over all ensembles. `capacity` uses `sSup` over achievable rates. |

### 3.4 Axiom Hygiene

- **Zero custom `axiom` declarations** across all 504 files. Clean.
- All JSON files declare exactly `["propext", "Quot.sound", "Classical.choice"]` as permitted axioms, the standard Lean 3 classical axioms.
- 27 files have `enable_nanoda: true` (nearly all in MathematicalPhysics/NumberTheory, the heaviest formalization targets).
- 10 files are missing the `enable_nanoda` field entirely (schema drift).

---

## 4. Top 8 Highest-EV Prover Targets

Ranked by (a) exact operator match to existing formalisation efforts, (b) finite-dimensional shadow verifiability, (c) statement hygiene (low vacuity/quantifier risk), (d) strategic value.

| Rank | Challenge | EV Rationale |
|---|---|---|
| 1 | **`AsymptoticallyMinimalLittlewood`** | Exact polynomial norm operator. Finite-dimensional shadow: for small N, brute-force all 2^N signings, compute exact sup-norm on rational points of unit circle using Fraction arithmetic. Clean quantifier structure. |
| 2 | **`BalancedRyser`** | Exact hypergraph covering operator. Finite shadow: for small q, enumerate all (q+1)x(q+1) partite hypergraphs, check intersecting+nonisolated+cover number. Pure combinatorial verification with int arithmetic. |
| 3 | **`StrongThinTree`** | Clean existential graph operator. Finite shadow: for small k-edge-connected multigraphs, find spanning tree satisfying cut bound. Direct graph kernel match. |
| 4 | **`BallPacking`** | Symplectic packing `<->` is a clean equivalence. Finite shadow: verify PackingInequalities for rational radii using Fraction arithmetic. The necessity direction (`->`) is the easier half. |
| 5 | **`AmplitudeDamping`** | Kraus operator contraction is finite-dimensional verifiable. Shadow: for 1-qubit channel, compute Kraus operators exactly with Fraction sqrt approximations, verify CPTP conditions and contraction. |
| 6 | **`ArithmeticHierarchy`** | `VF ⊂ VBP ⊂ VP ⊂ VNP`, foundational separation. Shadow: for small polynomial families, verify circuit/ABP/formula size bounds with exact int arithmetic. High strategic value despite difficulty. |
| 7 | **`AlgorithmicThinTrees`** | Algorithmic version of StrongThinTree. Shadow: implement the stack machine in Python, verify poly-time bound on small inputs. |
| 8 | **`CoveringDensity`** | `OptimalOrder` for covering densities. Shadow: for small dimensions, compute lattice covering density for simple lattices (Z^n, A_n, D_n) with exact Fraction arithmetic. |

**Honorable mentions:** `VPVNP` (cleaner than ArithmeticHierarchy but subset), `RyserCovering` (variant of BalancedRyser), `BallPackingNecessity` (easier one-directional version of BallPacking).

---

## 5. Hygiene Summary

| Check | Result |
|---|---|
| Custom `axiom` declarations | **0** (clean) |
| Actual `admit` tactics | **0** (clean; 12 comment-only matches) |
| `sorry` in challenge statements | 504/504 (expected, these are unproven challenges) |
| Permitted axioms uniformity | **100%**, all 504 JSONs declare exactly `[propext, Quot.sound, Classical.choice]` |
| `enable_nanoda` schema consistency | 27 true / 467 false / 10 missing |
| Files using `module` keyword (Lean 4.20+) | Present in heavy formalization targets (AntiDeSitterCosmicCensorship, AbelianVarietyLFunctionNonvanishing, CosmicCensorship, BlackHoleFormation, NavierStokes, Schanuel, AlgebraicIndependenceExpPi, etc.) |
| Largest file | `BlackHoleFormation.lean` (38,736 bytes, 1246 lines) |
| Smallest file | `AsymptoticallyMinimalLittlewood.lean` (625 bytes, 23 lines) |

---

*Generated by static analysis of `openai/math` Dec 31 snapshot (commit `a2bbc6fd`). All counts verified by automated parse. No `lake build` performed.*
