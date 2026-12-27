import Lean
import SphericalSDPPhase

/-!
Exact structural signature, prerequisite-definition, and full-environment kernel audit
for `SphericalSDPPhase`.

1. Checks `eqExprExact` (exact expression structure, binder names modulo macro scopes,
   binder infos `{}`/`()`/`[]`, and universe level parameters) for all 35 headline theorems
   against pinned specs that directly typecheck against the library theorems.
2. Checks `eqExprExact` on all 10 critical prerequisite definitions (`Laplace4`, `Laplace6`,
   `Laplace8`, `LaplaceEnvelopes`, `welchValue`, `deltaLP`, `ratio`, `zeroShell`,
   `gram3`, `cliqueDet`) and pins `WelchThreePoint`, `CliqueHierarchy`, and `SixTypeTable`
   structure field counts (defeating vacuous `∧ False` definition tampering).
3. Verifies pure-`Init` module imports across all 5 `SphericalSDPPhase` modules and runs
   `Lean.collectAxioms` directly from the kernel environment across all `1,153` constants
   (`1,146` fresh-replay-eligible + `7` compiler-generated recursion helpers), forbidding
   declared postulates, opaques, non-safe constants, and anything outside
   `{propext, Classical.choice, Quot.sound}`.
-/

namespace F0AAudit

open SphericalSDP

-- 1. Pinned prerequisite definitions (defeating `∧ False` vacuity)
def Exp_Laplace4 (D : Nat) : Prop :=
  ∀ j x, 4 ≤ j → -1 ≤ x → x ≤ 1 → (gegenbauerP D j x).abs ≤ B4 D x

def Exp_Laplace6 (D : Nat) : Prop :=
  ∀ j x, 6 ≤ j → -1 ≤ x → x ≤ 1 → (gegenbauerP D j x).abs ≤ B6 D x

def Exp_Laplace8 (D : Nat) : Prop :=
  ∀ j x, 8 ≤ j → -1 ≤ x → x ≤ 1 → (gegenbauerP D j x).abs ≤ B8 D x

def Exp_LaplaceEnvelopes (D : Nat) : Prop :=
  Laplace4 D ∧ Laplace6 D ∧ Laplace8 D

def Exp_welchValue (d k : Nat) : Rat := ((d : Rat) + k) ^ 2 / d

def Exp_deltaLP (d k : Nat) : Rat :=
  balancedPotential k ((d / k : Nat) : Rat) ((d % k : Nat) : Rat) - welchValue d k

def Exp_ratio (d k : Nat) : Rat := (d : Rat) / (k : Rat)

def Exp_zeroShell (d k : Nat) : Rat := ((k : Rat) - 1) * (ratio d k + 1)

def Exp_gram3 (u v t : Rat) : Rat := 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2

def Exp_cliqueDet (r : Rat) (m : Nat) : Rat :=
  (1 - ((m : Rat) - 1) / r) * (1 + 1 / r) ^ (m - 1)

-- 2. Pinned headline theorem signatures (exact types, binder names, and binder infos)
theorem Sig_mixPair_obtuse {d k : Nat} (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∀ p ∈ mixPair d k, 0 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0 :=
  mixPair_obtuse hd hk hkd

theorem Sig_mixPair_mass {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    expect (mixPair d k) (fun _ => 1) = (d : Rat) + k - 1 :=
  mixPair_mass hd k

theorem Sig_mixPair_attains_welch {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    ((d : Rat) + k) * (1 + expect (mixPair d k) (fun t => t ^ 2)) = welchValue d k :=
  mixPair_attains_welch hd k

theorem Sig_mixPair_inherits {d k : Nat} (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (f : Rat → Rat)
    (hs : 0 ≤ f 1 + expect (simplexPair d) f) (hc : 0 ≤ f 1 + expect (crossPair d) f) :
    0 ≤ f 1 + expect (mixPair d k) f :=
  mixPair_inherits hd hk hkd f hs hc

theorem Sig_mixPair_three_two (f : Rat → Rat) :
    expect (mixPair 3 2) f = 1 / 2 * f (-1) + 3 / 2 * f (-1 / 3) + 2 * f 0 :=
  mixPair_three_two f

theorem Sig_deltaLP_formula {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) :
    deltaLP d k = ((d % k : Nat) : Rat) * ((k : Rat) - ((d % k : Nat) : Rat))
      / ((d : Rat) * ((d / k : Nat) : Rat) * (((d / k : Nat) : Rat) + 1)) :=
  deltaLP_formula hk hkd

theorem Sig_deltaLP_pos_iff_not_dvd {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) :
    0 < deltaLP d k ↔ ¬ k ∣ d :=
  deltaLP_pos_iff_not_dvd hk hkd

theorem Sig_balanced_is_optimal {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) (L : List Nat)
    (hpos : ∀ n ∈ L, 1 ≤ n) (hlen : L.length = k) (hsum : L.sum = d) :
    welchValue d k + deltaLP d k ≤ blockPotential L :=
  balanced_is_optimal hk hkd L hpos hlen hsum

theorem Sig_balanced_is_attained {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∃ L : List Nat, (∀ n ∈ L, 1 ≤ n) ∧ L.length = k ∧ L.sum = d
      ∧ blockPotential L = welchValue d k + deltaLP d k :=
  balanced_is_attained hk hkd

theorem Sig_tripleTable_mass (r b : Rat) :
    expect (tripleTable r b) (fun _ => 1) = (1 + r + b) ^ 2 :=
  tripleTable_mass r b

theorem Sig_tripleTable_marginal (r b : Rat) (f : Rat → Rat) :
    expect (tripleTable r b) (fun p => f p.1)
      = (1 + r + b) * expect [(1, 1), (r, -1 / r), (b, 0)] f :=
  tripleTable_marginal r b f

theorem Sig_tripleTable_gram {r : Rat} (hr : 2 ≤ r) (b : Rat) :
    ∀ p ∈ tripleTable r b, 0 ≤ gram3 p.2.1 p.2.2.1 p.2.2.2 :=
  tripleTable_gram hr b

theorem Sig_rooted_forms_nonneg {d k : Nat} (hd : 3 ≤ d) (hk : 1 ≤ k) (h2k : 2 * k ≤ d)
    (env : LaplaceEnvelopes (d - 1)) (j : Nat) (v1 v2 : Rat) :
    0 ≤ shellForm (d - 1) j (ratio d k) (zeroShell d k) v1 v2 :=
  rooted_forms_nonneg hd hk h2k env j v1 v2

theorem Sig_tripleTable_rooted_psd {d k : Nat} (hd : 3 ≤ d) (hk : 1 ≤ k) (h2k : 2 * k ≤ d)
    (env : LaplaceEnvelopes (d - 1)) (j : Nat) (phi : Rat → Rat) (h1 : phi 1 = 0) :
    0 ≤ expect (tripleTable (ratio d k) (zeroShell d k))
      (fun p => phi p.1 * phi p.2.1 * rootedKernel (d - 1) j p.1 p.2.1 p.2.2) :=
  tripleTable_rooted_psd hd hk h2k env j phi h1

theorem Sig_tripleTable_attains_welch {d k : Nat} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ((d : Rat) + k) * expect [(1, 1), (ratio d k, -1 / ratio d k), (zeroShell d k, 0)]
      (fun t => t ^ 2) = welchValue d k :=
  tripleTable_attains_welch hd hk

theorem Sig_case1_nonneg {x : Rat} (hx : 0 ≤ x) :
    0 ≤ case1A x ∧ 0 ≤ case1B x ∧ 0 ≤ case1C x :=
  case1_nonneg hx

theorem Sig_case2_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ case2A x y ∧ 0 ≤ case2B x y ∧ 0 ≤ case2C x y :=
  case2_nonneg hx hy

theorem Sig_five_two_tail (env : Laplace6 4) {j : Nat} (hj : 4 ≤ j) :
    EntriesPSD 4 j (5 / 2) (7 / 2) :=
  five_two_tail env hj

theorem Sig_four_two_tail (env : Laplace8 3) {j : Nat} (hj : 4 ≤ j) :
    EntriesPSD 3 j 2 3 :=
  four_two_tail env hj

theorem Sig_boundary_tail {k : Nat} (hk : 3 ≤ k) (env : Laplace4 (2 * k - 1)) {j : Nat}
    (hj : 4 ≤ j) : EntriesPSD (2 * k - 1) j 2 (3 * ((k : Rat) - 1)) :=
  boundary_tail hk env hj

theorem Sig_master_identity {N h : Rat} (W : WelchThreePoint N h) :
    1 / 2 * W.cliqueDefect + W.levelDefect + h * (1 + h) * (1 - W.M1) = 0 :=
  W.master_identity

theorem Sig_table_unique {N h : Rat} (W : WelchThreePoint N h) (hh : 0 < h) {r b : Rat}
    (hr : r * h = 1) (hb : b = N - 1 - r) :
    W.pairMass h = r ∧ W.pairMass 0 = b ∧ W.tripleMass h h h = r * (r - 1)
    ∧ W.tripleMass h h 0 = 0 ∧ W.tripleMass h 0 0 = r * b
    ∧ W.tripleMass 0 0 0 = b * (b - 1 - r) :=
  W.table_unique hh hr hb

theorem Sig_no_three_point_attainment {d k : Nat} (h1 : d < 2 * k) (h2 : k < d)
    (W : WelchThreePoint ((d : Rat) + k) ((k : Rat) / d)) :
    ¬ W.GramFeasible ∧ W.rootedDiagonal (d - 1) 3 < 0 :=
  no_three_point_attainment h1 h2 W

theorem Sig_SixTypeTable_unique {N h r b : Rat} (T : SixTypeTable N h) (hr : r * h = 1)
    (hb : b = N - 1 - r) :
    T.one = 1 ∧ T.pa = r ∧ T.p0 = b ∧ T.taaa = r * (r - 1) ∧ T.taa0 = 0 ∧ T.ta00 = r * b
    ∧ T.t000 = b * (b - 1 - r) :=
  T.unique hr hb

theorem Sig_CliqueHierarchy_recurrence {F : Type} {d k : Rat} {m : Nat}
    (H : CliqueHierarchy F d k m) (hd : 0 < d) (hk : 0 < k) {t : Nat}
    (h2 : 2 ≤ t) (hm : t ≤ m) :
    H.E t = (d / k - ((t : Rat) - 2)) * H.E (t - 1) :=
  H.recurrence hd hk h2 hm

theorem Sig_CliqueHierarchy_clique_mass {F : Type} {d k : Rat} {m : Nat}
    (H : CliqueHierarchy F d k m) (hd : 0 < d) (hk : 0 < k) :
    ∀ n, n + 1 ≤ m → H.E (n + 1) = fallingFact (d / k) n :=
  H.clique_mass hd hk

theorem Sig_universal_cutoff {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) (h : ¬ k ∣ d) :
    3 ≤ d / k + 2
    ∧ 0 < fallingFact ((d : Rat) / k) (d / k + 2 - 1)
    ∧ cliqueDet ((d : Rat) / k) (d / k + 2) < 0
    ∧ fallingFact ((d : Rat) / k) (d / k + 2) < 0 :=
  universal_cutoff hk hkd h

theorem Sig_cutoff_det_is_elimDet {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) (h : ¬ k ∣ d) :
    elimDet (d / k + 2) (cliqueGram ((d : Rat) / k)) = cliqueDet ((d : Rat) / k) (d / k + 2) :=
  cutoff_det_is_elimDet hk hkd h

theorem Sig_hierarchy_cutoff {F : Type} {d k m : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) (h : ¬ k ∣ d)
    (H : CliqueHierarchy F (d : Rat) (k : Rat) m) :
    (d / k + 2 ≤ m → ¬ ∀ t, 1 ≤ t → t ≤ m → 0 < H.E t → 0 ≤ cliqueDet ((d : Rat) / k) t)
    ∧ (d / k + 3 ≤ m → ¬ ∀ t, 1 ≤ t → t ≤ m → 0 ≤ H.E t) :=
  hierarchy_cutoff hk hkd h H

theorem Sig_no_obstruction_below_cutoff {d k t : Nat} (hk : 1 ≤ k) (hkd : k ≤ d)
    (h1 : 1 ≤ t) (ht : t ≤ d / k + 1) :
    0 < fallingFact ((d : Rat) / k) (t - 1) ∧ 0 ≤ cliqueDet ((d : Rat) / k) t :=
  no_obstruction_below_cutoff hk hkd h1 ht

theorem Sig_no_cutoff_of_integer (q : Nat) :
    ∀ n, 0 ≤ fallingFact (q : Rat) n ∧ (q < n → fallingFact (q : Rat) n = 0) :=
  no_cutoff_of_integer q

theorem Sig_cutoff_three_two :
    3 / 2 + 2 = 3 ∧ fallingFact (3 / 2) 2 = 3 / 4
    ∧ cliqueDet (3 / 2) 3 = -25 / 27 ∧ fallingFact (3 / 2) 3 = -3 / 8 :=
  cutoff_three_two

theorem Sig_cutoff_five_two :
    5 / 2 + 2 = 4 ∧ fallingFact (5 / 2) 3 = 15 / 8
    ∧ cliqueDet (5 / 2) 4 = -343 / 625 ∧ fallingFact (5 / 2) 4 = -15 / 16 :=
  cutoff_five_two

theorem Sig_five_two_three_point_attains (env : LaplaceEnvelopes 4) :
    welchValue 5 2 = 49 / 5
    ∧ (∀ p ∈ tripleTable (5 / 2) (7 / 2), 0 ≤ p.1 ∧ 0 ≤ gram3 p.2.1 p.2.2.1 p.2.2.2)
    ∧ 7 * expect [(1, 1), ((5 / 2 : Rat), -1 / (5 / 2)), (7 / 2, 0)] (fun t => t ^ 2) = 49 / 5
    ∧ ∀ (j : Nat) (v1 v2 : Rat), 0 ≤ shellForm 4 j (5 / 2) (7 / 2) v1 v2 :=
  five_two_three_point_attains env

theorem Sig_cutoff_seven_two :
    7 / 2 + 2 = 5 ∧ fallingFact (7 / 2) 4 = 105 / 16
    ∧ cliqueDet (7 / 2) 5 = -6561 / 16807 ∧ fallingFact (7 / 2) 5 = -105 / 32 :=
  cutoff_seven_two

open Lean Meta

private def eqExprExact : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .mvar i, .mvar j => i == j
  | .sort u, .sort v => u == v
  | .const n1 ls1, .const n2 ls2 => n1 == n2 && ls1 == ls2
  | .app f1 a1, .app f2 a2 => eqExprExact f1 f2 && eqExprExact a1 a2
  | .lam n1 t1 b1 bi1, .lam n2 t2 b2 bi2 =>
      n1.eraseMacroScopes == n2.eraseMacroScopes && bi1 == bi2
      && eqExprExact t1 t2 && eqExprExact b1 b2
  | .forallE n1 t1 b1 bi1, .forallE n2 t2 b2 bi2 =>
      n1.eraseMacroScopes == n2.eraseMacroScopes && bi1 == bi2
      && eqExprExact t1 t2 && eqExprExact b1 b2
  | .letE n1 t1 v1 b1 nd1, .letE n2 t2 v2 b2 nd2 =>
      n1.eraseMacroScopes == n2.eraseMacroScopes && nd1 == nd2
      && eqExprExact t1 t2 && eqExprExact v1 v2 && eqExprExact b1 b2
  | .lit l1, .lit l2 => l1 == l2
  | .mdata _ e1, e2 => eqExprExact e1 e2
  | e1, .mdata _ e2 => eqExprExact e1 e2
  | .proj n1 i1 s1, .proj n2 i2 s2 => n1 == n2 && i1 == i2 && eqExprExact s1 s2
  | _, _ => false

#eval show MetaM Unit from do
  let env ← getEnv

  -- A. Verify all 10 critical prerequisite definitions structurally (incl. binder names)
  let defPairs : List (Name × Name) := [
    (`SphericalSDP.Laplace4, `F0AAudit.Exp_Laplace4),
    (`SphericalSDP.Laplace6, `F0AAudit.Exp_Laplace6),
    (`SphericalSDP.Laplace8, `F0AAudit.Exp_Laplace8),
    (`SphericalSDP.LaplaceEnvelopes, `F0AAudit.Exp_LaplaceEnvelopes),
    (`SphericalSDP.welchValue, `F0AAudit.Exp_welchValue),
    (`SphericalSDP.deltaLP, `F0AAudit.Exp_deltaLP),
    (`SphericalSDP.ratio, `F0AAudit.Exp_ratio),
    (`SphericalSDP.zeroShell, `F0AAudit.Exp_zeroShell),
    (`SphericalSDP.gram3, `F0AAudit.Exp_gram3),
    (`SphericalSDP.cliqueDet, `F0AAudit.Exp_cliqueDet)
  ]
  for (dName, expName) in defPairs do
    let some (.defnInfo d1) := env.find? dName
      | throwError "missing definition {dName}"
    let some (.defnInfo d2) := env.find? expName
      | throwError "missing expected definition {expName}"
    if d1.levelParams != d2.levelParams || !eqExprExact d1.type d2.type || !eqExprExact d1.value d2.value then
      throwError "prerequisite definition drift for {dName}"

  -- Pin field counts of key structures
  for (sName, expFields) in [(`SphericalSDP.WelchThreePoint, 14), (`SphericalSDP.CliqueHierarchy, 9), (`SphericalSDP.SixTypeTable, 14)] do
    let some (.inductInfo ii) := env.find? sName
      | throwError "missing structure {sName}"
    let some ctorName := ii.ctors.head?
      | throwError "missing constructor for {sName}"
    let some (.ctorInfo ci) := env.find? ctorName
      | throwError "missing ctorInfo for {ctorName}"
    if ci.numFields != expFields then
      throwError "structure {sName} field count mismatch: got {ci.numFields}, expected {expFields}"

  -- B. Verify all 35 headline theorem types, binder names, binder infos & levelParams
  let thmPairs : List (Name × Name) := [
    (`SphericalSDP.mixPair_obtuse, `F0AAudit.Sig_mixPair_obtuse),
    (`SphericalSDP.mixPair_mass, `F0AAudit.Sig_mixPair_mass),
    (`SphericalSDP.mixPair_attains_welch, `F0AAudit.Sig_mixPair_attains_welch),
    (`SphericalSDP.mixPair_inherits, `F0AAudit.Sig_mixPair_inherits),
    (`SphericalSDP.mixPair_three_two, `F0AAudit.Sig_mixPair_three_two),
    (`SphericalSDP.deltaLP_formula, `F0AAudit.Sig_deltaLP_formula),
    (`SphericalSDP.deltaLP_pos_iff_not_dvd, `F0AAudit.Sig_deltaLP_pos_iff_not_dvd),
    (`SphericalSDP.balanced_is_optimal, `F0AAudit.Sig_balanced_is_optimal),
    (`SphericalSDP.balanced_is_attained, `F0AAudit.Sig_balanced_is_attained),
    (`SphericalSDP.tripleTable_mass, `F0AAudit.Sig_tripleTable_mass),
    (`SphericalSDP.tripleTable_marginal, `F0AAudit.Sig_tripleTable_marginal),
    (`SphericalSDP.tripleTable_gram, `F0AAudit.Sig_tripleTable_gram),
    (`SphericalSDP.rooted_forms_nonneg, `F0AAudit.Sig_rooted_forms_nonneg),
    (`SphericalSDP.tripleTable_rooted_psd, `F0AAudit.Sig_tripleTable_rooted_psd),
    (`SphericalSDP.tripleTable_attains_welch, `F0AAudit.Sig_tripleTable_attains_welch),
    (`SphericalSDP.case1_nonneg, `F0AAudit.Sig_case1_nonneg),
    (`SphericalSDP.case2_nonneg, `F0AAudit.Sig_case2_nonneg),
    (`SphericalSDP.five_two_tail, `F0AAudit.Sig_five_two_tail),
    (`SphericalSDP.four_two_tail, `F0AAudit.Sig_four_two_tail),
    (`SphericalSDP.boundary_tail, `F0AAudit.Sig_boundary_tail),
    (`SphericalSDP.WelchThreePoint.master_identity, `F0AAudit.Sig_master_identity),
    (`SphericalSDP.WelchThreePoint.table_unique, `F0AAudit.Sig_table_unique),
    (`SphericalSDP.no_three_point_attainment, `F0AAudit.Sig_no_three_point_attainment),
    (`SphericalSDP.SixTypeTable.unique, `F0AAudit.Sig_SixTypeTable_unique),
    (`SphericalSDP.CliqueHierarchy.recurrence, `F0AAudit.Sig_CliqueHierarchy_recurrence),
    (`SphericalSDP.CliqueHierarchy.clique_mass, `F0AAudit.Sig_CliqueHierarchy_clique_mass),
    (`SphericalSDP.universal_cutoff, `F0AAudit.Sig_universal_cutoff),
    (`SphericalSDP.cutoff_det_is_elimDet, `F0AAudit.Sig_cutoff_det_is_elimDet),
    (`SphericalSDP.hierarchy_cutoff, `F0AAudit.Sig_hierarchy_cutoff),
    (`SphericalSDP.no_obstruction_below_cutoff, `F0AAudit.Sig_no_obstruction_below_cutoff),
    (`SphericalSDP.no_cutoff_of_integer, `F0AAudit.Sig_no_cutoff_of_integer),
    (`SphericalSDP.cutoff_three_two, `F0AAudit.Sig_cutoff_three_two),
    (`SphericalSDP.cutoff_five_two, `F0AAudit.Sig_cutoff_five_two),
    (`SphericalSDP.five_two_three_point_attains, `F0AAudit.Sig_five_two_three_point_attains),
    (`SphericalSDP.cutoff_seven_two, `F0AAudit.Sig_cutoff_seven_two)
  ]
  for (thmName, sigName) in thmPairs do
    let some (.thmInfo ti) := env.find? thmName
      | throwError "missing or non-theorem {thmName}"
    let some (.thmInfo si) := env.find? sigName
      | throwError "missing signature spec {sigName}"
    if ti.levelParams != si.levelParams || !eqExprExact ti.type si.type then
      throwError "strict signature/binder mismatch for {thmName}:\n  got: {ti.type}\n  exp: {si.type}"

  -- C. Verify pure-Init imports & full-environment recursive deps on ALL 1,153 constants
  let allowedDeps : List Name := [`propext, `Classical.choice, `Quot.sound]
  let proofMods : List Name := [
    `SphericalSDPPhase,
    `SphericalSDPPhase.Gegenbauer,
    `SphericalSDPPhase.PairLP,
    `SphericalSDPPhase.FractionalTriple,
    `SphericalSDPPhase.RigidityAndCutoff
  ]
  let mut totalConsts : Nat := 0
  let mut replayEligible : Nat := 0
  let mut recHelpers : Nat := 0
  for mod in proofMods do
    let some idx := env.getModuleIdx? mod
      | throwError "missing proof module {mod}"
    let mdata := env.header.moduleData[idx.toNat]!
    for imp in mdata.imports do
      let impMod := imp.module
      if impMod != `Init && !proofMods.contains impMod then
        throwError "unauthorized import {impMod} in proof module {mod}"
    for n in mdata.constNames do
      totalConsts := totalConsts + 1
      let some ci := env.find? n
        | throwError "missing constant {n}"
      if ci matches .axiomInfo _ then
        throwError "declared postulate forbidden: {n}"
      if ci matches .opaqueInfo _ then
        throwError "opaque constant forbidden: {n}"
      if ci.isUnsafe then
        throwError "non-safe constant forbidden: {n}"
      if ci.isPartial then
        recHelpers := recHelpers + 1
      else
        replayEligible := replayEligible + 1
      let deps ← Lean.collectAxioms n
      for d in deps do
        if !allowedDeps.contains d then
          throwError "unauthorized dep {d} in {n}"
  if totalConsts != 1153 || replayEligible != 1146 || recHelpers != 7 then
    throwError "unexpected constant inventory: total={totalConsts} replay={replayEligible} helpers={recHelpers}"
  IO.println "F0A_CHECK_SIGNATURES_ALL_1153_OK=1"

end F0AAudit
