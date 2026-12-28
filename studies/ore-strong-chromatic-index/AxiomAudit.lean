import Lean
import OreStrong
open Lean Elab Command

/-- Check every constant whose name mentions `OreStrong` (including private auxiliaries):
the only axioms allowed are `propext` and `Quot.sound`. -/
elab "#audit_ore_strong" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound]
  let mut n := 0
  let mut thms := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : NameSet := {}
  for (nm, ci) in env.constants.toList do
    unless (nm.toString.splitOn "OreStrong").length > 1 do continue
    n := n + 1
    if ci matches .thmInfo _ then thms := thms + 1
    let axs ← liftCoreM <| collectAxioms nm
    for a in axs do used := used.insert a
    let off := axs.filter (fun a => !allowed.contains a)
    unless off.isEmpty do bad := bad.push (nm, off)
  if n == 0 then throwError "no OreStrong constants found"
  unless bad.isEmpty do
    throwError m!"axiom audit FAILED for {bad.size} constants: {bad.toList}"
  logInfo m!"axiom audit OK: {n} constants ({thms} theorems) mention OreStrong; axioms used: {used.toList}"

#audit_ore_strong

/-! Main theorems, printed one by one (a missing name is an error). -/
#print axioms OreStrong.summary
#print axioms OreStrong.summary_universal
#print axioms OreStrong.complete_exact
#print axioms OreStrong.K34_extremal
#print axioms OreStrong.lift4_extremal
#print axioms OreStrong.lift5_extremal
#print axioms OreStrong.lift6_extremal
#print axioms OreStrong.lift7_extremal
#print axioms OreStrong.lift7b_extremal
#print axioms OreStrong.lift7_free
#print axioms OreStrong.lift8_extremal
#print axioms OreStrong.lift9_extremal
#print axioms OreStrong.lift10_extremal
#print axioms OreStrong.L_simple
#print axioms OreStrong.L_bipartite
#print axioms OreStrong.L_length
#print axioms OreStrong.L_vertex_iff
#print axioms OreStrong.L_connected
#print axioms OreStrong.L_opposite_not_adj
#print axioms OreStrong.L_not_complete_bipartite
#print axioms OreStrong.L_hasFreePair
#print axioms OreStrong.L_ore_degree
#print axioms OreStrong.L_ore
#print axioms OreStrong.L_cover
#print axioms OreStrong.L_edgeSurj
#print axioms OreStrong.LColor_isStrong
#print axioms OreStrong.LColor_opposite
#print axioms OreStrong.L_colorable
#print axioms OreStrong.L_noThreeFree
#print axioms OreStrong.L_lower
#print axioms OreStrong.L_exact
#print axioms OreStrong.noncomplete_extremal_all_theta
#print axioms OreStrong.Ltheta_extremal
#print axioms OreStrong.IsCover.deg_eq
#print axioms OreStrong.IsCover.ore_le
#print axioms OreStrong.IsCover.ore_eq
#print axioms OreStrong.IsCover.edgeSurj_of_connected
#print axioms OreStrong.strong_coloring_pullback
#print axioms OreStrong.IsCover.strongColorable
#print axioms OreStrong.IsCover.bipartite
#print axioms OreStrong.IsCover.colorable_base
#print axioms OreStrong.IsCover.oreBound
#print axioms OreStrong.IsCover.oreBound_of_connected
#print axioms OreStrong.oreBound_needs_surj
#print axioms OreStrong.strongColorable_iff_fn
#print axioms OreStrong.complete_isCompleteBipartite
#print axioms OreStrong.IsCompleteBipartite.noTwoFree
