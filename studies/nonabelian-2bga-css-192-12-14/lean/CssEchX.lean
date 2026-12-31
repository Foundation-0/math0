prelude
import CssData

/-! Independent echelon rows in the HX row space and the forward kernel inclusion. -/

namespace CssCerts

theorem echX_good : goodEch echX pivX = true := by decide +kernel

theorem echXPairs_spec : echXPairs.all (fun p => xorMask hxRows p.2 == p.1) = true := by
  decide +kernel

theorem echX_len : echX.length = 90 := by decide +kernel

/-- every echelon row lies in the X check row space. -/
theorem echX_mem_rowspace (e : Nat) (he : e ∈ echX) : ∃ m, xorMask hxRows m = e := by
  rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
  exact ⟨p.2, beq_iff_eq.mp (List.all_eq_true.mp echXPairs_spec p hp)⟩

/-- the echelon rows are linearly independent over GF(2). -/
theorem echX_independent : ∀ (S : List Bool), S.length = echX.length → S.any id = true →
    xorSel echX S ≠ 0 :=
  fun S hl ha => indep_of_goodEch echX pivX S echX_good hl ha

/-- `rank HX ≥ 90`: ninety independent vectors in the X check row space. -/
theorem rankHX_ge_90 : ∃ (E : List Nat), E.length = 90 ∧
    (∀ e ∈ E, ∃ m, xorMask hxRows m = e) ∧
    ∀ (S : List Bool), S.length = E.length → S.any id = true → xorSel E S ≠ 0 :=
  ⟨echX, echX_len, echX_mem_rowspace, echX_independent⟩

theorem kerHX_imp_kerEchX (z : Nat) (h : ∀ r ∈ hxRows, dot 192 r z = false) :
    ∀ e ∈ echX, dot 192 e z = false := by
  intro e he
  rcases echX_mem_rowspace e he with ⟨m, hm⟩
  rw [← hm]
  exact dot_xorMask_false 192 z hxRows h m

end CssCerts
