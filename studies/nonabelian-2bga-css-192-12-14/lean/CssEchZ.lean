prelude
import CssData

/-! Independent echelon rows in the HZ row space and the forward kernel inclusion. -/

namespace CssCerts

theorem echZ_good : goodEch echZ pivZ = true := by decide +kernel

theorem echZPairs_spec : echZPairs.all (fun p => xorMask hzRows p.2 == p.1) = true := by
  decide +kernel

theorem echZ_len : echZ.length = 90 := by decide +kernel

/-- every echelon row lies in the Z check row space. -/
theorem echZ_mem_rowspace (e : Nat) (he : e ∈ echZ) : ∃ m, xorMask hzRows m = e := by
  rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
  exact ⟨p.2, beq_iff_eq.mp (List.all_eq_true.mp echZPairs_spec p hp)⟩

theorem echZ_independent : ∀ (S : List Bool), S.length = echZ.length → S.any id = true →
    xorSel echZ S ≠ 0 :=
  fun S hl ha => indep_of_goodEch echZ pivZ S echZ_good hl ha

/-- `rank HZ ≥ 90`: ninety independent vectors in the Z check row space. -/
theorem rankHZ_ge_90 : ∃ (E : List Nat), E.length = 90 ∧
    (∀ e ∈ E, ∃ m, xorMask hzRows m = e) ∧
    ∀ (S : List Bool), S.length = E.length → S.any id = true → xorSel E S ≠ 0 :=
  ⟨echZ, echZ_len, echZ_mem_rowspace, echZ_independent⟩

theorem kerHZ_imp_kerEchZ (z : Nat) (h : ∀ r ∈ hzRows, dot 192 r z = false) :
    ∀ e ∈ echZ, dot 192 e z = false := by
  intro e he
  rcases echZ_mem_rowspace e he with ⟨m, hm⟩
  rw [← hm]
  exact dot_xorMask_false 192 z hzRows h m

end CssCerts
