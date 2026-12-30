prelude
import CssData
import CssBiorthogonal

/-! Independence modulo the check row spaces via two biorthogonal families. -/

namespace CssCerts

/-- dual witness for the X-logical combination selected by `m`. -/
def witX (m : Nat) : Nat := xorMask dualZ12 (lowBit m)

/-- dual witness for the Z-logical combination selected by `m`. -/
def witZ (m : Nat) : Nat := xorMask dualX12 (lowBit m)

theorem logX12_in_kerHZ : logX12.all (fun v => hzRows.all (fun r => dot 192 r v == false)) = true := by
  rw [dot192_eq]
  decide +kernel

theorem logZ12_in_kerHX : logZ12.all (fun v => hxRows.all (fun r => dot 192 r v == false)) = true := by
  rw [dot192_eq]
  decide +kernel

theorem dualZ12_in_kerHX : dualZ12.all (fun z => hxRows.all (fun r => dot 192 r z == false)) = true := by
  rw [dot192_eq]
  decide +kernel

theorem dualX12_in_kerHZ : dualX12.all (fun z => hzRows.all (fun r => dot 192 r z == false)) = true := by
  rw [dot192_eq]
  decide +kernel

theorem logX12_biorthogonal : biorthogonal (dot 192) logX12 dualZ12 = true := by
  rw [dot192_eq]
  decide +kernel

theorem logZ12_biorthogonal : biorthogonal (dot 192) logZ12 dualX12 = true := by
  rw [dot192_eq]
  decide +kernel

private theorem witness_spec (xs ys : List Nat) (hlen : xs.length = 12)
    (h : biorthogonal (dot 192) xs ys = true) :
    (List.range 4096).all (fun m =>
      if m == 0 then true else dot 192 (xorMask xs m) (xorMask ys (lowBit m)) == true) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  split
  · rfl
  · rename_i hne
    rw [dot_xorMask_biorthogonal 192 xs ys h, hlen]
    exact beq_iff_eq.mpr (dot_lowBit 12 m (List.mem_range.mp hm) (fun h0 => hne (beq_iff_eq.mpr h0)))

/-- for every nonempty combination `m < 2^12` of the twelve X-logicals, the dual
witness `witX m` pairs to `1` with the combination. -/
theorem witX_spec : (List.range 4096).all (fun m =>
    if m == 0 then true else dot 192 (xorMask logX12 m) (witX m) == true) = true := by
  exact witness_spec logX12 dualZ12 rfl logX12_biorthogonal

theorem witZ_spec : (List.range 4096).all (fun m =>
    if m == 0 then true else dot 192 (xorMask logZ12 m) (witZ m) == true) = true := by
  exact witness_spec logZ12 dualX12 rfl logZ12_biorthogonal

private theorem independent (checks xs ys : List Nat)
    (hker : ys.all (fun z => checks.all (fun r => dot 192 r z == false)) = true)
    (hspec : (List.range 4096).all (fun m =>
      if m == 0 then true else dot 192 (xorMask xs m) (xorMask ys (lowBit m)) == true) = true)
    (m : Nat) (hm : m < 4096) (hm0 : m ≠ 0) : ∀ m', xorMask checks m' ≠ xorMask xs m := by
  apply not_in_rowspace 192 (xorMask ys (lowBit m))
  · intro r hr
    apply dot_xorMask_false_right
    intro z hz
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hker z hz) r hr)
  · have h := List.all_eq_true.mp hspec m (List.mem_range.mpr hm)
    simpa [hm0] using h

/-- the twelve X-logicals are independent modulo the X check row space:
no nonempty combination lies in `rowspace HX`. -/
theorem logX12_independent (m m' : Nat) (hm : m < 4096) (hm0 : m ≠ 0)
    (h : xorMask hxRows m' = xorMask logX12 m) : False := by
  exact independent hxRows logX12 dualZ12 dualZ12_in_kerHX witX_spec m hm hm0 m' h

/-- the twelve Z-logicals are independent modulo the Z check row space. -/
theorem logZ12_independent (m m' : Nat) (hm : m < 4096) (hm0 : m ≠ 0)
    (h : xorMask hzRows m' = xorMask logZ12 m) : False := by
  exact independent hzRows logZ12 dualX12 dualX12_in_kerHZ witZ_spec m hm hm0 m' h

end CssCerts
