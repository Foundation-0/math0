/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace LoopedCircuitExact
namespace Cross

abbrev Grid (H W : Nat) := Fin H × Fin W

variable {H W : Nat} {α : Type}

/-- Flatten after transposing. -/
def idx (p : Grid H W) : Fin (W*H) :=
  ⟨p.1.val + H*p.2.val, by
    have h := Nat.mul_le_mul_left H p.2.isLt
    rw [Nat.mul_succ, Nat.mul_comm H W] at h
    omega⟩

def unidx (k : Fin (W*H)) : Grid H W :=
  have h : H > 0 := by
    by_cases e : H = 0
    · simp [e] at k
      exact Fin.elim0 k
    omega
  (⟨k.val % H, Nat.mod_lt _ h⟩, ⟨k.val / H, (Nat.div_lt_iff_lt_mul h).2 k.isLt⟩)

@[simp] theorem decode (p : Grid H W) : unidx (idx p) = p := by
  have h : 0 < H := Nat.zero_lt_of_lt p.1.isLt
  apply Prod.ext <;> apply Fin.ext
  · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt p.1.isLt)
  · simp [idx, unidx, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt p.1.isLt]

@[simp] theorem encode (k : Fin (W*H)) : idx (unidx k) = k :=
  Fin.ext (Nat.mod_add_div _ _)

def forward (x : Grid H W → α) (k : Fin (W*H)) := x (unidx k)
def backward_WH (y : Fin (W*H) → α) (p : Grid H W) := y (idx p)

/-- Read the input as H rows of W, transpose, flatten, then view as H by W.
The output slot k = row * W + col therefore reads (k % H) * W + k / H. -/
def wrongIdx (p : Grid H W) : Fin (W*H) :=
  let k := (idx p.swap).cast (Nat.mul_comm H W)
  (idx (unidx k).swap).cast (Nat.mul_comm H W)

def backward_HW (y : Fin (W*H) → α) (p : Grid H W) := y (wrongIdx p)

theorem square (y : Fin (H*H) → α) : backward_HW (H:=H) (W:=H) y = backward_WH y := by
  funext p
  have h : (idx p.swap).cast (Nat.mul_comm H H) = idx p.swap := rfl
  simp [backward_HW, wrongIdx, h, backward_WH]

/-- Encode each input by its transposed slot. Slot (0,1) should read H,
but the wrong stride reads W. -/
theorem rectangle (h : 2 ≤ H) (w : 2 ≤ W) (ne : H ≠ W) :
    ∃ x : Grid H W → Nat, backward_HW (forward x) ≠ x := by
  let p : Grid H W := (⟨0, by omega⟩, ⟨1, by omega⟩)
  refine ⟨fun a => (idx a).val, fun e => ne ?_⟩
  have he := congrFun e p
  simp only [backward_HW, forward, encode] at he
  simpa [wrongIdx, idx, unidx, p, Nat.mod_eq_of_lt (show 1 < H by omega),
    Nat.div_eq_of_lt (show 1 < H by omega)] using he.symm

/-- Enumerate each input cell once in scan order. -/
def cells (H W : Nat) := (List.finRange (W*H)).map (unidx (H:=H) (W:=W))

theorem enumeration : (cells H W).Nodup ∧ ∀ p : Grid H W, p ∈ cells H W := by
  constructor
  · apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp fun {a b} h e =>
      h (by simpa using congrArg idx e)
  · exact fun p => List.mem_map.mpr ⟨idx p, List.mem_finRange _, decode p⟩

def dot (l : List α) (x y : α → Int) := (l.map fun i => x i * y i).sum

theorem adjoint (x : Grid H W → Int) (y : Fin (W*H) → Int) :
    dot (List.finRange _) (forward x) y = dot (cells H W) x (backward_WH y) := by
  simp [dot, cells, List.map_map, Function.comp_def, forward, backward_WH]

end Cross
open Cross

theorem cross_scan_transpose_adjoint {H W : Nat} {α : Type}
    (x : Grid H W → α) (y : Fin (W*H) → α) :
    backward_WH (forward x) = x ∧ forward (backward_WH y) = y ∧
    (∀ a : Grid H W → Int, ∀ b : Fin (W*H) → Int,
      dot (List.finRange _) (forward a) b = dot (cells H W) a (backward_WH b)) ∧
    (H = W → backward_HW y = backward_WH y) ∧
    (2 ≤ H → 2 ≤ W → H ≠ W → ∃ z : Grid H W → Nat, backward_HW (forward z) ≠ z) := by
  refine ⟨?_, ?_, adjoint, ?_, rectangle⟩
  · funext p
    simp [forward, backward_WH]
  · funext k
    simp [forward, backward_WH]
  · rintro rfl
    exact square y

theorem wrong_stride_example :
    let x : Grid 2 3 → Nat := fun p => (idx p).val
    backward_HW (forward x) (0,1) = 3 ∧ backward_WH (forward x) (0,1) = 2 := by
  decide
end LoopedCircuitExact
