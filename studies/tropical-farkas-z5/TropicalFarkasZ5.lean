import Init

namespace TropicalFarkasZ5

-- For finite valuations the least allowed row height is the largest
-- truncated difference. Columns are enumerated, rows may be arbitrary.
variable {I J : Type} (A : I → J → Nat) (c : J → Nat)

def base (i : I) : List J → Nat
  | [] => 0
  | j::js => max (c j - A i j) (base i js)

theorem base_le (i : I) (js : List J) (u : Nat) :
    base A c i js ≤ u ↔ ∀ j ∈ js, c j ≤ u + A i j := by
  induction js with
  | nil => simp [base]
  | cons j js ih =>
    simp only [base, Nat.max_le, ih, List.forall_mem_cons, Nat.sub_le_iff_le_add]

def cover (twice : Bool) (p : I → Prop) :=
  ∃ i, p i ∧ (twice = true → ∃ k, k ≠ i ∧ p k)

def feasible (js : List J) (twice : Bool) (x : I → Nat) :=
  (∀ i, ∀ j ∈ js, c j ≤ x i + A i j) ∧
  (∀ j ∈ js, cover twice fun i => x i + A i j = c j)

theorem alternative (js : List J) (twice : Bool) :
    (∃ x, feasible A c js twice x) ↔
    ¬ ∃ j ∈ js, ¬ cover twice (fun i => base A c i js + A i j = c j) := by
  have least (i : I) := (base_le A c i js _).mp (Nat.le_refl _)
  constructor
  · rintro ⟨x, hx, hit⟩ ⟨j,hj,bad⟩
    have keep (i : I) (h : x i + A i j = c j) : base A c i js + A i j = c j := by
      have := (base_le A c i js _).mpr (hx i)
      have := least i j hj
      omega
    obtain ⟨i,hi,h2⟩ := hit j hj
    apply bad
    refine ⟨i, keep i hi, fun t => ?_⟩
    obtain ⟨k,ne,hk⟩ := h2 t
    exact ⟨k,ne,keep k hk⟩
  · intro h
    refine ⟨fun i => base A c i js, least, fun j hj => ?_⟩
    exact Classical.byContradiction fun bad => h ⟨j,hj,bad⟩

theorem extraDigit :
    280182^2 + 1 = 40193 * 5^9 ∧ 40193 % 5 ≠ 0 ∧
    (102662389557^2 + 1) % 5^16 = 0 ∧
    (102662389557 - 280182) % 5^9 = 0 ∧
    (102662389557 - 280182) % 5^10 ≠ 0 ∧
    (102662389557 + 280182) % 5 ≠ 0 := by decide +kernel

#print axioms alternative
#print axioms extraDigit
end TropicalFarkasZ5
