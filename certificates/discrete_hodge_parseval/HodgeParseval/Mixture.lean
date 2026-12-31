import HodgeParseval.Weighted

/-!
# Mixing kernels before or after dividing by row sums

Mix symmetric kernels first and divide once, and the result is self-adjoint for its own row
sums. Divide each kernel first and mix afterwards, and this can fail for every weight.
-/

namespace HodgeParseval

/-- The mixture `∑ r, w r B r`. -/
def mixture {n R : Nat} (w : Vec R) (B : Fin R → Mat n) : Mat n :=
  fun i j => sum fun r => w r * B r i j

/-- Mix first, then divide each row by its sum. -/
def mixThenNormalize {n R : Nat} (w : Vec R) (B : Fin R → Mat n) : Mat n :=
  fun i j => mixture w B i j / rowSum (mixture w B) i

/-- Divide each kernel by its row sums, then mix. -/
def normalizeThenMix {n R : Nat} (w : Vec R) (B : Fin R → Mat n) : Mat n :=
  fun i j => sum fun r => w r * (B r i j / rowSum (B r) i)

/-- The difference of the products around a triangle in its two directions. -/
def cycleGap {n : Nat} (A : Mat n) (i j k : Fin n) : Rat :=
  A i j * A j k * A k i - A i k * A k j * A j i

theorem mixture_symm {n R : Nat} (w : Vec R) {B : Fin R → Mat n} (hB : ∀ r, IsSymm (B r)) :
    IsSymm (mixture w B) := fun i j => sum_congr fun r => by rw [hB r i j]

theorem sum_pos {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (hp : ∃ i, 0 < f i) :
    0 < sum f := by
  obtain ⟨i, hi⟩ := hp
  have := le_sum f h i
  grind

theorem mixture_pos {n R : Nat} {w : Vec R} {B : Fin R → Mat n} (hB : ∀ r i j, 0 < B r i j)
    (hw : ∀ r, 0 ≤ w r) (hp : ∃ r, 0 < w r) (i j : Fin n) : 0 < mixture w B i j :=
  sum_pos (fun r => Rat.mul_nonneg (hw r) (Rat.le_of_lt (hB r i j)))
    (hp.elim fun r hr => ⟨r, Rat.mul_pos hr (hB r i j)⟩)

theorem rowSum_mixture_pos {n R : Nat} {w : Vec R} {B : Fin R → Mat n}
    (hB : ∀ r i j, 0 < B r i j) (hw : ∀ r, 0 ≤ w r) (hp : ∃ r, 0 < w r) (i : Fin n) :
    0 < rowSum (mixture w B) i :=
  sum_pos (fun j => Rat.le_of_lt (mixture_pos hB hw hp i j)) ⟨i, mixture_pos hB hw hp i i⟩

/-- **Mixing first keeps self-adjointness**, for the row sums of the mixture. Only nonzero
row sums are needed. -/
theorem mixThenNormalize_selfAdjoint {n R : Nat} {w : Vec R} {B : Fin R → Mat n}
    (hB : ∀ r, IsSymm (B r)) (hd : ∀ i, rowSum (mixture w B) i ≠ 0) :
    WSelfAdjoint (rowSum (mixture w B)) (mixThenNormalize w B) :=
  (wSelfAdjoint_iff _ _).mpr fun i j => by
    have h1 := hd i; have h2 := hd j; have h3 := mixture_symm w hB i j
    unfold mixThenNormalize; grind

/-- A weighted self-adjoint matrix has zero skew part. -/
theorem wskew_eq_zero {n : Nat} {d : Vec n} (hd : ∀ i, d i ≠ 0) {S : Mat n}
    (hS : WSelfAdjoint d S) (i j : Fin n) : wskew d S i j = 0 := by
  have h := (wSelfAdjoint_iff d S).mp hS i j
  have := hd i
  unfold wskew wadj; grind

/-- Self-adjointness for some nonzero weights balances every triangle. -/
theorem cycleGap_eq_zero {n : Nat} {d : Vec n} (hd : ∀ i, d i ≠ 0) {S : Mat n}
    (hS : WSelfAdjoint d S) (i j k : Fin n) : cycleGap S i j k = 0 := by
  have h := (wSelfAdjoint_iff d S).mp hS
  have h1 := h i j; have h2 := h j k; have h3 := h k i
  simp only at h1 h2 h3
  have hp : d i * d j * d k ≠ 0 := by
    intro e
    rcases Rat.mul_eq_zero.mp e with e | e
    · rcases Rat.mul_eq_zero.mp e with e | e
      · exact hd i e
      · exact hd j e
    · exact hd k e
  have e : d i * d j * d k * cycleGap S i j k = 0 := by
    unfold cycleGap
    have e1 : d i * d j * d k * (S i j * S j k * S k i) =
        (d i * S i j) * (d j * S j k) * (d k * S k i) := by grind
    have e2 : d i * d j * d k * (S i k * S k j * S j i) =
        (d j * S j i) * (d k * S k j) * (d i * S i k) := by grind
    have e3 : ∀ x y : Rat, d i * d j * d k * (x - y) =
        d i * d j * d k * x - d i * d j * d k * y := fun x y => by grind
    rw [e3, e1, e2, h1, h2, h3]; grind
  rcases Rat.mul_eq_zero.mp e with e | e
  · exact absurd e hp
  · exact e

/-- **Positive symmetric kernels, mixed first**: self-adjoint, no skew part, no cycle gap. -/
theorem mixThenNormalize_balanced {n R : Nat} {w : Vec R} {B : Fin R → Mat n}
    (hB : ∀ r, IsSymm (B r)) (hpos : ∀ r i j, 0 < B r i j) (hw : ∀ r, 0 ≤ w r)
    (hp : ∃ r, 0 < w r) :
    WSelfAdjoint (rowSum (mixture w B)) (mixThenNormalize w B) ∧
      (∀ i j, wskew (rowSum (mixture w B)) (mixThenNormalize w B) i j = 0) ∧
      ∀ i j k, cycleGap (mixThenNormalize w B) i j k = 0 := by
  have hd : ∀ i, rowSum (mixture w B) i ≠ 0 := fun i e => by
    have := rowSum_mixture_pos hpos hw hp i; grind
  have h := mixThenNormalize_selfAdjoint hB hd
  exact ⟨h, wskew_eq_zero hd h, cycleGap_eq_zero hd h⟩

/-- Two positive symmetric kernels on three sites. -/
def twoKernels : Fin 2 → Mat 3 := fun r i j =>
  if r = 0 then
    if i = 0 then if j = 0 then 4 else if j = 1 then 1 else 2
    else if i = 1 then if j = 0 then 1 else if j = 1 then 1 else 3
    else if j = 0 then 2 else if j = 1 then 3 else 1
  else
    if i = 0 then if j = 0 then 1 else if j = 1 then 3 else 2
    else if i = 1 then if j = 0 then 3 else if j = 1 then 4 else 1
    else if j = 0 then 2 else 1

/-- **Dividing first breaks it.** The same two kernels at equal shares have a positive cycle
gap, so no nonzero weights make the result self-adjoint. -/
theorem normalizeThenMix_unbalanced :
    (∀ r, IsSymm (twoKernels r)) ∧ (∀ r i j, 0 < twoKernels r i j) ∧
      0 < cycleGap (normalizeThenMix (fun _ => 1 / 2) twoKernels) 0 1 2 ∧
      ∀ d : Vec 3, (∀ i, d i ≠ 0) →
        ¬ WSelfAdjoint d (normalizeThenMix (fun _ => 1 / 2) twoKernels) := by
  have hg : 0 < cycleGap (normalizeThenMix (fun _ => 1 / 2) twoKernels) 0 1 2 := by
    decide +kernel
  refine ⟨by unfold IsSymm; decide +kernel, by decide +kernel, hg, fun d hd h => ?_⟩
  have := cycleGap_eq_zero hd h 0 1 2
  grind

end HodgeParseval
