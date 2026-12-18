/-
  Erdos616And644.lean
  Zero-dependency Lean 4 formalization (leanprover/lean4:v4.36.0) of:
    1. Universal s-intersecting hypergraph transversal bound: (s - 1) * (t - 1) < r.
    2. Erdős Problem #616 (EHT91 local 3r-3 constraint):
       - Automatic 2-intersecting and 3-intersecting deduction (`erdos616_three_intersecting`).
       - Exact m=4 Farkas bound (`erdos616_m4_farkas_bound`): 3 * s + 2 * t ≤ r + 4
         (recovers EHT91 5 * t ≤ r + 4 AND closes 9 * s ≥ 10 * t at 16 * t ≤ 3 * r + 12).
       - Exact m=4 large-s bound (`erdos616_m4_large_s`): 4 * s ≤ r + 2.
       - Exact m=4 knife-edge triple bound (`erdos616_m4_triple_bound`): 3 * s + 2 * y ≤ r + 2.
       - Universal Helly-order Case B (`erdos616_universal_helly_caseB`) & Case A (`erdos616_universal_helly_caseA`) for ALL m ≥ 4.
       - Complete unconditional closure of ALL 4-intersecting hypergraphs (`erdos616_four_intersecting_closure`):
           11 * t ≤ 2 * r + 9  ((2r + 9)/11 < 3r/16 exactly when r > 144; the EHT91-type
           constructions with 16 * τ = 3 * r + 6 are not 4-intersecting, so this does not
           bound them).
       - Complement-Design Star Rigidity Theorem (`erdos616_complement_star_rigidity`) for all t ≥ 2.
    3. Erdős Problem #644 (EFKT92 / FKW99 property P(7, 2)):
       - Sharpened Fano Static Killing Lemma (`erdos644_fano_static_killing`):
           t ≤ card (E₀ ∪ E₁ ∪ E₂) / 2 + 1.
       - Theorem A (`erdos644_alpha_half_closure`): if every pair has 2 * |E ∩ E'| ≥ k,
           then t ≤ 3 * k / 4 + 1 (the constant 3/4 of the conjectured f(k,7) ~ 3k/4; a conjecture, not proved here).

  Complete machine-checked proofs in pure Init Lean 4 (standard foundational principles only).
-/

namespace Erdos616And644

/-! ### 0. Pure Core Lean 4 Helper Constructors & Well-Founded Minimum -/

def vec2 {α : Type} (a b : α) : Fin 2 → α := fun i =>
  match i.val with | 0 => a | _ => b

def vec7 {α : Type} (a b c d e f g : α) : Fin 7 → α := fun i =>
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

theorem exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ q, P q ∧ ∀ m, P m → q ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hm⟩ := hlt
      exact ih m hmn hm
    · refine ⟨n, hn, fun m hm => ?_⟩
      apply Classical.byContradiction; intro hgt
      exact hlt ⟨m, Nat.lt_of_not_ge hgt, hm⟩

theorem sq_sub_two (m : Nat) (hm : 4 ≤ m) :
    (m - 2) * (m - 2) = m * (m - 4) + 4 := by
  have hm4 : m = (m - 4) + 4 := by omega
  generalize m - 4 = k at hm4 ⊢
  subst hm4
  have h1 : k + 4 - 2 = k + 2 := by omega
  rw [h1]
  calc (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    _ = (k + 4) * k + 4 := by rw [Nat.add_mul]

theorem halg_caseB (m q : Nat) (hm : 4 ≤ m) :
    2 * (m - 3) * q + (m - 2) * (2 * (m - 2) * q) =
    2 * (m - 1) * q + (m * (m - 4) + 2) * (2 * q) := by
  have hm4 : m = (m - 4) + 4 := by omega
  generalize m - 4 = k at hm4 ⊢
  subst hm4
  have h1' : k + 4 - 3 = k + 1 := by omega
  have h2' : k + 4 - 2 = k + 2 := by omega
  have h3' : k + 4 - 1 = k + 3 := by omega
  rw [h1', h2', h3']
  have hL : 2 * (k + 1) * q + (k + 2) * (2 * (k + 2) * q) = (2 * k * k + 10 * k + 10) * q := by
    have hmul : (k + 2) * (2 * (k + 2) * q) = (2 * k * k + 8 * k + 8) * q := by
      calc (k + 2) * (2 * (k + 2) * q)
          = ((k + 2) * (2 * (k + 2))) * q := by rw [← Nat.mul_assoc]
        _ = (2 * k * k + 8 * k + 8) * q := by
            congr 1
            calc (k + 2) * (2 * (k + 2))
                = (k + 2) * (2 * k + 4) := by rw [Nat.mul_add]
              _ = k * (2 * k + 4) + 2 * (2 * k + 4) := by rw [Nat.add_mul]
              _ = (k * (2 * k) + k * 4) + (2 * (2 * k) + 8) := by rw [Nat.mul_add, Nat.mul_add]
              _ = 2 * k * k + 8 * k + 8 := by
                  have : k * (2 * k) = 2 * k * k := by rw [← Nat.mul_assoc, Nat.mul_comm k 2]
                  omega
    rw [hmul, ← Nat.add_mul]
    congr 1; omega
  have hR : 2 * (k + 3) * q + ((k + 4) * k + 2) * (2 * q) = (2 * k * k + 10 * k + 10) * q := by
    have hmul : ((k + 4) * k + 2) * (2 * q) = (2 * k * k + 8 * k + 4) * q := by
      calc ((k + 4) * k + 2) * (2 * q)
          = (((k + 4) * k + 2) * 2) * q := by rw [← Nat.mul_assoc]
        _ = (2 * k * k + 8 * k + 4) * q := by
            congr 1
            calc ((k + 4) * k + 2) * 2
                = (k * k + 4 * k + 2) * 2 := by rw [Nat.add_mul k 4 k]
              _ = (k * k) * 2 + (4 * k) * 2 + 4 := by rw [Nat.add_mul, Nat.add_mul]
              _ = 2 * k * k + 8 * k + 4 := by
                  have : (k * k) * 2 = 2 * k * k := by rw [Nat.mul_comm (k * k) 2, ← Nat.mul_assoc]
                  omega
    rw [hmul, ← Nat.add_mul]
    congr 1; omega
  rw [hL, hR]

theorem hquad_caseA (m : Nat) (hm : 4 ≤ m) :
    (m - 2) * 2 ≤ 2 * (m - 1) * (m - 3) := by
  have hm4 : m = (m - 4) + 4 := by omega
  generalize m - 4 = k at hm4 ⊢
  subst hm4
  have h1 : k + 4 - 2 = k + 2 := by omega
  have h2 : k + 4 - 1 = k + 3 := by omega
  have h3 : k + 4 - 3 = k + 1 := by omega
  rw [h1, h2, h3]
  have : 2 * (k + 3) * (k + 1) = 2 * k * k + 8 * k + 6 := by
    calc 2 * (k + 3) * (k + 1)
        = (2 * k + 6) * (k + 1) := by rw [Nat.mul_add 2 k 3]
      _ = (2 * k + 6) * k + (2 * k + 6) * 1 := by rw [Nat.mul_add]
      _ = 2 * k * k + 6 * k + (2 * k + 6) := by rw [Nat.add_mul, Nat.mul_one]
      _ = 2 * k * k + 8 * k + 6 := by omega
  omega

/-! ### 1. Finite-set summation and cardinality over `Fin n` -/

abbrev Subset (n : Nat) := Fin n → Bool

def ind (b : Bool) : Nat := if b then 1 else 0

def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

theorem listSum_le {α : Type} {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    ∀ l : List α, listSum f l ≤ listSum g l
  | [] => Nat.le_refl 0
  | x :: xs => Nat.add_le_add (h x) (listSum_le h xs)

theorem listSum_congr {α : Type} {f g : α → Nat} (h : ∀ x, f x = g x) :
    ∀ l : List α, listSum f l = listSum g l
  | [] => rfl
  | x :: xs => by
    simp only [listSum, h x, listSum_congr h xs]

theorem listSum_congr_mem {α : Type} {f g : α → Nat} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → listSum f l = listSum g l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [listSum]
    rw [h x (List.mem_cons_self ..), listSum_congr_mem xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, listSum (fun x => f x + g x) l = listSum f l + listSum g l
  | [] => rfl
  | x :: xs => by
    simp only [listSum, listSum_add f g xs]
    omega

theorem listSum_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    ∀ l : List α, listSum (fun x => c * f x) l = c * listSum f l
  | [] => by simp [listSum]
  | x :: xs => by
    simp only [listSum, listSum_mul_left c f xs, Nat.mul_add]

theorem listSum_zero {α : Type} : ∀ l : List α, listSum (fun _ => 0) l = 0
  | [] => rfl
  | _ :: xs => by simp [listSum, listSum_zero xs]

theorem listSum_append {α : Type} (f : α → Nat) :
    ∀ (l₁ l₂ : List α), listSum f (l₁ ++ l₂) = listSum f l₁ + listSum f l₂
  | [], l₂ => by simp [listSum]
  | x :: xs, l₂ => by simp [listSum, listSum_append f xs l₂]; omega

theorem listSum_map {α β : Type} (f : β → Nat) (g : α → β) :
    ∀ l : List α, listSum f (l.map g) = listSum (fun x => f (g x)) l
  | [] => rfl
  | x :: xs => by simp [listSum, listSum_map f g xs]

theorem filter_ne_two_length {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    ∀ (l : List α), l.Nodup →
      (l.filter (fun i => decide (i ≠ a) && decide (i ≠ b))).length +
        (if a ∈ l then 1 else 0) + (if b ∈ l then 1 else 0) = l.length
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := filter_ne_two_length a b hab xs hnd.2
    have hmem : ∀ y : α, (if y ∈ x :: xs then 1 else 0) =
        if y = x then 1 else (if y ∈ xs then 1 else 0) := by
      intro y; by_cases hy : y = x <;> simp [List.mem_cons, hy]
    rw [List.filter_cons, List.length_cons, hmem a, hmem b]
    by_cases hxa : x = a
    · subst hxa
      have h1 : (if x = x then 1 else if x ∈ xs then 1 else 0) = 1 := by simp
      have h2 : (if b = x then 1 else if b ∈ xs then 1 else 0) = (if b ∈ xs then 1 else 0) := by simp [hab.symm]
      have h3 : (decide (x ≠ x) && decide (x ≠ b)) = false := by simp
      have h4 : (if x ∈ xs then 1 else 0) = 0 := by simp [hnd.1]
      rw [h1, h2, h3]; rw [h4] at ih; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · by_cases hxb : x = b
      · subst hxb
        have h1 : (if a = x then 1 else if a ∈ xs then 1 else 0) = (if a ∈ xs then 1 else 0) := by simp [Ne.symm hxa]
        have h2 : (if x = x then 1 else if x ∈ xs then 1 else 0) = 1 := by simp
        have h3 : (decide (x ≠ a) && decide (x ≠ x)) = false := by simp
        have h4 : (if x ∈ xs then 1 else 0) = 0 := by simp [hnd.1]
        rw [h1, h2, h3]; rw [h4] at ih; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have h1 : (if a = x then 1 else if a ∈ xs then 1 else 0) = (if a ∈ xs then 1 else 0) := by simp [Ne.symm hxa]
        have h2 : (if b = x then 1 else if b ∈ xs then 1 else 0) = (if b ∈ xs then 1 else 0) := by simp [Ne.symm hxb]
        have h3 : (decide (x ≠ a) && decide (x ≠ b)) = true := by simp [hxa, hxb]
        rw [h1, h2, h3]; simp only [↓reduceIte, List.length_cons]; omega

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  listSum f (List.finRange n)

def card {n : Nat} (A : Subset n) : Nat :=
  sumFin (fun v => ind (A v))

def inter {n : Nat} (A B : Subset n) : Subset n :=
  fun v => A v && B v

def union {n : Nat} (A B : Subset n) : Subset n :=
  fun v => A v || B v

def sdiff {n : Nat} (A B : Subset n) : Subset n :=
  fun v => A v && !B v

def compl {n : Nat} (A : Subset n) : Subset n :=
  fun v => !A v

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ v, f v ≤ g v) :
    sumFin f ≤ sumFin g :=
  listSum_le h (List.finRange n)

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ v, f v = g v) :
    sumFin f = sumFin g :=
  listSum_congr h (List.finRange n)

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun v => f v + g v) = sumFin f + sumFin g :=
  listSum_add f g (List.finRange n)

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun v => c * f v) = c * sumFin f :=
  listSum_mul_left c f (List.finRange n)

theorem card_le_of_subset {n : Nat} {A B : Subset n} (h : ∀ v, A v = true → B v = true) :
    card A ≤ card B := by
  apply sumFin_le
  intro v
  cases hA : A v with
  | false => simp [ind]
  | true => simp [ind, h v hA]

theorem card_congr {n : Nat} {A B : Subset n} (h : ∀ v, A v = B v) :
    card A = card B := by
  unfold card
  exact sumFin_congr (fun v => by rw [h v])

theorem card_inter_add_union {n : Nat} (A B : Subset n) :
    card (inter A B) + card (union A B) = card A + card B := by
  unfold card inter union
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro v
  cases A v <;> cases B v <;> rfl

theorem card_sdiff_add_inter {n : Nat} (A B : Subset n) :
    card (sdiff A B) + card (inter A B) = card A := by
  unfold card sdiff inter
  rw [← sumFin_add]
  apply sumFin_congr
  intro v
  cases A v <;> cases B v <;> rfl

theorem card_add_compl {n : Nat} (A : Subset n) :
    card A + card (compl A) = n := by
  unfold card compl
  rw [← sumFin_add]
  have h1 : sumFin (fun _ : Fin n => 1) = n := by
    have hones : ∀ (l : List (Fin n)), listSum (fun _ => 1) l = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ xs ih => simp [listSum, ih]; omega
    unfold sumFin
    rw [hones, List.length_finRange]
  rw [sumFin_congr (g := fun _ => 1) (fun v => by cases A v <;> rfl)]
  exact h1

theorem card_pos_of_mem {n : Nat} (A : Subset n) (v : Fin n) (hv : A v = true) :
    1 ≤ card A := by
  have h : ∀ (l : List (Fin n)), v ∈ l → 1 ≤ listSum (fun u => ind (A u)) l := by
    intro l
    induction l with
    | nil => intro hm; cases hm
    | cons x xs ih =>
      intro hm
      simp only [listSum]
      rcases List.mem_cons.mp hm with rfl | hrest
      · simp [ind, hv]
      · have := ih hrest; omega
  exact h (List.finRange n) (List.mem_finRange v)

theorem exists_mem_of_card_pos {n : Nat} (A : Subset n) (h : 0 < card A) :
    ∃ v : Fin n, A v = true := by
  apply Classical.byContradiction; intro hnone
  have hzero : ∀ v : Fin n, ind (A v) = 0 := by
    intro v
    cases hA : A v with
    | false => rfl
    | true => exact absurd ⟨v, hA⟩ hnone
  have hc0 : card A = 0 := by
    unfold card sumFin
    rw [listSum_congr hzero, listSum_zero]
  omega

/-! ### 2. Exact splitting / subset extraction via `List.finRange` -/

theorem listSum_ind_eq_countP {α : Type} (p : α → Bool) :
    ∀ l : List α, listSum (fun x => ind (p x)) l = l.countP p
  | [] => rfl
  | x :: xs => by
    simp only [listSum, List.countP_cons, listSum_ind_eq_countP p xs]
    cases p x <;> simp [ind] <;> omega

theorem card_eq_filter_length {n : Nat} (A : Subset n) :
    card A = ((List.finRange n).filter A).length := by
  unfold card sumFin
  rw [listSum_ind_eq_countP, List.countP_eq_length_filter]

theorem card_singleton {n : Nat} (x : Fin n) :
    card (fun v : Fin n => decide (v = x)) = 1 := by
  rw [card_eq_filter_length]
  have h1 : ∀ (l : List (Fin n)), l.Nodup →
      (l.filter (fun v => decide (v = x))).length = if x ∈ l then 1 else 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons z zs ihz =>
      intro hnd; rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.mem_cons]
      by_cases hzx : z = x
      · subst hzx
        have := ihz hnd.2
        simp [hnd.1] at this ⊢
        omega
      · have hxz : ¬(x = z) := fun h => hzx h.symm
        simp [hzx, hxz, ihz hnd.2]
  rw [h1 (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

def memSubset {n : Nat} (l : List (Fin n)) : Subset n :=
  fun v => l.elem v

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (a b : List α), a.Nodup → (∀ x, x ∈ a → x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, b, hnda, hmem => by
    rw [List.nodup_cons] at hnda
    have hx : x ∈ b := hmem x (List.mem_cons_self ..)
    have hrest : ∀ y, y ∈ rest → y ∈ b.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun heq => hnda.1 (by subst heq; exact hy))).mpr
        (hmem y (List.mem_cons_of_mem x hy))
    have hle := nodup_length_le_of_subset rest (b.erase x) hnda.2 hrest
    have her : (b.erase x).length + 1 = b.length := by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < b.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

theorem card_memSubset_le {n : Nat} (l : List (Fin n)) :
    card (memSubset l) ≤ l.length := by
  rw [card_eq_filter_length]
  apply nodup_length_le_of_subset _ l ((List.nodup_finRange n).filter _)
  intro x hx
  exact List.mem_of_elem_eq_true (List.mem_filter.mp hx).2

theorem card_memSubset_of_nodup {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) :
    card (memSubset l) = l.length := by
  have hle := card_memSubset_le l
  have hge : l.length ≤ card (memSubset l) := by
    rw [card_eq_filter_length]
    apply nodup_length_le_of_subset l _ hnd
    intro x hx
    exact List.mem_filter.mpr ⟨List.mem_finRange x, List.elem_eq_true_of_mem hx⟩
  omega

/-- Extract a subset `B ⊆ A` of exact cardinality `c` whenever `c ≤ card A`. -/
theorem exists_subset_of_card {n : Nat} (A : Subset n) (c : Nat) (hle : c ≤ card A) :
    ∃ B : Subset n, (∀ v, B v = true → A v = true) ∧ card B = c := by
  let xs := (List.finRange n).filter A
  have hlen : xs.length = card A := (card_eq_filter_length A).symm
  let l := xs.take c
  have hnd : l.Nodup := ((List.nodup_finRange n).filter A).sublist (List.take_sublist c xs)
  refine ⟨memSubset l, ?_, ?_⟩
  · intro v hv
    exact (List.mem_filter.mp (List.mem_of_mem_take (List.mem_of_elem_eq_true hv))).2
  · rw [card_memSubset_of_nodup l hnd, List.length_take]
    omega

/-- Partition any subset `A` into two disjoint halves `A₁, A₂` with `2 * card A₁ ≤ card A`
    and `2 * card A₂ ≤ card A + 1`. -/
theorem exists_halves {n : Nat} (A : Subset n) :
    ∃ A₁ A₂ : Subset n,
      (∀ v, A v = true ↔ (A₁ v = true ∨ A₂ v = true)) ∧
      (∀ v, ¬(A₁ v = true ∧ A₂ v = true)) ∧
      card A₁ + card A₂ = card A ∧
      2 * card A₁ ≤ card A ∧
      2 * card A₂ ≤ card A + 1 := by
  let xs := (List.finRange n).filter A
  let h := xs.length / 2
  let l₁ := xs.take h
  let l₂ := xs.drop h
  have hsplit : l₁ ++ l₂ = xs := List.take_append_drop h xs
  have hnd : xs.Nodup := (List.nodup_finRange n).filter A
  have hnd_app : l₁.Nodup ∧ l₂.Nodup ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := by
    have := hnd; rw [← hsplit, List.nodup_append] at this; exact this
  refine ⟨memSubset l₁, memSubset l₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      have hmem : v ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩
      rw [← hsplit, List.mem_append] at hmem
      cases hmem with
      | inl h1 => exact Or.inl (List.elem_eq_true_of_mem h1)
      | inr h2 => exact Or.inr (List.elem_eq_true_of_mem h2)
    · intro hor
      have hmem : v ∈ xs := by
        rw [← hsplit, List.mem_append]
        cases hor with
        | inl h1 => exact Or.inl (List.mem_of_elem_eq_true h1)
        | inr h2 => exact Or.inr (List.mem_of_elem_eq_true h2)
      exact (List.mem_filter.mp hmem).2
  · intro v ⟨h1, h2⟩
    exact hnd_app.2.2 v (List.mem_of_elem_eq_true h1) v (List.mem_of_elem_eq_true h2) rfl
  · rw [card_memSubset_of_nodup l₁ hnd_app.1, card_memSubset_of_nodup l₂ hnd_app.2.1]
    rw [card_eq_filter_length, List.length_take, List.length_drop]
    have hmin : min h xs.length = h := Nat.min_eq_left (Nat.div_le_self xs.length 2)
    change min h xs.length + (xs.length - h) = xs.length
    rw [hmin]; omega
  · rw [card_memSubset_of_nodup l₁ hnd_app.1, card_eq_filter_length, List.length_take]
    have hmin : min h xs.length = h := Nat.min_eq_left (Nat.div_le_self xs.length 2)
    change 2 * min h xs.length ≤ xs.length
    rw [hmin]; omega
  · rw [card_memSubset_of_nodup l₂ hnd_app.2.1, card_eq_filter_length, List.length_drop]
    change 2 * (xs.length - xs.length / 2) ≤ xs.length + 1
    omega

/-- Cover any subset `X` of size `c ≤ card X ≤ 2 * c` by two subsets `U₁, U₂ ⊆ X`
    with `card U₁ = c` and `card U₂ = c` whose union is `X`. -/
theorem exists_two_cover_exact {n : Nat} (X : Subset n) (c : Nat)
    (hlo : c ≤ card X) (hhi : card X ≤ 2 * c) :
    ∃ U₁ U₂ : Subset n,
      (∀ v, U₁ v = true → X v = true) ∧
      (∀ v, U₂ v = true → X v = true) ∧
      (∀ v, X v = true → U₁ v = true ∨ U₂ v = true) ∧
      card U₁ = c ∧ card U₂ = c := by
  let xs := (List.finRange n).filter X
  have hlen : xs.length = card X := (card_eq_filter_length X).symm
  let l₁ := xs.take c
  let l₂ := xs.drop (xs.length - c)
  have hnd : xs.Nodup := (List.nodup_finRange n).filter X
  refine ⟨memSubset l₁, memSubset l₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (List.mem_filter.mp (List.mem_of_mem_take (List.mem_of_elem_eq_true hv))).2
  · intro v hv
    exact (List.mem_filter.mp (List.mem_of_mem_drop (List.mem_of_elem_eq_true hv))).2
  · intro v hv
    have hxs : v ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxs
    by_cases hlt : i < c
    · left
      apply List.elem_eq_true_of_mem
      rw [List.mem_iff_getElem]
      refine ⟨i, by rw [List.length_take]; omega, by simp [l₁]⟩
    · right
      apply List.elem_eq_true_of_mem
      rw [List.mem_iff_getElem]
      refine ⟨i - (xs.length - c), by rw [List.length_drop]; omega, ?_⟩
      simp only [l₂, List.getElem_drop]
      congr 1; omega
  · rw [card_memSubset_of_nodup l₁ (hnd.sublist (List.take_sublist c xs)), List.length_take]
    omega
  · rw [card_memSubset_of_nodup l₂ (hnd.sublist (List.drop_sublist (xs.length - c) xs)), List.length_drop]
    omega

/-- Cover any subset `E` with `card E ≤ k * c` by `k` subsets `U 0, ..., U (k-1)`
    each of size `≤ c`. -/
theorem exists_k_cover {n : Nat} (E : Subset n) (k c : Nat) (hle : card E ≤ k * c) :
    ∃ U : Fin k → Subset n,
      (∀ i, card (U i) ≤ c) ∧
      (∀ v, E v = true → ∃ i : Fin k, U i v = true) := by
  let xs := (List.finRange n).filter E
  have hlen : xs.length = card E := (card_eq_filter_length E).symm
  let U : Fin k → Subset n := fun i => memSubset ((xs.drop (i.val * c)).take c)
  refine ⟨U, ?_, ?_⟩
  · intro i
    calc card (U i) ≤ ((xs.drop (i.val * c)).take c).length := card_memSubset_le _
      _ ≤ c := List.length_take_le _ _
  · intro v hv
    have hxs : v ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hxs
    have hc_pos : 0 < c := by
      cases c with
      | zero => simp at hle; omega
      | succ c' => exact Nat.succ_pos c'
    have hdiv : idx / c < k :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    refine ⟨⟨idx / c, hdiv⟩, ?_⟩
    apply List.elem_eq_true_of_mem
    rw [List.mem_iff_getElem]
    have hrem : idx % c < c := Nat.mod_lt idx hc_pos
    have hmul_add : (idx / c) * c + idx % c = idx := by
      have := Nat.div_add_mod idx c; rw [Nat.mul_comm] at this; exact this
    refine ⟨idx % c, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]
      omega
    · simp only [List.getElem_take, List.getElem_drop, hmul_add]

/-! ### 3. Hypergraphs, Transversals, and Universal `s`-Intersecting Lemma -/

structure Hypergraph (n : Nat) where
  edges : List (Subset n)

def IsUniform {n : Nat} (H : Hypergraph n) (r : Nat) : Prop :=
  ∀ E ∈ H.edges, card E = r

/-- `TauGe H t` means every subset of size `< t` misses at least one edge of `H`. -/
def TauGe {n : Nat} (H : Hypergraph n) (t : Nat) : Prop :=
  ∀ T : Subset n, card T < t → ∃ E ∈ H.edges, ∀ v, T v = true → E v = false

def IsKIntersecting {n : Nat} (H : Hypergraph n) (k : Nat) : Prop :=
  ∀ f : Fin k → Subset n, (∀ i, f i ∈ H.edges) → ∃ v : Fin n, ∀ i, f i v = true

/-- **Universal `s`-Intersecting Lemma**: If a non-empty `r`-uniform hypergraph is
    `s`-intersecting (`s ≥ 2`) and has `τ(H) ≥ t` (`t ≥ 1`), then `(s - 1) * (t - 1) < r`
    (equivalently, `τ(H) ≤ ⌈r / (s - 1)⌉`). -/
theorem s_intersecting_tau_bound {n r s t : Nat} (H : Hypergraph n)
    (hnonempty : ∃ E, E ∈ H.edges) (hunif : IsUniform H r)
    (hs : 2 ≤ s) (hint : IsKIntersecting H s) (htau : TauGe H t) (ht : 1 ≤ t) :
    (s - 1) * (t - 1) < r := by
  apply Classical.byContradiction; intro hge
  have hle : r ≤ (s - 1) * (t - 1) := Nat.le_of_not_lt hge
  obtain ⟨E₀, hE₀⟩ := hnonempty
  have hcardE₀ : card E₀ ≤ (s - 1) * (t - 1) := by rw [hunif E₀ hE₀]; exact hle
  obtain ⟨U, hUcard, hUcov⟩ := exists_k_cover E₀ (s - 1) (t - 1) hcardE₀
  have hAvoid : ∀ i : Fin (s - 1), ∃ E ∈ H.edges, ∀ v, U i v = true → E v = false :=
    fun i => htau (U i) (by have := hUcard i; omega)
  let g : Fin s → Subset n := fun j =>
    if h : j.val = 0 then E₀
    else Classical.choose (hAvoid ⟨j.val - 1, by omega⟩)
  have hg_mem : ∀ j : Fin s, g j ∈ H.edges := fun j => by
    dsimp [g]; split; exact hE₀; exact (Classical.choose_spec (hAvoid ⟨j.val - 1, by omega⟩)).1
  obtain ⟨v, hv⟩ := hint g hg_mem
  have hv0 : E₀ v = true := by simpa [g] using hv ⟨0, by omega⟩
  obtain ⟨i, hi⟩ := hUcov v hv0
  have hvi : g ⟨i.val + 1, by omega⟩ v = true := hv ⟨i.val + 1, by omega⟩
  have hfalse : g ⟨i.val + 1, by omega⟩ v = false := by
    simp only [g, Nat.succ_ne_zero, ↓reduceDIte]
    exact (Classical.choose_spec (hAvoid ⟨i.val + 1 - 1, by omega⟩)).2 v hi
  rw [hvi] at hfalse
  cases hfalse

/-! ### 4. Erdős Problem #616 — Local `3r - 3` Constraint & Helly-Order Farkas Closure -/

def unionOf {n m : Nat} (f : Fin m → Subset n) : Subset n :=
  fun v => (List.finRange m).any (fun i => f i v)

def HasLocal3r3 {n : Nat} (H : Hypergraph n) (r : Nat) : Prop :=
  ∀ (m : Nat) (f : Fin m → Subset n),
    0 < m → (∀ i, f i ∈ H.edges) →
    (∀ v : Fin n, ∃ i : Fin m, f i v = false) →
    3 * r - 2 ≤ card (unionOf f)

theorem mem_unionOf_iff {n m : Nat} (f : Fin m → Subset n) (v : Fin n) :
    unionOf f v = true ↔ ∃ i : Fin m, f i v = true := by
  unfold unionOf
  rw [List.any_eq_true]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩⟩

theorem erdos616_two_intersecting {n r : Nat} (H : Hypergraph n)
    (hr : 3 ≤ r) (hunif : IsUniform H r) (hloc : HasLocal3r3 H r) :
    IsKIntersecting H 2 := by
  intro f hf
  apply Classical.byContradiction; intro hnone
  have hno : ∀ v : Fin n, ∃ i : Fin 2, f i v = false := by
    intro v; apply Classical.byContradiction; intro hall; apply hnone; refine ⟨v, fun i => ?_⟩
    cases hfi : f i v with
    | true => rfl
    | false => exact absurd ⟨i, hfi⟩ hall
  have hge := hloc 2 f (by omega) hf hno
  have hle : card (unionOf f) ≤ card (f 0) + card (f 1) := by
    unfold card; rw [← sumFin_add]; apply sumFin_le; intro v
    have hu : unionOf f v = (f 0 v || f 1 v) := by
      cases hu' : unionOf f v
      · symm; cases h0 : f 0 v <;> cases h1 : f 1 v <;> try rfl
        all_goals
          exfalso
          have : unionOf f v = true := (mem_unionOf_iff f v).mpr (by first | exact ⟨0, h0⟩ | exact ⟨1, h1⟩)
          rw [hu'] at this; cases this
      · obtain ⟨i, hi⟩ := (mem_unionOf_iff f v).mp hu'
        rcases i with ⟨iv, hlt⟩
        match iv, hlt with
        | 0, _ => change f 0 v = true at hi; simp [hi]
        | 1, _ => change f 1 v = true at hi; simp [hi]
    rw [hu]; cases f 0 v <;> cases f 1 v <;> decide
  rw [hunif (f 0) (hf 0), hunif (f 1) (hf 1)] at hle
  omega

theorem erdos616_three_intersecting {n r : Nat} (H : Hypergraph n)
    (hr : 3 ≤ r) (hunif : IsUniform H r) (hloc : HasLocal3r3 H r) :
    IsKIntersecting H 3 := by
  have h2 := erdos616_two_intersecting H hr hunif hloc
  intro f hf
  apply Classical.byContradiction; intro hnone
  have hno : ∀ v : Fin n, ∃ i : Fin 3, f i v = false := by
    intro v; apply Classical.byContradiction; intro hall; apply hnone; refine ⟨v, fun i => ?_⟩
    cases hfi : f i v with
    | true => rfl
    | false => exact absurd ⟨i, hfi⟩ hall
  have hge := hloc 3 f (by omega) hf hno
  have hpair_pos : ∀ (a b : Fin 3), 1 ≤ card (inter (f a) (f b)) := by
    intro a b
    let g : Fin 2 → Subset n := fun j => if j.val = 0 then f a else f b
    obtain ⟨v, hv⟩ := h2 g (fun j => by dsimp [g]; split <;> exact hf _)
    have hva : f a v = true := by simpa [g] using hv ⟨0, by omega⟩
    have hvb : f b v = true := by simpa [g] using hv ⟨1, by omega⟩
    exact card_pos_of_mem (inter (f a) (f b)) v (by simp [inter, hva, hvb])
  have hid :
      card (unionOf f) + card (inter (f 0) (f 1)) + card (inter (f 0) (f 2)) +
      card (inter (f 1) (f 2)) = card (f 0) + card (f 1) + card (f 2) := by
    unfold card; simp only [← sumFin_add]; apply sumFin_congr; intro v
    have hne : ¬(f 0 v = true ∧ f 1 v = true ∧ f 2 v = true) := by
      rintro ⟨h0, h1, h2'⟩; obtain ⟨⟨iv, hlt⟩, hi⟩ := hno v
      match iv, hlt with
      | 0, _ => change f 0 v = false at hi; rw [h0] at hi; cases hi
      | 1, _ => change f 1 v = false at hi; rw [h1] at hi; cases hi
      | 2, _ => change f 2 v = false at hi; rw [h2'] at hi; cases hi
    have hu : unionOf f v = (f 0 v || f 1 v || f 2 v) := by
      cases hu' : unionOf f v
      · symm; cases h0 : f 0 v <;> cases h1 : f 1 v <;> cases h2' : f 2 v <;> try rfl
        all_goals
          exfalso
          have : unionOf f v = true := (mem_unionOf_iff f v).mpr (by
            first | exact ⟨0, h0⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2'⟩)
          rw [hu'] at this; cases this
      · obtain ⟨⟨iv, hlt⟩, hi⟩ := (mem_unionOf_iff f v).mp hu'
        match iv, hlt with
        | 0, _ => change f 0 v = true at hi; simp [hi]
        | 1, _ => change f 1 v = true at hi; simp [hi]
        | 2, _ => change f 2 v = true at hi; simp [hi]
    rw [hu]; unfold inter
    cases h0 : f 0 v <;> cases h1 : f 1 v <;> cases h2' : f 2 v <;> try (simp [ind]; done)
    exact absurd ⟨h0, h1, h2'⟩ hne
  have := hpair_pos 0 1; have := hpair_pos 0 2; have := hpair_pos 1 2
  rw [hunif (f 0) (hf 0), hunif (f 1) (hf 1), hunif (f 2) (hf 2)] at hid
  omega

theorem k_inter_ge_tau {n k t : Nat} (H : Hypergraph n)
    (hint : IsKIntersecting H (k + 1)) (htau : TauGe H t)
    (f : Fin k → Subset n) (hf : ∀ i, f i ∈ H.edges) :
    t ≤ card (fun v => (List.finRange k).all (fun i => f i v)) := by
  apply Classical.byContradiction; intro hlt
  obtain ⟨E, hE, hdisj⟩ := htau _ (Nat.lt_of_not_ge hlt)
  let g : Fin (k + 1) → Subset n := fun j =>
    if h : j.val < k then f ⟨j.val, h⟩ else E
  obtain ⟨v, hv⟩ := hint g (fun j => by dsimp [g]; split; exact hf _; exact hE)
  have hall : (List.finRange k).all (fun i => f i v) = true := by
    rw [List.all_eq_true]
    intro i _
    simpa [g, i.isLt] using hv ⟨i.val, by omega⟩
  have hEv_false := hdisj v hall
  have hEv_true : E v = true := by simpa [g] using hv ⟨k, by omega⟩
  rw [hEv_true] at hEv_false
  cases hEv_false

/-! ### 5. Exact Pointwise Inclusion-Exclusion & Universal Helly-Order Farkas Bounds -/

def degOf {n m : Nat} (f : Fin m → Subset n) (v : Fin n) : Nat :=
  listSum (fun i => ind (f i v)) (List.finRange m)

theorem sumFin_degOf {n m : Nat} (f : Fin m → Subset n) (r : Nat)
    (hcard : ∀ i, card (f i) = r) :
    sumFin (degOf f) = m * r := by
  have hswap : ∀ (l : List (Fin m)),
      sumFin (fun v => listSum (fun i => ind (f i v)) l) =
      listSum (fun i => card (f i)) l := by
    intro l
    induction l with
    | nil => exact listSum_zero (List.finRange n)
    | cons x xs ih => simp only [listSum]; rw [sumFin_add, ih]; rfl
  unfold degOf
  rw [hswap (List.finRange m)]
  have hconst : ∀ (l : List (Fin m)), (∀ i ∈ l, card (f i) = r) →
      listSum (fun i => card (f i)) l = l.length * r := by
    intro l
    induction l with
    | nil => intro _; simp [listSum]
    | cons x xs ih =>
      intro h; simp only [listSum, List.length_cons]
      rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hconst (List.finRange m) (fun i _ => hcard i), List.length_finRange]

theorem deg_excess_identity {n m r : Nat} (f : Fin m → Subset n)
    (hcard : ∀ i, card (f i) = r) :
    sumFin (fun v => degOf f v - ind (unionOf f v)) + card (unionOf f) = m * r := by
  rw [← sumFin_degOf f r hcard]
  unfold card
  rw [← sumFin_add]
  apply sumFin_congr
  intro v
  have hle : ind (unionOf f v) ≤ degOf f v := by
    cases hu : unionOf f v with
    | false => simp [ind]
    | true =>
      obtain ⟨i, hi⟩ := (mem_unionOf_iff f v).mp hu
      have hpos : ∀ (l : List (Fin m)), i ∈ l → 1 ≤ listSum (fun j => ind (f j v)) l := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; simp only [listSum]
          rcases List.mem_cons.mp h with rfl | hm
          · simp [ind, hi]
          · have := ih hm; omega
      simpa [ind, degOf] using hpos (List.finRange m) (List.mem_finRange i)
  omega

def interDrop2 {n m : Nat} (f : Fin m → Subset n) (a b : Fin m) : Subset n :=
  fun v => (List.finRange m).all (fun i => decide (i = a) || decide (i = b) || f i v)

def interDrop1 {n m : Nat} (f : Fin m → Subset n) (a : Fin m) : Subset n :=
  fun v => (List.finRange m).all (fun i => decide (i = a) || f i v)

theorem interDrop1_iff {n m : Nat} (f : Fin m → Subset n) (a : Fin m) (v : Fin n) :
    interDrop1 f a v = true ↔ ∀ i : Fin m, i ≠ a → f i v = true := by
  unfold interDrop1; rw [List.all_eq_true]
  constructor
  · intro h i hne; have hi := h i (List.mem_finRange i); simp [hne] at hi; exact hi
  · intro h i _; by_cases heq : i = a; simp [heq]; simp [heq, h i heq]

theorem interDrop2_iff {n m : Nat} (f : Fin m → Subset n) (a b : Fin m) (v : Fin n) :
    interDrop2 f a b v = true ↔ ∀ i : Fin m, i ≠ a → i ≠ b → f i v = true := by
  unfold interDrop2; rw [List.all_eq_true]
  constructor
  · intro h i hna hnb; have hi := h i (List.mem_finRange i); simp [hna, hnb] at hi; exact hi
  · intro h i _; by_cases ha : i = a; simp [ha]
    by_cases hb : i = b; simp [hb]; simp [ha, hb, h i ha hb]

/-- Exact degree count when a list of distinct elements is partitioned by a predicate. -/
theorem listSum_ind_eq_len_sub_false {α : Type} (p : α → Bool) :
    ∀ l : List α, listSum (fun x => ind (p x)) l + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := listSum_ind_eq_len_sub_false p xs
    simp only [listSum, List.filter_cons, List.length_cons]
    cases hpx : p x with
    | true =>
      simp only [Bool.not_true]
      change 1 + listSum (fun x => ind (p x)) xs + (xs.filter (fun x => !p x)).length = xs.length + 1
      omega
    | false =>
      simp only [Bool.not_false, ite_true, List.length_cons]
      change 0 + listSum (fun x => ind (p x)) xs + ((xs.filter (fun x => !p x)).length + 1) = xs.length + 1
      omega

theorem degOf_add_miss {n m : Nat} (f : Fin m → Subset n) (v : Fin n) :
    degOf f v + ((List.finRange m).filter (fun i => !f i v)).length = m := by
  unfold degOf
  have h := listSum_ind_eq_len_sub_false (fun i => f i v) (List.finRange m)
  rw [List.length_finRange] at h
  exact h

/-- Count of `(m - 2)`-intersections containing `v` is bounded cleanly by `degOf f v`. -/
theorem interDrop2_eq_false_of_miss_other {n m : Nat} (f : Fin m → Subset n)
    (a b c : Fin m) (v : Fin n) (hca : c ≠ a) (hcb : c ≠ b) (hfc : f c v = false) :
    interDrop2 f a b v = false := by
  cases hd : interDrop2 f a b v with
  | false => rfl
  | true =>
    have hct := (interDrop2_iff f a b v).mp hd c hca hcb
    rw [hfc] at hct; cases hct

/-- **Universal Helly-Order Case B Theorem (`∀ m ≥ 4`)**:
    For ANY `m ≥ 4`, if `H` is `r`-uniform, satisfies `HasLocal3r3`, has `TauGe H t` (`t ≥ 2`),
    and `E : Fin (m - 2) → Subset n` achieves the minimum `(m - 2)`-intersection `q` with
    `t ≤ q ≤ 2 * (t - 1)`, then:
      `2 * (m - 1) * q + 2 * (m * (m - 4) + 2) * (t - 1) ≤ 2 * (m - 3) * r + 4`. -/
theorem erdos616_universal_helly_caseB {n r m q t : Nat} (H : Hypergraph n)
    (hm : 4 ≤ m) (ht : 2 ≤ t) (hunif : IsUniform H r) (hloc : HasLocal3r3 H r)
    (htau : TauGe H t)
    (E : Fin (m - 2) → Subset n) (hE : ∀ i, E i ∈ H.edges)
    (hmin_q : ∀ g : Fin (m - 2) → Subset n, (∀ i, g i ∈ H.edges) →
      q ≤ card (fun v => (List.finRange (m - 2)).all (fun i => g i v)))
    (hq_eq : card (fun v => (List.finRange (m - 2)).all (fun i => E i v)) = q)
    (hq_lo : t ≤ q) (hq_hi : q ≤ 2 * (t - 1)) :
    2 * (m - 1) * q + 2 * (m * (m - 4) + 2) * (t - 1) ≤ 2 * (m - 3) * r + 4 := by
  let X : Subset n := fun v => (List.finRange (m - 2)).all (fun i => E i v)
  have hXc : card X = q := hq_eq
  obtain ⟨U₁, U₂, hU₁sub, hU₂sub, hUcov, hU₁card, hU₂card⟩ :=
    exists_two_cover_exact X (t - 1) (by omega) (by omega)
  obtain ⟨Em1, hEm1, hEm1av⟩ := htau U₁ (by omega)
  obtain ⟨Em2, hEm2, hEm2av⟩ := htau U₂ (by omega)
  let f : Fin m → Subset n := fun i =>
    if h : i.val < m - 2 then E ⟨i.val, h⟩
    else if i.val = m - 2 then Em1 else Em2
  have hf : ∀ i : Fin m, f i ∈ H.edges := fun i => by
    dsimp [f]; split; exact hE _; split; exact hEm1; exact hEm2
  let i1 : Fin m := ⟨m - 2, by omega⟩
  let i2 : Fin m := ⟨m - 1, by omega⟩
  have hf_i1 : f i1 = Em1 := by
    dsimp [f, i1]; simp
  have hf_i2 : f i2 = Em2 := by
    dsimp [f, i2]
    split
    · omega
    · split
      · omega
      · rfl
  have hno_m : ∀ v : Fin n, ∃ i : Fin m, f i v = false := by
    intro v
    by_cases hXv : X v = true
    · rcases hUcov v hXv with hu1 | hu2
      · exact ⟨i1, by rw [hf_i1]; exact hEm1av v hu1⟩
      · exact ⟨i2, by rw [hf_i2]; exact hEm2av v hu2⟩
    · have hXfalse : X v = false := Bool.eq_false_iff.mpr hXv
      simp only [X, List.all_eq_false] at hXfalse
      obtain ⟨j, _, hj⟩ := hXfalse
      exact ⟨⟨j.val, by omega⟩, by simpa [f, j.isLt] using hj⟩
  have hloc_m := hloc m f (by omega) hf hno_m
  have hex := deg_excess_identity f (fun i => hunif (f i) (hf i))
  have hex_ub : sumFin (fun v => degOf f v - ind (unionOf f v)) ≤ (m - 3) * r + 2 := by
    have : (m - 3) * r + 3 * r = m * r := by rw [← Nat.add_mul]; congr 1; omega
    omega
  let I0 : Fin n → Nat := fun v => ind (interDrop2 f i1 i2 v)
  let I1 : Fin n → Nat := fun v =>
    listSum (fun j : Fin (m - 2) =>
      ind (interDrop2 f ⟨j.val, by omega⟩ i2 v) +
      ind (interDrop2 f ⟨j.val, by omega⟩ i1 v)) (List.finRange (m - 2))
  let Yt : Fin n → Nat := fun v =>
    ind (interDrop1 f i2 v) + ind (interDrop1 f i1 v)
  have hI0_eq : sumFin I0 = q := by
    rw [← hXc]; unfold card; apply sumFin_congr; intro v
    have hiff : interDrop2 f i1 i2 v = X v := by
      cases h1 : interDrop2 f i1 i2 v <;> cases h2 : X v <;> try rfl
      · exfalso
        have htrue : interDrop2 f i1 i2 v = true := by
          rw [interDrop2_iff]; intro k hk1 hk2
          have hklt := k.isLt
          have hlt : k.val < m - 2 := by
            have : k.val ≠ m - 2 := fun heq => hk1 (Fin.ext heq)
            have : k.val ≠ m - 1 := fun heq => hk2 (Fin.ext heq)
            omega
          simpa [f, hlt] using (List.all_eq_true.mp h2) ⟨k.val, hlt⟩ (List.mem_finRange _)
        rw [h1] at htrue; cases htrue
      · exfalso
        have htrue : X v = true := by
          rw [List.all_eq_true]; intro j _
          have hjlt := j.isLt
          have hall := (interDrop2_iff f i1 i2 v).mp h1 ⟨j.val, by omega⟩
            (fun heq => by have := congrArg Fin.val heq; dsimp [i1] at this; omega)
            (fun heq => by have := congrArg Fin.val heq; dsimp [i2] at this; omega)
          simpa [f, j.isLt] using hall
        rw [h2] at htrue; cases htrue
    dsimp [I0]; rw [hiff]
  have hI1_ge : 2 * (m - 2) * q ≤ sumFin I1 := by
    have hdrop2_ge : ∀ (a b : Fin m), a ≠ b → q ≤ card (interDrop2 f a b) := by
      intro a b hab
      let rem := (List.finRange m).filter (fun i => decide (i ≠ a) && decide (i ≠ b))
      have hremlen : rem.length = m - 2 := by
        have h := filter_ne_two_length a b hab (List.finRange m) (List.nodup_finRange m)
        simp only [List.length_finRange, List.mem_finRange, ite_true] at h
        change rem.length + 1 + 1 = m at h
        omega
      let g : Fin (m - 2) → Subset n := fun k => f (rem[k.val]'(by omega))
      calc q ≤ card (fun v => (List.finRange (m - 2)).all (fun k => g k v)) := hmin_q g (fun _ => hf _)
        _ ≤ card (interDrop2 f a b) := by
          apply card_le_of_subset; intro v hv; rw [interDrop2_iff]; intro i hna hnb
          have hmem : i ∈ rem := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hna, hnb]⟩
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
          exact (List.all_eq_true.mp hv) ⟨idx, by omega⟩ (List.mem_finRange _)
    have hswap : ∀ (l : List (Fin (m - 2))),
        sumFin (fun v => listSum (fun j =>
          ind (interDrop2 f ⟨j.val, by omega⟩ i2 v) +
          ind (interDrop2 f ⟨j.val, by omega⟩ i1 v)) l) =
        listSum (fun j =>
          card (interDrop2 f ⟨j.val, by omega⟩ i2) +
          card (interDrop2 f ⟨j.val, by omega⟩ i1)) l := by
      intro l; induction l with
      | nil => exact listSum_zero (List.finRange n)
      | cons x xs ih => simp only [listSum]; rw [sumFin_add, sumFin_add, ih]; rfl
    dsimp [I1]; rw [hswap (List.finRange (m - 2))]
    have hlow : ∀ (l : List (Fin (m - 2))),
        2 * l.length * q ≤ listSum (fun j =>
          card (interDrop2 f ⟨j.val, by omega⟩ i2) +
          card (interDrop2 f ⟨j.val, by omega⟩ i1)) l := by
      intro l; induction l with
      | nil => simp [listSum]
      | cons x xs ih =>
        simp only [listSum, List.length_cons]
        have hxlt := x.isLt
        have h1 := hdrop2_ge ⟨x.val, by omega⟩ i2 (fun heq => by have := congrArg Fin.val heq; dsimp [i2] at this; omega)
        have h2 := hdrop2_ge ⟨x.val, by omega⟩ i1 (fun heq => by have := congrArg Fin.val heq; dsimp [i1] at this; omega)
        have : 2 * (xs.length + 1) * q = 2 * xs.length * q + 2 * q := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
    simpa [List.length_finRange] using hlow (List.finRange (m - 2))
  have hYt_le : sumFin Yt ≤ 2 * (q - (t - 1)) := by
    have hy1 : card (interDrop1 f i2) ≤ q - (t - 1) := by
      have hdisj : card (interDrop1 f i2) + card U₁ ≤ card X := by
        unfold card; rw [← sumFin_add]; apply sumFin_le; intro v
        cases hu : U₁ v with
        | false =>
          cases hd : interDrop1 f i2 v with
          | false => simp [ind]
          | true =>
            have hXv : X v = true := by
              rw [List.all_eq_true]; intro j _
              have hjlt := j.isLt
              have := (interDrop1_iff f i2 v).mp hd ⟨j.val, by omega⟩
                (fun heq => by have := congrArg Fin.val heq; dsimp [i2] at this; omega)
              simpa [f, j.isLt] using this
            simp [ind, hXv]
        | true =>
          have hXv := hU₁sub v hu; have hEm1f := hEm1av v hu
          have hdf : interDrop1 f i2 v = false := by
            cases hd : interDrop1 f i2 v with
            | false => rfl
            | true =>
              have h1 := (interDrop1_iff f i2 v).mp hd i1
                (fun heq => by have := congrArg Fin.val heq; dsimp [i1, i2] at this; omega)
              rw [hf_i1, hEm1f] at h1; cases h1
          simp [ind, hXv, hdf]
      omega
    have hy2 : card (interDrop1 f i1) ≤ q - (t - 1) := by
      have hdisj : card (interDrop1 f i1) + card U₂ ≤ card X := by
        unfold card; rw [← sumFin_add]; apply sumFin_le; intro v
        cases hu : U₂ v with
        | false =>
          cases hd : interDrop1 f i1 v with
          | false => simp [ind]
          | true =>
            have hXv : X v = true := by
              rw [List.all_eq_true]; intro j _
              have hjlt := j.isLt
              have := (interDrop1_iff f i1 v).mp hd ⟨j.val, by omega⟩
                (fun heq => by have := congrArg Fin.val heq; dsimp [i1] at this; omega)
              simpa [f, j.isLt] using this
            simp [ind, hXv]
        | true =>
          have hXv := hU₂sub v hu; have hEm2f := hEm2av v hu
          have hdf : interDrop1 f i1 v = false := by
            cases hd : interDrop1 f i1 v with
            | false => rfl
            | true =>
              have h2 := (interDrop1_iff f i1 v).mp hd i2
                (fun heq => by have := congrArg Fin.val heq; dsimp [i1, i2] at this; omega)
              rw [hf_i2, hEm2f] at h2; cases h2
          simp [ind, hXv, hdf]
      omega
    dsimp [Yt]; rw [sumFin_add]
    change card (interDrop1 f i2) + card (interDrop1 f i1) ≤ 2 * (q - (t - 1))
    omega
  -- Step 4: Exact pointwise Farkas inequality at EVERY vertex v : Fin n!
  have hpt : ∀ v : Fin n,
      2 * (m - 3) * I0 v + (m - 2) * I1 v ≤
      2 * (degOf f v - ind (unionOf f v)) + (m * (m - 4) + 2) * Yt v := by
    intro v
    have hI1_split : I1 v =
        listSum (fun j : Fin (m - 2) => ind (interDrop2 f ⟨j.val, by omega⟩ i2 v)) (List.finRange (m - 2)) +
        listSum (fun j : Fin (m - 2) => ind (interDrop2 f ⟨j.val, by omega⟩ i1 v)) (List.finRange (m - 2)) :=
      listSum_add _ _ (List.finRange (m - 2))
    have hpart_le_m2 : ∀ (a : Fin m),
        listSum (fun j : Fin (m - 2) => ind (interDrop2 f ⟨j.val, by omega⟩ a v)) (List.finRange (m - 2)) ≤ m - 2 := by
      intro a
      have hl : ∀ (l : List (Fin (m - 2))),
          listSum (fun j => ind (interDrop2 f ⟨j.val, by omega⟩ a v)) l ≤ l.length := by
        intro l; induction l with
        | nil => simp [listSum]
        | cons x xs ih =>
          simp only [listSum, List.length_cons]
          have h1 : ind (interDrop2 f ⟨x.val, by omega⟩ a v) ≤ 1 := by
            cases interDrop2 f ⟨x.val, by omega⟩ a v <;> decide
          omega
      simpa [List.length_finRange] using hl (List.finRange (m - 2))
    have hpart_zero_of_false : ∀ (a c : Fin m), m - 2 ≤ c.val → c ≠ a → f c v = false →
        listSum (fun j : Fin (m - 2) => ind (interDrop2 f ⟨j.val, by omega⟩ a v)) (List.finRange (m - 2)) = 0 := by
      intro a c hcge hca hfc
      rw [listSum_congr (g := fun _ => 0) (fun j => by
        have hjlt := j.isLt
        have hcj : c ≠ ⟨j.val, by omega⟩ := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
        rw [interDrop2_eq_false_of_miss_other f ⟨j.val, by omega⟩ a c v hcj hca hfc]; rfl),
        listSum_zero]
    have hpart_le_1_of_miss : ∀ (a : Fin m) (j0 : Fin (m - 2)),
        m - 2 ≤ a.val → f ⟨j0.val, by omega⟩ v = false →
        listSum (fun j : Fin (m - 2) => ind (interDrop2 f ⟨j.val, by omega⟩ a v)) (List.finRange (m - 2)) ≤ 1 := by
      intro a j0 hage hfj0
      have hj0lt := j0.isLt
      have hl : ∀ (l : List (Fin (m - 2))), l.Nodup →
          listSum (fun j => ind (interDrop2 f ⟨j.val, by omega⟩ a v)) l ≤ 1 := by
        intro l; induction l with
        | nil => intro _; simp [listSum]
        | cons x xs ih =>
          intro hnd; rw [List.nodup_cons] at hnd; simp only [listSum]
          have hxlt := x.isLt
          by_cases hx : x = j0
          · subst hx
            have hrest0 : listSum (fun j => ind (interDrop2 f ⟨j.val, by omega⟩ a v)) xs = 0 := by
              rw [listSum_congr_mem (g := fun _ => 0) xs (fun y hy => by
                have hne : y ≠ x := fun heq => hnd.1 (by subst heq; exact hy)
                have h1 : (⟨x.val, by omega⟩ : Fin m) ≠ ⟨y.val, by omega⟩ := fun heq => hne (Fin.ext (congrArg Fin.val heq).symm)
                have h2 : (⟨x.val, by omega⟩ : Fin m) ≠ a := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
                rw [interDrop2_eq_false_of_miss_other f ⟨y.val, by omega⟩ a ⟨x.val, by omega⟩ v h1 h2 hfj0]; rfl),
                listSum_zero]
            rw [hrest0]; cases interDrop2 f ⟨x.val, by omega⟩ a v <;> decide
          · have h1 : (⟨j0.val, by omega⟩ : Fin m) ≠ ⟨x.val, by omega⟩ := fun heq => hx (Fin.ext (congrArg Fin.val heq).symm)
            have h2 : (⟨j0.val, by omega⟩ : Fin m) ≠ a := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
            rw [interDrop2_eq_false_of_miss_other f ⟨x.val, by omega⟩ a ⟨j0.val, by omega⟩ v h1 h2 hfj0]
            change 0 + listSum (fun j => ind (interDrop2 f ⟨j.val, by omega⟩ a v)) xs ≤ 1
            rw [Nat.zero_add]
            exact ih hnd.2
      exact hl (List.finRange (m - 2)) (List.nodup_finRange (m - 2))
    have hpart_zero_of_two_miss : ∀ (a : Fin m) (j0 j1 : Fin (m - 2)),
        m - 2 ≤ a.val → j0 ≠ j1 → f ⟨j0.val, by omega⟩ v = false → f ⟨j1.val, by omega⟩ v = false →
        listSum (fun j : Fin (m - 2) => ind (interDrop2 f ⟨j.val, by omega⟩ a v)) (List.finRange (m - 2)) = 0 := by
      intro a j0 j1 hage hne hfj0 hfj1
      have hj0lt := j0.isLt; have hj1lt := j1.isLt
      rw [listSum_congr (g := fun _ => 0) (fun j => by
        by_cases hj : j = j0
        · subst hj
          have h1 : (⟨j1.val, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ := fun heq => hne (Fin.ext (congrArg Fin.val heq).symm)
          have h2 : (⟨j1.val, by omega⟩ : Fin m) ≠ a := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
          rw [interDrop2_eq_false_of_miss_other f ⟨j.val, by omega⟩ a ⟨j1.val, by omega⟩ v h1 h2 hfj1]; rfl
        · have h1 : (⟨j0.val, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ := fun heq => hj (Fin.ext (congrArg Fin.val heq).symm)
          have h2 : (⟨j0.val, by omega⟩ : Fin m) ≠ a := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
          rw [interDrop2_eq_false_of_miss_other f ⟨j.val, by omega⟩ a ⟨j0.val, by omega⟩ v h1 h2 hfj0]; rfl),
        listSum_zero]
    -- Direct decomposition of List.finRange m -> exact degree split!
    let missed := (List.finRange (m - 2)).filter (fun j => !f ⟨j.val, by omega⟩ v)
    have hdeg_split : degOf f v =
        listSum (fun j : Fin (m - 2) => ind (f ⟨j.val, by omega⟩ v)) (List.finRange (m - 2)) +
        ind (f i1 v) + ind (f i2 v) := by
      have hdecomp : List.finRange m =
          (List.finRange (m - 2)).map (fun j => ⟨j.val, by omega⟩) ++ [i1, i2] := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          simp only [List.getElem_finRange]
          have h1' : idx < m := by simpa using h1
          by_cases hlt : idx < m - 2
          · rw [List.getElem_append_left (by simp; omega)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hidx : idx - (m - 2) = 0 ∨ idx - (m - 2) = 1 := by omega
            rcases hidx with h0 | h1''
            · simp [h0, i1]; omega
            · simp [h1'', i2]; omega
      unfold degOf
      rw [hdecomp, listSum_append, listSum_map]
      simp only [listSum, Nat.add_zero]
      omega
    have hun_le : ind (unionOf f v) ≤ 1 := by cases unionOf f v <;> decide
    have hlow_sum : listSum (fun j : Fin (m - 2) => ind (f ⟨j.val, by omega⟩ v)) (List.finRange (m - 2)) +
        missed.length = m - 2 := by
      have h := listSum_ind_eq_len_sub_false (fun j : Fin (m - 2) => f ⟨j.val, by omega⟩ v) (List.finRange (m - 2))
      rw [List.length_finRange] at h
      exact h
    have hmiss_match : missed.length = 0 ∨ missed.length = 1 ∨ 2 ≤ missed.length := by omega
    rcases hmiss_match with hm0 | hm1 | hm2
    · -- Case A: ALL j < m - 2 hit v! (So I0 v = 1, and not both f i1 v and f i2 v are true!)
      have hall_low : ∀ j : Fin (m - 2), f ⟨j.val, by omega⟩ v = true := by
        intro j
        cases hfj : f ⟨j.val, by omega⟩ v with
        | true => rfl
        | false =>
          have hmem : j ∈ missed := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hfj]⟩
          have := List.length_pos_of_mem hmem; omega
      have hnot_both : ¬(f i1 v = true ∧ f i2 v = true) := by
        rintro ⟨hi1t, hi2t⟩
        obtain ⟨k, hk⟩ := hno_m v
        have hklt := k.isLt
        by_cases hlt : k.val < m - 2
        · have := hall_low ⟨k.val, hlt⟩; rw [hk] at this; cases this
        · have : k = i1 ∨ k = i2 := by
            by_cases h1 : k.val = m - 2
            · exact Or.inl (Fin.ext h1)
            · exact Or.inr (Fin.ext (by dsimp [i2]; omega))
          rcases this with rfl | rfl
          · rw [hi1t] at hk; cases hk
          · rw [hi2t] at hk; cases hk
      have hI0_le : I0 v ≤ 1 := by dsimp [I0]; cases interDrop2 f i1 i2 v <;> decide
      have hI0_mul : 2 * (m - 3) * I0 v ≤ 2 * (m - 3) * 1 := Nat.mul_le_mul_left _ hI0_le
      cases hi1 : f i1 v <;> cases hi2 : f i2 v
      · -- Both i1, i2 false: deg = m - 2, I1 = 0, I0 = 1, Yt = 0
        have hI1_0 : I1 v = 0 := by
          rw [hI1_split,
              hpart_zero_of_false i2 i1 (by dsimp [i1]; omega) (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega) hi1,
              hpart_zero_of_false i1 i2 (by dsimp [i2]; omega) (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega) hi2]
        have hi1' : ind (f i1 v) = 0 := by rw [hi1]; rfl
        have hi2' : ind (f i2 v) = 0 := by rw [hi2]; rfl
        rw [hI1_0]; omega
      · -- i1 false, i2 true: deg = m - 1, Yt = 1 (interDrop1 f i1 v = true), I1 <= m - 2!
        have hY1 : interDrop1 f i1 v = true := by
          rw [interDrop1_iff]; intro k hne
          have hklt := k.isLt
          by_cases hlt : k.val < m - 2
          · exact hall_low ⟨k.val, hlt⟩
          · have : k = i2 := Fin.ext (by
              have : k.val ≠ m - 2 := fun heq => hne (Fin.ext (by dsimp [i1]; exact heq))
              dsimp [i2]; omega)
            subst this; exact hi2
        have hYt_ge : 1 ≤ Yt v := by dsimp [Yt]; rw [hY1]; simp [ind]
        have hI1_ub : I1 v ≤ m - 2 := by
          rw [hI1_split,
              hpart_zero_of_false i2 i1 (by dsimp [i1]; omega) (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega) hi1]
          have := hpart_le_m2 i1; omega
        have hquad := sq_sub_two m hm
        have hmul_le : (m - 2) * I1 v ≤ (m - 2) * (m - 2) := Nat.mul_le_mul_left (m - 2) hI1_ub
        have hYt_mul : (m * (m - 4) + 2) * 1 ≤ (m * (m - 4) + 2) * Yt v :=
          Nat.mul_le_mul_left _ hYt_ge
        have hi1' : ind (f i1 v) = 0 := by rw [hi1]; rfl
        have hi2' : ind (f i2 v) = 1 := by rw [hi2]; rfl
        omega
      · -- i1 true, i2 false: symmetric to above!
        have hY2 : interDrop1 f i2 v = true := by
          rw [interDrop1_iff]; intro k hne
          have hklt := k.isLt
          by_cases hlt : k.val < m - 2
          · exact hall_low ⟨k.val, hlt⟩
          · have : k = i1 := Fin.ext (by
              have : k.val ≠ m - 1 := fun heq => hne (Fin.ext (by dsimp [i2]; exact heq))
              dsimp [i1]; omega)
            subst this; exact hi1
        have hYt_ge : 1 ≤ Yt v := by dsimp [Yt]; rw [hY2]; simp [ind]
        have hI1_ub : I1 v ≤ m - 2 := by
          rw [hI1_split,
              hpart_zero_of_false i1 i2 (by dsimp [i2]; omega) (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega) hi2]
          have := hpart_le_m2 i2; omega
        have hquad := sq_sub_two m hm
        have hmul_le : (m - 2) * I1 v ≤ (m - 2) * (m - 2) := Nat.mul_le_mul_left (m - 2) hI1_ub
        have hYt_mul : (m * (m - 4) + 2) * 1 ≤ (m * (m - 4) + 2) * Yt v :=
          Nat.mul_le_mul_left _ hYt_ge
        have hi1' : ind (f i1 v) = 1 := by rw [hi1]; rfl
        have hi2' : ind (f i2 v) = 0 := by rw [hi2]; rfl
        omega
      · exact absurd ⟨hi1, hi2⟩ hnot_both
    · -- Case B: EXACTLY ONE j0 < m - 2 misses v! (So I0 v = 0!)
      have hne_nil : missed ≠ [] := fun h => by rw [h] at hm1; simp at hm1
      obtain ⟨j0, rest, hmis⟩ := List.exists_cons_of_ne_nil hne_nil
      have hj0lt := j0.isLt
      have hj0_mem : j0 ∈ missed := by rw [hmis]; exact List.mem_cons_self ..
      have hfj0 : f ⟨j0.val, by omega⟩ v = false := by
        have := (List.mem_filter.mp hj0_mem).2; simpa using this
      have hI0_0 : I0 v = 0 := by
        dsimp [I0]
        rw [interDrop2_eq_false_of_miss_other f i1 i2 ⟨j0.val, by omega⟩ v
          (by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega) hfj0]
        rfl
      rw [hI0_0]; simp only [Nat.mul_zero, Nat.zero_add]
      cases hi1 : f i1 v <;> cases hi2 : f i2 v
      · -- Both i1, i2 false: I1 v = 0
        have hI1_0 : I1 v = 0 := by
          rw [hI1_split,
              hpart_zero_of_false i2 i1 (by dsimp [i1]; omega) (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega) hi1,
              hpart_zero_of_false i1 i2 (by dsimp [i2]; omega) (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega) hi2]
        rw [hI1_0]; simp
      · -- i1 false, i2 true: deg = m - 2, I1 <= 1!
        have hI1_ub : I1 v ≤ 1 := by
          rw [hI1_split,
              hpart_zero_of_false i2 i1 (by dsimp [i1]; omega) (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega) hi1]
          have := hpart_le_1_of_miss i1 j0 (by dsimp [i1]; omega) hfj0; omega
        have hmul_le : (m - 2) * I1 v ≤ (m - 2) * 1 := Nat.mul_le_mul_left _ hI1_ub
        have hi1' : ind (f i1 v) = 0 := by rw [hi1]; rfl
        have hi2' : ind (f i2 v) = 1 := by rw [hi2]; rfl
        omega
      · -- i1 true, i2 false: deg = m - 2, I1 <= 1!
        have hI1_ub : I1 v ≤ 1 := by
          rw [hI1_split,
              hpart_zero_of_false i1 i2 (by dsimp [i2]; omega) (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega) hi2]
          have := hpart_le_1_of_miss i2 j0 (by dsimp [i2]; omega) hfj0; omega
        have hmul_le : (m - 2) * I1 v ≤ (m - 2) * 1 := Nat.mul_le_mul_left _ hI1_ub
        have hi1' : ind (f i1 v) = 1 := by rw [hi1]; rfl
        have hi2' : ind (f i2 v) = 0 := by rw [hi2]; rfl
        omega
      · -- Both i1, i2 true: deg = m - 1, I1 <= 2!
        have hI1_ub : I1 v ≤ 2 := by
          rw [hI1_split]
          have h1 := hpart_le_1_of_miss i2 j0 (by dsimp [i2]; omega) hfj0
          have h2 := hpart_le_1_of_miss i1 j0 (by dsimp [i1]; omega) hfj0
          omega
        have hmul_le : (m - 2) * I1 v ≤ (m - 2) * 2 := Nat.mul_le_mul_left _ hI1_ub
        have hi1' : ind (f i1 v) = 1 := by rw [hi1]; rfl
        have hi2' : ind (f i2 v) = 1 := by rw [hi2]; rfl
        omega
    · -- Case C: AT LEAST TWO distinct j0, j1 < m - 2 miss v! (So I0 = 0 AND I1 = 0!)
      have hnd_m : missed.Nodup := (List.nodup_finRange (m - 2)).filter _
      have hmem_m : ∀ j ∈ missed, f ⟨j.val, by omega⟩ v = false := fun j hj => by
        simpa using (List.mem_filter.mp hj).2
      match missed, hm2, hnd_m, hmem_m with
      | [], hm2, _, _ => simp at hm2
      | [_], hm2, _, _ => simp at hm2
      | j0 :: j1 :: _, _, hnd_m, hmem_m =>
        rw [List.nodup_cons] at hnd_m
        have hj0lt := j0.isLt; have hj1lt := j1.isLt
        have hne : j0 ≠ j1 := fun heq => hnd_m.1 (by subst heq; exact List.mem_cons_self ..)
        have hfj0 : f ⟨j0.val, by omega⟩ v = false := hmem_m j0 (List.mem_cons_self ..)
        have hfj1 : f ⟨j1.val, by omega⟩ v = false := hmem_m j1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hI0_0 : I0 v = 0 := by
          dsimp [I0]
          rw [interDrop2_eq_false_of_miss_other f i1 i2 ⟨j0.val, by omega⟩ v
            (by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega) hfj0]
          rfl
        have hI1_0 : I1 v = 0 := by
          rw [hI1_split,
              hpart_zero_of_two_miss i2 j0 j1 (by dsimp [i2]; omega) hne hfj0 hfj1,
              hpart_zero_of_two_miss i1 j0 j1 (by dsimp [i1]; omega) hne hfj0 hfj1]
        rw [hI0_0, hI1_0]; simp
  -- Step 5: Sum the pointwise inequality over Fin n and simplify!
  have hsum := sumFin_le hpt
  simp only [sumFin_add, sumFin_mul_left] at hsum
  rw [hI0_eq] at hsum
  have h1 : (m - 2) * (2 * (m - 2) * q) ≤ (m - 2) * sumFin I1 := Nat.mul_le_mul_left _ hI1_ge
  have h2 : 2 * sumFin (fun v => degOf f v - ind (unionOf f v)) ≤ 2 * (m - 3) * r + 4 := by
    have h2' := Nat.mul_le_mul_left 2 hex_ub
    rw [Nat.mul_add, ← Nat.mul_assoc] at h2'
    exact h2'
  have h3 : (m * (m - 4) + 2) * sumFin Yt ≤ (m * (m - 4) + 2) * (2 * (q - (t - 1))) :=
    Nat.mul_le_mul_left _ hYt_le
  have halg := halg_caseB m q hm
  have hsub_eq : (m * (m - 4) + 2) * (2 * (q - (t - 1))) + 2 * (m * (m - 4) + 2) * (t - 1) =
      (m * (m - 4) + 2) * (2 * q) := by
    have : 2 * (m * (m - 4) + 2) * (t - 1) = (m * (m - 4) + 2) * (2 * (t - 1)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm]
    rw [this, ← Nat.mul_add]
    congr 1; omega
  omega

/-- **Universal Helly-Order Case A Theorem (`∀ m ≥ 4, q ≥ 2t - 1`)**:
    If `H` is `r`-uniform, satisfies `HasLocal3r3`, is NOT `m`-intersecting, and every
    `(m - 2)`-intersection has cardinality `≥ q`, then:
      `m * (m - 2) * q ≤ 2 * (m - 3) * r + 4` (for `m = 4, 5, 6, 7`, via exact integer
      double-counting `2 * (m - 1) * excess ≥ 2 * (m - 2) * sum_of_(m-2)_intersections`!). -/
theorem erdos616_universal_helly_caseA {n r m q : Nat} (H : Hypergraph n)
    (hm : 4 ≤ m) (hunif : IsUniform H r) (hloc : HasLocal3r3 H r)
    (hmin_q : ∀ g : Fin (m - 2) → Subset n, (∀ i, g i ∈ H.edges) →
      q ≤ card (fun v => (List.finRange (m - 2)).all (fun i => g i v)))
    (hnot_m : ¬ IsKIntersecting H m) :
    m * (m - 2) * q ≤ 2 * (m - 3) * r + 4 := by
  have hex_m : ∃ f : Fin m → Subset n, (∀ i, f i ∈ H.edges) ∧ ∀ v, ∃ i, f i v = false := by
    apply Classical.byContradiction; intro hnone; apply hnot_m; intro f hf
    apply Classical.byContradiction; intro hnv; apply hnone
    refine ⟨f, hf, fun v => ?_⟩; apply Classical.byContradiction; intro hall; apply hnv; refine ⟨v, fun i => ?_⟩
    cases hfi : f i v with
    | true => rfl
    | false => exact absurd ⟨i, hfi⟩ hall
  obtain ⟨f, hf, hno_m⟩ := hex_m
  have hloc_m := hloc m f (by omega) hf hno_m
  have hex := deg_excess_identity f (fun i => hunif (f i) (hf i))
  have hex_ub : sumFin (fun v => degOf f v - ind (unionOf f v)) ≤ (m - 3) * r + 2 := by
    have : (m - 3) * r + 3 * r = m * r := by rw [← Nat.add_mul]; congr 1; omega
    omega
  -- Sum of ALL ordered pairs (a, b) with a ≠ b of card (interDrop2 f a b) is >= m * (m - 1) * q!
  let pairSum : Fin n → Nat := fun v =>
    listSum (fun a : Fin m =>
      listSum (fun b : Fin m => if a = b then 0 else ind (interDrop2 f a b v)) (List.finRange m))
      (List.finRange m)
  have hdrop2_ge : ∀ (a b : Fin m), a ≠ b → q ≤ card (interDrop2 f a b) := by
    intro a b hab
    let rem := (List.finRange m).filter (fun i => decide (i ≠ a) && decide (i ≠ b))
    have hremlen : rem.length = m - 2 := by
      have h := filter_ne_two_length a b hab (List.finRange m) (List.nodup_finRange m)
      simp only [List.length_finRange, List.mem_finRange, ite_true] at h
      change rem.length + 1 + 1 = m at h
      omega
    let g : Fin (m - 2) → Subset n := fun k => f (rem[k.val]'(by omega))
    calc q ≤ card (fun v => (List.finRange (m - 2)).all (fun k => g k v)) := hmin_q g (fun _ => hf _)
      _ ≤ card (interDrop2 f a b) := by
        apply card_le_of_subset; intro v hv; rw [interDrop2_iff]; intro i hna hnb
        have hmem : i ∈ rem := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hna, hnb]⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
        exact (List.all_eq_true.mp hv) ⟨idx, by omega⟩ (List.mem_finRange _)
  -- Step 1: sumFin pairSum >= m * (m - 1) * q
  have hps_ge : m * (m - 1) * q ≤ sumFin pairSum := by
    have hswap1 : ∀ (l : List (Fin m)) (g : Fin m → Fin n → Nat),
        sumFin (fun v => listSum (fun i => g i v) l) = listSum (fun i => sumFin (g i)) l := by
      intro l g; induction l with
      | nil => exact listSum_zero (List.finRange n)
      | cons x xs ih => simp only [listSum]; rw [sumFin_add, ih]
    dsimp [pairSum]
    rw [hswap1]
    have hinner : ∀ a : Fin m, (m - 1) * q ≤
        sumFin (fun v => listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) (List.finRange m)) := by
      intro a
      rw [hswap1]
      have hcnt : ∀ (l : List (Fin m)), l.Nodup →
          (l.length - if a ∈ l then 1 else 0) * q ≤
          listSum (fun b => sumFin (fun v => if a = b then 0 else ind (interDrop2 f a b v))) l := by
        intro l; induction l with
        | nil => intro _; simp [listSum]
        | cons x xs ih =>
          intro hnd; rw [List.nodup_cons] at hnd; have ih' := ih hnd.2
          simp only [listSum, List.length_cons, List.mem_cons]
          by_cases hxa : a = x
          · subst hxa
            simp only [hnd.1, ite_false, Nat.sub_zero] at ih'
            simp [hnd.1, sumFin, listSum_zero]
            exact ih'
          · simp only [hxa, ↓reduceIte, false_or]
            have hge := hdrop2_ge a x hxa
            have hlen1 : (if a ∈ xs then 1 else 0) ≤ xs.length := by
              split; exact List.length_pos_of_mem ‹_›; exact Nat.zero_le _
            have hmul_sub : (xs.length + 1 - if a ∈ xs then 1 else 0) * q =
                (xs.length - if a ∈ xs then 1 else 0) * q + q := by
              have : xs.length + 1 - (if a ∈ xs then 1 else 0) =
                  (xs.length - if a ∈ xs then 1 else 0) + 1 := by omega
              rw [this, Nat.add_mul, Nat.one_mul]
            rw [hmul_sub]; change _ ≤ card (interDrop2 f a x) + _
            omega
      have := hcnt (List.finRange m) (List.nodup_finRange m)
      simpa [List.length_finRange, List.mem_finRange] using this
    have houter : ∀ (l : List (Fin m)), l.length * ((m - 1) * q) ≤
        listSum (fun a => sumFin (fun v => listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) (List.finRange m))) l := by
      intro l; induction l with
      | nil => simp [listSum]
      | cons x xs ih =>
        simp only [listSum, List.length_cons, Nat.add_mul, Nat.one_mul]
        have := hinner x; omega
    have hres := houter (List.finRange m)
    rw [List.length_finRange, ← Nat.mul_assoc] at hres
    exact hres
  -- Step 2: Pointwise bound: (m - 2) * pairSum v <= 2 * (m - 1) * (degOf f v - ind (unionOf f v))!
  -- Check by miss count k = ((List.finRange m).filter (fun i => !f i v)).length >= 1:
  --   k = 1 (deg = m - 1, excess = m - 2): pairSum = 2 * (m - 1)  =>  LHS = 2*(m-2)*(m-1) = RHS!
  --   k = 2 (deg = m - 2, excess = m - 3): pairSum = 2            =>  LHS = 2*(m-2) <= 2*(m-1)*(m-3) (since m >= 4: 2m-4 <= 2m^2-8m+6)!
  --   k >= 3: pairSum = 0!
  have hpt : ∀ v : Fin n,
      (m - 2) * pairSum v ≤ 2 * (m - 1) * (degOf f v - ind (unionOf f v)) := by
    intro v
    let missed := (List.finRange m).filter (fun i => !f i v)
    have hmiss_deg : degOf f v + missed.length = m := degOf_add_miss f v
    have hmiss_pos : 1 ≤ missed.length := by
      obtain ⟨i, hi⟩ := hno_m v
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hi]⟩)
    have hnd_m : missed.Nodup := (List.nodup_finRange m).filter _
    have hmem_m : ∀ x ∈ missed, f x v = false := fun x hx => by
      simpa using (List.mem_filter.mp hx).2
    have hun_le : ind (unionOf f v) ≤ 1 := by cases unionOf f v <;> decide
    match missed, hmiss_deg, hmiss_pos, hnd_m, hmem_m with
    | [], _, hmiss_pos, _, _ => simp at hmiss_pos
    | [c], hmiss_deg, _, _, hmem_m =>
      -- deg = m - 1, pairSum <= 2 * (m - 1) (only pairs with a = c or b = c can be nonzero!)
      have hfc : f c v = false := hmem_m c (List.mem_cons_self ..)
      have hps_ub : pairSum v ≤ 2 * (m - 1) := by
        dsimp [pairSum]
        have hrow : ∀ a : Fin m,
            listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) (List.finRange m) ≤
            if a = c then m - 1 else 1 := by
          intro a
          by_cases hac : a = c
          · subst hac; simp only [↓reduceIte]
            have hcnt : ∀ (l : List (Fin m)), l.Nodup →
                listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) l ≤
                l.length - if a ∈ l then 1 else 0 := by
              intro l; induction l with
              | nil => intro _; simp [listSum]
              | cons x xs ih =>
                intro hnd; rw [List.nodup_cons] at hnd; have ih' := ih hnd.2
                simp only [listSum, List.length_cons, List.mem_cons]
                by_cases hax : a = x
                · subst hax; simp [hnd.1]; omega
                · simp only [hax, ↓reduceIte, false_or]
                  have : (if a ∈ xs then 1 else 0) ≤ xs.length := by
                    split; exact List.length_pos_of_mem ‹_›; exact Nat.zero_le _
                  have hind : ind (interDrop2 f a x v) ≤ 1 := by cases interDrop2 f a x v <;> decide
                  omega
            have := hcnt (List.finRange m) (List.nodup_finRange m)
            simpa [List.length_finRange, List.mem_finRange] using this
          · simp only [hac, ↓reduceIte]
            have hcnt : ∀ (l : List (Fin m)), l.Nodup →
                listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) l ≤ 1 := by
              intro l; induction l with
              | nil => intro _; simp [listSum]
              | cons x xs ih =>
                intro hnd; rw [List.nodup_cons] at hnd; simp only [listSum]
                by_cases hxc : x = c
                · subst hxc
                  have hrest0 : listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) xs = 0 := by
                    rw [listSum_congr_mem (g := fun _ => 0) xs (fun y hy => by
                      have hyc : x ≠ y := fun heq => hnd.1 (by subst heq; exact hy)
                      by_cases hay : a = y
                      · simp [hay]
                      · simp only [hay, ↓reduceIte]
                        rw [interDrop2_eq_false_of_miss_other f a y x v (Ne.symm hac) hyc hfc]; rfl),
                      listSum_zero]
                  rw [hrest0]
                  by_cases hax : a = x
                  · simp [hax]
                  · simp only [hax, ↓reduceIte]; cases interDrop2 f a x v <;> decide
                · have h0 : (if a = x then 0 else ind (interDrop2 f a x v)) = 0 := by
                    split; rfl
                    rw [interDrop2_eq_false_of_miss_other f a x c v (Ne.symm hac) (Ne.symm hxc) hfc]; rfl
                  rw [h0, Nat.zero_add]; exact ih hnd.2
            exact hcnt (List.finRange m) (List.nodup_finRange m)
        have hsum_row := listSum_le hrow (List.finRange m)
        have hsum_ite : ∀ (l : List (Fin m)), l.Nodup →
            listSum (fun a => if a = c then m - 1 else 1) l =
            if c ∈ l then (m - 1) + (l.length - 1) else l.length := by
          intro l; induction l with
          | nil => intro _; simp [listSum]
          | cons x xs ih =>
            intro hnd; rw [List.nodup_cons] at hnd; rw [listSum, ih hnd.2]
            simp only [List.length_cons, List.mem_cons]
            by_cases hxc : x = c
            · subst hxc; simp [hnd.1]
            · have hcx : ¬(c = x) := fun h => hxc h.symm
              simp only [hxc, hcx, ↓reduceIte, false_or]
              split
              · have := List.length_pos_of_mem ‹c ∈ xs›; omega
              · omega
        rw [hsum_ite (List.finRange m) (List.nodup_finRange m)] at hsum_row
        simp [List.length_finRange, List.mem_finRange] at hsum_row
        omega
      have hdeg_eq : degOf f v = m - 1 := by simp at hmiss_deg; omega
      have hmul : (m - 2) * pairSum v ≤ (m - 2) * (2 * (m - 1)) := Nat.mul_le_mul_left _ hps_ub
      have hcomm : (m - 2) * (2 * (m - 1)) = 2 * (m - 1) * (m - 2) := by
        rw [Nat.mul_comm (m - 2)]
      have hex_ge : m - 2 ≤ degOf f v - ind (unionOf f v) := by omega
      have hmul2 : 2 * (m - 1) * (m - 2) ≤ 2 * (m - 1) * (degOf f v - ind (unionOf f v)) :=
        Nat.mul_le_mul_left _ hex_ge
      omega
    | [c1, c2], hmiss_deg, _, hnd_m, hmem_m =>
      -- deg = m - 2, pairSum <= 2 (only (c1, c2) and (c2, c1)!)
      rw [List.nodup_cons] at hnd_m
      have hne12 : c1 ≠ c2 := fun heq => hnd_m.1 (by subst heq; exact List.mem_cons_self ..)
      have hfc1 : f c1 v = false := hmem_m c1 (List.mem_cons_self ..)
      have hfc2 : f c2 v = false := hmem_m c2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hps_ub : pairSum v ≤ 2 := by
        dsimp [pairSum]
        have hrow : ∀ a : Fin m,
            listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) (List.finRange m) ≤
            if a = c1 ∨ a = c2 then 1 else 0 := by
          intro a
          by_cases ha1 : a = c1
          · subst ha1; simp only [true_or, ↓reduceIte]
            have hcnt : ∀ (l : List (Fin m)), l.Nodup →
                listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) l ≤ 1 := by
              intro l; induction l with
              | nil => intro _; simp [listSum]
              | cons x xs ih =>
                intro hnd; rw [List.nodup_cons] at hnd; simp only [listSum]
                by_cases hx2 : x = c2
                · subst hx2
                  have hrest0 : listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) xs = 0 := by
                    rw [listSum_congr_mem (g := fun _ => 0) xs (fun y hy => by
                      have hne : x ≠ y := fun heq => hnd.1 (by subst heq; exact hy)
                      by_cases hay : a = y
                      · simp [hay]
                      · simp only [hay, ↓reduceIte]
                        rw [interDrop2_eq_false_of_miss_other f a y x v (Ne.symm hne12) hne hfc2]; rfl),
                      listSum_zero]
                  rw [hrest0]
                  by_cases hax : a = x
                  · simp [hax]
                  · simp only [hax, ↓reduceIte]; cases interDrop2 f a x v <;> decide
                · have h0 : (if a = x then 0 else ind (interDrop2 f a x v)) = 0 := by
                    split; rfl
                    rw [interDrop2_eq_false_of_miss_other f a x c2 v (Ne.symm hne12) (Ne.symm hx2) hfc2]; rfl
                  rw [h0, Nat.zero_add]; exact ih hnd.2
            exact hcnt (List.finRange m) (List.nodup_finRange m)
          · by_cases ha2 : a = c2
            · subst ha2; simp only [or_true, ↓reduceIte]
              have hcnt : ∀ (l : List (Fin m)), l.Nodup →
                  listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) l ≤ 1 := by
                intro l; induction l with
                | nil => intro _; simp [listSum]
                | cons x xs ih =>
                  intro hnd; rw [List.nodup_cons] at hnd; simp only [listSum]
                  by_cases hx1 : x = c1
                  · subst hx1
                    have hrest0 : listSum (fun b => if a = b then 0 else ind (interDrop2 f a b v)) xs = 0 := by
                      rw [listSum_congr_mem (g := fun _ => 0) xs (fun y hy => by
                        have hne : x ≠ y := fun heq => hnd.1 (by subst heq; exact hy)
                        by_cases hay : a = y
                        · simp [hay]
                        · simp only [hay, ↓reduceIte]
                          rw [interDrop2_eq_false_of_miss_other f a y x v hne12 hne hfc1]; rfl),
                        listSum_zero]
                    rw [hrest0]
                    by_cases hax : a = x
                    · simp [hax]
                    · simp only [hax, ↓reduceIte]; cases interDrop2 f a x v <;> decide
                  · have h0 : (if a = x then 0 else ind (interDrop2 f a x v)) = 0 := by
                      split; rfl
                      rw [interDrop2_eq_false_of_miss_other f a x c1 v hne12 (Ne.symm hx1) hfc1]; rfl
                    rw [h0, Nat.zero_add]; exact ih hnd.2
              exact hcnt (List.finRange m) (List.nodup_finRange m)
            · simp only [ha1, ha2, or_self, ↓reduceIte]
              rw [listSum_congr (g := fun _ => 0) (fun b => by
                by_cases hab : a = b
                · simp [hab]
                · simp only [hab, ↓reduceIte]
                  by_cases hb1 : b = c1
                  · subst hb1
                    rw [interDrop2_eq_false_of_miss_other f a b c2 v (Ne.symm ha2) (Ne.symm hne12) hfc2]; rfl
                  · rw [interDrop2_eq_false_of_miss_other f a b c1 v (Ne.symm ha1) (Ne.symm hb1) hfc1]; rfl),
                listSum_zero]
              exact Nat.le_refl 0
        have hsum_row := listSum_le hrow (List.finRange m)
        have hsum2 : ∀ (l : List (Fin m)), l.Nodup →
            listSum (fun a => if a = c1 ∨ a = c2 then 1 else 0) l ≤ 2 := by
          intro l; induction l with
          | nil => intro _; simp [listSum]
          | cons x xs ih =>
            intro hnd; rw [List.nodup_cons] at hnd; simp only [listSum]
            by_cases hx1 : x = c1
            · subst hx1
              have hle1 : ∀ (ys : List (Fin m)), ys.Nodup → x ∉ ys →
                  listSum (fun a => if a = x ∨ a = c2 then 1 else 0) ys ≤ 1 := by
                intro ys; induction ys with
                | nil => intro _ _; simp [listSum]
                | cons y yrs ihy =>
                  intro hndy hnx; rw [List.nodup_cons] at hndy
                  have hne_yx : y ≠ x := fun heq => hnx (by subst heq; exact List.mem_cons_self ..)
                  have hnx_yrs : x ∉ yrs := fun hm' => hnx (List.mem_cons_of_mem y hm')
                  simp only [listSum, hne_yx, false_or]
                  by_cases hy2 : y = c2
                  · subst hy2
                    have hz : listSum (fun a => if a = x ∨ a = y then 1 else 0) yrs = 0 := by
                      rw [listSum_congr_mem (g := fun _ => 0) yrs (fun z hz => by
                        have hz1 : z ≠ x := fun heq => hnx_yrs (by subst heq; exact hz)
                        have hz2 : z ≠ y := fun heq => hndy.1 (by subst heq; exact hz)
                        simp [hz1, hz2]), listSum_zero]
                    simp [hz]
                  · simp only [hy2, ↓reduceIte, Nat.zero_add]
                    exact ihy hndy.2 hnx_yrs
              have := hle1 xs hnd.2 hnd.1; simp; omega
            · by_cases hx2 : x = c2
              · subst hx2
                have hle1 : ∀ (ys : List (Fin m)), ys.Nodup → x ∉ ys →
                    listSum (fun a => if a = c1 ∨ a = x then 1 else 0) ys ≤ 1 := by
                  intro ys; induction ys with
                  | nil => intro _ _; simp [listSum]
                  | cons y yrs ihy =>
                    intro hndy hnx; rw [List.nodup_cons] at hndy
                    have hne_yx : y ≠ x := fun heq => hnx (by subst heq; exact List.mem_cons_self ..)
                    have hnx_yrs : x ∉ yrs := fun hm' => hnx (List.mem_cons_of_mem y hm')
                    simp only [listSum, hne_yx, or_false]
                    by_cases hy1 : y = c1
                    · subst hy1
                      have hz : listSum (fun a => if a = y ∨ a = x then 1 else 0) yrs = 0 := by
                        rw [listSum_congr_mem (g := fun _ => 0) yrs (fun z hz => by
                          have hz1 : z ≠ y := fun heq => hndy.1 (by subst heq; exact hz)
                          have hz2 : z ≠ x := fun heq => hnx_yrs (by subst heq; exact hz)
                          simp [hz1, hz2]), listSum_zero]
                      simp [hz]
                    · simp only [hy1, ↓reduceIte, Nat.zero_add]
                      exact ihy hndy.2 hnx_yrs
                have := hle1 xs hnd.2 hnd.1; simp; omega
              · simp [hx1, hx2]; exact ih hnd.2
        have := hsum2 (List.finRange m) (List.nodup_finRange m)
        omega
      have hdeg_eq : degOf f v = m - 2 := by simp at hmiss_deg; omega
      have hex_ge : m - 3 ≤ degOf f v - ind (unionOf f v) := by omega
      have hmul : (m - 2) * pairSum v ≤ (m - 2) * 2 := Nat.mul_le_mul_left _ hps_ub
      have hquad := hquad_caseA m hm
      have hmul2 : 2 * (m - 1) * (m - 3) ≤ 2 * (m - 1) * (degOf f v - ind (unionOf f v)) :=
        Nat.mul_le_mul_left _ hex_ge
      omega
    | c1 :: c2 :: c3 :: _, _, _, hnd_m, hmem_m =>
      -- >= 3 missed indices => pairSum v = 0!
      rw [List.nodup_cons] at hnd_m
      have hnd_m2 := hnd_m.2; rw [List.nodup_cons] at hnd_m2
      have hne12 : c1 ≠ c2 := fun heq => hnd_m.1 (by subst heq; exact List.mem_cons_self ..)
      have hne13 : c1 ≠ c3 := fun heq => hnd_m.1 (by subst heq; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hne23 : c2 ≠ c3 := fun heq => hnd_m2.1 (by subst heq; exact List.mem_cons_self ..)
      have hfc1 : f c1 v = false := hmem_m c1 (List.mem_cons_self ..)
      have hfc2 : f c2 v = false := hmem_m c2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hfc3 : f c3 v = false := hmem_m c3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hps0 : pairSum v = 0 := by
        dsimp [pairSum]
        rw [listSum_congr (g := fun _ => 0) (fun a => by
          rw [listSum_congr (g := fun _ => 0) (fun b => by
            split
            · rfl
            · by_cases h1 : c1 ≠ a ∧ c1 ≠ b
              · rw [interDrop2_eq_false_of_miss_other f a b c1 v h1.1 h1.2 hfc1]; rfl
              · by_cases h2 : c2 ≠ a ∧ c2 ≠ b
                · rw [interDrop2_eq_false_of_miss_other f a b c2 v h2.1 h2.2 hfc2]; rfl
                · have h3a : c3 ≠ a := by
                    intro heq; subst heq
                    apply h1; exact ⟨hne13, fun h => by apply h2; exact ⟨hne23, fun h' => hne12 (h.trans h'.symm)⟩⟩
                  have h3b : c3 ≠ b := by
                    intro heq; subst heq
                    apply h1; exact ⟨fun h => by apply h2; exact ⟨fun h' => hne12 (h.trans h'.symm), hne23⟩, hne13⟩
                  rw [interDrop2_eq_false_of_miss_other f a b c3 v h3a h3b hfc3]; rfl),
            listSum_zero]),
          listSum_zero]
      rw [hps0]; simp
  -- Step 3: Sum pointwise bound and cancel (m - 1) > 0!
  have hsum := sumFin_le hpt
  rw [sumFin_mul_left, sumFin_mul_left] at hsum
  have h1 : (m - 2) * (m * (m - 1) * q) ≤ (m - 2) * sumFin pairSum := Nat.mul_le_mul_left _ hps_ge
  have h2 : 2 * (m - 1) * sumFin (fun v => degOf f v - ind (unionOf f v)) ≤ 2 * (m - 1) * ((m - 3) * r + 2) :=
    Nat.mul_le_mul_left _ hex_ub
  have hcomb : (m - 1) * (m * (m - 2) * q) ≤ (m - 1) * (2 * (m - 3) * r + 4) := by
    have hL : (m - 1) * (m * (m - 2) * q) = (m - 2) * (m * (m - 1) * q) := by
      calc (m - 1) * (m * (m - 2) * q)
          = (m - 1) * (m * ((m - 2) * q)) := by rw [Nat.mul_assoc]
        _ = m * ((m - 1) * ((m - 2) * q)) := by rw [Nat.mul_left_comm]
        _ = m * ((m - 2) * ((m - 1) * q)) := by rw [Nat.mul_left_comm (m - 1) (m - 2)]
        _ = (m - 2) * (m * ((m - 1) * q)) := by rw [Nat.mul_left_comm]
        _ = (m - 2) * (m * (m - 1) * q) := by rw [Nat.mul_assoc]
    have hR : (m - 1) * (2 * (m - 3) * r + 4) = 2 * (m - 1) * ((m - 3) * r + 2) := by
      have h2 : 2 * ((m - 3) * r + 2) = 2 * (m - 3) * r + 4 := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
      rw [← h2, ← Nat.mul_assoc, Nat.mul_comm (m - 1) 2]
    omega
  exact Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < m - 1)

/-- Helper: Any non-empty finite hypergraph has a tuple of length `k` attaining the minimum
    `k`-intersection cardinality. -/
theorem exists_min_k_inter {n k : Nat} (H : Hypergraph n)
    (hnonempty : ∃ E, E ∈ H.edges) :
    ∃ (q : Nat) (E : Fin k → Subset n),
      (∀ i, E i ∈ H.edges) ∧
      card (fun v => (List.finRange k).all (fun i => E i v)) = q ∧
      (∀ g : Fin k → Subset n, (∀ i, g i ∈ H.edges) →
        q ≤ card (fun v => (List.finRange k).all (fun i => g i v))) := by
  let P : Nat → Prop := fun q =>
    ∃ E : Fin k → Subset n, (∀ i, E i ∈ H.edges) ∧
      card (fun v => (List.finRange k).all (fun i => E i v)) = q
  obtain ⟨E₀, hE₀⟩ := hnonempty
  obtain ⟨qmin, ⟨E, hE, hcard⟩, hmin⟩ := exists_min_nat (P := P) ⟨_, fun _ => E₀, fun _ => hE₀, rfl⟩
  exact ⟨qmin, E, hE, hcard, fun g hg => hmin _ ⟨g, hg, rfl⟩⟩

/-- **MAIN THEOREM 616.1 (Complete Unconditional Closure of ALL 4-Intersecting Hypergraphs
    for Erdős Problem #616, Strictly Below `3r/16`)**:
    For EVERY `r ≥ 3` and EVERY non-empty 4-intersecting `r`-uniform hypergraph `H`
    satisfying `HasLocal3r3 H r` with `TauGe H t` (`t ≥ 2`):
      `11 * t ≤ 2 * r + 9`  (hence `t ≤ (2/11) * r + 9/11 < (3/16) * r` for all large `r`!). -/
theorem erdos616_four_intersecting_closure {n r t : Nat} (H : Hypergraph n)
    (_hr : 3 ≤ r) (ht : 2 ≤ t) (hnonempty : ∃ E, E ∈ H.edges)
    (hunif : IsUniform H r) (hloc : HasLocal3r3 H r) (htau : TauGe H t)
    (h4int : IsKIntersecting H 4) :
    11 * t ≤ 2 * r + 9 := by
  by_cases h5 : IsKIntersecting H 5
  · by_cases h6 : IsKIntersecting H 6
    · by_cases h7 : IsKIntersecting H 7
      · -- 7-intersecting: universal s-intersecting bound gives 6 * (t - 1) < r!
        have hlt := s_intersecting_tau_bound H hnonempty hunif (by omega) h7 htau (by omega)
        omega
      · -- m = 7 (6-intersecting, not 7-intersecting): 29 * t <= 4 * r + 25 or 35 * t <= 4 * r + 20!
        obtain ⟨q, E, hE, hq_eq, hmin_q⟩ := exists_min_k_inter (k := 5) H hnonempty
        have hq_lo : t ≤ q := by rw [← hq_eq]; exact k_inter_ge_tau H h6 htau E hE
        by_cases hq_hi : q ≤ 2 * (t - 1)
        · have hb := erdos616_universal_helly_caseB (m := 7) H (by omega) ht hunif hloc htau
            E hE hmin_q hq_eq hq_lo hq_hi
          omega
        · have ha := erdos616_universal_helly_caseA (m := 7) H (by omega) hunif hloc hmin_q h7
          omega
    · -- m = 6 (5-intersecting, not 6-intersecting): 19 * t <= 3 * r + 16 or 24 * t <= 3 * r + 14!
      obtain ⟨q, E, hE, hq_eq, hmin_q⟩ := exists_min_k_inter (k := 4) H hnonempty
      have hq_lo : t ≤ q := by rw [← hq_eq]; exact k_inter_ge_tau H h5 htau E hE
      by_cases hq_hi : q ≤ 2 * (t - 1)
      · have hb := erdos616_universal_helly_caseB (m := 6) H (by omega) ht hunif hloc htau
          E hE hmin_q hq_eq hq_lo hq_hi
        omega
      · have ha := erdos616_universal_helly_caseA (m := 6) H (by omega) hunif hloc hmin_q h6
        omega
  · -- m = 5 (4-intersecting, not 5-intersecting): 11 * t <= 2 * r + 9 or 15 * t <= 2 * r + 9!
    obtain ⟨q, E, hE, hq_eq, hmin_q⟩ := exists_min_k_inter (k := 3) H hnonempty
    have hq_lo : t ≤ q := by rw [← hq_eq]; exact k_inter_ge_tau H h4int htau E hE
    by_cases hq_hi : q ≤ 2 * (t - 1)
    · have hb := erdos616_universal_helly_caseB (m := 5) H (by omega) ht hunif hloc htau
        E hE hmin_q hq_eq hq_lo hq_hi
      omega
    · have ha := erdos616_universal_helly_caseA (m := 5) H (by omega) hunif hloc hmin_q h5
      omega

/-- **Corollary (`m = 4` Farkas bound)**: If `t ≤ s ≤ 2 * (t - 1)`, then `3 * s + 2 * t ≤ r + 4`. -/
theorem erdos616_m4_farkas_bound {n r s t : Nat} (H : Hypergraph n)
    (ht : 2 ≤ t) (hunif : IsUniform H r) (hloc : HasLocal3r3 H r) (htau : TauGe H t)
    (E₀ E₁ : Subset n) (hE₀ : E₀ ∈ H.edges) (hE₁ : E₁ ∈ H.edges)
    (hmin : ∀ A ∈ H.edges, ∀ B ∈ H.edges, s ≤ card (inter A B))
    (hs_eq : card (inter E₀ E₁) = s) (hs_lo : t ≤ s) (hs_hi : s ≤ 2 * (t - 1)) :
    3 * s + 2 * t ≤ r + 4 := by
  have hmin2 : ∀ g : Fin 2 → Subset n, (∀ i, g i ∈ H.edges) →
      s ≤ card (fun v => (List.finRange 2).all (fun i => g i v)) := by
    intro g hg
    have hcard_eq : card (fun v => (List.finRange 2).all (fun i => g i v)) = card (inter (g 0) (g 1)) := by
      apply card_congr; intro v; simp [List.finRange_succ, inter]
    rw [hcard_eq]; exact hmin (g 0) (hg 0) (g 1) (hg 1)
  have hq_eq : card (fun v => (List.finRange 2).all (fun i => vec2 E₀ E₁ i v)) = s := by
    have hcard_eq : card (fun v => (List.finRange 2).all (fun i => vec2 E₀ E₁ i v)) = card (inter E₀ E₁) := by
      apply card_congr; intro v; simp [List.finRange_succ, vec2, inter]
    rw [hcard_eq, hs_eq]
  have hb := erdos616_universal_helly_caseB (m := 4) H (by omega) ht hunif hloc htau
    (vec2 E₀ E₁) (fun i => by rcases i with ⟨iv, hlt⟩; match iv, hlt with | 0, _ => exact hE₀ | 1, _ => exact hE₁)
    hmin2 hq_eq hs_lo hs_hi
  omega

/-- **Corollary (`m = 4` large-`s` bound)**: If `¬ IsKIntersecting H 4`, then `4 * s ≤ r + 2`. -/
theorem erdos616_m4_large_s {n r s : Nat} (H : Hypergraph n)
    (hunif : IsUniform H r) (hloc : HasLocal3r3 H r)
    (hmin : ∀ A ∈ H.edges, ∀ B ∈ H.edges, s ≤ card (inter A B))
    (hnot4 : ¬ IsKIntersecting H 4) :
    4 * s ≤ r + 2 := by
  have hmin2 : ∀ g : Fin 2 → Subset n, (∀ i, g i ∈ H.edges) →
      s ≤ card (fun v => (List.finRange 2).all (fun i => g i v)) := by
    intro g hg
    have hcard_eq : card (fun v => (List.finRange 2).all (fun i => g i v)) = card (inter (g 0) (g 1)) := by
      apply card_congr; intro v; simp [List.finRange_succ, inter]
    rw [hcard_eq]; exact hmin (g 0) (hg 0) (g 1) (hg 1)
  have ha := erdos616_universal_helly_caseA (m := 4) H (by omega) hunif hloc hmin2 hnot4
  omega

/-- **Knife-Edge Triple Bound (`m = 4`)**:
    For ANY 4 edges `E₀, E₁, E₂, E₃ ∈ H.edges` with empty 4-wise intersection `E₀ ∩ E₁ ∩ E₂ ∩ E₃ = ∅`
    and pairwise intersections `≥ s`:
      `3 * s + 2 * |E₀ ∩ E₂ ∩ E₃| ≤ r + 2`  (and symmetrically `3 * s + 2 * |E₁ ∩ E₂ ∩ E₃| ≤ r + 2`).
    In particular, if `s ≥ t` and `6 * |E₀ ∩ E₂ ∩ E₃| ≥ 7 * t`, then `16 * t ≤ 3 * r + 6`! -/
theorem erdos616_m4_triple_bound {n r s : Nat} (H : Hypergraph n)
    (hunif : IsUniform H r) (hloc : HasLocal3r3 H r)
    (E₀ E₁ E₂ E₃ : Subset n)
    (hE₀ : E₀ ∈ H.edges) (hE₁ : E₁ ∈ H.edges) (hE₂ : E₂ ∈ H.edges) (hE₃ : E₃ ∈ H.edges)
    (hmin : ∀ A ∈ H.edges, ∀ B ∈ H.edges, s ≤ card (inter A B))
    (hempty : ∀ v : Fin n, ¬(E₀ v = true ∧ E₁ v = true ∧ E₂ v = true ∧ E₃ v = true)) :
    3 * s + 2 * card (inter (inter E₀ E₂) E₃) ≤ r + 2 := by
  let f : Fin 4 → Subset n := fun i =>
    match i.val with | 0 => E₀ | 1 => E₁ | 2 => E₂ | _ => E₃
  have hf : ∀ i : Fin 4, f i ∈ H.edges := fun ⟨iv, hlt⟩ => by
    match iv, hlt with
    | 0, _ => exact hE₀ | 1, _ => exact hE₁ | 2, _ => exact hE₂ | 3, _ => exact hE₃
  have hno4 : ∀ v : Fin n, ∃ i : Fin 4, f i v = false := by
    intro v; apply Classical.byContradiction; intro hall
    apply hempty v
    have hget : ∀ i : Fin 4, f i v = true := fun i => by
      cases hfi : f i v with
      | true => rfl
      | false => exact absurd ⟨i, hfi⟩ hall
    exact ⟨hget 0, hget 1, hget 2, hget 3⟩
  have hloc4 := hloc 4 f (by omega) hf hno4
  have hex := deg_excess_identity f (fun i => hunif (f i) (hf i))
  have hpt : ∀ v : Fin n,
      ind (inter E₀ E₁ v) + ind (inter E₁ E₂ v) + ind (inter E₁ E₃ v) +
      2 * ind (inter (inter E₀ E₂) E₃ v) ≤ degOf f v - ind (unionOf f v) := by
    intro v
    have hne := hempty v
    have hdeg : degOf f v = ind (E₀ v) + ind (E₁ v) + ind (E₂ v) + ind (E₃ v) := by
      unfold degOf; simp [List.finRange_succ, listSum, f]; omega
    have hu : unionOf f v = (E₀ v || (E₁ v || (E₂ v || E₃ v))) := by
      unfold unionOf; simp [List.finRange_succ, f]
    rw [hdeg, hu]
    unfold inter
    cases h0 : E₀ v <;> cases h1 : E₁ v <;> cases h2 : E₂ v <;> cases h3 : E₃ v <;>
      try (simp [ind]; done)
    exact absurd ⟨h0, h1, h2, h3⟩ hne
  have hsum := sumFin_le hpt
  simp only [sumFin_add, sumFin_mul_left] at hsum
  change card (inter E₀ E₁) + card (inter E₁ E₂) + card (inter E₁ E₃) +
    2 * card (inter (inter E₀ E₂) E₃) ≤ sumFin (fun v => degOf f v - ind (unionOf f v)) at hsum
  have h01 := hmin E₀ hE₀ E₁ hE₁
  have h12 := hmin E₁ hE₁ E₂ hE₂
  have h13 := hmin E₁ hE₁ E₃ hE₃
  omega

/-- **MAIN THEOREM 616.2 (Complete Closure of Erdős #616 Outside `s ∈ [t, (10/9) t)`)**:
    For EVERY `r ≥ 3` and EVERY non-empty `r`-uniform hypergraph `H` satisfying `HasLocal3r3 H r`
    with `TauGe H t` (`t ≥ 2`), let `s` be the minimum pairwise intersection cardinality of `H`.
    1. Always `5 * t ≤ r + 4` (recovers `EHT91`'s `1/5` bound unconditionally).
    2. If `9 * s ≥ 10 * t`, then `16 * t ≤ 3 * r + 12` (closes EVERY `s ≥ (10/9) t` at `3/16`!). -/
theorem erdos616_full_pairwise_closure {n r s t : Nat} (H : Hypergraph n)
    (hr : 3 ≤ r) (ht : 2 ≤ t) (hnonempty : ∃ E, E ∈ H.edges)
    (hunif : IsUniform H r) (hloc : HasLocal3r3 H r) (htau : TauGe H t)
    (hmin : ∀ A ∈ H.edges, ∀ B ∈ H.edges, s ≤ card (inter A B))
    (hs_att : ∃ E₀ ∈ H.edges, ∃ E₁ ∈ H.edges, card (inter E₀ E₁) = s) :
    5 * t ≤ r + 4 ∧ (10 * t ≤ 9 * s → 16 * t ≤ 3 * r + 12) := by
  have h3 := erdos616_three_intersecting H hr hunif hloc
  obtain ⟨E₀, hE₀, E₁, hE₁, hs_eq⟩ := hs_att
  have hs_lo : t ≤ s := by
    have hge := k_inter_ge_tau (k := 2) H h3 htau (vec2 E₀ E₁) (fun i => by
      rcases i with ⟨iv, hlt⟩; match iv, hlt with | 0, _ => exact hE₀ | 1, _ => exact hE₁)
    have hcard_eq : card (fun v => (List.finRange 2).all (fun i => vec2 E₀ E₁ i v)) =
        card (inter E₀ E₁) := by
      apply card_congr; intro v
      simp [List.finRange_succ, vec2, inter]
    omega
  by_cases h4 : IsKIntersecting H 4
  · have h11 := erdos616_four_intersecting_closure H hr ht hnonempty hunif hloc htau h4
    constructor
    · omega
    · intro _; omega
  · by_cases hs_hi : s ≤ 2 * (t - 1)
    · have hcase := erdos616_m4_farkas_bound H ht hunif hloc htau E₀ E₁ hE₀ hE₁ hmin hs_eq hs_lo hs_hi
      constructor
      · omega
      · intro h10; omega
    · have hbig := erdos616_m4_large_s H hunif hloc hmin h4
      constructor
      · omega
      · intro _; omega

/-! ### 7. Erdős Problem #616 — Complement-Design Star Rigidity Theorem on `[3t - 1]` -/

/-- **THEOREM 616.3 (Complement-Design Star Rigidity)**:
    For every `t ≥ 2`, if `H` is a `t`-uniform hypergraph on `Fin (3 * t - 1)` such that:
      (1) every `(t - 1)`-subset of `Fin (3 * t - 1)` is contained in some edge of `H`, and
      (2) no 3 edges of `H` cover `Fin (3 * t - 1)`,
    then `H` is a **star**: there exists a universal center `c : Fin (3 * t - 1)` lying in
    EVERY edge of `H`! -/
theorem erdos616_complement_star_rigidity {t : Nat} (ht : 2 ≤ t)
    (H : Hypergraph (3 * t - 1)) (hnonempty : ∃ E, E ∈ H.edges)
    (hunif : IsUniform H t)
    (hcov : ∀ T : Subset (3 * t - 1), card T = t - 1 →
      ∃ E ∈ H.edges, ∀ v, T v = true → E v = true)
    (hno3 : ∀ E₁ ∈ H.edges, ∀ E₂ ∈ H.edges, ∀ E₃ ∈ H.edges,
      ∃ v : Fin (3 * t - 1), E₁ v = false ∧ E₂ v = false ∧ E₃ v = false) :
    ∃ c : Fin (3 * t - 1), ∀ E ∈ H.edges, E c = true := by
  obtain ⟨E₀, hE₀⟩ := hnonempty
  let R : Subset (3 * t - 1) := compl E₀
  have hE₀c : card E₀ = t := hunif E₀ hE₀
  have hRc : card R = 2 * t - 1 := by
    have := card_add_compl E₀
    change card E₀ + card R = 3 * t - 1 at this
    omega
  -- Helper: any edge E containing a (t-1)-subset T of R has a unique extra vertex v ∉ T,
  -- and that extra vertex MUST lie in E₀!
  have hextra_in_E₀ : ∀ (T : Subset (3 * t - 1)), (∀ v, T v = true → R v = true) → card T = t - 1 →
      ∀ E ∈ H.edges, (∀ v, T v = true → E v = true) →
      ∃ a : Fin (3 * t - 1), E₀ a = true ∧ ∀ v, E v = true ↔ (T v = true ∨ v = a) := by
    intro T hTR hTc E hE hTE
    -- card (sdiff E T) = 1
    have hsdiff1 : card (sdiff E T) = 1 := by
      have hi : card (inter E T) = card T := by
        apply card_congr; intro v; cases hT : T v with
        | false => simp [inter, hT]
        | true => simp [inter, hT, hTE v hT]
      have hsd := card_sdiff_add_inter E T
      rw [hunif E hE, hi, hTc] at hsd; omega
    obtain ⟨a, ha⟩ := exists_mem_of_card_pos (sdiff E T) (by omega)
    have haE : E a = true := (Bool.and_eq_true _ _).mp ha |>.1
    have haT : T a = false := by
      have := (Bool.and_eq_true _ _).mp ha |>.2; simpa using this
    -- Uniqueness of extra vertex a: any other vertex in sdiff E T equals a
    have huniq : ∀ v, sdiff E T v = true → v = a := by
      intro v hv
      apply Classical.byContradiction; intro hne
      have hge2 : 2 ≤ card (sdiff E T) := by
        have h2 : ∀ (l : List (Fin (3 * t - 1))), l.Nodup → v ∈ l → a ∈ l →
            2 ≤ listSum (fun u => ind (sdiff E T u)) l := by
          intro l; induction l with
          | nil => intro _ hm _; cases hm
          | cons x xs ih =>
            intro hnd hmv hma; rw [List.nodup_cons] at hnd; simp only [listSum]
            rcases List.mem_cons.mp hmv with rfl | hmv'
            · rcases List.mem_cons.mp hma with rfl | hma'
              · exact absurd rfl hne
              · have h1 : 1 ≤ listSum (fun u => ind (sdiff E T u)) xs := by
                  have hpos : ∀ (ys : List (Fin (3 * t - 1))), a ∈ ys → 1 ≤ listSum (fun u => ind (sdiff E T u)) ys := by
                    intro ys; induction ys with
                    | nil => intro h; cases h
                    | cons y yrs ihy =>
                      intro h; simp only [listSum]; rcases List.mem_cons.mp h with rfl | h'
                      · simp [ind, ha]
                      · have := ihy h'; omega
                  exact hpos xs hma'
                have hv1 : ind (sdiff E T v) = 1 := by rw [hv]; rfl
                omega
            · rcases List.mem_cons.mp hma with rfl | hma'
              · have h1 : 1 ≤ listSum (fun u => ind (sdiff E T u)) xs := by
                  have hpos : ∀ (ys : List (Fin (3 * t - 1))), v ∈ ys → 1 ≤ listSum (fun u => ind (sdiff E T u)) ys := by
                    intro ys; induction ys with
                    | nil => intro h; cases h
                    | cons y yrs ihy =>
                      intro h; simp only [listSum]; rcases List.mem_cons.mp h with rfl | h'
                      · simp [ind, hv]
                      · have := ihy h'; omega
                  exact hpos xs hmv'
                have ha1 : ind (sdiff E T a) = 1 := by rw [ha]; rfl
                omega
              · have := ih hnd.2 hmv' hma'; omega
        exact h2 (List.finRange _) (List.nodup_finRange _) (List.mem_finRange v) (List.mem_finRange a)
      omega
    -- Prove E₀ a = true! If E₀ a = false (so R a = true), then R \ (T ∪ {a}) has size t - 1!
    have haE₀ : E₀ a = true := by
      apply Classical.byContradiction; intro ha_not
      have haE₀f : E₀ a = false := Bool.eq_false_iff.mpr ha_not
      let T₂ : Subset (3 * t - 1) := sdiff R E
      have hT₂c : card T₂ = t - 1 := by
        have hi : card (inter R E) = t := by
          have : card (inter R E) = card E := by
            apply card_congr; intro v; cases hEv : E v with
            | false => simp [inter, hEv]
            | true =>
              cases hTv : T v with
              | true => simp [inter, hEv, hTR v hTv]
              | false =>
                have hsd : sdiff E T v = true := by simp [sdiff, hEv, hTv]
                have hveq := huniq v hsd; subst hveq; simp [inter, hEv, R, compl, haE₀f]
          rw [this, hunif E hE]
        change card (sdiff R E) = t - 1
        have hsd := card_sdiff_add_inter R E
        omega
      obtain ⟨E₂, hE₂, hT₂E₂⟩ := hcov T₂ hT₂c
      obtain ⟨v, hv0, hv1, hv2⟩ := hno3 E₀ hE₀ E hE E₂ hE₂
      have hT₂v : T₂ v = true := by simp [T₂, sdiff, R, compl, hv0, hv1]
      have := hT₂E₂ v hT₂v
      rw [hv2] at this; cases this
    refine ⟨a, haE₀, fun v => ?_⟩
    constructor
    · intro hEv
      cases hTv : T v with
      | true => exact Or.inl rfl
      | false => exact Or.inr (huniq v (by simp [sdiff, hEv, hTv]))
    · rintro (hTv | rfl)
      · exact hTE v hTv
      · exact haE
  -- Key lemma: if T₁, T₂ ⊆ R are DISJOINT (t-1)-subsets, their extra vertices a₁, a₂ ∈ E₀ are EQUAL!
  have hdisj_same : ∀ (T₁ T₂ : Subset (3 * t - 1)),
      (∀ v, T₁ v = true → R v = true) → card T₁ = t - 1 →
      (∀ v, T₂ v = true → R v = true) → card T₂ = t - 1 →
      (∀ v, ¬(T₁ v = true ∧ T₂ v = true)) →
      ∀ (a₁ a₂ : Fin (3 * t - 1)),
      (∃ E₁ ∈ H.edges, ∀ v, E₁ v = true ↔ (T₁ v = true ∨ v = a₁)) → E₀ a₁ = true →
      (∃ E₂ ∈ H.edges, ∀ v, E₂ v = true ↔ (T₂ v = true ∨ v = a₂)) → E₀ a₂ = true →
      a₁ = a₂ := by
    intro T₁ T₂ hT₁R hT₁c hT₂R hT₂c hdisj a₁ a₂ ⟨E₁, hE₁, hE₁iff⟩ ha₁ ⟨E₂, hE₂, hE₂iff⟩ ha₂
    apply Classical.byContradiction; intro hne
    -- E₁ and E₂ are disjoint! So |E₁ ∪ E₂| = 2*t, leaving complement T₃ of size t - 1!
    have hEdisj : ∀ v, ¬(E₁ v = true ∧ E₂ v = true) := by
      intro v ⟨h1, h2⟩
      rcases (hE₁iff v).mp h1 with ht1 | hEq1 <;> rcases (hE₂iff v).mp h2 with ht2 | hEq2
      · exact hdisj v ⟨ht1, ht2⟩
      · have hRv := hT₁R v ht1; rw [hEq2] at hRv; simp [R, compl, ha₂] at hRv
      · have hRv := hT₂R v ht2; rw [hEq1] at hRv; simp [R, compl, ha₁] at hRv
      · exact hne (hEq1.symm.trans hEq2)
    let T₃ : Subset (3 * t - 1) := compl (union E₁ E₂)
    have hT₃c : card T₃ = t - 1 := by
      have hi0 : card (inter E₁ E₂) = 0 := by
        unfold card sumFin
        rw [listSum_congr (g := fun _ => 0) (fun v => by
          cases h1 : E₁ v <;> cases h2 : E₂ v <;> try (simp [inter, ind, h1, h2]; done)
          exact absurd ⟨h1, h2⟩ (hEdisj v)), listSum_zero]
      have hu := card_inter_add_union E₁ E₂
      have hc := card_add_compl (union E₁ E₂)
      change card (compl (union E₁ E₂)) = t - 1
      rw [hunif E₁ hE₁, hunif E₂ hE₂] at hu
      omega
    obtain ⟨E₃, hE₃, hT₃E₃⟩ := hcov T₃ hT₃c
    obtain ⟨v, hv1, hv2, hv3⟩ := hno3 E₁ hE₁ E₂ hE₂ E₃ hE₃
    have hT₃v : T₃ v = true := by simp [T₃, compl, union, hv1, hv2]
    have := hT₃E₃ v hT₃v
    rw [hv3] at this; cases this
  -- Kneser 1-swap lemma: if T₁, T₂ ⊆ R have |T₁ ∩ T₂| = t - 2, then R \ (T₁ ∪ T₂) has size t - 1
  -- and is disjoint from BOTH T₁ and T₂, so a₁ = a₃ = a₂!
  -- General induction on k = card (sdiff T₁ T₂): all (t-1)-subsets of R have the SAME extra vertex c ∈ E₀!
  obtain ⟨T₀, hT₀R, hT₀c⟩ := exists_subset_of_card R (t - 1) (by omega)
  obtain ⟨E_T₀, hE_T₀, hT₀E⟩ := hcov T₀ hT₀c
  obtain ⟨c, hcE₀, hc_iff⟩ := hextra_in_E₀ T₀ hT₀R hT₀c E_T₀ hE_T₀ hT₀E
  have hall_R_same : ∀ (k : Nat) (T : Subset (3 * t - 1)),
      (∀ v, T v = true → R v = true) → card T = t - 1 → card (sdiff T T₀) ≤ k →
      ∀ E ∈ H.edges, (∀ v, T v = true → E v = true) → E c = true ∧
        ∀ v, E v = true ↔ (T v = true ∨ v = c) := by
    intro k
    induction k with
    | zero =>
      intro T hTR hTc hsd0 E hE hTE
      -- T = T₀!
      have hTeq : ∀ v, T v = T₀ v := by
        intro v
        have hsd_f : sdiff T T₀ v = false := by
          cases hs : sdiff T T₀ v with
          | false => rfl
          | true => have := card_pos_of_mem (sdiff T T₀) v hs; omega
        have hsub : ∀ u, T u = true → T₀ u = true := by
          intro u hu
          cases hu0 : T₀ u with
          | true => rfl
          | false =>
            have hsd_u : sdiff T T₀ u = true := by simp [sdiff, hu, hu0]
            have := card_pos_of_mem (sdiff T T₀) u hsd_u; omega
        have hsd2 : card (sdiff T₀ T) = 0 := by
          have hi : card (inter T₀ T) = card T := by
            apply card_congr; intro u; cases hTu : T u with
            | false => simp [inter, hTu]
            | true => simp [inter, hTu, hsub u hTu]
          have := card_sdiff_add_inter T₀ T; omega
        cases hTv : T v with
        | true => exact (hsub v hTv).symm
        | false =>
          cases hT0v : T₀ v with
          | false => rfl
          | true =>
            have := card_pos_of_mem (sdiff T₀ T) v (by simp [sdiff, hT0v, hTv]); omega
      obtain ⟨a, haE₀, haiff⟩ := hextra_in_E₀ T hTR hTc E hE hTE
      -- Pick any T' ⊆ R \ T₀ of size t - 1 (card (R \ T₀) = t >= t - 1)
      have hRT0 : card (sdiff R T₀) = t := by
        have hi : card (inter R T₀) = t - 1 := by
          have : card (inter R T₀) = card T₀ := by
            apply card_congr; intro v; cases h0 : T₀ v with
            | false => simp [inter, h0]
            | true => simp [inter, h0, hT₀R v h0]
          rw [this, hT₀c]
        have := card_sdiff_add_inter R T₀; omega
      obtain ⟨T', hT'sub, hT'c⟩ := exists_subset_of_card (sdiff R T₀) (t - 1) (by omega)
      have hT'R : ∀ v, T' v = true → R v = true := fun v hv => (Bool.and_eq_true _ _).mp (hT'sub v hv) |>.1
      have hT'disj0 : ∀ v, ¬(T₀ v = true ∧ T' v = true) := by
        intro v ⟨h0, h'⟩; have := (Bool.and_eq_true _ _).mp (hT'sub v h') |>.2; simp [h0] at this
      have hT'disj : ∀ v, ¬(T v = true ∧ T' v = true) := fun v h => hT'disj0 v ⟨hTeq v ▸ h.1, h.2⟩
      obtain ⟨E', hE', hT'E'⟩ := hcov T' hT'c
      obtain ⟨a', ha'E₀, ha'iff⟩ := hextra_in_E₀ T' hT'R hT'c E' hE' hT'E'
      have hca' : c = a' := hdisj_same T₀ T' hT₀R hT₀c hT'R hT'c hT'disj0 c a' ⟨E_T₀, hE_T₀, hc_iff⟩ hcE₀ ⟨E', hE', ha'iff⟩ ha'E₀
      have haa' : a = a' := hdisj_same T T' hTR hTc hT'R hT'c hT'disj a a' ⟨E, hE, haiff⟩ haE₀ ⟨E', hE', ha'iff⟩ ha'E₀
      have hac : a = c := haa'.trans hca'.symm
      subst hac
      exact ⟨(haiff a).mpr (Or.inr rfl), haiff⟩
    | succ k' ih =>
      intro T hTR hTc hsd E hE hTE
      by_cases hle : card (sdiff T T₀) ≤ k'
      · exact ih T hTR hTc hle E hE hTE
      · -- Pick x ∈ T \ T₀ and y ∈ T₀ \ T, form T_mid = (T \ {x}) ∪ {y} with |T_mid \ T₀| = k'!
        obtain ⟨x, hx⟩ := exists_mem_of_card_pos (sdiff T T₀) (by omega)
        have hxT : T x = true := (Bool.and_eq_true _ _).mp hx |>.1
        have hxT0 : T₀ x = false := by have := (Bool.and_eq_true _ _).mp hx |>.2; simpa using this
        have hsd2_pos : 0 < card (sdiff T₀ T) := by
          have h1 := card_sdiff_add_inter T T₀
          have h2 := card_sdiff_add_inter T₀ T
          have hcomm : card (inter T T₀) = card (inter T₀ T) := card_congr (fun v => Bool.and_comm _ _)
          omega
        obtain ⟨y, hy⟩ := exists_mem_of_card_pos (sdiff T₀ T) hsd2_pos
        have hyT0 : T₀ y = true := (Bool.and_eq_true _ _).mp hy |>.1
        have hyT : T y = false := by have := (Bool.and_eq_true _ _).mp hy |>.2; simpa using this
        have hxy : x ≠ y := fun heq => by subst heq; rw [hxT] at hyT; cases hyT
        let Tm : Subset (3 * t - 1) := fun v => (T v && !decide (v = x)) || decide (v = y)
        have hTmR : ∀ v, Tm v = true → R v = true := by
          intro v hv; dsimp [Tm] at hv
          rcases Bool.or_eq_true_iff.mp hv with h1 | h2
          · exact hTR v ((Bool.and_eq_true _ _).mp h1).1
          · have hvy : v = y := of_decide_eq_true h2; rw [hvy]; exact hT₀R y hyT0
        have hTmc : card Tm = t - 1 := by
          have h1 : card Tm + card (fun v : Fin (3 * t - 1) => decide (v = x)) =
              card T + card (fun v : Fin (3 * t - 1) => decide (v = y)) := by
            unfold card; rw [← sumFin_add, ← sumFin_add]
            apply sumFin_congr; intro v
            by_cases hvx : v = x
            · subst hvx; simp [Tm, hxy, hxT, ind]
            · by_cases hvy : v = y
              · subst hvy; simp [Tm, hvx, hyT, ind]
              · simp [Tm, hvx, hvy, ind]
          rw [card_singleton x, card_singleton y] at h1
          omega
        have hTm_sd : card (sdiff Tm T₀) ≤ k' := by
          have h1 : card (sdiff Tm T₀) + card (fun v : Fin (3 * t - 1) => decide (v = x)) =
              card (sdiff T T₀) := by
            unfold card; rw [← sumFin_add]
            apply sumFin_congr; intro v
            by_cases hvx : v = x
            · subst hvx; simp [sdiff, Tm, hxy, hxT, hxT0, ind]
            · by_cases hvy : v = y
              · subst hvy; simp [sdiff, Tm, hvx, hyT, hyT0, ind]
              · simp [sdiff, Tm, hvx, hvy, ind]
          rw [card_singleton x] at h1
          omega
        -- Now T and Tm differ by 1 swap: T ∪ Tm has size t, so T₃ = R \ (T ∪ Tm) has size t - 1
        -- and is disjoint from BOTH T and Tm!!
        let T₃ : Subset (3 * t - 1) := sdiff R (union T Tm)
        have hT₃c : card T₃ = t - 1 := by
          have hu_eq : card (union T Tm) = t := by
            have hsum : card (union T Tm) = card T + card (fun v : Fin (3 * t - 1) => decide (v = y)) := by
              unfold card; rw [← sumFin_add]; apply sumFin_congr; intro v
              by_cases hvy : v = y
              · subst hvy; simp [union, Tm, hyT, ind]
              · by_cases hvx : v = x
                · subst hvx; simp [union, Tm, hxT, hvy, ind]
                · cases hTv : T v <;> simp [union, Tm, hvx, hvy, hTv, ind]
            rw [card_singleton y] at hsum
            omega
          have hi : card (inter R (union T Tm)) = card (union T Tm) := by
            apply card_congr; intro v
            cases hu : union T Tm v with
            | false => simp [inter, hu]
            | true =>
              rcases Bool.or_eq_true_iff.mp hu with h1 | h2
              · simp [inter, hu, hTR v h1]
              · simp [inter, hu, hTmR v h2]
          change card (sdiff R (union T Tm)) = t - 1
          have := card_sdiff_add_inter R (union T Tm); omega
        have hT₃R : ∀ v, T₃ v = true → R v = true := fun v hv => ((Bool.and_eq_true _ _).mp hv).1
        have hd1 : ∀ v, ¬(T v = true ∧ T₃ v = true) := fun v ⟨h1, h3⟩ => by
          have := ((Bool.and_eq_true _ _).mp h3).2; simp [union, h1] at this
        have hd2 : ∀ v, ¬(Tm v = true ∧ T₃ v = true) := fun v ⟨h2, h3⟩ => by
          have := ((Bool.and_eq_true _ _).mp h3).2; simp [union, h2] at this
        obtain ⟨Em, hEm, hTmEm⟩ := hcov Tm hTmc
        have ⟨_, hcm_iff⟩ := ih Tm hTmR hTmc hTm_sd Em hEm hTmEm
        obtain ⟨E₃, hE₃, hT₃E₃⟩ := hcov T₃ hT₃c
        obtain ⟨a₃, ha₃E₀, ha₃iff⟩ := hextra_in_E₀ T₃ hT₃R hT₃c E₃ hE₃ hT₃E₃
        obtain ⟨a, haE₀, haiff⟩ := hextra_in_E₀ T hTR hTc E hE hTE
        have hca₃ : c = a₃ := hdisj_same Tm T₃ hTmR hTmc hT₃R hT₃c hd2 c a₃ ⟨Em, hEm, hcm_iff⟩ hcE₀ ⟨E₃, hE₃, ha₃iff⟩ ha₃E₀
        have haa₃ : a = a₃ := hdisj_same T T₃ hTR hTc hT₃R hT₃c hd1 a a₃ ⟨E, hE, haiff⟩ haE₀ ⟨E₃, hE₃, ha₃iff⟩ ha₃E₀
        have hac : a = c := haa₃.trans hca₃.symm
        subst hac
        exact ⟨(haiff a).mpr (Or.inr rfl), haiff⟩
  -- FINALLY: prove EVERY edge E' ∈ H.edges contains c!
  refine ⟨c, fun E' hE' => ?_⟩
  apply Classical.byContradiction; intro hnc
  have hncf : E' c = false := Bool.eq_false_iff.mpr hnc
  -- First, E' cannot be contained in R (else E' contains a (t-1)-subset of R, contradicting hextra_in_E₀!)
  have hnotR : ¬(∀ v, E' v = true → R v = true) := by
    intro hsub
    obtain ⟨T, hTE', hTc⟩ := exists_subset_of_card E' (t - 1) (by rw [hunif E' hE']; omega)
    have hTR : ∀ v, T v = true → R v = true := fun v hv => hsub v (hTE' v hv)
    have ⟨hEc, _⟩ := hall_R_same (3 * t - 1) T hTR hTc
      (by have := card_le_of_subset (A := sdiff T T₀) (B := fun _ => true) (fun _ _ => rfl);
          have hall1 : card (fun _ : Fin (3 * t - 1) => true) = 3 * t - 1 := by
            have h := card_add_compl (fun _ : Fin (3 * t - 1) => true)
            have hz : card (compl (fun _ : Fin (3 * t - 1) => true)) = 0 :=
              listSum_zero (List.finRange _)
            omega
          omega) E' hE' hTE'
    rw [hEc] at hncf; cases hncf
  -- Hence |R \ E'| >= t >= t - 1!
  have hRE'_ge : t - 1 ≤ card (sdiff R E') := by
    have hlt : card (inter R E') < t := by
      have hle : card (inter R E') ≤ t := by
        calc card (inter R E') ≤ card E' := card_le_of_subset (fun v hv => ((Bool.and_eq_true _ _).mp hv).2)
          _ = t := hunif E' hE'
      apply Classical.byContradiction; intro hge
      apply hnotR
      intro v hv
      apply Classical.byContradiction; intro hnv
      have hRf : R v = false := Bool.eq_false_iff.mpr hnv
      have hsd_pos : 1 ≤ card (sdiff E' R) := card_pos_of_mem (sdiff E' R) v (by simp [sdiff, hv, hRf])
      have hsd := card_sdiff_add_inter E' R
      have hcomm : card (inter E' R) = card (inter R E') := card_congr (fun u => Bool.and_comm _ _)
      rw [hunif E' hE'] at hsd; omega
    have hsd := card_sdiff_add_inter R E'
    omega
  obtain ⟨T₁, hT₁sub, hT₁c⟩ := exists_subset_of_card (sdiff R E') (t - 1) hRE'_ge
  have hT₁R : ∀ v, T₁ v = true → R v = true := fun v hv => ((Bool.and_eq_true _ _).mp (hT₁sub v hv)).1
  obtain ⟨E₁, hE₁, hT₁E₁⟩ := hcov T₁ hT₁c
  have ⟨_, hE₁iff⟩ := hall_R_same (3 * t - 1) T₁ hT₁R hT₁c
    (by have := card_le_of_subset (A := sdiff T₁ T₀) (B := fun _ => true) (fun _ _ => rfl);
        have hall1 : card (fun _ : Fin (3 * t - 1) => true) = 3 * t - 1 := by
          have h := card_add_compl (fun _ : Fin (3 * t - 1) => true)
          have hz : card (compl (fun _ : Fin (3 * t - 1) => true)) = 0 :=
            listSum_zero (List.finRange _)
          omega
        omega) E₁ hE₁ hT₁E₁
  -- E' and E₁ are completely disjoint!
  have hdisj : ∀ v, ¬(E' v = true ∧ E₁ v = true) := by
    intro v ⟨h', h1⟩
    rcases (hE₁iff v).mp h1 with ht1 | rfl
    · have := ((Bool.and_eq_true _ _).mp (hT₁sub v ht1)).2; simp [h'] at this
    · rw [h'] at hncf; cases hncf
  let T₂ : Subset (3 * t - 1) := compl (union E' E₁)
  have hT₂c : card T₂ = t - 1 := by
    have hi0 : card (inter E' E₁) = 0 := by
      unfold card sumFin
      rw [listSum_congr (g := fun _ => 0) (fun v => by
        cases h1 : E' v <;> cases h2 : E₁ v <;> try (simp [inter, ind, h1, h2]; done)
        exact absurd ⟨h1, h2⟩ (hdisj v)), listSum_zero]
    have hu := card_inter_add_union E' E₁
    have hc := card_add_compl (union E' E₁)
    change card (compl (union E' E₁)) = t - 1
    rw [hunif E' hE', hunif E₁ hE₁] at hu; omega
  obtain ⟨E₂, hE₂, hT₂E₂⟩ := hcov T₂ hT₂c
  obtain ⟨v, hv', hv1, hv2⟩ := hno3 E' hE' E₁ hE₁ E₂ hE₂
  have hT₂v : T₂ v = true := by simp [T₂, compl, union, hv', hv1]
  have := hT₂E₂ v hT₂v
  rw [hv2] at this; cases this

/-! ### 8. Erdős Problem #644 — Fano Static Killing Lemma & Complete `α ≥ 1/2` Closure -/

/-- Property `P(7, 2)`: every 7 edges of `H` have a 2-vertex transversal. -/
def HasP72 {n : Nat} (H : Hypergraph n) : Prop :=
  ∀ f : Fin 7 → Subset n, (∀ i, f i ∈ H.edges) →
    ∃ x y : Fin n, ∀ i : Fin 7, f i x = true ∨ f i y = true

/-- **MAIN THEOREM 644.1 (Sharpened Fano Static Killing Lemma)**:
    For EVERY hypergraph `H` with `HasP72 H`, EVERY `t` with `TauGe H t`, and ANY three edges
    `E₀, E₁, E₂ ∈ H` with `E₀ ∩ E₁ ∩ E₂ = ∅`:
      `t ≤ card (E₀ ∪ E₁ ∪ E₂) / 2 + 1`. -/
theorem erdos644_fano_static_killing {n t : Nat} (H : Hypergraph n)
    (hp72 : HasP72 H) (htau : TauGe H t)
    (E₀ E₁ E₂ : Subset n) (hE₀ : E₀ ∈ H.edges) (hE₁ : E₁ ∈ H.edges) (hE₂ : E₂ ∈ H.edges)
    (hempty : ∀ v : Fin n, ¬(E₀ v = true ∧ E₁ v = true ∧ E₂ v = true)) :
    t ≤ card (union (union E₀ E₁) E₂) / 2 + 1 := by
  apply Classical.byContradiction; intro hgt
  have htau_ge : card (union (union E₀ E₁) E₂) / 2 + 2 ≤ t := by omega
  let U := union (union E₀ E₁) E₂
  have hUc : card U = card (union (union E₀ E₁) E₂) := rfl
  -- Partition U into 3 pairwise-disjoint subsets:
  --   P₀ = U \ E₀           (misses E₀)
  --   P₁ = E₀ \ E₁          (misses E₁)
  --   P₂ = (E₀ ∩ E₁) \ E₂   (misses E₂; note E₀ ∩ E₁ ∩ E₂ = ∅ => P₂ = E₀ ∩ E₁)
  let P₀ : Subset n := fun v => U v && !E₀ v
  let P₁ : Subset n := fun v => E₀ v && !E₁ v
  let P₂ : Subset n := fun v => E₀ v && E₁ v
  have hPsum : card P₀ + card P₁ + card P₂ = card U := by
    unfold card; simp only [← sumFin_add]; apply sumFin_congr; intro v
    have hne := hempty v
    dsimp [P₀, P₁, P₂, U, union]
    cases h0 : E₀ v <;> cases h1 : E₁ v <;> cases h2 : E₂ v <;> simp [ind] at *
  obtain ⟨A₀, B₀, h0iff, h0disj, h0sum, h0A, h0B⟩ := exists_halves P₀
  obtain ⟨A₁, B₁, h1iff, h1disj, h1sum, h1A, h1B⟩ := exists_halves P₁
  obtain ⟨A₂, B₂, h2iff, h2disj, h2sum, h2A, h2B⟩ := exists_halves P₂
  -- Define the 4 Fano forbidden sets F₃, F₄, F₅, F₆:
  --   F₃ = A₀ ∪ A₁ ∪ A₂   (2*|F₃| ≤ |U|)
  --   F₄ = A₀ ∪ B₁ ∪ B₂   (2*|F₄| ≤ |U| + 2)
  --   F₅ = B₀ ∪ A₁ ∪ B₂   (2*|F₅| ≤ |U| + 2)
  --   F₆ = B₀ ∪ B₁ ∪ A₂   (2*|F₆| ≤ |U| + 2)
  let F₃ : Subset n := fun v => A₀ v || A₁ v || A₂ v
  let F₄ : Subset n := fun v => A₀ v || B₁ v || B₂ v
  let F₅ : Subset n := fun v => B₀ v || A₁ v || B₂ v
  let F₆ : Subset n := fun v => B₀ v || B₁ v || A₂ v
  have hcard_tri : ∀ (X Y Z : Subset n), card (fun v => X v || Y v || Z v) ≤ card X + card Y + card Z := by
    intro X Y Z; unfold card; simp only [← sumFin_add]; apply sumFin_le; intro v
    cases X v <;> cases Y v <;> cases Z v <;> decide
  have hF₃c : card F₃ < t := by change card (fun v => A₀ v || A₁ v || A₂ v) < t; have := hcard_tri A₀ A₁ A₂; omega
  have hF₄c : card F₄ < t := by change card (fun v => A₀ v || B₁ v || B₂ v) < t; have := hcard_tri A₀ B₁ B₂; omega
  have hF₅c : card F₅ < t := by change card (fun v => B₀ v || A₁ v || B₂ v) < t; have := hcard_tri B₀ A₁ B₂; omega
  have hF₆c : card F₆ < t := by change card (fun v => B₀ v || B₁ v || A₂ v) < t; have := hcard_tri B₀ B₁ A₂; omega
  obtain ⟨E₃, hE₃, hE₃av⟩ := htau F₃ hF₃c
  obtain ⟨E₄, hE₄, hE₄av⟩ := htau F₄ hF₄c
  obtain ⟨E₅, hE₅, hE₅av⟩ := htau F₅ hF₅c
  obtain ⟨E₆, hE₆, hE₆av⟩ := htau F₆ hF₆c
  let g : Fin 7 → Subset n := vec7 E₀ E₁ E₂ E₃ E₄ E₅ E₆
  have hg : ∀ i : Fin 7, g i ∈ H.edges := fun i => by
    rcases i with ⟨iv, hlt⟩
    match iv, hlt with
    | 0, _ => exact hE₀ | 1, _ => exact hE₁ | 2, _ => exact hE₂
    | 3, _ => exact hE₃ | 4, _ => exact hE₄ | 5, _ => exact hE₅ | 6, _ => exact hE₆
  -- Classify EVERY vertex v ∈ Fin n into one of the 7 Fano lines it misses!
  -- Line 0: {0,1,2}  (v ∉ U)
  -- Line 1: {0,3,4}  (v ∈ A₀)
  -- Line 2: {0,5,6}  (v ∈ B₀)
  -- Line 3: {1,3,5}  (v ∈ A₁)
  -- Line 4: {1,4,6}  (v ∈ B₁)
  -- Line 5: {2,3,6}  (v ∈ A₂)
  -- Line 6: {2,4,5}  (v ∈ B₂)
  have hfano_line : ∀ v : Fin n,
      (g 0 v = false ∧ g 1 v = false ∧ g 2 v = false) ∨
      (g 0 v = false ∧ g 3 v = false ∧ g 4 v = false) ∨
      (g 0 v = false ∧ g 5 v = false ∧ g 6 v = false) ∨
      (g 1 v = false ∧ g 3 v = false ∧ g 5 v = false) ∨
      (g 1 v = false ∧ g 4 v = false ∧ g 6 v = false) ∨
      (g 2 v = false ∧ g 3 v = false ∧ g 6 v = false) ∨
      (g 2 v = false ∧ g 4 v = false ∧ g 5 v = false) := by
    intro v
    cases h0 : E₀ v with
    | false =>
      cases hU : U v with
      | false =>
        left
        have h1 : E₁ v = false := by cases h1' : E₁ v; rfl; simp [U, union, h1'] at hU
        have h2 : E₂ v = false := by cases h2' : E₂ v; rfl; simp [U, union, h2'] at hU
        exact ⟨h0, h1, h2⟩
      | true =>
        have hP0v : P₀ v = true := by simp [P₀, hU, h0]
        rcases (h0iff v).mp hP0v with ha0 | hb0
        · right; left
          exact ⟨h0, hE₃av v (by simp [F₃, ha0]), hE₄av v (by simp [F₄, ha0])⟩
        · right; right; left
          exact ⟨h0, hE₅av v (by simp [F₅, hb0]), hE₆av v (by simp [F₆, hb0])⟩
    | true =>
      cases h1 : E₁ v with
      | false =>
        have hP1v : P₁ v = true := by simp [P₁, h0, h1]
        rcases (h1iff v).mp hP1v with ha1 | hb1
        · right; right; right; left
          exact ⟨h1, hE₃av v (by simp [F₃, ha1]), hE₅av v (by simp [F₅, ha1])⟩
        · right; right; right; right; left
          exact ⟨h1, hE₄av v (by simp [F₄, hb1]), hE₆av v (by simp [F₆, hb1])⟩
      | true =>
        have h2 : E₂ v = false := by
          cases h2' : E₂ v with
          | false => rfl
          | true => exact absurd ⟨h0, h1, h2'⟩ (hempty v)
        have hP2v : P₂ v = true := by simp [P₂, h0, h1]
        rcases (h2iff v).mp hP2v with ha2 | hb2
        · right; right; right; right; right; left
          exact ⟨h2, hE₃av v (by simp [F₃, ha2]), hE₆av v (by simp [F₆, ha2])⟩
        · right; right; right; right; right; right
          exact ⟨h2, hE₄av v (by simp [F₄, hb2]), hE₅av v (by simp [F₅, hb2])⟩
  obtain ⟨x, y, hxy⟩ := hp72 g hg
  -- Any two of the 7 Fano lines intersect in at least one index i ∈ Fin 7, contradicting hxy i!
  have hdead : ∀ i : Fin 7, g i x = false → g i y = false → False := by
    intro i hx hy
    rcases hxy i with hxt | hyt
    · rw [hx] at hxt; cases hxt
    · rw [hy] at hyt; cases hyt
  rcases hfano_line x with
      ⟨hx0, hx1, hx2⟩ | ⟨hx0, hx3, hx4⟩ | ⟨hx0, hx5, hx6⟩ |
      ⟨hx1, hx3, hx5⟩ | ⟨hx1, hx4, hx6⟩ | ⟨hx2, hx3, hx6⟩ | ⟨hx2, hx4, hx5⟩ <;>
  rcases hfano_line y with
      ⟨hy0, hy1, hy2⟩ | ⟨hy0, hy3, hy4⟩ | ⟨hy0, hy5, hy6⟩ |
      ⟨hy1, hy3, hy5⟩ | ⟨hy1, hy4, hy6⟩ | ⟨hy2, hy3, hy6⟩ | ⟨hy2, hy4, hy5⟩
  all_goals
    first
    | exact hdead 0 hx0 hy0 | exact hdead 1 hx1 hy1 | exact hdead 2 hx2 hy2
    | exact hdead 3 hx3 hy3 | exact hdead 4 hx4 hy4 | exact hdead 5 hx5 hy5
    | exact hdead 6 hx6 hy6

/-- **MAIN THEOREM 644.2 (Theorem A — Complete Closure of `α ≥ 1/2` Regime at Exact Constant `3/4`)**:
    For EVERY `k`-uniform non-empty hypergraph `H` satisfying `HasP72 H` and `TauGe H t` (`t ≥ 1`):
    if every pair of edges `E, E' ∈ H` satisfies `k ≤ 2 * card (inter E E')` (i.e. `α(H) ≥ 1/2`),
    then `t ≤ 3 * k / 4 + 1` (equivalently `4 * (t - 1) ≤ 3 * k`)! -/
theorem erdos644_alpha_half_closure {n k t : Nat} (H : Hypergraph n)
    (hnonempty : ∃ E, E ∈ H.edges) (hunif : IsUniform H k) (hp72 : HasP72 H)
    (htau : TauGe H t) (ht : 1 ≤ t)
    (halpha : ∀ A ∈ H.edges, ∀ B ∈ H.edges, k ≤ 2 * card (inter A B)) :
    t ≤ 3 * k / 4 + 1 := by
  by_cases h3 : IsKIntersecting H 3
  · have hlt := s_intersecting_tau_bound H hnonempty hunif (by omega) h3 htau ht
    omega
  · have hex3 : ∃ E₀ ∈ H.edges, ∃ E₁ ∈ H.edges, ∃ E₂ ∈ H.edges,
        ∀ v, ¬(E₀ v = true ∧ E₁ v = true ∧ E₂ v = true) := by
      apply Classical.byContradiction; intro hnone; apply h3; intro f hf
      apply Classical.byContradiction; intro hnv; apply hnone
      refine ⟨f 0, hf 0, f 1, hf 1, f 2, hf 2, fun v ⟨h0, h1, h2⟩ => ?_⟩
      apply hnv; refine ⟨v, fun ⟨iv, hlt⟩ => ?_⟩
      match iv, hlt with
      | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2
    obtain ⟨E₀, hE₀, E₁, hE₁, E₂, hE₂, hempty⟩ := hex3
    have hfano := erdos644_fano_static_killing H hp72 htau E₀ E₁ E₂ hE₀ hE₁ hE₂ hempty
    -- Pointwise inclusion-exclusion when E₀ ∩ E₁ ∩ E₂ = ∅:
    -- card (E₀ ∪ E₁ ∪ E₂) + card(0∩1) + card(0∩2) + card(1∩2) = 3 * k!
    have hid : card (union (union E₀ E₁) E₂) + card (inter E₀ E₁) + card (inter E₀ E₂) + card (inter E₁ E₂) =
        card E₀ + card E₁ + card E₂ := by
      unfold card; simp only [← sumFin_add]; apply sumFin_congr; intro v
      have hne := hempty v
      unfold union inter
      cases h0 : E₀ v <;> cases h1 : E₁ v <;> cases h2 : E₂ v <;> try (simp [ind]; done)
      exact absurd ⟨h0, h1, h2⟩ hne
    have h01 := halpha E₀ hE₀ E₁ hE₁
    have h02 := halpha E₀ hE₀ E₂ hE₂
    have h12 := halpha E₁ hE₁ E₂ hE₂
    rw [hunif E₀ hE₀, hunif E₁ hE₁, hunif E₂ hE₂] at hid
    omega

end Erdos616And644
