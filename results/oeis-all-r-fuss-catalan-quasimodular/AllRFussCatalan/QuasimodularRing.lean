/-
AllRFussCatalan/QuasimodularRing.lean — Ramanujan's Quasimodular Ring ℚ[E₂, E₄, E₆],
Covariant Ladder, Universal All-k All-r Quasimodular Closure, β_k-Monomial Law,
Gap-3 Bridge to Lagrange–Burgers, and Symbolic Polynomial Ring PolyQMod.

Pure Lean 4 `Init` only (zero Mathlib, zero sorry, zero Quot.sound / Classical.choice).
-/
import AllRFussCatalan.RatQ
import AllRFussCatalan.FPS
import AllRFussCatalan.LagrangeBurgers

namespace AllRFussCatalan

namespace Quasimodular

/-! ### 1. Monomials `E₂^a · E₄^b · E₆^c` and Strict Lexicographic Order -/

/-- Monomial exponent triple `(a, b, c)` representing `E₂^a · E₄^b · E₆^c`. -/
abbrev Mon := Nat × Nat × Nat

/-- Monomial multiplication (componentwise exponent addition). -/
def monAdd (m₁ m₂ : Mon) : Mon :=
  (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2 + m₂.2.2)

/-- Modular weight `2a + 4b + 6c` of `E₂^a · E₄^b · E₆^c`. -/
def monWeight (m : Mon) : Nat :=
  2 * m.1 + 4 * m.2.1 + 6 * m.2.2

/-- Strict lexicographic order on monomials. -/
def monLt (m₁ m₂ : Mon) : Bool :=
  if m₁.1 < m₂.1 then true
  else if m₁.1 > m₂.1 then false
  else if m₁.2.1 < m₂.2.1 then true
  else if m₁.2.1 > m₂.2.1 then false
  else decide (m₁.2.2 < m₂.2.2)

theorem monWeight_add (m₁ m₂ : Mon) :
    monWeight (monAdd m₁ m₂) = monWeight m₁ + monWeight m₂ := by
  rcases m₁ with ⟨a₁, b₁, c₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂⟩
  change 2 * (a₁ + a₂) + 4 * (b₁ + b₂) + 6 * (c₁ + c₂) =
      (2 * a₁ + 4 * b₁ + 6 * c₁) + (2 * a₂ + 4 * b₂ + 6 * c₂)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  calc
    2 * a₁ + 2 * a₂ + (4 * b₁ + 4 * b₂) + (6 * c₁ + 6 * c₂)
        = (2 * a₁ + (2 * a₂ + 4 * b₁) + 4 * b₂) + (6 * c₁ + 6 * c₂) := by
          simp only [Nat.add_assoc]
    _ = (2 * a₁ + (4 * b₁ + 2 * a₂) + 4 * b₂) + (6 * c₁ + 6 * c₂) := by
          rw [Nat.add_comm (2 * a₂) (4 * b₁)]
    _ = (2 * a₁ + 4 * b₁) + ((2 * a₂ + 4 * b₂) + 6 * c₁) + 6 * c₂ := by
          simp only [Nat.add_assoc]
    _ = (2 * a₁ + 4 * b₁) + (6 * c₁ + (2 * a₂ + 4 * b₂)) + 6 * c₂ := by
          rw [Nat.add_comm (2 * a₂ + 4 * b₂) (6 * c₁)]
    _ = (2 * a₁ + 4 * b₁ + 6 * c₁) + (2 * a₂ + 4 * b₂ + 6 * c₂) := by
          simp only [Nat.add_assoc]

/-- Propositional version of `monLt`. -/
def MonLtP (m₁ m₂ : Mon) : Prop :=
  m₁.1 < m₂.1 ∨
  (m₁.1 = m₂.1 ∧ m₁.2.1 < m₂.2.1) ∨
  (m₁.1 = m₂.1 ∧ m₁.2.1 = m₂.2.1 ∧ m₁.2.2 < m₂.2.2)

theorem monLt_eq_true_iff (m₁ m₂ : Mon) : monLt m₁ m₂ = true ↔ MonLtP m₁ m₂ := by
  rcases m₁ with ⟨a₁, b₁, c₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂⟩
  unfold monLt MonLtP
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i h1; exact Or.inl h1
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        have ha : a₁ = a₂ := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
        split at h
        · rename_i h3; exact Or.inr (Or.inl ⟨ha, h3⟩)
        · rename_i h3
          split at h
          · cases h
          · rename_i h4
            have hb : b₁ = b₂ := Nat.le_antisymm (Nat.not_lt.mp h4) (Nat.not_lt.mp h3)
            exact Or.inr (Or.inr ⟨ha, hb, of_decide_eq_true h⟩)
  · intro h
    split
    · rfl
    · rename_i h1
      split
      · rename_i h2
        rcases h with ha | ⟨ha, _⟩ | ⟨ha, _, _⟩
        · exact False.elim (h1 ha)
        · subst ha; exact False.elim (Nat.lt_irrefl _ h2)
        · subst ha; exact False.elim (Nat.lt_irrefl _ h2)
      · rename_i h2
        split
        · rfl
        · rename_i h3
          split
          · rename_i h4
            rcases h with ha | ⟨_, hb⟩ | ⟨_, hb, _⟩
            · exact False.elim (h1 ha)
            · exact False.elim (h3 hb)
            · subst hb; exact False.elim (Nat.lt_irrefl _ h4)
          · rename_i h4
            rcases h with ha | ⟨_, hb⟩ | ⟨_, _, hc⟩
            · exact False.elim (h1 ha)
            · exact False.elim (h3 hb)
            · exact decide_eq_true hc

theorem monLt_irrefl (m : Mon) : monLt m m = false := by
  cases h : monLt m m with
  | false => rfl
  | true =>
    rcases (monLt_eq_true_iff m m).mp h with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
    · exact False.elim (Nat.lt_irrefl _ h1)
    · exact False.elim (Nat.lt_irrefl _ h2)
    · exact False.elim (Nat.lt_irrefl _ h3)

theorem monLt_ne {m₁ m₂ : Mon} (h : monLt m₁ m₂ = true) : m₁ ≠ m₂ := by
  intro heq
  subst heq
  rw [monLt_irrefl] at h
  cases h

theorem monLt_trans {m₁ m₂ m₃ : Mon}
    (h12 : monLt m₁ m₂ = true) (h23 : monLt m₂ m₃ = true) : monLt m₁ m₃ = true := by
  rcases m₁ with ⟨a₁, b₁, c₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂⟩
  rcases m₃ with ⟨a₃, b₃, c₃⟩
  rw [monLt_eq_true_iff] at h12 h23 ⊢
  unfold MonLtP at h12 h23 ⊢
  dsimp only at h12 h23 ⊢
  rcases h12 with ha1 | ⟨ha1, hb1⟩ | ⟨ha1, hb1, hc1⟩
  · rcases h23 with ha2 | ⟨ha2, _⟩ | ⟨ha2, _, _⟩
    · exact Or.inl (Nat.lt_trans ha1 ha2)
    · rw [← ha2]; exact Or.inl ha1
    · rw [← ha2]; exact Or.inl ha1
  · rcases h23 with ha2 | ⟨ha2, hb2⟩ | ⟨ha2, hb2, _⟩
    · rw [ha1]; exact Or.inl ha2
    · exact Or.inr (Or.inl ⟨ha1.trans ha2, Nat.lt_trans hb1 hb2⟩)
    · rw [← hb2]; exact Or.inr (Or.inl ⟨ha1.trans ha2, hb1⟩)
  · rcases h23 with ha2 | ⟨ha2, hb2⟩ | ⟨ha2, hb2, hc2⟩
    · rw [ha1]; exact Or.inl ha2
    · rw [hb1]; exact Or.inr (Or.inl ⟨ha1.trans ha2, hb2⟩)
    · exact Or.inr (Or.inr ⟨ha1.trans ha2, hb1.trans hb2, Nat.lt_trans hc1 hc2⟩)

theorem monLt_trichotomy (m₁ m₂ : Mon) :
    monLt m₁ m₂ = true ∨ m₁ = m₂ ∨ monLt m₂ m₁ = true := by
  rcases m₁ with ⟨a₁, b₁, c₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂⟩
  cases Nat.lt_trichotomy a₁ a₂ with
  | inl ha => exact Or.inl ((monLt_eq_true_iff _ _).mpr (Or.inl ha))
  | inr ha =>
    cases ha with
    | inl haeq =>
      subst haeq
      cases Nat.lt_trichotomy b₁ b₂ with
      | inl hb => exact Or.inl ((monLt_eq_true_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, hb⟩)))
      | inr hb =>
        cases hb with
        | inl hbeq =>
          subst hbeq
          cases Nat.lt_trichotomy c₁ c₂ with
          | inl hc => exact Or.inl ((monLt_eq_true_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl, hc⟩)))
          | inr hc =>
            cases hc with
            | inl hceq => subst hceq; exact Or.inr (Or.inl rfl)
            | inr hcgt => exact Or.inr (Or.inr ((monLt_eq_true_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl, hcgt⟩))))
        | inr hbgt => exact Or.inr (Or.inr ((monLt_eq_true_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, hbgt⟩))))
    | inr hagt => exact Or.inr (Or.inr ((monLt_eq_true_iff _ _).mpr (Or.inl hagt)))

theorem monLt_add_left (m₀ m₁ m₂ : Mon) (h : monLt m₁ m₂ = true) :
    monLt (monAdd m₀ m₁) (monAdd m₀ m₂) = true := by
  rw [monLt_eq_true_iff] at h ⊢
  rcases m₀ with ⟨a₀, b₀, c₀⟩
  rcases m₁ with ⟨a₁, b₁, c₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂⟩
  rcases h with ha | ⟨ha, hb⟩ | ⟨ha, hb, hc⟩
  · exact Or.inl (Nat.add_lt_add_left ha a₀)
  · exact Or.inr (Or.inl ⟨congrArg (a₀ + ·) ha, Nat.add_lt_add_left hb b₀⟩)
  · exact Or.inr (Or.inr ⟨congrArg (a₀ + ·) ha, congrArg (b₀ + ·) hb, Nat.add_lt_add_left hc c₀⟩)

/-! ### 2. Canonical Sparse Polynomial Ring `QMod = ℚ[E₂, E₄, E₆]` -/

/-- Canonical list invariant: strictly ascending monomials, every coefficient nonzero. -/
def isCanon : List (Mon × RatQ) → Bool
  | [] => true
  | [(_, c)] => decide (c ≠ 0)
  | (m₁, c₁) :: (m₂, c₂) :: rest =>
      decide (c₁ ≠ 0) && monLt m₁ m₂ && isCanon ((m₂, c₂) :: rest)

/-- All monomials in `l` are strictly greater than `m₀`. -/
def allGt (m₀ : Mon) : List (Mon × RatQ) → Bool
  | [] => true
  | (m, _) :: rest => monLt m₀ m && allGt m₀ rest

theorem isCanon_tail {t : Mon × RatQ} {rest : List (Mon × RatQ)}
    (h : isCanon (t :: rest) = true) : isCanon rest = true := by
  cases rest with
  | nil => rfl
  | cons t₂ r₂ =>
    unfold isCanon at h
    exact (Bool.and_eq_true _ _).mp h |>.2

theorem isCanon_head_ne_zero {m : Mon} {c : RatQ} {rest : List (Mon × RatQ)}
    (h : isCanon ((m, c) :: rest) = true) : c ≠ 0 := by
  cases rest with
  | nil =>
    unfold isCanon at h
    exact of_decide_eq_true h
  | cons t₂ r₂ =>
    unfold isCanon at h
    have h1 := ((Bool.and_eq_true _ _).mp h).1
    exact of_decide_eq_true (((Bool.and_eq_true _ _).mp h1).1)

theorem isCanon_allGt {m : Mon} {c : RatQ} {rest : List (Mon × RatQ)}
    (h : isCanon ((m, c) :: rest) = true) : allGt m rest = true := by
  induction rest generalizing m c with
  | nil => rfl
  | cons t₂ r₂ ih =>
    rcases t₂ with ⟨m₂, c₂⟩
    unfold isCanon at h
    have h1 := ((Bool.and_eq_true _ _).mp h).1
    have hlt : monLt m m₂ = true := ((Bool.and_eq_true _ _).mp h1).2
    have htail : isCanon ((m₂, c₂) :: r₂) = true := ((Bool.and_eq_true _ _).mp h).2
    have hgt2 : allGt m₂ r₂ = true := ih htail
    unfold allGt
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨hlt, ?_⟩
    clear h h1 htail ih
    induction r₂ with
    | nil => rfl
    | cons t₃ r₃ ihr =>
      rcases t₃ with ⟨m₃, c₃⟩
      unfold allGt at hgt2 ⊢
      have hg := (Bool.and_eq_true _ _).mp hgt2
      exact (Bool.and_eq_true _ _).mpr ⟨monLt_trans hlt hg.1, ihr hg.2⟩

theorem isCanon_cons {m : Mon} {c : RatQ} {rest : List (Mon × RatQ)}
    (hc : c ≠ 0) (hrest : isCanon rest = true)
    (hhead : match rest with | [] => True | (m₂, _) :: _ => monLt m m₂ = true) :
    isCanon ((m, c) :: rest) = true := by
  cases rest with
  | nil => exact decide_eq_true hc
  | cons t₂ r₂ =>
    rcases t₂ with ⟨m₂, c₂⟩
    unfold isCanon
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨(Bool.and_eq_true _ _).mpr ⟨decide_eq_true hc, hhead⟩, hrest⟩

/-- Raw coefficient extraction from any association list (sums duplicates if any). -/
def coeffList (l : List (Mon × RatQ)) (m : Mon) : RatQ :=
  match l with
  | [] => 0
  | (m', c) :: rest => if m' = m then c + coeffList rest m else coeffList rest m

theorem coeffList_zero_of_allGt {m₀ : Mon} {l : List (Mon × RatQ)}
    (hgt : allGt m₀ l = true) (m : Mon) (hle : m = m₀ ∨ monLt m m₀ = true) :
    coeffList l m = 0 := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨m', c'⟩
    unfold allGt at hgt
    have hg := (Bool.and_eq_true _ _).mp hgt
    have hne : m' ≠ m := by
      intro heq
      subst heq
      cases hle with
      | inl hm => subst hm; exact monLt_ne hg.1 rfl
      | inr hlt => exact monLt_ne (monLt_trans hg.1 hlt) rfl
    unfold coeffList
    split
    · rename_i heq; exact False.elim (hne heq)
    · exact ih hg.2

theorem isCanon_ext {l₁ l₂ : List (Mon × RatQ)}
    (h₁ : isCanon l₁ = true) (h₂ : isCanon l₂ = true)
    (hcoeff : ∀ m, coeffList l₁ m = coeffList l₂ m) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons t₂ r₂ =>
      rcases t₂ with ⟨m₂, c₂⟩
      have hc2 := isCanon_head_ne_zero h₂
      have hgt2 := isCanon_allGt h₂
      have hm := hcoeff m₂
      change (0 : RatQ) = if m₂ = m₂ then c₂ + coeffList r₂ m₂ else coeffList r₂ m₂ at hm
      split at hm
      · rw [coeffList_zero_of_allGt hgt2 m₂ (Or.inl rfl), RatQ.add_zero] at hm
        exact False.elim (hc2 hm.symm)
      · rename_i hne; exact False.elim (hne rfl)
  | cons t₁ r₁ ih =>
    rcases t₁ with ⟨m₁, c₁⟩
    have hc1 := isCanon_head_ne_zero h₁
    have hgt1 := isCanon_allGt h₁
    cases l₂ with
    | nil =>
      have hm := hcoeff m₁
      change (if m₁ = m₁ then c₁ + coeffList r₁ m₁ else coeffList r₁ m₁) = 0 at hm
      split at hm
      · rw [coeffList_zero_of_allGt hgt1 m₁ (Or.inl rfl), RatQ.add_zero] at hm
        exact False.elim (hc1 hm)
      · rename_i hne; exact False.elim (hne rfl)
    | cons t₂ r₂ =>
      rcases t₂ with ⟨m₂, c₂⟩
      have hc2 := isCanon_head_ne_zero h₂
      have hgt2 := isCanon_allGt h₂
      rcases monLt_trichotomy m₁ m₂ with hlt | heq | hgt
      · have hm := hcoeff m₁
        have h1val : coeffList ((m₁, c₁) :: r₁) m₁ = c₁ := by
          unfold coeffList; split
          · rw [coeffList_zero_of_allGt hgt1 m₁ (Or.inl rfl), RatQ.add_zero]
          · rename_i hne; exact False.elim (hne rfl)
        have h2val : coeffList ((m₂, c₂) :: r₂) m₁ = 0 := by
          unfold coeffList; split
          · rename_i he; subst he; exact False.elim (monLt_ne hlt rfl)
          · exact coeffList_zero_of_allGt hgt2 m₁ (Or.inr hlt)
        rw [h1val, h2val] at hm
        exact False.elim (hc1 hm)
      · subst heq
        have hc_eq : c₁ = c₂ := by
          have hm := hcoeff m₁
          have h1val : coeffList ((m₁, c₁) :: r₁) m₁ = c₁ := by
            unfold coeffList; split
            · rw [coeffList_zero_of_allGt hgt1 m₁ (Or.inl rfl), RatQ.add_zero]
            · rename_i hne; exact False.elim (hne rfl)
          have h2val : coeffList ((m₁, c₂) :: r₂) m₁ = c₂ := by
            unfold coeffList; split
            · rw [coeffList_zero_of_allGt hgt2 m₁ (Or.inl rfl), RatQ.add_zero]
            · rename_i hne; exact False.elim (hne rfl)
          rw [h1val, h2val] at hm
          exact hm
        subst hc_eq
        have hr_eq : r₁ = r₂ := by
          apply ih (isCanon_tail h₁) (isCanon_tail h₂)
          intro m
          by_cases hmm : m₁ = m
          · subst hmm
            rw [coeffList_zero_of_allGt hgt1 m₁ (Or.inl rfl),
                coeffList_zero_of_allGt hgt2 m₁ (Or.inl rfl)]
          · have hm := hcoeff m
            unfold coeffList at hm
            split at hm
            · rename_i he; exact False.elim (hmm he)
            · exact hm
        rw [hr_eq]
      · have hm := hcoeff m₂
        have h1val : coeffList ((m₁, c₁) :: r₁) m₂ = 0 := by
          unfold coeffList; split
          · rename_i he; subst he; exact False.elim (monLt_ne hgt rfl)
          · exact coeffList_zero_of_allGt hgt1 m₂ (Or.inr hgt)
        have h2val : coeffList ((m₂, c₂) :: r₂) m₂ = c₂ := by
          unfold coeffList; split
          · rw [coeffList_zero_of_allGt hgt2 m₂ (Or.inl rfl), RatQ.add_zero]
          · rename_i hne; exact False.elim (hne rfl)
        rw [h1val, h2val] at hm
        exact False.elim (hc2 hm.symm)

/-! #### Sorted Merge Addition, Negation, Scaling, Multiplication on Canonical Lists -/

/-- Pure structurally recursive helper for sorted merge addition (zero `WellFounded.fix`,
    so `mergeAdd` reduces natively inside the Lean kernel!). -/
def insertMerge (m₁ : Mon) (c₁ : RatQ) (t₁ : List (Mon × RatQ))
    (mergeTail : List (Mon × RatQ) → List (Mon × RatQ)) :
    List (Mon × RatQ) → List (Mon × RatQ)
  | [] => (m₁, c₁) :: t₁
  | (m₂, c₂) :: t₂ =>
      if monLt m₁ m₂ then (m₁, c₁) :: mergeTail ((m₂, c₂) :: t₂)
      else if monLt m₂ m₁ then (m₂, c₂) :: insertMerge m₁ c₁ t₁ mergeTail t₂
      else
        let s := c₁ + c₂
        if s = 0 then mergeTail t₂ else (m₁, s) :: mergeTail t₂

/-- Sorted merge addition of two canonical lists (pure structural recursion!). -/
def mergeAdd : List (Mon × RatQ) → List (Mon × RatQ) → List (Mon × RatQ)
  | [], l₂ => l₂
  | (m₁, c₁) :: t₁, l₂ => insertMerge m₁ c₁ t₁ (mergeAdd t₁) l₂

theorem mergeAdd_cons_cons (m₁ : Mon) (c₁ : RatQ) (t₁ : List (Mon × RatQ))
    (m₂ : Mon) (c₂ : RatQ) (t₂ : List (Mon × RatQ)) :
    mergeAdd ((m₁, c₁) :: t₁) ((m₂, c₂) :: t₂) =
      if monLt m₁ m₂ then (m₁, c₁) :: mergeAdd t₁ ((m₂, c₂) :: t₂)
      else if monLt m₂ m₁ then (m₂, c₂) :: mergeAdd ((m₁, c₁) :: t₁) t₂
      else
        let s := c₁ + c₂
        if s = 0 then mergeAdd t₁ t₂ else (m₁, s) :: mergeAdd t₁ t₂ := rfl

theorem allGt_mergeAdd {m₀ : Mon} {l₁ l₂ : List (Mon × RatQ)}
    (h₁ : allGt m₀ l₁ = true) (h₂ : allGt m₀ l₂ = true) :
    allGt m₀ (mergeAdd l₁ l₂) = true := by
  induction l₁ generalizing l₂ with
  | nil => exact h₂
  | cons p₁ t₁ ih₁ =>
    rcases p₁ with ⟨m₁, c₁⟩
    induction l₂ with
    | nil => exact h₁
    | cons p₂ t₂ ih₂ =>
      rcases p₂ with ⟨m₂, c₂⟩
      unfold allGt at h₁ h₂
      have hg1 := (Bool.and_eq_true _ _).mp h₁
      have hg2 := (Bool.and_eq_true _ _).mp h₂
      rw [mergeAdd_cons_cons]
      split
      · unfold allGt
        exact (Bool.and_eq_true _ _).mpr ⟨hg1.1, ih₁ hg1.2 ((Bool.and_eq_true _ _).mpr hg2)⟩
      · split
        · unfold allGt
          exact (Bool.and_eq_true _ _).mpr ⟨hg2.1, ih₂ hg2.2⟩
        · dsimp only
          split
          · exact ih₁ hg1.2 hg2.2
          · unfold allGt
            exact (Bool.and_eq_true _ _).mpr ⟨hg1.1, ih₁ hg1.2 hg2.2⟩

private theorem isCanon_cons_of_allGt {m : Mon} {c : RatQ} {rest : List (Mon × RatQ)}
    (hc : c ≠ 0) (hrest : isCanon rest = true) (hgt : allGt m rest = true) :
    isCanon ((m, c) :: rest) = true := by
  cases rest with
  | nil => exact isCanon_cons hc hrest trivial
  | cons p r =>
    rcases p with ⟨m₂, c₂⟩
    exact isCanon_cons hc hrest ((Bool.and_eq_true _ _).mp hgt).1

theorem isCanon_mergeAdd {l₁ l₂ : List (Mon × RatQ)}
    (h₁ : isCanon l₁ = true) (h₂ : isCanon l₂ = true) :
    isCanon (mergeAdd l₁ l₂) = true := by
  induction l₁ generalizing l₂ with
  | nil => exact h₂
  | cons p₁ t₁ ih₁ =>
    rcases p₁ with ⟨m₁, c₁⟩
    induction l₂ with
    | nil => exact h₁
    | cons p₂ t₂ ih₂ =>
      rcases p₂ with ⟨m₂, c₂⟩
      have hc1 := isCanon_head_ne_zero h₁
      have hgt1 := isCanon_allGt h₁
      have ht1 := isCanon_tail h₁
      have hc2 := isCanon_head_ne_zero h₂
      have hgt2 := isCanon_allGt h₂
      have ht2 := isCanon_tail h₂
      rw [mergeAdd_cons_cons]
      split
      · rename_i hlt12
        have hall2 : allGt m₁ ((m₂, c₂) :: t₂) = true := by
          unfold allGt
          refine (Bool.and_eq_true _ _).mpr ⟨hlt12, ?_⟩
          clear h₁ h₂ hc1 hgt1 ht1 hc2 ht2 ih₁ ih₂
          induction t₂ with
          | nil => rfl
          | cons q r ihr =>
            rcases q with ⟨m, c⟩
            unfold allGt at hgt2 ⊢
            have hg := (Bool.and_eq_true _ _).mp hgt2
            exact (Bool.and_eq_true _ _).mpr ⟨monLt_trans hlt12 hg.1, ihr hg.2⟩
        exact isCanon_cons_of_allGt hc1 (ih₁ ht1 h₂) (allGt_mergeAdd hgt1 hall2)
      · rename_i hnot12
        split
        · rename_i hlt21
          have hall1 : allGt m₂ ((m₁, c₁) :: t₁) = true := by
            unfold allGt
            refine (Bool.and_eq_true _ _).mpr ⟨hlt21, ?_⟩
            clear h₁ h₂ hc1 ht1 hc2 hgt2 ht2 ih₁ ih₂
            induction t₁ with
            | nil => rfl
            | cons q r ihr =>
              rcases q with ⟨m, c⟩
              unfold allGt at hgt1 ⊢
              have hg := (Bool.and_eq_true _ _).mp hgt1
              exact (Bool.and_eq_true _ _).mpr ⟨monLt_trans hlt21 hg.1, ihr hg.2⟩
          exact isCanon_cons_of_allGt hc2 (ih₂ ht2) (allGt_mergeAdd hall1 hgt2)
        · rename_i hnot21
          have hmeq : m₁ = m₂ := by
            rcases monLt_trichotomy m₁ m₂ with hlt | heq | hgt
            · exact False.elim (hnot12 hlt)
            · exact heq
            · exact False.elim (hnot21 hgt)
          subst hmeq
          dsimp only
          split
          · exact ih₁ ht1 ht2
          · rename_i hne0
            exact isCanon_cons_of_allGt hne0 (ih₁ ht1 ht2) (allGt_mergeAdd hgt1 hgt2)

theorem coeffList_mergeAdd (l₁ l₂ : List (Mon × RatQ)) (m : Mon) :
    coeffList (mergeAdd l₁ l₂) m = coeffList l₁ m + coeffList l₂ m := by
  induction l₁ generalizing l₂ with
  | nil =>
    change coeffList l₂ m = 0 + coeffList l₂ m
    exact (RatQ.zero_add _).symm
  | cons p₁ t₁ ih₁ =>
    rcases p₁ with ⟨m₁, c₁⟩
    induction l₂ with
    | nil =>
      change coeffList ((m₁, c₁) :: t₁) m = coeffList ((m₁, c₁) :: t₁) m + 0
      exact (RatQ.add_zero _).symm
    | cons p₂ t₂ ih₂ =>
      rcases p₂ with ⟨m₂, c₂⟩
      rw [mergeAdd_cons_cons]
      split
      · unfold coeffList
        rw [ih₁ ((m₂, c₂) :: t₂)]
        split
        · exact (RatQ.add_assoc _ _ _).symm
        · rfl
      · rename_i hnot12
        split
        · unfold coeffList
          rw [ih₂]
          split
          · calc
              c₂ + (coeffList ((m₁, c₁) :: t₁) m + coeffList t₂ m)
                  = (c₂ + coeffList ((m₁, c₁) :: t₁) m) + coeffList t₂ m := (RatQ.add_assoc _ _ _).symm
              _ = (coeffList ((m₁, c₁) :: t₁) m + c₂) + coeffList t₂ m := by rw [RatQ.add_comm c₂]
              _ = coeffList ((m₁, c₁) :: t₁) m + (c₂ + coeffList t₂ m) := RatQ.add_assoc _ _ _
          · rfl
        · rename_i hnot21
          have hmeq : m₁ = m₂ := by
            rcases monLt_trichotomy m₁ m₂ with hlt | heq | hgt
            · exact False.elim (hnot12 hlt)
            · exact heq
            · exact False.elim (hnot21 hgt)
          subst hmeq
          dsimp only
          split
          · rename_i hsum0
            rw [ih₁ t₂]
            change coeffList t₁ m + coeffList t₂ m =
                (if m₁ = m then c₁ + coeffList t₁ m else coeffList t₁ m) +
                (if m₁ = m then c₂ + coeffList t₂ m else coeffList t₂ m)
            split
            · calc
                coeffList t₁ m + coeffList t₂ m
                    = 0 + (coeffList t₁ m + coeffList t₂ m) := (RatQ.zero_add _).symm
                _ = (c₁ + c₂) + (coeffList t₁ m + coeffList t₂ m) := by rw [hsum0]
                _ = c₁ + ((c₂ + coeffList t₁ m) + coeffList t₂ m) := by simp only [RatQ.add_assoc]
                _ = c₁ + ((coeffList t₁ m + c₂) + coeffList t₂ m) := by rw [RatQ.add_comm c₂]
                _ = (c₁ + coeffList t₁ m) + (c₂ + coeffList t₂ m) := by simp only [RatQ.add_assoc]
            · rfl
          · unfold coeffList
            rw [ih₁ t₂]
            split
            · calc
                (c₁ + c₂) + (coeffList t₁ m + coeffList t₂ m)
                    = c₁ + ((c₂ + coeffList t₁ m) + coeffList t₂ m) := by simp only [RatQ.add_assoc]
                _ = c₁ + ((coeffList t₁ m + c₂) + coeffList t₂ m) := by rw [RatQ.add_comm c₂]
                _ = (c₁ + coeffList t₁ m) + (c₂ + coeffList t₂ m) := by simp only [RatQ.add_assoc]
            · rfl

/-- Negation of a canonical list. -/
def negList : List (Mon × RatQ) → List (Mon × RatQ)
  | [] => []
  | (m, c) :: rest => (m, -c) :: negList rest

private theorem neg_ne_zero {c : RatQ} (hc : c ≠ 0) : -c ≠ 0 := by
  intro h
  apply hc
  have h2 := congrArg (fun x : RatQ => -x) h
  rw [RatQ.neg_neg, RatQ.neg_zero] at h2
  exact h2

theorem isCanon_negList {l : List (Mon × RatQ)} (h : isCanon l = true) :
    isCanon (negList l) = true := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    cases rest with
    | nil =>
      unfold isCanon at h
      exact decide_eq_true (neg_ne_zero (of_decide_eq_true h))
    | cons p₂ r₂ =>
      rcases p₂ with ⟨m₂, c₂⟩
      unfold isCanon at h
      have h1 := ((Bool.and_eq_true _ _).mp h).1
      have hc := of_decide_eq_true (((Bool.and_eq_true _ _).mp h1).1)
      have hlt := ((Bool.and_eq_true _ _).mp h1).2
      have ht := ((Bool.and_eq_true _ _).mp h).2
      exact isCanon_cons (neg_ne_zero hc) (ih ht) hlt

theorem coeffList_negList (l : List (Mon × RatQ)) (m : Mon) :
    coeffList (negList l) m = -(coeffList l m) := by
  induction l with
  | nil => exact RatQ.neg_zero.symm
  | cons p rest ih =>
    rcases p with ⟨m', c'⟩
    unfold negList coeffList
    split
    · rw [ih]
      have hneg_add : ∀ x y : RatQ, -(x + y) = (-x) + (-y) := fun x y => by
        have hsum : (x + y) + ((-x) + (-y)) = 0 := by
          calc
            (x + y) + ((-x) + (-y))
                = x + ((y + (-x)) + (-y)) := by simp only [RatQ.add_assoc]
            _ = x + (((-x) + y) + (-y)) := by rw [RatQ.add_comm y (-x)]
            _ = (x + (-x)) + (y + (-y)) := by simp only [RatQ.add_assoc]
            _ = 0 + 0 := by rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel]
            _ = 0 := RatQ.zero_add 0
        calc
          -(x + y) = -(x + y) + 0 := (RatQ.add_zero _).symm
          _ = -(x + y) + ((x + y) + ((-x) + (-y))) := by rw [hsum]
          _ = (-(x + y) + (x + y)) + ((-x) + (-y)) := (RatQ.add_assoc _ _ _).symm
          _ = 0 + ((-x) + (-y)) := by rw [RatQ.neg_add_cancel]
          _ = (-x) + (-y) := RatQ.zero_add _
      exact (hneg_add c' (coeffList rest m)).symm
    · exact ih

/-- Scalar multiplication of a canonical list by `q ∈ ℚ`. -/
def scaleList (q : RatQ) (l : List (Mon × RatQ)) : List (Mon × RatQ) :=
  if q = 0 then []
  else l.map (fun (m, c) => (m, q * c))

private theorem mul_ne_zero {a b : RatQ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  apply hb
  have h1 := congrArg (RatQ.inv a * ·) h
  rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel a ha, RatQ.one_mul, RatQ.mul_zero] at h1
  exact h1

theorem isCanon_scaleList (q : RatQ) {l : List (Mon × RatQ)} (h : isCanon l = true) :
    isCanon (scaleList q l) = true := by
  unfold scaleList
  split
  · rfl
  · rename_i hq0
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨m, c⟩
      cases rest with
      | nil =>
        unfold isCanon at h
        exact decide_eq_true (mul_ne_zero hq0 (of_decide_eq_true h))
      | cons p₂ r₂ =>
        rcases p₂ with ⟨m₂, c₂⟩
        unfold isCanon at h
        have h1 := ((Bool.and_eq_true _ _).mp h).1
        have hc := of_decide_eq_true (((Bool.and_eq_true _ _).mp h1).1)
        have hlt := ((Bool.and_eq_true _ _).mp h1).2
        have ht := ((Bool.and_eq_true _ _).mp h).2
        exact isCanon_cons (mul_ne_zero hq0 hc) (ih ht) hlt

theorem coeffList_scaleList (q : RatQ) (l : List (Mon × RatQ)) (m : Mon) :
    coeffList (scaleList q l) m = q * coeffList l m := by
  unfold scaleList
  split
  · rename_i hq0; subst hq0; exact (RatQ.zero_mul _).symm
  · induction l with
    | nil => exact (RatQ.mul_zero q).symm
    | cons p rest ih =>
      rcases p with ⟨m', c'⟩
      unfold List.map coeffList
      split
      · rw [ih, RatQ.left_distrib]
      · exact ih

/-- Multiply a canonical list by a single term `(m₀, c₀)`. Automatically canonical! -/
def mulTerm (m₀ : Mon) (c₀ : RatQ) (l : List (Mon × RatQ)) : List (Mon × RatQ) :=
  if c₀ = 0 then []
  else l.map (fun (m, c) => (monAdd m₀ m, c₀ * c))

theorem isCanon_mulTerm (m₀ : Mon) (c₀ : RatQ) {l : List (Mon × RatQ)} (h : isCanon l = true) :
    isCanon (mulTerm m₀ c₀ l) = true := by
  unfold mulTerm
  split
  · rfl
  · rename_i hc0
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨m, c⟩
      cases rest with
      | nil =>
        unfold isCanon at h
        exact decide_eq_true (mul_ne_zero hc0 (of_decide_eq_true h))
      | cons p₂ r₂ =>
        rcases p₂ with ⟨m₂, c₂⟩
        unfold isCanon at h
        have h1 := ((Bool.and_eq_true _ _).mp h).1
        have hc := of_decide_eq_true (((Bool.and_eq_true _ _).mp h1).1)
        have hlt := ((Bool.and_eq_true _ _).mp h1).2
        have ht := ((Bool.and_eq_true _ _).mp h).2
        exact isCanon_cons (mul_ne_zero hc0 hc) (ih ht) (monLt_add_left m₀ m m₂ hlt)

theorem coeffList_mulTerm (m₀ : Mon) (c₀ : RatQ) (l : List (Mon × RatQ)) (m : Mon) :
    coeffList (mulTerm m₀ c₀ l) m =
      if m₀.1 ≤ m.1 ∧ m₀.2.1 ≤ m.2.1 ∧ m₀.2.2 ≤ m.2.2 then
        c₀ * coeffList l (m.1 - m₀.1, m.2.1 - m₀.2.1, m.2.2 - m₀.2.2)
      else 0 := by
  rcases m₀ with ⟨a₀, b₀, c₀e⟩
  rcases m with ⟨a, b, ce⟩
  unfold mulTerm
  split
  · rename_i hzero; subst hzero
    split
    · exact (RatQ.zero_mul _).symm
    · rfl
  · induction l with
    | nil =>
      split
      · exact (RatQ.mul_zero c₀).symm
      · rfl
    | cons p rest ih =>
      rcases p with ⟨⟨a', b', c'⟩, v'⟩
      change (if (a₀ + a', b₀ + b', c₀e + c') = (a, b, ce) then
            c₀ * v' + coeffList (List.map (fun x => match x with | (m, c) => (monAdd (a₀, b₀, c₀e) m, c₀ * c)) rest) (a, b, ce)
          else
            coeffList (List.map (fun x => match x with | (m, c) => (monAdd (a₀, b₀, c₀e) m, c₀ * c)) rest) (a, b, ce)) =
          if a₀ ≤ a ∧ b₀ ≤ b ∧ c₀e ≤ ce then
            c₀ * (if (a', b', c') = (a - a₀, b - b₀, ce - c₀e) then
                v' + coeffList rest (a - a₀, b - b₀, ce - c₀e)
              else coeffList rest (a - a₀, b - b₀, ce - c₀e))
          else 0
      by_cases hle : a₀ ≤ a ∧ b₀ ≤ b ∧ c₀e ≤ ce
      · have hle_rhs : (if a₀ ≤ a ∧ b₀ ≤ b ∧ c₀e ≤ ce then
            c₀ * (if (a', b', c') = (a - a₀, b - b₀, ce - c₀e) then
                v' + coeffList rest (a - a₀, b - b₀, ce - c₀e)
              else coeffList rest (a - a₀, b - b₀, ce - c₀e))
          else 0) = c₀ * (if (a', b', c') = (a - a₀, b - b₀, ce - c₀e) then
              v' + coeffList rest (a - a₀, b - b₀, ce - c₀e)
            else coeffList rest (a - a₀, b - b₀, ce - c₀e)) := by
          split
          · rfl
          · rename_i hnot; exact False.elim (hnot hle)
        rw [hle_rhs]
        have hih_le : coeffList (List.map (fun x => match x with | (m, c) => (monAdd (a₀, b₀, c₀e) m, c₀ * c)) rest) (a, b, ce) =
            c₀ * coeffList rest (a - a₀, b - b₀, ce - c₀e) := by
          rw [ih]
          split
          · rfl
          · rename_i hnot; exact False.elim (hnot hle)
        have heq_iff : (a₀ + a', b₀ + b', c₀e + c') = (a, b, ce) ↔
            (a', b', c') = (a - a₀, b - b₀, ce - c₀e) := by
          constructor
          · intro h
            have h1 : a₀ + a' = a := congrArg Prod.fst h
            have h2 : b₀ + b' = b := congrArg (fun x => x.2.1) h
            have h3 : c₀e + c' = ce := congrArg (fun x => x.2.2) h
            have ea : a' = a - a₀ := by rw [← h1, Nat.add_sub_cancel_left]
            have eb : b' = b - b₀ := by rw [← h2, Nat.add_sub_cancel_left]
            have ec : c' = ce - c₀e := by rw [← h3, Nat.add_sub_cancel_left]
            rw [ea, eb, ec]
          · intro h
            have h1 : a' = a - a₀ := congrArg Prod.fst h
            have h2 : b' = b - b₀ := congrArg (fun x => x.2.1) h
            have h3 : c' = ce - c₀e := congrArg (fun x => x.2.2) h
            rw [h1, h2, h3, Nat.add_sub_of_le hle.1, Nat.add_sub_of_le hle.2.1,
                Nat.add_sub_of_le hle.2.2]
        rw [hih_le]
        split
        · rename_i hmatch
          have hmatch' := heq_iff.mp hmatch
          split
          · exact (RatQ.left_distrib _ _ _).symm
          · rename_i hnot; exact False.elim (hnot hmatch')
        · rename_i hnomatch
          split
          · rename_i hmatch'; exact False.elim (hnomatch (heq_iff.mpr hmatch'))
          · rfl
      · have hle_rhs : (if a₀ ≤ a ∧ b₀ ≤ b ∧ c₀e ≤ ce then
            c₀ * (if (a', b', c') = (a - a₀, b - b₀, ce - c₀e) then
                v' + coeffList rest (a - a₀, b - b₀, ce - c₀e)
              else coeffList rest (a - a₀, b - b₀, ce - c₀e))
          else 0) = 0 := by
          split
          · rename_i hle'; exact False.elim (hle hle')
          · rfl
        have hih_not : coeffList (List.map (fun x => match x with | (m, c) => (monAdd (a₀, b₀, c₀e) m, c₀ * c)) rest) (a, b, ce) = 0 := by
          rw [ih]
          split
          · rename_i hle'; exact False.elim (hle hle')
          · rfl
        rw [hle_rhs, hih_not]
        split
        · rename_i hmatch
          have h1 : a₀ + a' = a := congrArg Prod.fst hmatch
          have h2 : b₀ + b' = b := congrArg (fun x => x.2.1) hmatch
          have h3 : c₀e + c' = ce := congrArg (fun x => x.2.2) hmatch
          exact False.elim (hle ⟨h1 ▸ Nat.le_add_right a₀ a',
                                 h2 ▸ Nat.le_add_right b₀ b',
                                 h3 ▸ Nat.le_add_right c₀e c'⟩)
        · rfl

/-- `RatQ`-typed finite-sum helpers (matching `+` and `*` directly). -/
private theorem finSumQ_add (n : Nat) (f g : Nat → RatQ) :
    CommQAlg.finSum n (fun i => f i + g i) = CommQAlg.finSum n f + CommQAlg.finSum n g :=
  CommQAlg.finSum_add (R := RatQ) n f g

private theorem finSumQ_mul (n : Nat) (f : Nat → RatQ) (a : RatQ) :
    CommQAlg.finSum n f * a = CommQAlg.finSum n (fun i => f i * a) :=
  CommQAlg.finSum_mul (R := RatQ) n f a

private theorem mul_finSumQ (n : Nat) (a : RatQ) (f : Nat → RatQ) :
    a * CommQAlg.finSum n f = CommQAlg.finSum n (fun i => a * f i) :=
  CommQAlg.mul_finSum (R := RatQ) a n f

/-- Canonical list multiplication. -/
def mulList (l₁ l₂ : List (Mon × RatQ)) : List (Mon × RatQ) :=
  match l₁ with
  | [] => []
  | (m₁, c₁) :: rest => mergeAdd (mulTerm m₁ c₁ l₂) (mulList rest l₂)

theorem isCanon_mulList (l₁ : List (Mon × RatQ)) {l₂ : List (Mon × RatQ)} (h₂ : isCanon l₂ = true) :
    isCanon (mulList l₁ l₂) = true := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m₁, c₁⟩
    exact isCanon_mergeAdd (isCanon_mulTerm m₁ c₁ h₂) ih

/-- Triple convolution sum giving the exact coefficient of `(a, b, c)` in a product. -/
def tripleConv (f g : Mon → RatQ) (m : Mon) : RatQ :=
  CommQAlg.finSum (m.1 + 1) (fun a₁ =>
    CommQAlg.finSum (m.2.1 + 1) (fun b₁ =>
      CommQAlg.finSum (m.2.2 + 1) (fun c₁ =>
        f (a₁, b₁, c₁) * g (m.1 - a₁, m.2.1 - b₁, m.2.2 - c₁))))

theorem coeffList_mulList (l₁ l₂ : List (Mon × RatQ)) (m : Mon) :
    coeffList (mulList l₁ l₂) m = tripleConv (coeffList l₁) (coeffList l₂) m := by
  rcases m with ⟨a, b, ce⟩
  induction l₁ with
  | nil =>
    unfold mulList tripleConv
    dsimp only
    change (0 : RatQ) = CommQAlg.finSum (a + 1) (fun a₁ =>
      CommQAlg.finSum (b + 1) (fun b₁ =>
        CommQAlg.finSum (ce + 1) (fun c₁ =>
          coeffList [] (a₁, b₁, c₁) * coeffList l₂ (a - a₁, b - b₁, ce - c₁))))
    have h0 : ∀ a₁, a₁ < a + 1 →
        CommQAlg.finSum (b + 1) (fun b₁ =>
          CommQAlg.finSum (ce + 1) (fun c₁ =>
            coeffList [] (a₁, b₁, c₁) * coeffList l₂ (a - a₁, b - b₁, ce - c₁))) = 0 := fun a₁ _ => by
      have hb : ∀ b₁, b₁ < b + 1 →
          CommQAlg.finSum (ce + 1) (fun c₁ =>
            coeffList [] (a₁, b₁, c₁) * coeffList l₂ (a - a₁, b - b₁, ce - c₁)) = 0 := fun b₁ _ => by
        rw [CommQAlg.finSum_congr (fun _ _ => by change (0 : RatQ) * _ = 0; exact RatQ.zero_mul _)]
        exact CommQAlg.finSum_zero_fn (ce + 1)
      rw [CommQAlg.finSum_congr hb]
      exact CommQAlg.finSum_zero_fn (b + 1)
    rw [CommQAlg.finSum_congr h0]
    exact (CommQAlg.finSum_zero_fn (a + 1)).symm
  | cons p rest ih =>
    rcases p with ⟨⟨a₁, b₁, c₁⟩, v₁⟩
    unfold mulList
    rw [coeffList_mergeAdd, coeffList_mulTerm, ih]
    unfold tripleConv
    dsimp only
    -- Split `coeffList ((a₁,b₁,c₁), v₁) :: rest` into single term + `rest`:
    have hsplit_head : ∀ x y z : Nat,
        coeffList (((a₁, b₁, c₁), v₁) :: rest) (x, y, z) * coeffList l₂ (a - x, b - y, ce - z) =
        (if (a₁, b₁, c₁) = (x, y, z) then v₁ * coeffList l₂ (a - x, b - y, ce - z) else 0) +
        coeffList rest (x, y, z) * coeffList l₂ (a - x, b - y, ce - z) := fun x y z => by
      change (if (a₁, b₁, c₁) = (x, y, z) then v₁ + coeffList rest (x, y, z) else coeffList rest (x, y, z)) *
          coeffList l₂ (a - x, b - y, ce - z) = _
      split
      · exact RatQ.right_distrib _ _ _
      · exact (RatQ.zero_add _).symm
    have hsum_split :
        CommQAlg.finSum (a + 1) (fun x => CommQAlg.finSum (b + 1) (fun y => CommQAlg.finSum (ce + 1) (fun z =>
          coeffList (((a₁, b₁, c₁), v₁) :: rest) (x, y, z) * coeffList l₂ (a - x, b - y, ce - z)))) =
        CommQAlg.finSum (a + 1) (fun x => CommQAlg.finSum (b + 1) (fun y => CommQAlg.finSum (ce + 1) (fun z =>
          if (a₁, b₁, c₁) = (x, y, z) then v₁ * coeffList l₂ (a - x, b - y, ce - z) else 0))) +
        CommQAlg.finSum (a + 1) (fun x => CommQAlg.finSum (b + 1) (fun y => CommQAlg.finSum (ce + 1) (fun z =>
          coeffList rest (x, y, z) * coeffList l₂ (a - x, b - y, ce - z)))) := by
      have h1 : ∀ x, x < a + 1 →
          CommQAlg.finSum (b + 1) (fun y => CommQAlg.finSum (ce + 1) (fun z =>
            coeffList (((a₁, b₁, c₁), v₁) :: rest) (x, y, z) * coeffList l₂ (a - x, b - y, ce - z))) =
          CommQAlg.finSum (b + 1) (fun y => CommQAlg.finSum (ce + 1) (fun z =>
            if (a₁, b₁, c₁) = (x, y, z) then v₁ * coeffList l₂ (a - x, b - y, ce - z) else 0)) +
          CommQAlg.finSum (b + 1) (fun y => CommQAlg.finSum (ce + 1) (fun z =>
            coeffList rest (x, y, z) * coeffList l₂ (a - x, b - y, ce - z))) := fun x _ => by
        rw [← finSumQ_add]
        apply CommQAlg.finSum_congr; intro y _
        rw [← finSumQ_add]
        apply CommQAlg.finSum_congr; intro z _
        exact hsplit_head x y z
      rw [CommQAlg.finSum_congr h1, finSumQ_add]
    rw [hsum_split]
    apply congrArg (· + _)
    -- Evaluate the single-point indicator triple sum:
    by_cases hle : a₁ ≤ a ∧ b₁ ≤ b ∧ c₁ ≤ ce
    · split
      · rw [CommQAlg.finSum_single (R := RatQ) (m := a₁) (Nat.lt_succ_of_le hle.1)]
        · rw [CommQAlg.finSum_single (R := RatQ) (m := b₁) (Nat.lt_succ_of_le hle.2.1)]
          · rw [CommQAlg.finSum_single (R := RatQ) (m := c₁) (Nat.lt_succ_of_le hle.2.2)]
            · split
              · rfl
              · rename_i hne; exact False.elim (hne rfl)
            · intro z _ hne
              split
              · rename_i heq; exact False.elim (hne (congrArg (fun t => t.2.2) heq).symm)
              · rfl
          · intro y _ hne
            have h0 : ∀ z, z < ce + 1 →
                (if (a₁, b₁, c₁) = (a₁, y, z) then v₁ * coeffList l₂ (a - a₁, b - y, ce - z) else 0) = 0 :=
              fun z _ => by
                split
                · rename_i heq; exact False.elim (hne (congrArg (fun t => t.2.1) heq).symm)
                · rfl
            rw [CommQAlg.finSum_congr h0]; exact CommQAlg.finSum_zero_fn (ce + 1)
        · intro x _ hne
          have h0 : ∀ y, y < b + 1 →
              CommQAlg.finSum (ce + 1) (fun z =>
                if (a₁, b₁, c₁) = (x, y, z) then v₁ * coeffList l₂ (a - x, b - y, ce - z) else 0) = 0 :=
            fun y _ => by
              have h0z : ∀ z, z < ce + 1 →
                  (if (a₁, b₁, c₁) = (x, y, z) then v₁ * coeffList l₂ (a - x, b - y, ce - z) else 0) = 0 :=
                fun z _ => by
                  split
                  · rename_i heq; exact False.elim (hne (congrArg Prod.fst heq).symm)
                  · rfl
              rw [CommQAlg.finSum_congr h0z]; exact CommQAlg.finSum_zero_fn (ce + 1)
          rw [CommQAlg.finSum_congr h0]; exact CommQAlg.finSum_zero_fn (b + 1)
      · rename_i hnot; exact False.elim (hnot hle)
    · split
      · rename_i hle'; exact False.elim (hle hle')
      · have h0 : ∀ x, x < a + 1 →
            CommQAlg.finSum (b + 1) (fun y => CommQAlg.finSum (ce + 1) (fun z =>
              if (a₁, b₁, c₁) = (x, y, z) then v₁ * coeffList l₂ (a - x, b - y, ce - z) else 0)) = 0 :=
          fun x hx => by
            have h0y : ∀ y, y < b + 1 →
                CommQAlg.finSum (ce + 1) (fun z =>
                  if (a₁, b₁, c₁) = (x, y, z) then v₁ * coeffList l₂ (a - x, b - y, ce - z) else 0) = 0 :=
              fun y hy => by
                have h0z : ∀ z, z < ce + 1 →
                    (if (a₁, b₁, c₁) = (x, y, z) then v₁ * coeffList l₂ (a - x, b - y, ce - z) else 0) = 0 :=
                  fun z hz => by
                    split
                    · rename_i heq
                      have h1 : a₁ = x := congrArg Prod.fst heq
                      have h2 : b₁ = y := congrArg (fun t => t.2.1) heq
                      have h3 : c₁ = z := congrArg (fun t => t.2.2) heq
                      exact False.elim (hle ⟨h1 ▸ Nat.le_of_lt_succ hx,
                                             h2 ▸ Nat.le_of_lt_succ hy,
                                             h3 ▸ Nat.le_of_lt_succ hz⟩)
                    · rfl
                rw [CommQAlg.finSum_congr h0z]; exact CommQAlg.finSum_zero_fn (ce + 1)
            rw [CommQAlg.finSum_congr h0y]; exact CommQAlg.finSum_zero_fn (b + 1)
        rw [CommQAlg.finSum_congr h0]; exact (CommQAlg.finSum_zero_fn (a + 1)).symm

/-! #### The Canonical Quasimodular Ring `QMod` and Its `CommQAlg` Instance -/

/-- Canonical element of Ramanujan's quasimodular ring `ℚ[E₂, E₄, E₆]`. -/
structure QMod where
  terms : List (Mon × RatQ)
  canon : isCanon terms = true
  deriving Repr

namespace QMod

theorem ext {p q : QMod} (h : p.terms = q.terms) : p = q := by
  cases p; cases q; cases h; rfl

instance : DecidableEq QMod := fun p q =>
  match decEq p.terms q.terms with
  | isTrue h => isTrue (ext h)
  | isFalse h => isFalse (fun heq => h (congrArg QMod.terms heq))

/-- Coefficient of monomial `m` in `p`. -/
def coeff (p : QMod) (m : Mon) : RatQ := coeffList p.terms m

theorem ext_coeff {p q : QMod} (h : ∀ m, coeff p m = coeff q m) : p = q :=
  ext (isCanon_ext p.canon q.canon h)

def zero : QMod := ⟨[], rfl⟩
def one : QMod := ⟨[((0, 0, 0), 1)], by decide⟩

def const (q : RatQ) : QMod :=
  if h : q = 0 then zero
  else ⟨[((0, 0, 0), q)], decide_eq_true h⟩

def mono (m : Mon) (q : RatQ) : QMod :=
  if h : q = 0 then zero
  else ⟨[(m, q)], decide_eq_true h⟩

def E2 : QMod := ⟨[((1, 0, 0), 1)], by decide⟩
def E4 : QMod := ⟨[((0, 1, 0), 1)], by decide⟩
def E6 : QMod := ⟨[((0, 0, 1), 1)], by decide⟩

def add (p q : QMod) : QMod := ⟨mergeAdd p.terms q.terms, isCanon_mergeAdd p.canon q.canon⟩
def neg (p : QMod) : QMod := ⟨negList p.terms, isCanon_negList p.canon⟩
def sub (p q : QMod) : QMod := add p (neg q)
def smulQ (q : RatQ) (p : QMod) : QMod := ⟨scaleList q p.terms, isCanon_scaleList q p.canon⟩
def mul (p q : QMod) : QMod := ⟨mulList p.terms q.terms, isCanon_mulList p.terms q.canon⟩

theorem coeff_zero (m : Mon) : coeff zero m = 0 := rfl

theorem coeff_mono (m₀ : Mon) (q : RatQ) (m : Mon) :
    coeff (mono m₀ q) m = if m₀ = m then q else 0 := by
  unfold mono coeff
  split
  · rename_i hq; subst hq; split <;> rfl
  · unfold coeffList; split
    · exact RatQ.add_zero q
    · rfl

theorem coeff_one (m : Mon) : coeff one m = if (0, 0, 0) = m then 1 else 0 := by
  unfold one coeff coeffList
  split
  · exact RatQ.add_zero 1
  · rfl

theorem coeff_add (p q : QMod) (m : Mon) : coeff (add p q) m = coeff p m + coeff q m :=
  coeffList_mergeAdd p.terms q.terms m

theorem coeff_neg (p : QMod) (m : Mon) : coeff (neg p) m = -(coeff p m) :=
  coeffList_negList p.terms m

theorem coeff_smulQ (q : RatQ) (p : QMod) (m : Mon) : coeff (smulQ q p) m = q * coeff p m :=
  coeffList_scaleList q p.terms m

theorem coeff_mul (p q : QMod) (m : Mon) : coeff (mul p q) m = tripleConv (coeff p) (coeff q) m :=
  coeffList_mulList p.terms q.terms m

/-- Helper: 1D convolution triangle swap over `RatQ`. -/
private theorem tri_swap_Q (n : Nat) (F : Nat → Nat → Nat → RatQ) :
    CommQAlg.finSum (n + 1) (fun s => CommQAlg.finSum (s + 1) (fun i => F i (s - i) (n - s))) =
    CommQAlg.finSum (n + 1) (fun i => CommQAlg.finSum ((n - i) + 1) (fun j => F i j ((n - i) - j))) := by
  have hL : CommQAlg.finSum (n + 1) (fun s => CommQAlg.finSum (s + 1) (fun i => F i (s - i) (n - s))) =
      CommQAlg.finSum (n + 1) (fun s => CommQAlg.finSum (n + 1) (fun i =>
        if i ≤ s then F i (s - i) (n - s) else 0)) := by
    apply CommQAlg.finSum_congr
    intro s hs
    have hslen : s ≤ n := Nat.le_of_lt_succ hs
    have hsplit : n + 1 = (s + 1) + (n - s) := by
      rw [Nat.add_comm s 1, Nat.add_assoc, Nat.add_sub_of_le hslen, Nat.add_comm]
    rw [hsplit, CommQAlg.finSum_split (R := RatQ) (s + 1) (n - s)]
    have h1 : CommQAlg.finSum (s + 1) (fun i => if i ≤ s then F i (s - i) (n - s) else (0 : RatQ)) =
        CommQAlg.finSum (s + 1) (fun i => F i (s - i) (n - s)) := by
      apply CommQAlg.finSum_congr; intro i hi
      split
      · rfl
      · rename_i hnot; exact False.elim (hnot (Nat.le_of_lt_succ hi))
    have h2 : CommQAlg.finSum (n - s) (fun j =>
        if s + 1 + j ≤ s then F (s + 1 + j) (s - (s + 1 + j)) (n - s) else (0 : RatQ)) = 0 := by
      rw [CommQAlg.finSum_congr (fun j _ => by
        split
        · rename_i hle
          have hlt : s < s + 1 + j := Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_add_right (s + 1) j)
          exact False.elim (Nat.not_le_of_gt hlt hle)
        · rfl)]
      exact CommQAlg.finSum_zero_fn (n - s)
    rw [h1, h2]
    exact (RatQ.add_zero _).symm
  have hR : CommQAlg.finSum (n + 1) (fun i => CommQAlg.finSum ((n - i) + 1) (fun j => F i j ((n - i) - j))) =
      CommQAlg.finSum (n + 1) (fun i => CommQAlg.finSum (n + 1) (fun s =>
        if i ≤ s then F i (s - i) (n - s) else (0 : RatQ))) := by
    apply CommQAlg.finSum_congr
    intro i hi
    have hilen : i ≤ n := Nat.le_of_lt_succ hi
    have hsplit : n + 1 = i + ((n - i) + 1) := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hilen]
    rw [hsplit, CommQAlg.finSum_split (R := RatQ) i ((n - i) + 1)]
    have h1 : CommQAlg.finSum i (fun s => if i ≤ s then F i (s - i) (n - s) else (0 : RatQ)) = 0 := by
      rw [CommQAlg.finSum_congr (fun s hs => by
        split
        · rename_i hle; exact False.elim (Nat.not_le_of_gt hs hle)
        · rfl)]
      exact CommQAlg.finSum_zero_fn i
    have h2 : CommQAlg.finSum ((n - i) + 1) (fun j =>
        if i ≤ i + j then F i ((i + j) - i) (n - (i + j)) else (0 : RatQ)) =
        CommQAlg.finSum ((n - i) + 1) (fun j => F i j ((n - i) - j)) := by
      apply CommQAlg.finSum_congr; intro j _
      split
      · rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]
      · rename_i hnot; exact False.elim (hnot (Nat.le_add_right i j))
    rw [h1, h2]
    exact (RatQ.zero_add _).symm
  rw [hL, CommQAlg.finSum_swap (R := RatQ), ← hR]

theorem mul_comm (p q : QMod) : mul p q = mul q p := by
  apply ext_coeff
  intro ⟨a, b, ce⟩
  rw [coeff_mul, coeff_mul]
  unfold tripleConv
  dsimp only
  rw [FPS.finSum_rev (R := RatQ) a]
  apply CommQAlg.finSum_congr; intro a₁ ha₁
  rw [FPS.finSum_rev (R := RatQ) b]
  apply CommQAlg.finSum_congr; intro b₁ hb₁
  rw [FPS.finSum_rev (R := RatQ) ce]
  apply CommQAlg.finSum_congr; intro c₁ hc₁
  rw [Nat.sub_sub_self (Nat.le_of_lt_succ ha₁),
      Nat.sub_sub_self (Nat.le_of_lt_succ hb₁),
      Nat.sub_sub_self (Nat.le_of_lt_succ hc₁), RatQ.mul_comm]

theorem mul_assoc (p q r : QMod) : mul (mul p q) r = mul p (mul q r) := by
  apply ext_coeff
  intro ⟨a, b, ce⟩
  rw [coeff_mul, coeff_mul]
  unfold tripleConv
  dsimp only
  -- Expand LHS: `∑_{sa,sb,sc} (∑_{a1,b1,c1} p(a1,b1,c1) q(sa-a1,sb-b1,sc-c1)) r(a-sa,b-sb,ce-sc)`
  have hL :
      CommQAlg.finSum (a + 1) (fun sa => CommQAlg.finSum (b + 1) (fun sb => CommQAlg.finSum (ce + 1) (fun sc =>
        coeff (mul p q) (sa, sb, sc) * coeff r (a - sa, b - sb, ce - sc)))) =
      CommQAlg.finSum (a + 1) (fun a₁ => CommQAlg.finSum ((a - a₁) + 1) (fun a₂ =>
        CommQAlg.finSum (b + 1) (fun b₁ => CommQAlg.finSum ((b - b₁) + 1) (fun b₂ =>
          CommQAlg.finSum (ce + 1) (fun c₁ => CommQAlg.finSum ((ce - c₁) + 1) (fun c₂ =>
            (coeff p (a₁, b₁, c₁) * coeff q (a₂, b₂, c₂)) *
            coeff r ((a - a₁) - a₂, (b - b₁) - b₂, (ce - c₁) - c₂))))))) := by
    -- Push `* r` inside `(a1, b1, c1)` sums, then swap `(sa, a1)`, `(sb, b1)`, `(sc, c1)` via `tri_swap_Q`:
    have h1 : ∀ sa, sa < a + 1 →
        CommQAlg.finSum (b + 1) (fun sb => CommQAlg.finSum (ce + 1) (fun sc =>
          coeff (mul p q) (sa, sb, sc) * coeff r (a - sa, b - sb, ce - sc))) =
        CommQAlg.finSum (sa + 1) (fun a₁ =>
          CommQAlg.finSum (b + 1) (fun b₁ => CommQAlg.finSum ((b - b₁) + 1) (fun b₂ =>
            CommQAlg.finSum (ce + 1) (fun c₁ => CommQAlg.finSum ((ce - c₁) + 1) (fun c₂ =>
              (coeff p (a₁, b₁, c₁) * coeff q (sa - a₁, b₂, c₂)) *
              coeff r (a - sa, (b - b₁) - b₂, (ce - c₁) - c₂)))))) := fun sa _ => by
      have h2 : ∀ sb, sb < b + 1 →
          CommQAlg.finSum (ce + 1) (fun sc =>
            coeff (mul p q) (sa, sb, sc) * coeff r (a - sa, b - sb, ce - sc)) =
          CommQAlg.finSum (sa + 1) (fun a₁ => CommQAlg.finSum (sb + 1) (fun b₁ =>
            CommQAlg.finSum (ce + 1) (fun c₁ => CommQAlg.finSum ((ce - c₁) + 1) (fun c₂ =>
              (coeff p (a₁, b₁, c₁) * coeff q (sa - a₁, sb - b₁, c₂)) *
              coeff r (a - sa, b - sb, (ce - c₁) - c₂))))) := fun sb _ => by
        have h3 : ∀ sc, sc < ce + 1 →
            coeff (mul p q) (sa, sb, sc) * coeff r (a - sa, b - sb, ce - sc) =
            CommQAlg.finSum (sa + 1) (fun a₁ => CommQAlg.finSum (sb + 1) (fun b₁ =>
              CommQAlg.finSum (sc + 1) (fun c₁ =>
                (coeff p (a₁, b₁, c₁) * coeff q (sa - a₁, sb - b₁, sc - c₁)) *
                coeff r (a - sa, b - sb, ce - sc)))) := fun sc _ => by
          rw [coeff_mul]; unfold tripleConv; dsimp only
          rw [finSumQ_mul]
          apply CommQAlg.finSum_congr; intro a₁ _
          rw [finSumQ_mul]
          apply CommQAlg.finSum_congr; intro b₁ _
          exact finSumQ_mul _ _ _
        rw [CommQAlg.finSum_congr h3, CommQAlg.finSum_swap (R := RatQ)]
        apply CommQAlg.finSum_congr; intro a₁ _
        rw [CommQAlg.finSum_swap (R := RatQ)]
        apply CommQAlg.finSum_congr; intro b₁ _
        exact tri_swap_Q ce (fun c₁ c₂ c₃ =>
          (coeff p (a₁, b₁, c₁) * coeff q (sa - a₁, sb - b₁, c₂)) * coeff r (a - sa, b - sb, c₃))
      rw [CommQAlg.finSum_congr h2, CommQAlg.finSum_swap (R := RatQ)]
      apply CommQAlg.finSum_congr; intro a₁ _
      exact tri_swap_Q b (fun b₁ b₂ b₃ =>
        CommQAlg.finSum (ce + 1) (fun c₁ => CommQAlg.finSum ((ce - c₁) + 1) (fun c₂ =>
          (coeff p (a₁, b₁, c₁) * coeff q (sa - a₁, b₂, c₂)) * coeff r (a - sa, b₃, (ce - c₁) - c₂))))
    rw [CommQAlg.finSum_congr h1]
    exact tri_swap_Q a (fun a₁ a₂ a₃ =>
      CommQAlg.finSum (b + 1) (fun b₁ => CommQAlg.finSum ((b - b₁) + 1) (fun b₂ =>
        CommQAlg.finSum (ce + 1) (fun c₁ => CommQAlg.finSum ((ce - c₁) + 1) (fun c₂ =>
          (coeff p (a₁, b₁, c₁) * coeff q (a₂, b₂, c₂)) *
          coeff r (a₃, (b - b₁) - b₂, (ce - c₁) - c₂))))))
  -- Expand RHS into the exact same 6-fold sum:
  have hR :
      CommQAlg.finSum (a + 1) (fun a₁ => CommQAlg.finSum (b + 1) (fun b₁ => CommQAlg.finSum (ce + 1) (fun c₁ =>
        coeff p (a₁, b₁, c₁) * coeff (mul q r) (a - a₁, b - b₁, ce - c₁)))) =
      CommQAlg.finSum (a + 1) (fun a₁ => CommQAlg.finSum ((a - a₁) + 1) (fun a₂ =>
        CommQAlg.finSum (b + 1) (fun b₁ => CommQAlg.finSum ((b - b₁) + 1) (fun b₂ =>
          CommQAlg.finSum (ce + 1) (fun c₁ => CommQAlg.finSum ((ce - c₁) + 1) (fun c₂ =>
            (coeff p (a₁, b₁, c₁) * coeff q (a₂, b₂, c₂)) *
            coeff r ((a - a₁) - a₂, (b - b₁) - b₂, (ce - c₁) - c₂))))))) := by
    apply CommQAlg.finSum_congr; intro a₁ _
    have hstep1 :
        CommQAlg.finSum (b + 1) (fun b₁ => CommQAlg.finSum (ce + 1) (fun c₁ =>
          coeff p (a₁, b₁, c₁) * coeff (mul q r) (a - a₁, b - b₁, ce - c₁))) =
        CommQAlg.finSum (b + 1) (fun b₁ =>
          CommQAlg.finSum ((a - a₁) + 1) (fun a₂ =>
            CommQAlg.finSum ((b - b₁) + 1) (fun b₂ =>
              CommQAlg.finSum (ce + 1) (fun c₁ => CommQAlg.finSum ((ce - c₁) + 1) (fun c₂ =>
                (coeff p (a₁, b₁, c₁) * coeff q (a₂, b₂, c₂)) *
                coeff r ((a - a₁) - a₂, (b - b₁) - b₂, (ce - c₁) - c₂)))))) := by
      apply CommQAlg.finSum_congr; intro b₁ _
      have hstep2 : ∀ c₁, c₁ < ce + 1 →
          coeff p (a₁, b₁, c₁) * coeff (mul q r) (a - a₁, b - b₁, ce - c₁) =
          CommQAlg.finSum ((a - a₁) + 1) (fun a₂ =>
            CommQAlg.finSum ((b - b₁) + 1) (fun b₂ =>
              CommQAlg.finSum ((ce - c₁) + 1) (fun c₂ =>
                (coeff p (a₁, b₁, c₁) * coeff q (a₂, b₂, c₂)) *
                coeff r ((a - a₁) - a₂, (b - b₁) - b₂, (ce - c₁) - c₂)))) := fun c₁ _ => by
        rw [coeff_mul]; unfold tripleConv; dsimp only
        rw [mul_finSumQ]
        apply CommQAlg.finSum_congr; intro a₂ _
        rw [mul_finSumQ]
        apply CommQAlg.finSum_congr; intro b₂ _
        rw [mul_finSumQ]
        apply CommQAlg.finSum_congr; intro c₂ _
        exact (RatQ.mul_assoc _ _ _).symm
      rw [CommQAlg.finSum_congr hstep2, CommQAlg.finSum_swap (R := RatQ)]
      apply CommQAlg.finSum_congr; intro a₂ _
      exact CommQAlg.finSum_swap (R := RatQ) _ _ _
    rw [hstep1, CommQAlg.finSum_swap (R := RatQ)]
  rw [hL, hR]

theorem one_mul (p : QMod) : mul one p = p := by
  apply ext_coeff
  intro ⟨a, b, ce⟩
  rw [coeff_mul]; unfold tripleConv; dsimp only
  rw [CommQAlg.finSum_single (R := RatQ) (m := 0) (Nat.zero_lt_succ a)]
  · rw [CommQAlg.finSum_single (R := RatQ) (m := 0) (Nat.zero_lt_succ b)]
    · rw [CommQAlg.finSum_single (R := RatQ) (m := 0) (Nat.zero_lt_succ ce)]
      · rw [coeff_one, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
        split
        · exact RatQ.one_mul _
        · rename_i hne; exact False.elim (hne rfl)
      · intro c₁ _ hne
        rw [coeff_one]; split
        · rename_i heq; exact False.elim (hne (congrArg (fun t => t.2.2) heq).symm)
        · exact RatQ.zero_mul _
    · intro b₁ _ hne
      have h0 : ∀ c₁, c₁ < ce + 1 → coeff one (0, b₁, c₁) * coeff p (a - 0, b - b₁, ce - c₁) = 0 :=
        fun c₁ _ => by
          rw [coeff_one]; split
          · rename_i heq; exact False.elim (hne (congrArg (fun t => t.2.1) heq).symm)
          · exact RatQ.zero_mul _
      rw [CommQAlg.finSum_congr h0]; exact CommQAlg.finSum_zero_fn (ce + 1)
  · intro a₁ _ hne
    have h0 : ∀ b₁, b₁ < b + 1 →
        CommQAlg.finSum (ce + 1) (fun c₁ => coeff one (a₁, b₁, c₁) * coeff p (a - a₁, b - b₁, ce - c₁)) = 0 :=
      fun b₁ _ => by
        have h0c : ∀ c₁, c₁ < ce + 1 → coeff one (a₁, b₁, c₁) * coeff p (a - a₁, b - b₁, ce - c₁) = 0 :=
          fun c₁ _ => by
            rw [coeff_one]; split
            · rename_i heq; exact False.elim (hne (congrArg Prod.fst heq).symm)
            · exact RatQ.zero_mul _
        rw [CommQAlg.finSum_congr h0c]; exact CommQAlg.finSum_zero_fn (ce + 1)
    rw [CommQAlg.finSum_congr h0]; exact CommQAlg.finSum_zero_fn (b + 1)

theorem left_distrib (p q r : QMod) : mul p (add q r) = add (mul p q) (mul p r) := by
  apply ext_coeff; intro ⟨a, b, ce⟩
  rw [coeff_add, coeff_mul, coeff_mul, coeff_mul]; unfold tripleConv; dsimp only
  rw [← finSumQ_add]
  apply CommQAlg.finSum_congr; intro a₁ _
  rw [← finSumQ_add]
  apply CommQAlg.finSum_congr; intro b₁ _
  rw [← finSumQ_add]
  apply CommQAlg.finSum_congr; intro c₁ _
  rw [coeff_add, RatQ.left_distrib]

instance : CommQAlg QMod where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  smulQ := smulQ
  add_assoc p q r := ext_coeff fun m => by rw [coeff_add, coeff_add, coeff_add, coeff_add, RatQ.add_assoc]
  add_comm p q := ext_coeff fun m => by rw [coeff_add, coeff_add, RatQ.add_comm]
  zero_add p := ext_coeff fun m => by rw [coeff_add, coeff_zero, RatQ.zero_add]
  add_neg p := ext_coeff fun m => by rw [coeff_add, coeff_neg, coeff_zero, RatQ.add_neg_cancel]
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib
  one_smulQ p := ext_coeff fun m => by rw [coeff_smulQ, RatQ.one_mul]
  zero_smulQ p := ext_coeff fun m => by rw [coeff_smulQ, coeff_zero, RatQ.zero_mul]
  smulQ_add q a b := ext_coeff fun m => by rw [coeff_smulQ, coeff_add, coeff_add, coeff_smulQ, coeff_smulQ, RatQ.left_distrib]
  add_smulQ p q a := ext_coeff fun m => by rw [coeff_smulQ, coeff_add, coeff_smulQ, coeff_smulQ, RatQ.right_distrib]
  mul_smulQ p q a := ext_coeff fun m => by rw [coeff_smulQ, coeff_smulQ, coeff_smulQ, RatQ.mul_assoc]
  smulQ_mul_left q a b := ext_coeff fun ⟨x, y, z⟩ => by
    rw [coeff_smulQ, coeff_mul, coeff_mul]; unfold tripleConv; dsimp only
    rw [mul_finSumQ]
    apply CommQAlg.finSum_congr; intro a₁ _
    rw [mul_finSumQ]
    apply CommQAlg.finSum_congr; intro b₁ _
    rw [mul_finSumQ]
    apply CommQAlg.finSum_congr; intro c₁ _
    rw [coeff_smulQ, RatQ.mul_assoc]

-- Direct `QMod`-typed algebraic lemmas (avoiding `CommQAlg.add` vs `QMod.add` unfolding noise):
theorem add_assoc (a b c : QMod) : add (add a b) c = add a (add b c) := CommQAlg.add_assoc a b c
theorem add_comm (a b : QMod) : add a b = add b a := CommQAlg.add_comm a b
theorem zero_add (a : QMod) : add zero a = a := CommQAlg.zero_add a
theorem add_zero (a : QMod) : add a zero = a := CommQAlg.add_zero a
theorem zero_mul (a : QMod) : mul zero a = zero := CommQAlg.zero_mul a
theorem mul_zero (a : QMod) : mul a zero = zero := CommQAlg.mul_zero a
theorem mul_one (a : QMod) : mul a one = a := CommQAlg.mul_one a
theorem right_distrib (a b c : QMod) : mul (add a b) c = add (mul a c) (mul b c) := CommQAlg.right_distrib a b c
theorem one_smulQ (a : QMod) : smulQ 1 a = a := CommQAlg.one_smulQ a
theorem zero_smulQ (a : QMod) : smulQ 0 a = zero := CommQAlg.zero_smulQ a
theorem smulQ_zero (q : RatQ) : smulQ q zero = zero := CommQAlg.smulQ_zero q
theorem smulQ_add (q : RatQ) (a b : QMod) : smulQ q (add a b) = add (smulQ q a) (smulQ q b) := CommQAlg.smulQ_add q a b
theorem add_smulQ (p q : RatQ) (a : QMod) : smulQ (p + q) a = add (smulQ p a) (smulQ q a) := CommQAlg.add_smulQ p q a
theorem mul_smulQ (p q : RatQ) (a : QMod) : smulQ (p * q) a = smulQ p (smulQ q a) := CommQAlg.mul_smulQ p q a
theorem smulQ_mul_left (q : RatQ) (a b : QMod) : mul (smulQ q a) b = smulQ q (mul a b) := CommQAlg.smulQ_mul_left q a b
theorem smulQ_mul_right (q : RatQ) (a b : QMod) : mul a (smulQ q b) = smulQ q (mul a b) := CommQAlg.smulQ_mul_right q a b
theorem neg_eq_smulQ (a : QMod) : neg a = smulQ (-1) a := CommQAlg.neg_eq_smulQ a
theorem neg_add_distrib (a b : QMod) : neg (add a b) = add (neg a) (neg b) := CommQAlg.neg_add_distrib a b
theorem finSum_smulQ (q : RatQ) (n : Nat) (f : Nat → QMod) :
    CommQAlg.finSum n (fun i => smulQ q (f i)) = smulQ q (CommQAlg.finSum n f) :=
  CommQAlg.finSum_smulQ (R := QMod) q n f

/-- Constant-term (`q = 0`, i.e., `E₂ = E₄ = E₆ = 1`) evaluation `QMod → ℚ`. -/
def evalConstList : List (Mon × RatQ) → RatQ
  | [] => 0
  | (_, c) :: rest => c + evalConstList rest

def evalConst (p : QMod) : RatQ := evalConstList p.terms

theorem evalConstList_mergeAdd (l₁ l₂ : List (Mon × RatQ)) :
    evalConstList (mergeAdd l₁ l₂) = evalConstList l₁ + evalConstList l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (RatQ.zero_add _).symm
  | cons p₁ t₁ ih₁ =>
    rcases p₁ with ⟨m₁, c₁⟩
    induction l₂ with
    | nil => exact (RatQ.add_zero _).symm
    | cons p₂ t₂ ih₂ =>
      rcases p₂ with ⟨m₂, c₂⟩
      rw [mergeAdd_cons_cons]
      split
      · change c₁ + evalConstList (mergeAdd t₁ ((m₂, c₂) :: t₂)) =
            (c₁ + evalConstList t₁) + evalConstList ((m₂, c₂) :: t₂)
        rw [ih₁ ((m₂, c₂) :: t₂), RatQ.add_assoc]
      · split
        · change c₂ + evalConstList (mergeAdd ((m₁, c₁) :: t₁) t₂) =
              evalConstList ((m₁, c₁) :: t₁) + (c₂ + evalConstList t₂)
          rw [ih₂]
          calc
            c₂ + (evalConstList ((m₁, c₁) :: t₁) + evalConstList t₂)
                = (c₂ + evalConstList ((m₁, c₁) :: t₁)) + evalConstList t₂ := (RatQ.add_assoc _ _ _).symm
            _ = (evalConstList ((m₁, c₁) :: t₁) + c₂) + evalConstList t₂ := by rw [RatQ.add_comm c₂]
            _ = evalConstList ((m₁, c₁) :: t₁) + (c₂ + evalConstList t₂) := RatQ.add_assoc _ _ _
        · dsimp only
          split
          · rename_i hs0
            rw [ih₁ t₂]
            change evalConstList t₁ + evalConstList t₂ = (c₁ + evalConstList t₁) + (c₂ + evalConstList t₂)
            calc
              evalConstList t₁ + evalConstList t₂
                  = 0 + (evalConstList t₁ + evalConstList t₂) := (RatQ.zero_add _).symm
              _ = (c₁ + c₂) + (evalConstList t₁ + evalConstList t₂) := by rw [hs0]
              _ = c₁ + ((c₂ + evalConstList t₁) + evalConstList t₂) := by simp only [RatQ.add_assoc]
              _ = c₁ + ((evalConstList t₁ + c₂) + evalConstList t₂) := by rw [RatQ.add_comm c₂]
              _ = (c₁ + evalConstList t₁) + (c₂ + evalConstList t₂) := by simp only [RatQ.add_assoc]
          · change (c₁ + c₂) + evalConstList (mergeAdd t₁ t₂) =
                (c₁ + evalConstList t₁) + (c₂ + evalConstList t₂)
            rw [ih₁ t₂]
            calc
              (c₁ + c₂) + (evalConstList t₁ + evalConstList t₂)
                  = c₁ + ((c₂ + evalConstList t₁) + evalConstList t₂) := by simp only [RatQ.add_assoc]
              _ = c₁ + ((evalConstList t₁ + c₂) + evalConstList t₂) := by rw [RatQ.add_comm c₂]
              _ = (c₁ + evalConstList t₁) + (c₂ + evalConstList t₂) := by simp only [RatQ.add_assoc]

theorem evalConst_zero : evalConst zero = 0 := rfl
theorem evalConst_one : evalConst one = 1 := RatQ.add_zero 1
theorem evalConst_E2 : evalConst E2 = 1 := RatQ.add_zero 1
theorem evalConst_add (p q : QMod) : evalConst (add p q) = evalConst p + evalConst q :=
  evalConstList_mergeAdd p.terms q.terms

theorem evalConst_smulQ (q : RatQ) (p : QMod) : evalConst (smulQ q p) = q * evalConst p := by
  unfold evalConst smulQ scaleList
  dsimp only
  split
  · rename_i hq; subst hq; exact (RatQ.zero_mul _).symm
  · induction p.terms with
    | nil => exact (RatQ.mul_zero q).symm
    | cons t rest ih =>
      rcases t with ⟨_, c⟩
      unfold List.map evalConstList
      rw [ih, RatQ.left_distrib]

theorem evalConst_mul (p q : QMod) : evalConst (mul p q) = evalConst p * evalConst q := by
  unfold evalConst mul
  dsimp only
  induction p.terms with
  | nil => exact (RatQ.zero_mul _).symm
  | cons t rest ih =>
    rcases t with ⟨m₁, c₁⟩
    change evalConstList (mergeAdd (mulTerm m₁ c₁ q.terms) (mulList rest q.terms)) =
        (c₁ + evalConstList rest) * evalConstList q.terms
    rw [evalConstList_mergeAdd, ih, RatQ.right_distrib]
    apply congrArg (· + _)
    unfold mulTerm
    split
    · rename_i hc; subst hc; exact (RatQ.zero_mul _).symm
    · induction q.terms with
      | nil => exact (RatQ.mul_zero c₁).symm
      | cons t₂ r₂ ih₂ =>
        rcases t₂ with ⟨_, c₂⟩
        unfold List.map evalConstList
        rw [ih₂, RatQ.left_distrib]

/-! ### 3. Modular Weight Grading, Weight Projection, and Ramanujan Derivation `θ` -/

/-- `p` is homogeneous of modular weight `w`. -/
def isHomog (w : Nat) (p : QMod) : Prop :=
  ∀ m : Mon, coeff p m ≠ 0 → monWeight m = w

/-- Every monomial appearing in `p` has weight `≤ w`. -/
def isWeightLe (w : Nat) (p : QMod) : Prop :=
  ∀ m : Mon, coeff p m ≠ 0 → monWeight m ≤ w

theorem isWeightLe_of_isHomog {w w' : Nat} {p : QMod} (hp : isHomog w p) (hle : w ≤ w') :
    isWeightLe w' p := fun m hm => by rw [hp m hm]; exact hle

theorem isHomog_zero (w : Nat) : isHomog w zero := fun _ h => False.elim (h rfl)

theorem isHomog_one : isHomog 0 one := fun m hm => by
  rw [coeff_one] at hm
  split at hm
  · rename_i heq; subst heq; rfl
  · exact False.elim (hm rfl)

theorem isHomog_mono (m₀ : Mon) (q : RatQ) : isHomog (monWeight m₀) (mono m₀ q) := fun m hm => by
  rw [coeff_mono] at hm
  split at hm
  · rename_i heq; subst heq; rfl
  · exact False.elim (hm rfl)

theorem isHomog_E2 : isHomog 2 E2 := fun m hm => by
  change coeffList [((1, 0, 0), 1)] m ≠ 0 at hm
  unfold coeffList at hm
  split at hm
  · rename_i heq; subst heq; rfl
  · exact False.elim (hm rfl)

theorem isHomog_E4 : isHomog 4 E4 := fun m hm => by
  change coeffList [((0, 1, 0), 1)] m ≠ 0 at hm
  unfold coeffList at hm
  split at hm
  · rename_i heq; subst heq; rfl
  · exact False.elim (hm rfl)

theorem isHomog_E6 : isHomog 6 E6 := fun m hm => by
  change coeffList [((0, 0, 1), 1)] m ≠ 0 at hm
  unfold coeffList at hm
  split at hm
  · rename_i heq; subst heq; rfl
  · exact False.elim (hm rfl)

theorem isHomog_add {w : Nat} {p q : QMod} (hp : isHomog w p) (hq : isHomog w q) :
    isHomog w (add p q) := fun m hm => by
  rw [coeff_add] at hm
  by_cases hp0 : coeff p m = 0
  · rw [hp0, RatQ.zero_add] at hm; exact hq m hm
  · exact hp m hp0

theorem isHomog_neg {w : Nat} {p : QMod} (hp : isHomog w p) : isHomog w (neg p) := fun m hm => by
  rw [coeff_neg] at hm
  apply hp m
  intro h0; rw [h0, RatQ.neg_zero] at hm; exact hm rfl

theorem isHomog_smulQ {w : Nat} (c : RatQ) {p : QMod} (hp : isHomog w p) :
    isHomog w (smulQ c p) := fun m hm => by
  rw [coeff_smulQ] at hm
  apply hp m
  intro h0; rw [h0, RatQ.mul_zero] at hm; exact hm rfl

theorem isHomog_finSum {w : Nat} (n : Nat) (f : Nat → QMod) (hf : ∀ i, i < n → isHomog w (f i)) :
    isHomog w (CommQAlg.finSum n f) := by
  induction n with
  | zero => exact isHomog_zero w
  | succ k ih =>
    rw [CommQAlg.finSum_succ]
    exact isHomog_add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf k (Nat.lt_succ_self k))

theorem isWeightLe_add {w : Nat} {p q : QMod} (hp : isWeightLe w p) (hq : isWeightLe w q) :
    isWeightLe w (add p q) := fun m hm => by
  rw [coeff_add] at hm
  by_cases hp0 : coeff p m = 0
  · rw [hp0, RatQ.zero_add] at hm; exact hq m hm
  · exact hp m hp0

theorem isWeightLe_smulQ {w : Nat} (c : RatQ) {p : QMod} (hp : isWeightLe w p) :
    isWeightLe w (smulQ c p) := fun m hm => by
  rw [coeff_smulQ] at hm
  apply hp m
  intro h0; rw [h0, RatQ.mul_zero] at hm; exact hm rfl

theorem isWeightLe_finSum {w : Nat} (n : Nat) (f : Nat → QMod) (hf : ∀ i, i < n → isWeightLe w (f i)) :
    isWeightLe w (CommQAlg.finSum n f) := by
  induction n with
  | zero => intro _ h; exact False.elim (h rfl)
  | succ k ih =>
    rw [CommQAlg.finSum_succ]
    exact isWeightLe_add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf k (Nat.lt_succ_self k))

/-- Helper: if a finite sum over `RatQ` is nonzero, some term is nonzero. -/
private theorem exists_ne_zero_of_finSum_ne_zero {n : Nat} {f : Nat → RatQ}
    (h : CommQAlg.finSum n f ≠ 0) : ∃ i, i < n ∧ f i ≠ 0 := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ k ih =>
    rw [CommQAlg.finSum_succ] at h
    by_cases hk : f k = 0
    · rw [hk] at h
      change CommQAlg.finSum k f + 0 ≠ 0 at h
      rw [RatQ.add_zero] at h
      rcases ih h with ⟨i, hi, hfi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
    · exact ⟨k, Nat.lt_succ_self k, hk⟩

theorem isHomog_mul {w₁ w₂ : Nat} {p q : QMod} (hp : isHomog w₁ p) (hq : isHomog w₂ q) :
    isHomog (w₁ + w₂) (mul p q) := fun ⟨a, b, ce⟩ hm => by
  rw [coeff_mul] at hm
  unfold tripleConv at hm
  dsimp only at hm
  rcases exists_ne_zero_of_finSum_ne_zero hm with ⟨a₁, ha₁, h1⟩
  rcases exists_ne_zero_of_finSum_ne_zero h1 with ⟨b₁, hb₁, h2⟩
  rcases exists_ne_zero_of_finSum_ne_zero h2 with ⟨c₁, hc₁, h3⟩
  have hpne : coeff p (a₁, b₁, c₁) ≠ 0 := by
    intro h0; rw [h0, RatQ.zero_mul] at h3; exact h3 rfl
  have hqne : coeff q (a - a₁, b - b₁, ce - c₁) ≠ 0 := by
    intro h0; rw [h0, RatQ.mul_zero] at h3; exact h3 rfl
  have hm_eq : (a, b, ce) = monAdd (a₁, b₁, c₁) (a - a₁, b - b₁, ce - c₁) := by
    unfold monAdd; dsimp only
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ ha₁),
        Nat.add_sub_of_le (Nat.le_of_lt_succ hb₁),
        Nat.add_sub_of_le (Nat.le_of_lt_succ hc₁)]
  rw [hm_eq, monWeight_add, hp _ hpne, hq _ hqne]

/-- Exact projection onto the weight-`w` homogeneous subspace `M̃_w`. -/
def filterWeight (w : Nat) : List (Mon × RatQ) → List (Mon × RatQ)
  | [] => []
  | (m, c) :: rest =>
      if monWeight m = w then (m, c) :: filterWeight w rest else filterWeight w rest

private theorem allGt_filterWeight {m₀ : Mon} (w : Nat) {l : List (Mon × RatQ)}
    (h : allGt m₀ l = true) : allGt m₀ (filterWeight w l) = true := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    unfold allGt at h
    have hg := (Bool.and_eq_true _ _).mp h
    unfold filterWeight
    split
    · unfold allGt; exact (Bool.and_eq_true _ _).mpr ⟨hg.1, ih hg.2⟩
    · exact ih hg.2

private theorem isCanon_filterWeight (w : Nat) {l : List (Mon × RatQ)} (h : isCanon l = true) :
    isCanon (filterWeight w l) = true := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    have hc := isCanon_head_ne_zero h
    have hgt := isCanon_allGt h
    have ht := isCanon_tail h
    unfold filterWeight
    split
    · exact isCanon_cons_of_allGt hc (ih ht) (allGt_filterWeight w hgt)
    · exact ih ht

private theorem coeffList_filterWeight (w : Nat) (l : List (Mon × RatQ)) (m : Mon) :
    coeffList (filterWeight w l) m = if monWeight m = w then coeffList l m else 0 := by
  induction l with
  | nil => split <;> rfl
  | cons p rest ih =>
    rcases p with ⟨m', c'⟩
    unfold filterWeight
    by_cases hw : monWeight m = w
    · by_cases hw' : monWeight m' = w
      · have hfilt : (if monWeight m' = w then (m', c') :: filterWeight w rest else filterWeight w rest) =
            (m', c') :: filterWeight w rest := by
          split
          · rfl
          · rename_i h; exact False.elim (h hw')
        have hrhs : (if monWeight m = w then coeffList ((m', c') :: rest) m else 0) =
            coeffList ((m', c') :: rest) m := by
          split
          · rfl
          · rename_i h; exact False.elim (h hw)
        have hih : coeffList (filterWeight w rest) m = coeffList rest m := by
          rw [ih]
          split
          · rfl
          · rename_i h; exact False.elim (h hw)
        rw [hfilt, hrhs]; unfold coeffList; rw [hih]
      · have hfilt : (if monWeight m' = w then (m', c') :: filterWeight w rest else filterWeight w rest) =
            filterWeight w rest := by
          split
          · rename_i h; exact False.elim (hw' h)
          · rfl
        have hrhs : (if monWeight m = w then coeffList ((m', c') :: rest) m else 0) =
            coeffList ((m', c') :: rest) m := by
          split
          · rfl
          · rename_i h; exact False.elim (h hw)
        have hih : coeffList (filterWeight w rest) m = coeffList rest m := by
          rw [ih]
          split
          · rfl
          · rename_i h; exact False.elim (h hw)
        rw [hfilt, hrhs, hih]
        change coeffList rest m = if m' = m then c' + coeffList rest m else coeffList rest m
        split
        · rename_i heq; rw [heq] at hw'; exact False.elim (hw' hw)
        · rfl
    · have hrhs : (if monWeight m = w then coeffList ((m', c') :: rest) m else 0) = 0 := by
        split
        · rename_i h; exact False.elim (hw h)
        · rfl
      have hih : coeffList (filterWeight w rest) m = 0 := by
        rw [ih]
        split
        · rename_i h; exact False.elim (hw h)
        · rfl
      rw [hrhs]
      split
      · rename_i hw'
        unfold coeffList
        split
        · rename_i heq; rw [heq] at hw'; exact False.elim (hw hw')
        · exact hih
      · exact hih

/-- Homogeneous weight-`w` projection `QMod → QMod`. -/
def weightProj (w : Nat) (p : QMod) : QMod :=
  ⟨filterWeight w p.terms, isCanon_filterWeight w p.canon⟩

theorem coeff_weightProj (w : Nat) (p : QMod) (m : Mon) :
    coeff (weightProj w p) m = if monWeight m = w then coeff p m else 0 :=
  coeffList_filterWeight w p.terms m

theorem weightProj_isHomog (w : Nat) (p : QMod) : isHomog w (weightProj w p) := fun m hm => by
  rw [coeff_weightProj] at hm
  split at hm
  · rename_i hw; exact hw
  · exact False.elim (hm rfl)

theorem weightProj_add (w : Nat) (p q : QMod) :
    weightProj w (add p q) = add (weightProj w p) (weightProj w q) := by
  apply ext_coeff; intro m
  rw [coeff_weightProj, coeff_add, coeff_add, coeff_weightProj, coeff_weightProj]
  split
  · rfl
  · exact (RatQ.add_zero 0).symm

theorem weightProj_smulQ (w : Nat) (c : RatQ) (p : QMod) :
    weightProj w (smulQ c p) = smulQ c (weightProj w p) := by
  apply ext_coeff; intro m
  rw [coeff_weightProj, coeff_smulQ, coeff_smulQ, coeff_weightProj]
  split
  · rfl
  · exact (RatQ.mul_zero c).symm

theorem weightProj_finSum (w n : Nat) (f : Nat → QMod) :
    weightProj w (CommQAlg.finSum n f) = CommQAlg.finSum n (fun i => weightProj w (f i)) := by
  induction n with
  | zero =>
    apply ext_coeff; intro m
    change coeff (weightProj w zero) m = coeff zero m
    rw [coeff_weightProj, coeff_zero]; split <;> rfl
  | succ k ih =>
    rw [CommQAlg.finSum_succ, CommQAlg.finSum_succ]
    change weightProj w (add (CommQAlg.finSum k f) (f k)) = add (CommQAlg.finSum k (fun i => weightProj w (f i))) (weightProj w (f k))
    rw [weightProj_add, ih]

theorem weightProj_eq_self_of_isHomog {w : Nat} {p : QMod} (hp : isHomog w p) :
    weightProj w p = p := by
  apply ext_coeff; intro m
  rw [coeff_weightProj]
  split
  · rfl
  · rename_i hne
    by_cases h0 : coeff p m = 0
    · exact h0.symm
    · exact False.elim (hne (hp m h0))

theorem weightProj_eq_zero_of_isHomog_ne {w w' : Nat} {p : QMod}
    (hp : isHomog w p) (hne : w ≠ w') : weightProj w' p = zero := by
  apply ext_coeff; intro m
  rw [coeff_weightProj, coeff_zero]
  split
  · rename_i hmw'
    by_cases h0 : coeff p m = 0
    · exact h0
    · exact False.elim (hne ((hp m h0).symm.trans hmw'))
  · rfl

/-! #### Ramanujan Derivation `θ` on `QMod = ℚ[E₂, E₄, E₆]` -/

/-- `θ(E₂) = (E₂² - E₄) / 12`. -/
def dE2 : QMod := smulQ (RatQ.ofFrac 1 12) (sub (mul E2 E2) E4)

/-- `θ(E₄) = (E₂ E₄ - E₆) / 3`. -/
def dE4 : QMod := smulQ (RatQ.ofFrac 1 3) (sub (mul E2 E4) E6)

/-- `θ(E₆) = (E₂ E₆ - E₄²) / 2`. -/
def dE6 : QMod := smulQ (RatQ.ofFrac 1 2) (sub (mul E2 E6) (mul E4 E4))

theorem isHomog_dE2 : isHomog 4 dE2 :=
  isHomog_smulQ _ (isHomog_add (isHomog_mul isHomog_E2 isHomog_E2) (isHomog_neg isHomog_E4))

theorem isHomog_dE4 : isHomog 6 dE4 :=
  isHomog_smulQ _ (isHomog_add (isHomog_mul isHomog_E2 isHomog_E4) (isHomog_neg isHomog_E6))

theorem isHomog_dE6 : isHomog 8 dE6 :=
  isHomog_smulQ _ (isHomog_add (isHomog_mul isHomog_E2 isHomog_E6) (isHomog_neg (isHomog_mul isHomog_E4 isHomog_E4)))

theorem evalConst_dE2 : evalConst dE2 = 0 := by decide
theorem evalConst_dE4 : evalConst dE4 = 0 := by decide
theorem evalConst_dE6 : evalConst dE6 = 0 := by decide

/-- Action of `θ` on a single monomial `(a, b, c)`. -/
def thetaMono (m : Mon) : QMod :=
  let t1 := match m.1 with
    | 0 => zero
    | a + 1 => smulQ (RatQ.ofNat (a + 1)) (mul (mono (a, m.2.1, m.2.2) 1) dE2)
  let t2 := match m.2.1 with
    | 0 => zero
    | b + 1 => smulQ (RatQ.ofNat (b + 1)) (mul (mono (m.1, b, m.2.2) 1) dE4)
  let t3 := match m.2.2 with
    | 0 => zero
    | c + 1 => smulQ (RatQ.ofNat (c + 1)) (mul (mono (m.1, m.2.1, c) 1) dE6)
  add (add t1 t2) t3

/-- Action of `θ` on a term list. -/
def thetaList : List (Mon × RatQ) → QMod
  | [] => zero
  | (m, c) :: rest => add (smulQ c (thetaMono m)) (thetaList rest)

/-- Ramanujan's differential operator `θ = q d/dq` on `QMod = ℚ[E₂, E₄, E₆]`. -/
def theta (p : QMod) : QMod := thetaList p.terms

theorem isHomog_thetaMono (m : Mon) : isHomog (monWeight m + 2) (thetaMono m) := by
  rcases m with ⟨a, b, c⟩
  unfold thetaMono
  dsimp only
  apply isHomog_add
  · apply isHomog_add
    · cases a with
      | zero => exact isHomog_zero _
      | succ a' =>
        have hw : monWeight (a', b, c) + 4 = monWeight (a' + 1, b, c) + 2 := by
          unfold monWeight; dsimp only
          rw [Nat.mul_add 2 a' 1, Nat.mul_one]
          calc
            2 * a' + 4 * b + 6 * c + 4
                = 2 * a' + (4 * b + 6 * c + (2 + 2)) := by simp only [Nat.add_assoc]
            _ = 2 * a' + ((2 + (4 * b + 6 * c)) + 2) := by
                rw [← Nat.add_assoc (4 * b + 6 * c) 2 2, Nat.add_comm (4 * b + 6 * c) 2]
            _ = 2 * a' + 2 + 4 * b + 6 * c + 2 := by simp only [Nat.add_assoc]
        rw [← hw]
        exact isHomog_smulQ _ (isHomog_mul (isHomog_mono _ _) isHomog_dE2)
    · cases b with
      | zero => exact isHomog_zero _
      | succ b' =>
        have hw : monWeight (a, b', c) + 6 = monWeight (a, b' + 1, c) + 2 := by
          unfold monWeight; dsimp only
          rw [Nat.mul_add 4 b' 1, Nat.mul_one]
          calc
            2 * a + 4 * b' + 6 * c + 6
                = (2 * a + 4 * b') + (6 * c + (4 + 2)) := by simp only [Nat.add_assoc]
            _ = (2 * a + 4 * b') + ((4 + 6 * c) + 2) := by
                rw [← Nat.add_assoc (6 * c) 4 2, Nat.add_comm (6 * c) 4]
            _ = 2 * a + (4 * b' + 4) + 6 * c + 2 := by simp only [Nat.add_assoc]
        rw [← hw]
        exact isHomog_smulQ _ (isHomog_mul (isHomog_mono _ _) isHomog_dE4)
  · cases c with
    | zero => exact isHomog_zero _
    | succ c' =>
      have hw : monWeight (a, b, c') + 8 = monWeight (a, b, c' + 1) + 2 := by
        unfold monWeight; dsimp only
        rw [Nat.mul_add 6 c' 1, Nat.mul_one]
        calc
          2 * a + 4 * b + 6 * c' + 8
              = (2 * a + 4 * b + 6 * c') + (6 + 2) := rfl
          _ = 2 * a + 4 * b + (6 * c' + 6) + 2 := by simp only [Nat.add_assoc]
      rw [← hw]
      exact isHomog_smulQ _ (isHomog_mul (isHomog_mono _ _) isHomog_dE6)

theorem isHomog_theta {w : Nat} {p : QMod} (hp : isHomog w p) :
    isHomog (w + 2) (theta p) := by
  unfold theta
  have hall : ∀ (l : List (Mon × RatQ)), isCanon l = true →
      (∀ m, coeffList l m ≠ 0 → monWeight m = w) → isHomog (w + 2) (thetaList l) := by
    intro l
    induction l with
    | nil => intros; exact isHomog_zero _
    | cons t rest ih =>
      intro hc hwh
      rcases t with ⟨m, c⟩
      have hne := isCanon_head_ne_zero hc
      have hgt := isCanon_allGt hc
      have hm_w : monWeight m = w := by
        apply hwh m
        unfold coeffList; split
        · rw [coeffList_zero_of_allGt hgt m (Or.inl rfl), RatQ.add_zero]; exact hne
        · rename_i h; exact False.elim (h rfl)
      have hrest_w : ∀ m', coeffList rest m' ≠ 0 → monWeight m' = w := fun m' hm' => by
        apply hwh m'
        by_cases heq : m = m'
        · subst heq
          rw [coeffList_zero_of_allGt hgt m (Or.inl rfl)] at hm'
          exact False.elim (hm' rfl)
        · unfold coeffList; split
          · rename_i h; exact False.elim (heq h)
          · exact hm'
      unfold thetaList
      apply isHomog_add
      · rw [← hm_w]; exact isHomog_smulQ c (isHomog_thetaMono m)
      · exact ih (isCanon_tail hc) hrest_w
  exact hall p.terms p.canon hp

theorem evalConst_thetaMono (m : Mon) : evalConst (thetaMono m) = 0 := by
  rcases m with ⟨a, b, c⟩
  let t1 : QMod := match a with | 0 => zero | a' + 1 => smulQ (RatQ.ofNat (a' + 1)) (mul (mono (a', b, c) 1) dE2)
  let t2 : QMod := match b with | 0 => zero | b' + 1 => smulQ (RatQ.ofNat (b' + 1)) (mul (mono (a, b', c) 1) dE4)
  let t3 : QMod := match c with | 0 => zero | c' + 1 => smulQ (RatQ.ofNat (c' + 1)) (mul (mono (a, b, c') 1) dE6)
  have h1 : evalConst t1 = 0 := by
    dsimp only [t1]
    cases a with
    | zero => rfl
    | succ a' => rw [evalConst_smulQ, evalConst_mul, evalConst_dE2, RatQ.mul_zero, RatQ.mul_zero]
  have h2 : evalConst t2 = 0 := by
    dsimp only [t2]
    cases b with
    | zero => rfl
    | succ b' => rw [evalConst_smulQ, evalConst_mul, evalConst_dE4, RatQ.mul_zero, RatQ.mul_zero]
  have h3 : evalConst t3 = 0 := by
    dsimp only [t3]
    cases c with
    | zero => rfl
    | succ c' => rw [evalConst_smulQ, evalConst_mul, evalConst_dE6, RatQ.mul_zero, RatQ.mul_zero]
  change evalConst (add (add t1 t2) t3) = 0
  rw [evalConst_add, evalConst_add, h1, h2, h3, RatQ.add_zero, RatQ.add_zero]

theorem evalConst_theta (p : QMod) : evalConst (theta p) = 0 := by
  unfold theta
  induction p.terms with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    unfold thetaList
    rw [evalConst_add, evalConst_smulQ, evalConst_thetaMono, RatQ.mul_zero, RatQ.zero_add, ih]

theorem thetaList_mergeAdd (l₁ l₂ : List (Mon × RatQ)) :
    thetaList (mergeAdd l₁ l₂) = add (thetaList l₁) (thetaList l₂) := by
  induction l₁ generalizing l₂ with
  | nil => exact (zero_add _).symm
  | cons p₁ t₁ ih₁ =>
    rcases p₁ with ⟨m₁, c₁⟩
    induction l₂ with
    | nil => exact (add_zero _).symm
    | cons p₂ t₂ ih₂ =>
      rcases p₂ with ⟨m₂, c₂⟩
      rw [mergeAdd_cons_cons]
      split
      · change add (smulQ c₁ (thetaMono m₁)) (thetaList (mergeAdd t₁ ((m₂, c₂) :: t₂))) =
            add (add (smulQ c₁ (thetaMono m₁)) (thetaList t₁)) (thetaList ((m₂, c₂) :: t₂))
        rw [ih₁ ((m₂, c₂) :: t₂), add_assoc]
      · rename_i hnot12
        split
        · change add (smulQ c₂ (thetaMono m₂)) (thetaList (mergeAdd ((m₁, c₁) :: t₁) t₂)) =
              add (thetaList ((m₁, c₁) :: t₁)) (add (smulQ c₂ (thetaMono m₂)) (thetaList t₂))
          rw [ih₂]
          calc
            add (smulQ c₂ (thetaMono m₂)) (add (thetaList ((m₁, c₁) :: t₁)) (thetaList t₂))
                = add (add (smulQ c₂ (thetaMono m₂)) (thetaList ((m₁, c₁) :: t₁))) (thetaList t₂) :=
                  (add_assoc _ _ _).symm
            _ = add (add (thetaList ((m₁, c₁) :: t₁)) (smulQ c₂ (thetaMono m₂))) (thetaList t₂) := by
                  rw [add_comm (smulQ c₂ (thetaMono m₂))]
            _ = add (thetaList ((m₁, c₁) :: t₁)) (add (smulQ c₂ (thetaMono m₂)) (thetaList t₂)) :=
                  add_assoc _ _ _
        · rename_i hnot21
          have hmeq : m₁ = m₂ := by
            rcases monLt_trichotomy m₁ m₂ with hlt | heq | hgt
            · exact False.elim (hnot12 hlt)
            · exact heq
            · exact False.elim (hnot21 hgt)
          subst hmeq
          dsimp only
          split
          · rename_i hs0
            rw [ih₁ t₂]
            change add (thetaList t₁) (thetaList t₂) =
                add (add (smulQ c₁ (thetaMono m₁)) (thetaList t₁))
                    (add (smulQ c₂ (thetaMono m₁)) (thetaList t₂))
            have hc0 : add (smulQ c₁ (thetaMono m₁)) (smulQ c₂ (thetaMono m₁)) = zero := by
              rw [← add_smulQ, hs0, zero_smulQ]
            calc
              add (thetaList t₁) (thetaList t₂)
                  = add zero (add (thetaList t₁) (thetaList t₂)) := (zero_add _).symm
              _ = add (add (smulQ c₁ (thetaMono m₁)) (smulQ c₂ (thetaMono m₁)))
                      (add (thetaList t₁) (thetaList t₂)) := by rw [hc0]
              _ = add (smulQ c₁ (thetaMono m₁))
                      (add (add (smulQ c₂ (thetaMono m₁)) (thetaList t₁)) (thetaList t₂)) := by
                    simp only [add_assoc]
              _ = add (smulQ c₁ (thetaMono m₁))
                      (add (add (thetaList t₁) (smulQ c₂ (thetaMono m₁))) (thetaList t₂)) := by
                    rw [add_comm (smulQ c₂ (thetaMono m₁))]
              _ = add (add (smulQ c₁ (thetaMono m₁)) (thetaList t₁))
                      (add (smulQ c₂ (thetaMono m₁)) (thetaList t₂)) := by
                    simp only [add_assoc]
          · change add (smulQ (c₁ + c₂) (thetaMono m₁)) (thetaList (mergeAdd t₁ t₂)) =
                add (add (smulQ c₁ (thetaMono m₁)) (thetaList t₁))
                    (add (smulQ c₂ (thetaMono m₁)) (thetaList t₂))
            rw [ih₁ t₂, add_smulQ]
            calc
              add (add (smulQ c₁ (thetaMono m₁)) (smulQ c₂ (thetaMono m₁)))
                  (add (thetaList t₁) (thetaList t₂))
                  = add (smulQ c₁ (thetaMono m₁))
                        (add (add (smulQ c₂ (thetaMono m₁)) (thetaList t₁)) (thetaList t₂)) := by
                    simp only [add_assoc]
              _ = add (smulQ c₁ (thetaMono m₁))
                      (add (add (thetaList t₁) (smulQ c₂ (thetaMono m₁))) (thetaList t₂)) := by
                    rw [add_comm (smulQ c₂ (thetaMono m₁))]
              _ = add (add (smulQ c₁ (thetaMono m₁)) (thetaList t₁))
                      (add (smulQ c₂ (thetaMono m₁)) (thetaList t₂)) := by
                    simp only [add_assoc]

theorem theta_add (p q : QMod) : theta (add p q) = add (theta p) (theta q) :=
  thetaList_mergeAdd p.terms q.terms

private theorem thetaList_scaleList (q : RatQ) (l : List (Mon × RatQ)) :
    thetaList (scaleList q l) = smulQ q (thetaList l) := by
  unfold scaleList
  split
  · rename_i hq; subst hq; exact (zero_smulQ _).symm
  · induction l with
    | nil => exact (smulQ_zero q).symm
    | cons t rest ih =>
      rcases t with ⟨m, c⟩
      unfold List.map thetaList
      rw [ih, smulQ_add, mul_smulQ]

theorem theta_smulQ (q : RatQ) (p : QMod) : theta (smulQ q p) = smulQ q (theta p) :=
  thetaList_scaleList q p.terms

theorem mono_mul_mono (m₁ m₂ : Mon) :
    mul (mono m₁ 1) (mono m₂ 1) = mono (monAdd m₁ m₂) 1 := by
  apply ext_coeff; intro m
  have h1ne : (1 : RatQ) ≠ 0 := by decide
  have hc1 : isCanon [(m₁, (1 : RatQ))] = true := decide_eq_true h1ne
  have hc2 : isCanon [(m₂, (1 : RatQ))] = true := decide_eq_true h1ne
  have h1 : mono m₁ 1 = ⟨[(m₁, 1)], hc1⟩ := by
    unfold mono; split
    · rename_i h; exact False.elim (h1ne h)
    · rfl
  have h2 : mono m₂ 1 = ⟨[(m₂, 1)], hc2⟩ := by
    unfold mono; split
    · rename_i h; exact False.elim (h1ne h)
    · rfl
  rw [h1, h2]
  change coeffList (mergeAdd (mulTerm m₁ 1 [(m₂, 1)]) []) m = coeff (mono (monAdd m₁ m₂) 1) m
  have hm : mergeAdd (mulTerm m₁ 1 [(m₂, 1)]) [] = [(monAdd m₁ m₂, 1 * 1)] := by
    unfold mulTerm
    split
    · rename_i h; exact False.elim (h1ne h)
    · rfl
  rw [hm, RatQ.one_mul, coeff_mono]
  change (if monAdd m₁ m₂ = m then 1 + 0 else 0) = if monAdd m₁ m₂ = m then 1 else 0
  split
  · exact RatQ.add_zero 1
  · rfl

theorem thetaMono_add (m₁ m₂ : Mon) :
    thetaMono (monAdd m₁ m₂) =
      add (mul (thetaMono m₁) (mono m₂ 1)) (mul (mono m₁ 1) (thetaMono m₂)) := by
  -- Check each coordinate `(a, b, c)` separately using `mono_mul_mono`:
  rcases m₁ with ⟨a₁, b₁, c₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂⟩
  -- Helper: `(a1 + a2) * x^(a1+a2-1) = a1 * x^(a1-1) * x^a2 + a2 * x^a1 * x^(a2-1)`
  have hcoord : ∀ (n₁ n₂ : Nat) (f : Nat → QMod) (D : QMod),
      (∀ k, mul (f k) (mono (0, 0, 0) 1) = f k) → True := fun _ _ _ _ _ => trivial
  clear hcoord
  -- Component 1 (`E₂`):
  let A1 : QMod := match a₁ with | 0 => zero | a + 1 => smulQ (RatQ.ofNat (a + 1)) (mul (mono (a, b₁, c₁) 1) dE2)
  let B1 : QMod := match b₁ with | 0 => zero | b + 1 => smulQ (RatQ.ofNat (b + 1)) (mul (mono (a₁, b, c₁) 1) dE4)
  let C1 : QMod := match c₁ with | 0 => zero | c + 1 => smulQ (RatQ.ofNat (c + 1)) (mul (mono (a₁, b₁, c) 1) dE6)
  let A2 : QMod := match a₂ with | 0 => zero | a + 1 => smulQ (RatQ.ofNat (a + 1)) (mul (mono (a, b₂, c₂) 1) dE2)
  let B2 : QMod := match b₂ with | 0 => zero | b + 1 => smulQ (RatQ.ofNat (b + 1)) (mul (mono (a₂, b, c₂) 1) dE4)
  let C2 : QMod := match c₂ with | 0 => zero | c + 1 => smulQ (RatQ.ofNat (c + 1)) (mul (mono (a₂, b₂, c) 1) dE6)
  let A12 : QMod := match a₁ + a₂ with | 0 => zero | a + 1 => smulQ (RatQ.ofNat (a + 1)) (mul (mono (a, b₁ + b₂, c₁ + c₂) 1) dE2)
  let B12 : QMod := match b₁ + b₂ with | 0 => zero | b + 1 => smulQ (RatQ.ofNat (b + 1)) (mul (mono (a₁ + a₂, b, c₁ + c₂) 1) dE4)
  let C12 : QMod := match c₁ + c₂ with | 0 => zero | c + 1 => smulQ (RatQ.ofNat (c + 1)) (mul (mono (a₁ + a₂, b₁ + b₂, c) 1) dE6)
  have hA : A12 = add (mul A1 (mono (a₂, b₂, c₂) 1)) (mul (mono (a₁, b₁, c₁) 1) A2) := by
    cases a₁ with
    | zero =>
      cases a₂ with
      | zero =>
        change zero = add (mul zero _) (mul _ zero)
        rw [zero_mul, mul_zero, add_zero]
      | succ a₂' =>
        change smulQ (RatQ.ofNat (0 + (a₂' + 1))) (mul (mono (0 + a₂', b₁ + b₂, c₁ + c₂) 1) dE2) =
            add (mul zero (mono (a₂' + 1, b₂, c₂) 1))
                (mul (mono (0, b₁, c₁) 1) (smulQ (RatQ.ofNat (a₂' + 1)) (mul (mono (a₂', b₂, c₂) 1) dE2)))
        rw [zero_mul, zero_add, smulQ_mul_right, ← mul_assoc, mono_mul_mono]
        unfold monAdd; dsimp only; rw [Nat.zero_add, Nat.zero_add]
    | succ a₁' =>
      cases a₂ with
      | zero =>
        change smulQ (RatQ.ofNat (a₁' + 1)) (mul (mono (a₁', b₁ + b₂, c₁ + c₂) 1) dE2) =
            add (mul (smulQ (RatQ.ofNat (a₁' + 1)) (mul (mono (a₁', b₁, c₁) 1) dE2)) (mono (0, b₂, c₂) 1))
                (mul (mono (a₁' + 1, b₁, c₁) 1) zero)
        rw [mul_zero, add_zero, smulQ_mul_left, mul_assoc,
            mul_comm dE2 (mono (0, b₂, c₂) 1), ← mul_assoc, mono_mul_mono]
        rfl
      | succ a₂' =>
        have hsum : (a₁' + 1) + (a₂' + 1) = (a₁' + a₂' + 1) + 1 := by
          rw [← Nat.add_assoc (a₁' + 1) a₂' 1, Nat.add_assoc a₁' 1 a₂', Nat.add_comm 1 a₂', ← Nat.add_assoc]
        have hmono1 : monAdd (a₁', b₁, c₁) (a₂' + 1, b₂, c₂) = (a₁' + a₂' + 1, b₁ + b₂, c₁ + c₂) := by
          unfold monAdd; dsimp only; rw [Nat.add_assoc]
        have hmono2 : monAdd (a₁' + 1, b₁, c₁) (a₂', b₂, c₂) = (a₁' + a₂' + 1, b₁ + b₂, c₁ + c₂) := by
          unfold monAdd; dsimp only
          rw [Nat.add_assoc a₁' 1 a₂', Nat.add_comm 1 a₂', ← Nat.add_assoc]
        change (match (a₁' + 1) + (a₂' + 1) with
            | 0 => zero | a + 1 => smulQ (RatQ.ofNat (a + 1)) (mul (mono (a, b₁ + b₂, c₁ + c₂) 1) dE2)) =
            add (mul (smulQ (RatQ.ofNat (a₁' + 1)) (mul (mono (a₁', b₁, c₁) 1) dE2)) (mono (a₂' + 1, b₂, c₂) 1))
                (mul (mono (a₁' + 1, b₁, c₁) 1) (smulQ (RatQ.ofNat (a₂' + 1)) (mul (mono (a₂', b₂, c₂) 1) dE2)))
        rw [hsum]; dsimp only
        rw [smulQ_mul_left, mul_assoc, mul_comm dE2 (mono (a₂' + 1, b₂, c₂) 1),
            ← mul_assoc, mono_mul_mono, hmono1,
            smulQ_mul_right, ← mul_assoc, mono_mul_mono, hmono2,
            ← add_smulQ, ← RatQ.ofNat_add, hsum]
  have hB : B12 = add (mul B1 (mono (a₂, b₂, c₂) 1)) (mul (mono (a₁, b₁, c₁) 1) B2) := by
    cases b₁ with
    | zero =>
      cases b₂ with
      | zero =>
        change zero = add (mul zero _) (mul _ zero)
        rw [zero_mul, mul_zero, add_zero]
      | succ b₂' =>
        change smulQ (RatQ.ofNat (0 + (b₂' + 1))) (mul (mono (a₁ + a₂, 0 + b₂', c₁ + c₂) 1) dE4) =
            add (mul zero (mono (a₂, b₂' + 1, c₂) 1))
                (mul (mono (a₁, 0, c₁) 1) (smulQ (RatQ.ofNat (b₂' + 1)) (mul (mono (a₂, b₂', c₂) 1) dE4)))
        rw [zero_mul, zero_add, smulQ_mul_right, ← mul_assoc, mono_mul_mono]
        unfold monAdd; dsimp only; rw [Nat.zero_add, Nat.zero_add]
    | succ b₁' =>
      cases b₂ with
      | zero =>
        change smulQ (RatQ.ofNat (b₁' + 1)) (mul (mono (a₁ + a₂, b₁', c₁ + c₂) 1) dE4) =
            add (mul (smulQ (RatQ.ofNat (b₁' + 1)) (mul (mono (a₁, b₁', c₁) 1) dE4)) (mono (a₂, 0, c₂) 1))
                (mul (mono (a₁, b₁' + 1, c₁) 1) zero)
        rw [mul_zero, add_zero, smulQ_mul_left, mul_assoc,
            mul_comm dE4 (mono (a₂, 0, c₂) 1), ← mul_assoc, mono_mul_mono]
        rfl
      | succ b₂' =>
        have hsum : (b₁' + 1) + (b₂' + 1) = (b₁' + b₂' + 1) + 1 := by
          rw [← Nat.add_assoc (b₁' + 1) b₂' 1, Nat.add_assoc b₁' 1 b₂', Nat.add_comm 1 b₂', ← Nat.add_assoc]
        have hmono1 : monAdd (a₁, b₁', c₁) (a₂, b₂' + 1, c₂) = (a₁ + a₂, b₁' + b₂' + 1, c₁ + c₂) := by
          unfold monAdd; dsimp only; rw [Nat.add_assoc]
        have hmono2 : monAdd (a₁, b₁' + 1, c₁) (a₂, b₂', c₂) = (a₁ + a₂, b₁' + b₂' + 1, c₁ + c₂) := by
          unfold monAdd; dsimp only
          rw [Nat.add_assoc b₁' 1 b₂', Nat.add_comm 1 b₂', ← Nat.add_assoc]
        change (match (b₁' + 1) + (b₂' + 1) with
            | 0 => zero | b + 1 => smulQ (RatQ.ofNat (b + 1)) (mul (mono (a₁ + a₂, b, c₁ + c₂) 1) dE4)) =
            add (mul (smulQ (RatQ.ofNat (b₁' + 1)) (mul (mono (a₁, b₁', c₁) 1) dE4)) (mono (a₂, b₂' + 1, c₂) 1))
                (mul (mono (a₁, b₁' + 1, c₁) 1) (smulQ (RatQ.ofNat (b₂' + 1)) (mul (mono (a₂, b₂', c₂) 1) dE4)))
        rw [hsum]; dsimp only
        rw [smulQ_mul_left, mul_assoc, mul_comm dE4 (mono (a₂, b₂' + 1, c₂) 1),
            ← mul_assoc, mono_mul_mono, hmono1,
            smulQ_mul_right, ← mul_assoc, mono_mul_mono, hmono2,
            ← add_smulQ, ← RatQ.ofNat_add, hsum]
  have hC : C12 = add (mul C1 (mono (a₂, b₂, c₂) 1)) (mul (mono (a₁, b₁, c₁) 1) C2) := by
    cases c₁ with
    | zero =>
      cases c₂ with
      | zero =>
        change zero = add (mul zero _) (mul _ zero)
        rw [zero_mul, mul_zero, add_zero]
      | succ c₂' =>
        change smulQ (RatQ.ofNat (0 + (c₂' + 1))) (mul (mono (a₁ + a₂, b₁ + b₂, 0 + c₂') 1) dE6) =
            add (mul zero (mono (a₂, b₂, c₂' + 1) 1))
                (mul (mono (a₁, b₁, 0) 1) (smulQ (RatQ.ofNat (c₂' + 1)) (mul (mono (a₂, b₂, c₂') 1) dE6)))
        rw [zero_mul, zero_add, smulQ_mul_right, ← mul_assoc, mono_mul_mono]
        unfold monAdd; dsimp only; rw [Nat.zero_add, Nat.zero_add]
    | succ c₁' =>
      cases c₂ with
      | zero =>
        change smulQ (RatQ.ofNat (c₁' + 1)) (mul (mono (a₁ + a₂, b₁ + b₂, c₁') 1) dE6) =
            add (mul (smulQ (RatQ.ofNat (c₁' + 1)) (mul (mono (a₁, b₁, c₁') 1) dE6)) (mono (a₂, b₂, 0) 1))
                (mul (mono (a₁, b₁, c₁' + 1) 1) zero)
        rw [mul_zero, add_zero, smulQ_mul_left, mul_assoc,
            mul_comm dE6 (mono (a₂, b₂, 0) 1), ← mul_assoc, mono_mul_mono]
        rfl
      | succ c₂' =>
        have hsum : (c₁' + 1) + (c₂' + 1) = (c₁' + c₂' + 1) + 1 := by
          rw [← Nat.add_assoc (c₁' + 1) c₂' 1, Nat.add_assoc c₁' 1 c₂', Nat.add_comm 1 c₂', ← Nat.add_assoc]
        have hmono1 : monAdd (a₁, b₁, c₁') (a₂, b₂, c₂' + 1) = (a₁ + a₂, b₁ + b₂, c₁' + c₂' + 1) := by
          unfold monAdd; dsimp only; rw [Nat.add_assoc]
        have hmono2 : monAdd (a₁, b₁, c₁' + 1) (a₂, b₂, c₂') = (a₁ + a₂, b₁ + b₂, c₁' + c₂' + 1) := by
          unfold monAdd; dsimp only
          rw [Nat.add_assoc c₁' 1 c₂', Nat.add_comm 1 c₂', ← Nat.add_assoc]
        change (match (c₁' + 1) + (c₂' + 1) with
            | 0 => zero | c + 1 => smulQ (RatQ.ofNat (c + 1)) (mul (mono (a₁ + a₂, b₁ + b₂, c) 1) dE6)) =
            add (mul (smulQ (RatQ.ofNat (c₁' + 1)) (mul (mono (a₁, b₁, c₁') 1) dE6)) (mono (a₂, b₂, c₂' + 1) 1))
                (mul (mono (a₁, b₁, c₁' + 1) 1) (smulQ (RatQ.ofNat (c₂' + 1)) (mul (mono (a₂, b₂, c₂') 1) dE6)))
        rw [hsum]; dsimp only
        rw [smulQ_mul_left, mul_assoc, mul_comm dE6 (mono (a₂, b₂, c₂' + 1) 1),
            ← mul_assoc, mono_mul_mono, hmono1,
            smulQ_mul_right, ← mul_assoc, mono_mul_mono, hmono2,
            ← add_smulQ, ← RatQ.ofNat_add, hsum]
  change add (add A12 B12) C12 =
      add (mul (add (add A1 B1) C1) (mono (a₂, b₂, c₂) 1))
          (mul (mono (a₁, b₁, c₁) 1) (add (add A2 B2) C2))
  rw [hA, hB, hC, right_distrib, right_distrib,
      left_distrib, left_distrib]
  -- Pure abelian group rearrangement of 6 summands:
  let x1 := mul A1 (mono (a₂, b₂, c₂) 1)
  let y1 := mul (mono (a₁, b₁, c₁) 1) A2
  let x2 := mul B1 (mono (a₂, b₂, c₂) 1)
  let y2 := mul (mono (a₁, b₁, c₁) 1) B2
  let x3 := mul C1 (mono (a₂, b₂, c₂) 1)
  let y3 := mul (mono (a₁, b₁, c₁) 1) C2
  change add (add (add x1 y1) (add x2 y2)) (add x3 y3) =
      add (add (add x1 x2) x3) (add (add y1 y2) y3)
  have hswap4 : ∀ u v w z : QMod, add (add u v) (add w z) = add (add u w) (add v z) :=
    fun u v w z => by
      calc
        add (add u v) (add w z)
            = add u (add (add v w) z) := by simp only [add_assoc]
        _ = add u (add (add w v) z) := by rw [add_comm v w]
        _ = add (add u w) (add v z) := by simp only [add_assoc]
  rw [hswap4 x1 y1 x2 y2, hswap4 (add x1 x2) (add y1 y2) x3 y3]

/-- Leibniz rule for Ramanujan's derivation `θ` on `QMod`. -/
theorem theta_mul (p q : QMod) :
    theta (mul p q) = add (mul (theta p) q) (mul p (theta q)) := by
  have hlist : ∀ (l₁ l₂ : List (Mon × RatQ)) (h₁ : isCanon l₁ = true) (h₂ : isCanon l₂ = true),
      thetaList (mulList l₁ l₂) =
        add (mul (thetaList l₁) ⟨l₂, h₂⟩) (mul ⟨l₁, h₁⟩ (thetaList l₂)) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ h₂
      change zero = add (mul zero ⟨l₂, h₂⟩) (mul zero (thetaList l₂))
      rw [zero_mul, zero_mul, add_zero]
    | cons t₁ r₁ ih =>
      intro l₂ h₁ h₂
      rcases t₁ with ⟨m₁, c₁⟩
      have hc1 := isCanon_head_ne_zero h₁
      have hr1 := isCanon_tail h₁
      have hdecomp1 : (⟨(m₁, c₁) :: r₁, h₁⟩ : QMod) =
          add (smulQ c₁ (mono m₁ 1)) ⟨r₁, hr1⟩ := by
        apply ext_coeff; intro m
        rw [coeff_add, coeff_smulQ, coeff_mono]
        change (if m₁ = m then c₁ + coeffList r₁ m else coeffList r₁ m) =
            c₁ * (if m₁ = m then 1 else 0) + coeffList r₁ m
        split
        · rw [RatQ.mul_one]
        · rw [RatQ.mul_zero, RatQ.zero_add]
      -- First handle `mulTerm m₁ c₁ l₂`:
      have hterm : thetaList (mulTerm m₁ c₁ l₂) =
          add (mul (smulQ c₁ (thetaMono m₁)) ⟨l₂, h₂⟩)
              (mul (smulQ c₁ (mono m₁ 1)) (thetaList l₂)) := by
        unfold mulTerm
        split
        · rename_i h0; exact False.elim (hc1 h0)
        · clear hdecomp1 ih r₁ h₁ hr1
          induction l₂ with
          | nil =>
            change zero = add (mul _ zero) (mul _ zero)
            rw [mul_zero, mul_zero, add_zero]
          | cons t₂ r₂ ih₂ =>
            rcases t₂ with ⟨m₂, c₂⟩
            have hr2 := isCanon_tail h₂
            have hdecomp2 : (⟨(m₂, c₂) :: r₂, h₂⟩ : QMod) =
                add (smulQ c₂ (mono m₂ 1)) ⟨r₂, hr2⟩ := by
              apply ext_coeff; intro m
              rw [coeff_add, coeff_smulQ, coeff_mono]
              change (if m₂ = m then c₂ + coeffList r₂ m else coeffList r₂ m) =
                  c₂ * (if m₂ = m then 1 else 0) + coeffList r₂ m
              split
              · rw [RatQ.mul_one]
              · rw [RatQ.mul_zero, RatQ.zero_add]
            change add (smulQ (c₁ * c₂) (thetaMono (monAdd m₁ m₂))) (thetaList _) =
                add (mul (smulQ c₁ (thetaMono m₁)) ⟨(m₂, c₂) :: r₂, h₂⟩)
                    (mul (smulQ c₁ (mono m₁ 1)) (add (smulQ c₂ (thetaMono m₂)) (thetaList r₂)))
            rw [ih₂ hr2, hdecomp2, left_distrib, left_distrib,
                thetaMono_add, smulQ_add]
            have h1 : smulQ (c₁ * c₂) (mul (thetaMono m₁) (mono m₂ 1)) =
                mul (smulQ c₁ (thetaMono m₁)) (smulQ c₂ (mono m₂ 1)) := by
              rw [smulQ_mul_left, smulQ_mul_right, ← mul_smulQ]
            have h2' : smulQ (c₁ * c₂) (mul (mono m₁ 1) (thetaMono m₂)) =
                mul (smulQ c₁ (mono m₁ 1)) (smulQ c₂ (thetaMono m₂)) := by
              rw [smulQ_mul_left, smulQ_mul_right, ← mul_smulQ]
            rw [h1, h2']
            have hswap4 : ∀ u v w z : QMod, add (add u v) (add w z) = add (add u w) (add v z) :=
              fun u v w z => by
                calc
                  add (add u v) (add w z)
                      = add u (add (add v w) z) := by simp only [add_assoc]
                  _ = add u (add (add w v) z) := by rw [add_comm v w]
                  _ = add (add u w) (add v z) := by simp only [add_assoc]
            exact hswap4 _ _ _ _
      change thetaList (mergeAdd (mulTerm m₁ c₁ l₂) (mulList r₁ l₂)) =
          add (mul (add (smulQ c₁ (thetaMono m₁)) (thetaList r₁)) ⟨l₂, h₂⟩)
              (mul ⟨(m₁, c₁) :: r₁, h₁⟩ (thetaList l₂))
      rw [thetaList_mergeAdd, hterm, ih l₂ hr1 h₂, hdecomp1,
          right_distrib, right_distrib]
      have hswap4 : ∀ u v w z : QMod, add (add u v) (add w z) = add (add u w) (add v z) :=
        fun u v w z => by
          calc
            add (add u v) (add w z)
                = add u (add (add v w) z) := by simp only [add_assoc]
            _ = add u (add (add w v) z) := by rw [add_comm v w]
            _ = add (add u w) (add v z) := by simp only [add_assoc]
      exact hswap4 _ _ _ _
  exact hlist p.terms q.terms p.canon q.canon

end QMod

/-! ### 4. Jacobi Exponent Identity, Differential-Algebra Covariant Ladder, and `cLadder` -/

/-- Elementary Jacobi triangular-exponent identity: `(2n + 1)² = 8 · (n(n+1)/2) + 1`. -/
theorem jacobi_exponent_identity (n : Nat) :
    (2 * n + 1) * (2 * n + 1) = 8 * (n * (n + 1) / 2) + 1 := by
  have htri : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    have heven : 2 ∣ n * (n + 1) := by
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ k ih =>
        rcases ih with ⟨t, ht⟩
        refine ⟨t + k + 1, ?_⟩
        calc
          (k + 1) * (k + 1 + 1)
              = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
          _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
          _ = 2 * t + 2 * (k + 1) := by rw [ht]
          _ = 2 * (t + (k + 1)) := (Nat.mul_add 2 t (k + 1)).symm
          _ = 2 * (t + k + 1) := by rw [Nat.add_assoc]
    exact Nat.mul_div_cancel' heven
  have h8 : 8 * (n * (n + 1) / 2) = 4 * (n * (n + 1)) := by
    have h42 : 8 = 4 * 2 := rfl
    rw [h42, Nat.mul_assoc, htri]
  rw [h8]
  calc
    (2 * n + 1) * (2 * n + 1)
        = (2 * n) * (2 * n) + (2 * n) * 1 + (1 * (2 * n) + 1 * 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_assoc]
    _ = 4 * (n * n) + 4 * n + 1 := by
          rw [Nat.mul_one, Nat.one_mul, Nat.one_mul, ← Nat.add_assoc]
          have h4nn : (2 * n) * (2 * n) = 4 * (n * n) := by
            calc
              (2 * n) * (2 * n) = 2 * (n * (2 * n)) := Nat.mul_assoc 2 n (2 * n)
              _ = 2 * ((2 * n) * n) := by rw [Nat.mul_comm n (2 * n)]
              _ = (2 * 2) * (n * n) := by simp only [Nat.mul_assoc]
              _ = 4 * (n * n) := rfl
          have h4n : 2 * n + 2 * n = 4 * n := by
            rw [← Nat.add_mul]
          rw [h4nn, Nat.add_assoc (4 * (n * n)), h4n]
    _ = 4 * (n * (n + 1)) + 1 := by
          rw [Nat.mul_add n n 1, Nat.mul_one, Nat.mul_add 4 (n * n) n]

/-- **General Differential-Algebra Covariant Ladder Theorem:**
    In ANY commutative `ℚ`-algebra `R` equipped with a `ℚ`-linear derivation `θ : R → R`,
    if `8 θ(J 0) = (E₂ - 1) · J 0` (the logarithmic derivative of Jacobi's cube `J₁ = ∏(1-x^k)³`)
    and `J (m + 1) = (8 θ + 1)(J m)` (from `(2n+1)² = 8·T_n + 1`), then for ALL `m : Nat`:
    `J m = c_m · J 0` where `c_0 = 1`, `c_{m+1} = (8 θ + E₂)(c_m)`. -/
theorem covariant_ladder_from_diff_alg {R : Type} [CommQAlg R]
    (θ : R → R)
    (hθ_add : ∀ a b, θ (CommQAlg.add a b) = CommQAlg.add (θ a) (θ b))
    (hθ_smul : ∀ q a, θ (CommQAlg.smulQ q a) = CommQAlg.smulQ q (θ a))
    (hθ_mul : ∀ a b, θ (CommQAlg.mul a b) = CommQAlg.add (CommQAlg.mul (θ a) b) (CommQAlg.mul a (θ b)))
    (E2 : R) (J : Nat → R)
    (hJ0 : CommQAlg.smulQ 8 (θ (J 0)) = CommQAlg.mul (CommQAlg.sub E2 CommQAlg.one) (J 0))
    (hJstep : ∀ m, J (m + 1) = CommQAlg.add (CommQAlg.smulQ 8 (θ (J m))) (J m)) :
    let c : Nat → R := Nat.rec CommQAlg.one (fun _ prev =>
      CommQAlg.add (CommQAlg.smulQ 8 (θ prev)) (CommQAlg.mul E2 prev))
    ∀ m : Nat, J m = CommQAlg.mul (c m) (J 0) := by
  intro c m
  have _ := hθ_add
  have _ := hθ_smul
  induction m with
  | zero =>
    exact (CommQAlg.one_mul (J 0)).symm
  | succ m ih =>
    rw [hJstep m, ih, hθ_mul, CommQAlg.smulQ_add,
        ← CommQAlg.smulQ_mul_left, ← CommQAlg.smulQ_mul_right, hJ0]
    have hE2m1 : CommQAlg.add (CommQAlg.mul (c m) (CommQAlg.mul (CommQAlg.sub E2 CommQAlg.one) (J 0)))
        (CommQAlg.mul (c m) (J 0)) =
        CommQAlg.mul (CommQAlg.mul E2 (c m)) (J 0) := by
      rw [← CommQAlg.mul_assoc (c m), CommQAlg.mul_comm (c m) (CommQAlg.sub E2 CommQAlg.one)]
      change CommQAlg.add
          (CommQAlg.mul (CommQAlg.mul (CommQAlg.add E2 (CommQAlg.neg CommQAlg.one)) (c m)) (J 0))
          (CommQAlg.mul (c m) (J 0)) = CommQAlg.mul (CommQAlg.mul E2 (c m)) (J 0)
      rw [← CommQAlg.right_distrib (CommQAlg.mul (CommQAlg.add E2 (CommQAlg.neg CommQAlg.one)) (c m)) (c m) (J 0),
          CommQAlg.right_distrib E2 (CommQAlg.neg CommQAlg.one) (c m),
          CommQAlg.neg_mul, CommQAlg.one_mul, CommQAlg.add_assoc, CommQAlg.neg_add, CommQAlg.add_zero]
    rw [CommQAlg.add_assoc, hE2m1, ← CommQAlg.right_distrib]

/-- Concrete covariant ladder `c_m = (8 θ + E₂)^m (1)` in `QMod = ℚ[E₂, E₄, E₆]`. -/
def cLadder : Nat → QMod
  | 0 => QMod.one
  | m + 1 => QMod.add (QMod.smulQ 8 (QMod.theta (cLadder m))) (QMod.mul QMod.E2 (cLadder m))

theorem isHomog_cLadder (m : Nat) : QMod.isHomog (2 * m) (cLadder m) := by
  induction m with
  | zero => exact QMod.isHomog_one
  | succ m ih =>
    unfold cLadder
    have h2 : 2 * (m + 1) = 2 * m + 2 := Nat.mul_add 2 m 1
    have h2' : 2 * (m + 1) = 2 + 2 * m := by rw [h2, Nat.add_comm]
    apply QMod.isHomog_add
    · rw [h2]; exact QMod.isHomog_smulQ 8 (QMod.isHomog_theta ih)
    · rw [h2']; exact QMod.isHomog_mul QMod.isHomog_E2 ih

theorem evalConst_cLadder (m : Nat) : QMod.evalConst (cLadder m) = 1 := by
  induction m with
  | zero => exact QMod.evalConst_one
  | succ m ih =>
    unfold cLadder
    rw [QMod.evalConst_add, QMod.evalConst_smulQ, QMod.evalConst_theta, RatQ.mul_zero,
        RatQ.zero_add, QMod.evalConst_mul, QMod.evalConst_E2, ih, RatQ.one_mul]

/-! ### 5. Universal Quasimodular Flow `Φ_qm`, Master Formula, Closure, and `β_k`-Monomial Law -/

/-- Universal even quasimodular series `H_qm(Z) = ∑_{m≥0} c_m / (4^m (2m+1)!) · Z^m`. -/
def hQM : FPS QMod := fun m =>
  QMod.smulQ (RatQ.inv (RatQ.ofNat (4 ^ m * fact (2 * m + 1)))) (cLadder m)

theorem hQM_zero_at : hQM 0 = QMod.one := by
  unfold hQM
  have h1 : RatQ.inv (RatQ.ofNat (4 ^ 0 * fact (2 * 0 + 1))) = 1 := by decide
  rw [h1, QMod.one_smulQ]; rfl

/-- `Ψ_{k, j} := [Z^j] (H_qm(Z)^{-k}) ∈ QMod` — exact `r`-independent quasimodular weights! -/
def psiCoeff (k j : Nat) : QMod := FPS.pow (FPS.invUnit hQM) k j

/-- A formal power series `F ∈ QMod[[Z]]` is weight-graded if `F m ∈ M̃_{2m}` for all `m`. -/
def IsWeightGraded (F : FPS QMod) : Prop :=
  ∀ m : Nat, QMod.isHomog (2 * m) (F m)

theorem isWeightGraded_hQM : IsWeightGraded hQM := fun m =>
  QMod.isHomog_smulQ _ (isHomog_cLadder m)

theorem isWeightGraded_one : IsWeightGraded (FPS.one : FPS QMod) := fun m => by
  cases m with
  | zero => exact QMod.isHomog_one
  | succ k => exact QMod.isHomog_zero _

theorem isWeightGraded_mul {F G : FPS QMod} (hF : IsWeightGraded F) (hG : IsWeightGraded G) :
    IsWeightGraded (FPS.mul F G) := fun m => by
  apply QMod.isHomog_finSum (m + 1)
  intro i hi
  have hsum : 2 * i + 2 * (m - i) = 2 * m := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]
  rw [← hsum]
  exact QMod.isHomog_mul (hF i) (hG (m - i))

theorem isWeightGraded_pow {F : FPS QMod} (hF : IsWeightGraded F) (k : Nat) :
    IsWeightGraded (FPS.pow F k) := by
  induction k with
  | zero => exact isWeightGraded_one
  | succ k ih => exact isWeightGraded_mul hF ih

theorem isWeightGraded_invUnit {F : FPS QMod} (hF : IsWeightGraded F) :
    IsWeightGraded (FPS.invUnit F) := by
  -- Strong induction on `m`:
  have hstrong : ∀ N m, m ≤ N → QMod.isHomog (2 * m) (FPS.invUnit F m) := by
    intro N
    induction N with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      rw [FPS.invUnit_zero]
      exact QMod.isHomog_one
    | succ N ih =>
      intro m hm
      cases m with
      | zero => rw [FPS.invUnit_zero]; exact QMod.isHomog_one
      | succ k =>
        rw [FPS.invUnit_succ]
        apply QMod.isHomog_neg
        apply QMod.isHomog_finSum (k + 1)
        intro j hj
        have hjle : j ≤ N := Nat.le_trans (Nat.le_of_lt_succ hj) (Nat.le_of_succ_le_succ hm)
        have hsum : 2 * (k + 1 - j) + 2 * j = 2 * (k + 1) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt_succ hj) (Nat.le_succ k))]
        rw [← hsum]
        exact QMod.isHomog_mul (hF (k + 1 - j)) (ih j hjle)
  intro m
  exact hstrong m m (Nat.le_refl m)

/-- **Unconditional Weight Homogeneity of `Ψ_{k, j}`:**
    For ALL `k, j : Nat`, `Ψ_{k, j} ∈ M̃_{2j}(SL₂(ℤ)) ⊂ ℚ[E₂, E₄, E₆]`! -/
theorem psiCoeff_isHomog (k j : Nat) : QMod.isHomog (2 * j) (psiCoeff k j) :=
  isWeightGraded_pow (isWeightGraded_invUnit isWeightGraded_hQM) k j

/-- Universal linear parameter `β_k(r) = k·r + (k + 2)/2`. -/
def betaK (r : RatQ) (k : Nat) : RatQ :=
  r * RatQ.ofNat k + RatQ.ofFrac ((k + 2 : Nat) : Int) 2

/-- **Master Quasimodular Formula for Column `k` at Parameter `r`:**
    - `k = 0`: `1`
    - `k ≥ 1`: `(1/k) ∑_{j=0}^{⌊(k-1)/2⌋} (β_k(r)^{k - 1 - 2j} / (k - 1 - 2j)!) · Ψ_{k, j}`. -/
def masterFormula (r : RatQ) (k : Nat) : QMod :=
  match k with
  | 0 => QMod.one
  | m + 1 =>
      let M := m / 2
      CommQAlg.finSum (M + 1) (fun j =>
        let deg := m - 2 * j
        QMod.smulQ ((betaK r (m + 1) ^ deg) * RatQ.inv (RatQ.ofNat ((m + 1) * fact deg)))
          (psiCoeff (m + 1) j))

/-! #### Connecting `masterFormula` Directly to `LagrangeBurgers.lagrangeFlow r phiQM` -/

/-- Even-index embedding `H_qm(W²) ∈ QMod[[W]]`. -/
def hQMEven : FPS QMod := fun n =>
  if n % 2 = 0 then hQM (n / 2) else QMod.zero

theorem hQMEven_zero_at : hQMEven 0 = QMod.one := by
  unfold hQMEven
  split
  · exact hQM_zero_at
  · rename_i h; exact False.elim (h rfl)

/-- Helper: even embedding respects multiplication `embedEven (f * g) ≈ embedEven f * embedEven g`. -/
def embedEven (F : FPS QMod) : FPS QMod := fun n =>
  if n % 2 = 0 then F (n / 2) else QMod.zero

theorem embedEven_one : FPS.Eqv (embedEven (FPS.one : FPS QMod)) FPS.one := fun n => by
  cases n with
  | zero => rfl
  | succ k =>
    unfold embedEven
    split
    · rename_i hev
      have hpos : 0 < (k + 1) / 2 := by
        have h2le : 2 ≤ k + 1 := by
          cases k with
          | zero => cases hev
          | succ k' => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))
        exact Nat.div_pos h2le (Nat.succ_pos 1)
      cases hq : (k + 1) / 2 with
      | zero => rw [hq] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
      | succ _ => rfl
    · rfl

theorem embedEven_mul (F G : FPS QMod) :
    FPS.Eqv (embedEven (FPS.mul F G)) (FPS.mul (embedEven F) (embedEven G)) := fun n => by
  unfold embedEven
  cases hmod : n % 2 with
  | zero =>
    have hn : n = 2 * (n / 2) := by
      have h := Nat.div_add_mod n 2
      rw [hmod, Nat.add_zero] at h
      exact h.symm
    let M := n / 2
    have hne : n = 2 * M := hn
    split
    · -- Show `FPS.mul (embedEven F) (embedEven G) (2 * M) = FPS.mul F G M`:
      change CommQAlg.finSum (M + 1) (fun i => QMod.mul (F i) (G (M - i))) =
          CommQAlg.finSum (n + 1) (fun j =>
            QMod.mul (if j % 2 = 0 then F (j / 2) else QMod.zero)
                     (if (n - j) % 2 = 0 then G ((n - j) / 2) else QMod.zero))
      rw [hne]
      generalize hM_eq : M = M'
      clear hM_eq hn hne hmod M n
      induction M' with
      | zero =>
        rw [CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add,
            CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
        rfl
      | succ k _ =>
        -- Direct induction on `m` for any `h : Nat → QMod` where odd indices vanish:
        have hsum_even : ∀ (m : Nat) (h : Nat → QMod),
            (∀ j, j % 2 = 1 → h j = QMod.zero) →
            CommQAlg.finSum (2 * m + 1) h = CommQAlg.finSum (m + 1) (fun i => h (2 * i)) := by
          intro m h hodd
          induction m with
          | zero => rfl
          | succ t iht =>
            have h2t : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by
              rw [Nat.mul_add 2 t 1, Nat.mul_one]
            rw [h2t, CommQAlg.finSum_succ, CommQAlg.finSum_succ, iht, CommQAlg.finSum_succ]
            have hodd_idx : (2 * t + 1) % 2 = 1 := by
              rw [Nat.add_mod, Nat.mul_mod_right]
            have haddz : ∀ x : QMod, CommQAlg.add x QMod.zero = x := QMod.add_zero
            rw [hodd (2 * t + 1) hodd_idx, haddz]
            have heq2 : 2 * t + 1 + 1 = 2 * (t + 1) := by
              rw [Nat.mul_add 2 t 1, Nat.mul_one, Nat.add_assoc]
            rw [heq2]; rfl
        rw [hsum_even (k + 1)]
        · apply CommQAlg.finSum_congr
          intro i hi
          have hi2 : (2 * i) % 2 = 0 := Nat.mul_mod_right 2 i
          have hsub : 2 * (k + 1) - 2 * i = 2 * (k + 1 - i) := (Nat.mul_sub_left_distrib 2 (k + 1) i).symm
          have hsubmod : (2 * (k + 1) - 2 * i) % 2 = 0 := by rw [hsub]; exact Nat.mul_mod_right 2 _
          have hdiv1 : (2 * i) / 2 = i := Nat.mul_div_cancel_left i (Nat.succ_pos 1)
          have hdiv2 : (2 * (k + 1) - 2 * i) / 2 = k + 1 - i := by
            rw [hsub]; exact Nat.mul_div_cancel_left (k + 1 - i) (Nat.succ_pos 1)
          have hif1 : (if (2 * i) % 2 = 0 then F ((2 * i) / 2) else QMod.zero) = F i := by
            split
            · rw [hdiv1]
            · rename_i hnot; exact False.elim (hnot hi2)
          have hif2 : (if (2 * (k + 1) - 2 * i) % 2 = 0 then G ((2 * (k + 1) - 2 * i) / 2) else QMod.zero) =
              G (k + 1 - i) := by
            split
            · rw [hdiv2]
            · rename_i hnot; exact False.elim (hnot hsubmod)
          rw [hif1, hif2]
        · intro j hj
          split
          · rename_i h0; rw [hj] at h0; cases h0
          · exact QMod.zero_mul _
    · rename_i hne0; exact False.elim (hne0 rfl)
  | succ r =>
    have hr1 : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (Nat.succ_pos 1)
      rw [hmod] at hlt
      cases r with
      | zero => exact hmod
      | succ r' => exact False.elim (Nat.not_lt_zero r' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))
    split
    · rename_i h0; cases h0
    · -- Every term in `∑_{j=0}^{n} (embedEven F j) * (embedEven G (n - j))` vanishes since `j` or `n - j` is odd!
      change QMod.zero = CommQAlg.finSum (n + 1) (fun j =>
          QMod.mul (if j % 2 = 0 then F (j / 2) else QMod.zero)
                   (if (n - j) % 2 = 0 then G ((n - j) / 2) else QMod.zero))
      symm
      rw [CommQAlg.finSum_congr (g := fun _ => QMod.zero) (fun j hj => by
        by_cases hj0 : j % 2 = 0
        · have hsub_ne : (n - j) % 2 ≠ 0 := by
            intro hsub0
            have h1 := Nat.div_add_mod j 2
            rw [hj0, Nat.add_zero] at h1
            have h2 := Nat.div_add_mod (n - j) 2
            rw [hsub0, Nat.add_zero] at h2
            have hn : n = 2 * (j / 2 + (n - j) / 2) := by
              rw [Nat.mul_add, h1, h2, Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
            have hmod0 : n % 2 = 0 := by rw [hn]; exact Nat.mul_mod_right 2 _
            rw [hr1] at hmod0; cases hmod0
          have h1 : (if j % 2 = 0 then F (j / 2) else QMod.zero) = F (j / 2) := by
            split
            · rfl
            · rename_i h; exact False.elim (h hj0)
          have h2 : (if (n - j) % 2 = 0 then G ((n - j) / 2) else QMod.zero) = QMod.zero := by
            split
            · rename_i h; exact False.elim (hsub_ne h)
            · rfl
          rw [h1, h2, QMod.mul_zero]
        · have h1 : (if j % 2 = 0 then F (j / 2) else QMod.zero) = QMod.zero := by
            split
            · rename_i h; exact False.elim (hj0 h)
            · rfl
          rw [h1, QMod.zero_mul])]
      exact CommQAlg.finSum_zero_fn (n + 1)

theorem embedEven_pow (F : FPS QMod) (k : Nat) :
    FPS.Eqv (embedEven (FPS.pow F k)) (FPS.pow (embedEven F) k) := by
  induction k with
  | zero => exact embedEven_one
  | succ k ih =>
    exact (embedEven_mul F (FPS.pow F k)).trans (FPS.mul_congr (FPS.Eqv.refl _) ih)

theorem invUnit_embedEven (F : FPS QMod) (hF0 : F 0 = QMod.one) :
    FPS.Eqv (FPS.invUnit (embedEven F)) (embedEven (FPS.invUnit F)) := by
  have he0 : embedEven F 0 = QMod.one := hF0
  apply FPS.eqv_of_unit_mul_eqv he0
  have hmid : FPS.Eqv (embedEven (FPS.mul F (FPS.invUnit F))) (embedEven FPS.one) := fun n => by
    unfold embedEven
    split
    · exact FPS.mul_invUnit F hF0 (n / 2)
    · rfl
  have hprod : FPS.Eqv (FPS.mul (embedEven F) (embedEven (FPS.invUnit F))) FPS.one :=
    (embedEven_mul F (FPS.invUnit F)).symm.trans (hmid.trans embedEven_one)
  exact (FPS.mul_invUnit (embedEven F) he0).trans hprod.symm

/-- Exact coefficients of `exp(a · X)`: `[W^n] exp(aW) = (a^n / n!) · 1`. -/
theorem expFPS_smulQ_X_coeff {R : Type} [CommQAlg R] (a : RatQ) (n : Nat) :
    FPS.expFPS (FPS.smulQ a (FPS.X : FPS R)) n =
      CommQAlg.smulQ ((a ^ n) * RatQ.inv (RatQ.ofNat (fact n))) CommQAlg.one := by
  induction n with
  | zero =>
    rw [FPS.expFPS_zero_at]
    have h1 : (a ^ 0) * RatQ.inv (RatQ.ofNat (fact 0)) = 1 := by
      change 1 * RatQ.inv (RatQ.ofNat 1) = 1; decide
    rw [h1, CommQAlg.one_smulQ]
  | succ k ih =>
    have hderiv : FPS.Eqv (FPS.deriv (FPS.expFPS (FPS.smulQ a (FPS.X : FPS R))))
        (FPS.smulQ a (FPS.expFPS (FPS.smulQ a (FPS.X : FPS R)))) := by
      refine (FPS.deriv_expFPS _).trans ?_
      have hd : FPS.Eqv (FPS.deriv (FPS.smulQ a (FPS.X : FPS R))) (FPS.const (CommQAlg.smulQ a CommQAlg.one)) := by
        intro m
        rw [FPS.deriv_smulQ a (FPS.X : FPS R) m]
        change CommQAlg.smulQ a (FPS.deriv (FPS.X : FPS R) m) = _
        rw [FPS.deriv_X m]
        cases m with
        | zero => rfl
        | succ _ => exact CommQAlg.smulQ_zero a
      refine (FPS.mul_congr hd (FPS.Eqv.refl _)).trans ((FPS.const_mul _ _).trans ?_)
      intro m
      change CommQAlg.mul (CommQAlg.smulQ a CommQAlg.one) _ = CommQAlg.smulQ a _
      rw [CommQAlg.smulQ_mul_left, CommQAlg.one_mul]
    have hk := hderiv k
    change CommQAlg.smulQ (RatQ.ofNat (k + 1)) (FPS.expFPS (FPS.smulQ a (FPS.X : FPS R)) (k + 1)) =
        CommQAlg.smulQ a (FPS.expFPS (FPS.smulQ a (FPS.X : FPS R)) k) at hk
    rw [ih, ← CommQAlg.mul_smulQ] at hk
    have hcancel := congrArg (CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1)))) hk
    rw [← CommQAlg.mul_smulQ, RatQ.ofNat_inv_mul (k + 1) (Nat.succ_pos k), CommQAlg.one_smulQ,
        ← CommQAlg.mul_smulQ] at hcancel
    rw [hcancel]
    apply congrArg (fun q => CommQAlg.smulQ q (CommQAlg.one : R))
    -- Show `inv(k+1) * (a * (a^k * inv(k!))) = a^(k+1) * inv((k+1)!)`
    have hfact : RatQ.inv (RatQ.ofNat (fact (k + 1))) =
        RatQ.inv (RatQ.ofNat (k + 1)) * RatQ.inv (RatQ.ofNat (fact k)) := by
      have hf : RatQ.ofNat (fact (k + 1)) = RatQ.ofNat (k + 1) * RatQ.ofNat (fact k) :=
        RatQ.ofNat_mul (k + 1) (fact k)
      have hne1 : RatQ.ofNat (k + 1) ≠ 0 := RatQ.ofNat_ne_zero (Nat.succ_pos k)
      have hne2 : RatQ.ofNat (fact k) ≠ 0 := RatQ.ofNat_ne_zero (fact_pos k)
      have hne12 : RatQ.ofNat (fact (k + 1)) ≠ 0 := RatQ.ofNat_ne_zero (fact_pos (k + 1))
      have hmul1 : RatQ.ofNat (fact (k + 1)) *
          (RatQ.inv (RatQ.ofNat (k + 1)) * RatQ.inv (RatQ.ofNat (fact k))) = 1 := by
        rw [hf]
        calc
          RatQ.ofNat (k + 1) * RatQ.ofNat (fact k) *
              (RatQ.inv (RatQ.ofNat (k + 1)) * RatQ.inv (RatQ.ofNat (fact k)))
              = (RatQ.ofNat (k + 1) * RatQ.inv (RatQ.ofNat (k + 1))) *
                (RatQ.ofNat (fact k) * RatQ.inv (RatQ.ofNat (fact k))) := by
                simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]
          _ = 1 * 1 := by rw [RatQ.mul_inv_cancel _ hne1, RatQ.mul_inv_cancel _ hne2]
          _ = 1 := RatQ.one_mul 1
      calc
        RatQ.inv (RatQ.ofNat (fact (k + 1)))
            = RatQ.inv (RatQ.ofNat (fact (k + 1))) * 1 := (RatQ.mul_one _).symm
        _ = RatQ.inv (RatQ.ofNat (fact (k + 1))) *
            (RatQ.ofNat (fact (k + 1)) * (RatQ.inv (RatQ.ofNat (k + 1)) * RatQ.inv (RatQ.ofNat (fact k)))) := by
            rw [hmul1]
        _ = (RatQ.inv (RatQ.ofNat (fact (k + 1))) * RatQ.ofNat (fact (k + 1))) *
            (RatQ.inv (RatQ.ofNat (k + 1)) * RatQ.inv (RatQ.ofNat (fact k))) := (RatQ.mul_assoc _ _ _).symm
        _ = 1 * (RatQ.inv (RatQ.ofNat (k + 1)) * RatQ.inv (RatQ.ofNat (fact k))) := by
            rw [RatQ.inv_mul_cancel _ hne12]
        _ = RatQ.inv (RatQ.ofNat (k + 1)) * RatQ.inv (RatQ.ofNat (fact k)) := RatQ.one_mul _
    rw [hfact]
    change RatQ.inv (RatQ.ofNat (k + 1)) * (a * (a ^ k * RatQ.inv (RatQ.ofNat (fact k)))) =
        (a * a ^ k) * (RatQ.inv (RatQ.ofNat (k + 1)) * RatQ.inv (RatQ.ofNat (fact k)))
    simp only [RatQ.mul_assoc, RatQ.mul_comm]

/-- Helper: `rpowFPS r (expFPS f) ≈ expFPS (smulQ r f)` whenever `f 0 = 0`. -/
theorem rpowFPS_expFPS {R : Type} [CommQAlg R] (r : RatQ) (f : FPS R) (hf0 : f 0 = CommQAlg.zero) :
    FPS.Eqv (FPS.rpowFPS r (FPS.expFPS f)) (FPS.expFPS (FPS.smulQ r f)) :=
  FPS.expFPS_congr (FPS.smulQ_congr r (FPS.logFPS_expFPS f hf0))

/-- Unit factor `U_r(W) = exp(-(r + 1/2) W) · H_qm(W²) ∈ QMod[[W]]`. -/
def uQM (r : RatQ) : FPS QMod :=
  FPS.mul (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) FPS.X)) hQMEven

theorem uQM_zero_at (r : RatQ) : uQM r 0 = QMod.one := by
  unfold uQM
  rw [FPS.mul_zero_at, FPS.expFPS_zero_at, hQMEven_zero_at, CommQAlg.one_mul]

/-- Compositional inverse coordinate `G_r(W) = W · U_r(W)`. -/
def gQM (r : RatQ) : FPS QMod := FPS.mul FPS.X (uQM r)

theorem gQM_zero_at (r : RatQ) : gQM r 0 = QMod.zero := by
  unfold gQM
  rw [FPS.mul_zero_at]; exact CommQAlg.zero_mul _

theorem gQM_one_at (r : RatQ) : gQM r 1 = QMod.one := by
  unfold gQM
  change CommQAlg.finSum 2 (fun i => QMod.mul (FPS.X i) (uQM r (1 - i))) = QMod.one
  rw [CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
  change QMod.add (QMod.mul QMod.zero (uQM r 1)) (QMod.mul QMod.one (uQM r 0)) = QMod.one
  rw [QMod.zero_mul, QMod.zero_add, QMod.one_mul, uQM_zero_at]

/-- Exact base (`r = 0`) quasimodular generating series `Φ_qm(u) = exp(G_0^{-1}(u)) ∈ QMod[[u]]`. -/
def phiQM : FPS QMod :=
  FPS.comp (FPS.expFPS (FPS.X : FPS QMod)) (LagrangeBurgers.compInv (gQM 0))

theorem phiQM_zero_at : phiQM 0 = QMod.one := by
  unfold phiQM
  rw [FPS.comp_zero_at, FPS.expFPS_zero_at]; rfl

/-- Left inverse of compositional inverse: `compInv f ∘ f ≈ X` whenever `f 0 = 0` and `f 1 = 1`. -/
private theorem compInv_comp_left {R : Type} [CommQAlg R] {f : FPS R}
    (hf0 : f 0 = CommQAlg.zero) (hf1 : f 1 = CommQAlg.one) :
    FPS.Eqv (FPS.comp (LagrangeBurgers.compInv f) f) FPS.X := by
  let g := LagrangeBurgers.compInv f
  let h := LagrangeBurgers.compInv g
  have hg0 : g 0 = CommQAlg.zero := LagrangeBurgers.compInv_zero_at f
  have hg1 : g 1 = CommQAlg.one := LagrangeBurgers.compInv_one_at f
  have hh0 : h 0 = CommQAlg.zero := LagrangeBurgers.compInv_zero_at g
  have hfg : FPS.Eqv (FPS.comp f g) FPS.X := LagrangeBurgers.comp_compInv f hf0 hf1
  have hgh : FPS.Eqv (FPS.comp g h) FPS.X := LagrangeBurgers.comp_compInv g hg0 hg1
  have hfh : FPS.Eqv f h :=
    (FPS.comp_X_right f).symm.trans
      ((FPS.comp_congr (FPS.Eqv.refl f) hgh.symm).trans
        ((FPS.comp_assoc f g h hg0 hh0).symm.trans
          ((FPS.comp_congr hfg (FPS.Eqv.refl h)).trans (FPS.comp_X_left h hh0))))
  exact (FPS.comp_congr (FPS.Eqv.refl g) hfh).trans hgh

/-- Helper: `(k + 2)/2 = (1/2) * k + 1` in `RatQ` for all `k : Nat`. -/
private theorem ofFrac_add_two_half (k : Nat) :
    RatQ.ofFrac ((k + 2 : Nat) : Int) 2 = RatQ.ofFrac 1 2 * RatQ.ofNat k + 1 := by
  have h2 : (2 : RatQ) ≠ 0 := by decide
  have h12_2 : RatQ.ofFrac 1 2 * 2 = 1 := by decide
  have hmul2 : RatQ.ofFrac ((k + 2 : Nat) : Int) 2 * 2 = (RatQ.ofFrac 1 2 * RatQ.ofNat k + 1) * 2 := by
    have hlhs : RatQ.ofFrac ((k + 2 : Nat) : Int) 2 * 2 = RatQ.ofNat (k + 2) := by
      have hinv2 : RatQ.ofFrac ((k + 2 : Nat) : Int) 2 = RatQ.ofNat (k + 2) * RatQ.inv 2 := by
        apply RatQ.ext_equiv
        have hinv_eq : RatQ.inv (2 : RatQ) = RatQ.ofFrac 1 2 := by decide
        rw [hinv_eq]
        have hc := RatQ.mul_cross (RatQ.ofNat (k + 2)) (RatQ.ofFrac 1 2)
        have hc1 : (RatQ.ofFrac ((k + 2 : Nat) : Int) 2).num * (2 : Int) =
            ((k + 2 : Nat) : Int) * ((RatQ.ofFrac ((k + 2 : Nat) : Int) 2).den : Int) :=
          RatQ.mkNorm_cross ((k + 2 : Nat) : Int) 2 (Nat.succ_pos 1)
        have hden : (RatQ.ofNat (k + 2)).den = 1 := rfl
        have hnum : (RatQ.ofNat (k + 2)).num = ((k + 2 : Nat) : Int) := rfl
        have hnum2 : (RatQ.ofFrac 1 2).num = 1 := by decide
        have hden2 : (RatQ.ofFrac 1 2).den = 2 := by decide
        rw [hnum, hden, hnum2, hden2, Int.mul_one, Nat.one_mul] at hc
        have hc' : (RatQ.ofNat (k + 2) * RatQ.ofFrac 1 2).num * (2 : Int) =
            ((k + 2 : Nat) : Int) * ((RatQ.ofNat (k + 2) * RatQ.ofFrac 1 2).den : Int) := hc
        have h2pos : (2 : Int) ≠ 0 := by decide
        apply Int.eq_of_mul_eq_mul_right h2pos
        calc
          (RatQ.ofFrac ((k + 2 : Nat) : Int) 2).num *
              ((RatQ.ofNat (k + 2) * RatQ.ofFrac 1 2).den : Int) * (2 : Int)
              = ((RatQ.ofFrac ((k + 2 : Nat) : Int) 2).num * (2 : Int)) *
                ((RatQ.ofNat (k + 2) * RatQ.ofFrac 1 2).den : Int) := by
                rw [Int.mul_assoc, Int.mul_comm _ (2 : Int), ← Int.mul_assoc]
          _ = (((k + 2 : Nat) : Int) * ((RatQ.ofFrac ((k + 2 : Nat) : Int) 2).den : Int)) *
              ((RatQ.ofNat (k + 2) * RatQ.ofFrac 1 2).den : Int) := by rw [hc1]
          _ = (((k + 2 : Nat) : Int) * ((RatQ.ofNat (k + 2) * RatQ.ofFrac 1 2).den : Int)) *
              ((RatQ.ofFrac ((k + 2 : Nat) : Int) 2).den : Int) := by
                rw [Int.mul_assoc, Int.mul_comm ((RatQ.ofFrac ((k + 2 : Nat) : Int) 2).den : Int), ← Int.mul_assoc]
          _ = ((RatQ.ofNat (k + 2) * RatQ.ofFrac 1 2).num * (2 : Int)) *
              ((RatQ.ofFrac ((k + 2 : Nat) : Int) 2).den : Int) := by rw [← hc']
          _ = (RatQ.ofNat (k + 2) * RatQ.ofFrac 1 2).num *
              ((RatQ.ofFrac ((k + 2 : Nat) : Int) 2).den : Int) * (2 : Int) := by
                rw [Int.mul_assoc, Int.mul_comm (2 : Int), ← Int.mul_assoc]
      rw [hinv2, RatQ.mul_assoc, RatQ.inv_mul_cancel 2 h2, RatQ.mul_one]
    rw [hlhs, RatQ.right_distrib, RatQ.one_mul, RatQ.mul_comm (RatQ.ofFrac 1 2),
        RatQ.mul_assoc, h12_2, RatQ.mul_one, RatQ.ofNat_add k 2]; rfl
  have hfin := congrArg (· * RatQ.inv 2) hmul2
  rw [RatQ.mul_assoc, RatQ.mul_assoc, RatQ.mul_inv_cancel 2 h2, RatQ.mul_one, RatQ.mul_one] at hfin
  exact hfin

/-- **Master Quasimodular Flow Theorem (Theorem 2 — Unconditional for ALL `r ∈ ℚ`, ALL `k : Nat`):**
    The 1-parameter Lagrange–Burgers flow `ℒ_r(Φ_qm)` equals `exp ∘ G_r^{-1}` and its `k`-th
    coefficient is given identically by `masterFormula r k`! -/
theorem lagrangeFlow_phiQM_eq_exp_compInv (r : RatQ) :
    FPS.Eqv (LagrangeBurgers.lagrangeFlow r phiQM)
      (FPS.comp (FPS.expFPS (FPS.X : FPS QMod)) (LagrangeBurgers.compInv (gQM r))) := by
  let Wr := LagrangeBurgers.compInv (gQM r)
  let Fr := FPS.comp (FPS.expFPS (FPS.X : FPS QMod)) Wr
  have hWr0 : Wr 0 = QMod.zero := LagrangeBurgers.compInv_zero_at (gQM r)
  have hFr0 : Fr 0 = QMod.one := by dsimp only [Fr]; rw [FPS.comp_zero_at, FPS.expFPS_zero_at]; rfl
  -- `Fr ≈ expFPS Wr`:
  have hFr_exp : FPS.Eqv Fr (FPS.expFPS Wr) :=
    (FPS.expFPS_comp FPS.X Wr hWr0).symm.trans (FPS.expFPS_congr (FPS.comp_X_left Wr hWr0))
  -- `rpowFPS r Fr ≈ expFPS (smulQ r Wr)`:
  have hFr_rpow : FPS.Eqv (FPS.rpowFPS r Fr) (FPS.expFPS (FPS.smulQ r Wr)) :=
    (FPS.rpowFPS_congr r hFr_exp hFr0).trans (rpowFPS_expFPS r Wr hWr0)
  -- `gQM 0 ≈ mul (expFPS (smulQ r X)) (gQM r)`:
  have hg_shift : FPS.Eqv (gQM 0) (FPS.mul (FPS.expFPS (FPS.smulQ r FPS.X)) (gQM r)) := by
    unfold gQM uQM
    have hexp_sum : FPS.Eqv
        (FPS.mul (FPS.expFPS (FPS.smulQ r (FPS.X : FPS QMod)))
                 (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) FPS.X)))
        (FPS.expFPS (FPS.smulQ (-(0 + RatQ.ofFrac 1 2)) FPS.X)) := by
      refine (FPS.expFPS_add _ _).symm.trans (FPS.expFPS_congr ?_)
      intro n
      change QMod.add (QMod.smulQ r (FPS.X n)) (QMod.smulQ (-(r + RatQ.ofFrac 1 2)) (FPS.X n)) =
          QMod.smulQ (-(0 + RatQ.ofFrac 1 2)) (FPS.X n)
      rw [← QMod.add_smulQ]
      apply congrArg (fun q => QMod.smulQ q (FPS.X n))
      have hneg_add : -(r + RatQ.ofFrac 1 2) = (-r) + (-(RatQ.ofFrac 1 2)) := by
        have hs : (r + RatQ.ofFrac 1 2) + ((-r) + (-(RatQ.ofFrac 1 2))) = 0 := by
          calc
            (r + RatQ.ofFrac 1 2) + ((-r) + (-(RatQ.ofFrac 1 2)))
                = r + ((RatQ.ofFrac 1 2 + (-r)) + (-(RatQ.ofFrac 1 2))) := by simp only [RatQ.add_assoc]
            _ = r + (((-r) + RatQ.ofFrac 1 2) + (-(RatQ.ofFrac 1 2))) := by rw [RatQ.add_comm (RatQ.ofFrac 1 2)]
            _ = (r + (-r)) + (RatQ.ofFrac 1 2 + (-(RatQ.ofFrac 1 2))) := by simp only [RatQ.add_assoc]
            _ = 0 + 0 := by rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel]
            _ = 0 := RatQ.zero_add 0
        calc
          -(r + RatQ.ofFrac 1 2) = -(r + RatQ.ofFrac 1 2) + 0 := (RatQ.add_zero _).symm
          _ = -(r + RatQ.ofFrac 1 2) + ((r + RatQ.ofFrac 1 2) + ((-r) + (-(RatQ.ofFrac 1 2)))) := by rw [hs]
          _ = (-(r + RatQ.ofFrac 1 2) + (r + RatQ.ofFrac 1 2)) + ((-r) + (-(RatQ.ofFrac 1 2))) := (RatQ.add_assoc _ _ _).symm
          _ = 0 + ((-r) + (-(RatQ.ofFrac 1 2))) := by rw [RatQ.neg_add_cancel]
          _ = (-r) + (-(RatQ.ofFrac 1 2)) := RatQ.zero_add _
      rw [hneg_add, RatQ.zero_add, ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
    have hre1 : FPS.Eqv
        (FPS.mul (FPS.expFPS (FPS.smulQ r (FPS.X : FPS QMod)))
                 (FPS.mul FPS.X (FPS.mul (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) FPS.X)) hQMEven)))
        (FPS.mul FPS.X (FPS.mul (FPS.mul (FPS.expFPS (FPS.smulQ r FPS.X))
                                         (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) FPS.X))) hQMEven)) := by
      have s1 := (FPS.mul_assoc (FPS.expFPS (FPS.smulQ r (FPS.X : FPS QMod))) FPS.X
          (FPS.mul (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) FPS.X)) hQMEven)).symm
      have s2 := FPS.mul_congr (FPS.mul_comm (FPS.expFPS (FPS.smulQ r (FPS.X : FPS QMod))) FPS.X)
          (FPS.Eqv.refl (FPS.mul (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) FPS.X)) hQMEven))
      have s3 := FPS.mul_assoc FPS.X (FPS.expFPS (FPS.smulQ r (FPS.X : FPS QMod)))
          (FPS.mul (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) FPS.X)) hQMEven)
      have s4 := FPS.mul_congr (FPS.Eqv.refl (FPS.X : FPS QMod))
          (FPS.mul_assoc (FPS.expFPS (FPS.smulQ r (FPS.X : FPS QMod)))
                         (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) FPS.X)) hQMEven).symm
      exact s1.trans (s2.trans (s3.trans s4))
    exact (FPS.mul_congr (FPS.Eqv.refl (FPS.X : FPS QMod))
            (FPS.mul_congr hexp_sum.symm (FPS.Eqv.refl hQMEven))).trans hre1.symm
  -- Compose `gQM 0` with `Wr`: `gQM 0 ∘ Wr ≈ X · Fr^r`!
  have hg0_Wr : FPS.Eqv (FPS.comp (gQM 0) Wr) (FPS.mul FPS.X (FPS.rpowFPS r Fr)) := by
    refine (FPS.comp_congr hg_shift (FPS.Eqv.refl Wr)).trans ?_
    refine (FPS.comp_mul _ _ Wr hWr0).trans ?_
    have hc1 : FPS.Eqv (FPS.comp (FPS.expFPS (FPS.smulQ r (FPS.X : FPS QMod))) Wr) (FPS.rpowFPS r Fr) := by
      have a1 := (FPS.expFPS_comp (FPS.smulQ r (FPS.X : FPS QMod)) Wr hWr0).symm
      have a2 := FPS.expFPS_congr ((FPS.comp_smulQ r (FPS.X : FPS QMod) Wr).trans
        (FPS.smulQ_congr r (FPS.comp_X_left Wr hWr0)))
      exact a1.trans (a2.trans hFr_rpow.symm)
    have hc2 : FPS.Eqv (FPS.comp (gQM r) Wr) FPS.X :=
      LagrangeBurgers.comp_compInv (gQM r) (gQM_zero_at r) (gQM_one_at r)
    exact (FPS.mul_congr hc1 hc2).trans (FPS.mul_comm _ FPS.X)
  -- Check `Fr ≈ comp phiQM (X · Fr^r)`:
  have hfix : FPS.Eqv Fr (FPS.comp phiQM (FPS.mul FPS.X (FPS.rpowFPS r Fr))) := by
    have hphi_g0 : FPS.Eqv (FPS.comp phiQM (gQM 0)) (FPS.expFPS (FPS.X : FPS QMod)) := by
      unfold phiQM
      refine (FPS.comp_assoc _ _ _ (LagrangeBurgers.compInv_zero_at (gQM 0)) (gQM_zero_at 0)).trans ?_
      have hinv := compInv_comp_left (gQM_zero_at 0) (gQM_one_at 0)
      exact (FPS.comp_congr (FPS.Eqv.refl _) hinv).trans (FPS.comp_X_right _)
    have h1 : FPS.Eqv (FPS.comp phiQM (FPS.comp (gQM 0) Wr)) Fr :=
      (FPS.comp_assoc phiQM (gQM 0) Wr (gQM_zero_at 0) hWr0).symm.trans
        (FPS.comp_congr hphi_g0 (FPS.Eqv.refl Wr))
    exact h1.symm.trans (FPS.comp_congr (FPS.Eqv.refl phiQM) hg0_Wr)
  -- Apply `LagrangeBurgers.lagrangeFlow_unique`:
  exact (LagrangeBurgers.lagrangeFlow_unique r phiQM Fr hFr0 hfix).symm

theorem masterFormula_eq_lagrangeFlow (r : RatQ) (k : Nat) :
    LagrangeBurgers.lagrangeFlow r phiQM k = masterFormula r k := by
  cases k with
  | zero => exact LagrangeBurgers.lagrangeFlow_zero_at r phiQM
  | succ m =>
    let Fr := FPS.comp (FPS.expFPS (FPS.X : FPS QMod)) (LagrangeBurgers.compInv (gQM r))
    have hFr_eq : LagrangeBurgers.lagrangeFlow r phiQM (m + 1) = Fr (m + 1) :=
      lagrangeFlow_phiQM_eq_exp_compInv r (m + 1)
    rw [hFr_eq]
    -- Show `expFPS X ≈ comp Fr (X · uQM r)` so we can apply `LagrangeBurgers.lagrange_burmann_inv`:
    have hcomp : FPS.Eqv (FPS.expFPS (FPS.X : FPS QMod)) (FPS.comp Fr (FPS.mul FPS.X (uQM r))) := by
      change FPS.Eqv (FPS.expFPS (FPS.X : FPS QMod))
          (FPS.comp (FPS.comp (FPS.expFPS (FPS.X : FPS QMod)) (LagrangeBurgers.compInv (gQM r))) (gQM r))
      have h1 := FPS.comp_assoc (FPS.expFPS (FPS.X : FPS QMod))
          (LagrangeBurgers.compInv (gQM r)) (gQM r) (LagrangeBurgers.compInv_zero_at (gQM r)) (gQM_zero_at r)
      have h2 := compInv_comp_left (gQM_zero_at r) (gQM_one_at r)
      exact (FPS.comp_X_right _).symm.trans ((FPS.comp_congr (FPS.Eqv.refl _) h2.symm).trans h1.symm)
    have hLB := LagrangeBurgers.lagrange_burmann_inv (uQM_zero_at r) hcomp m
    -- Compute `deriv (expFPS X) ≈ expFPS X`:
    have hdExp : FPS.Eqv (FPS.deriv (FPS.expFPS (FPS.X : FPS QMod))) (FPS.expFPS (FPS.X : FPS QMod)) :=
      (FPS.deriv_expFPS _).trans ((FPS.mul_congr FPS.deriv_X (FPS.Eqv.refl _)).trans (FPS.one_mul _))
    -- Compute `invUnit (uQM r) ≈ expFPS ((r + 1/2) X) * embedEven (invUnit hQM)`:
    have hinvU : FPS.Eqv (FPS.invUnit (uQM r))
        (FPS.mul (FPS.expFPS (FPS.smulQ (r + RatQ.ofFrac 1 2) (FPS.X : FPS QMod)))
                 (embedEven (FPS.invUnit hQM))) := by
      apply FPS.eqv_of_unit_mul_eqv (uQM_zero_at r)
      have hprod : FPS.Eqv
          (FPS.mul (uQM r) (FPS.mul (FPS.expFPS (FPS.smulQ (r + RatQ.ofFrac 1 2) (FPS.X : FPS QMod)))
                                    (embedEven (FPS.invUnit hQM))))
          FPS.one := by
        unfold uQM
        have hre : FPS.Eqv
            (FPS.mul (FPS.mul (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) (FPS.X : FPS QMod))) hQMEven)
                     (FPS.mul (FPS.expFPS (FPS.smulQ (r + RatQ.ofFrac 1 2) FPS.X)) (embedEven (FPS.invUnit hQM))))
            (FPS.mul (FPS.mul (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) FPS.X))
                              (FPS.expFPS (FPS.smulQ (r + RatQ.ofFrac 1 2) FPS.X)))
                     (FPS.mul hQMEven (embedEven (FPS.invUnit hQM)))) := by
          let a := FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) (FPS.X : FPS QMod))
          let b := hQMEven
          let c := FPS.expFPS (FPS.smulQ (r + RatQ.ofFrac 1 2) (FPS.X : FPS QMod))
          let d := embedEven (FPS.invUnit hQM)
          exact (FPS.mul_assoc a b (FPS.mul c d)).trans
            ((FPS.mul_congr (FPS.Eqv.refl a)
              ((FPS.mul_assoc b c d).symm.trans
                ((FPS.mul_congr (FPS.mul_comm b c) (FPS.Eqv.refl d)).trans (FPS.mul_assoc c b d)))).trans
              (FPS.mul_assoc a c (FPS.mul b d)).symm)
        have hexp1 : FPS.Eqv
            (FPS.mul (FPS.expFPS (FPS.smulQ (-(r + RatQ.ofFrac 1 2)) (FPS.X : FPS QMod)))
                     (FPS.expFPS (FPS.smulQ (r + RatQ.ofFrac 1 2) FPS.X)))
            FPS.one := by
          refine (FPS.expFPS_add _ _).symm.trans ((FPS.expFPS_congr ?_).trans FPS.expFPS_zero)
          intro n
          change QMod.add (QMod.smulQ (-(r + RatQ.ofFrac 1 2)) (FPS.X n))
                          (QMod.smulQ (r + RatQ.ofFrac 1 2) (FPS.X n)) = QMod.zero
          rw [← QMod.add_smulQ, RatQ.neg_add_cancel, QMod.zero_smulQ]
        have hh1 : FPS.Eqv (FPS.mul hQMEven (embedEven (FPS.invUnit hQM))) FPS.one :=
          (FPS.mul_congr (FPS.Eqv.refl hQMEven) (invUnit_embedEven hQM hQM_zero_at).symm).trans
            (FPS.mul_invUnit hQMEven hQMEven_zero_at)
        exact hre.trans ((FPS.mul_congr hexp1 hh1).trans (FPS.one_mul FPS.one))
      exact (FPS.mul_invUnit (uQM r) (uQM_zero_at r)).trans hprod.symm
    -- Raise to power `m + 1`:
    have hexp_pow : ∀ (a : RatQ) (p : Nat),
        FPS.Eqv (FPS.pow (FPS.expFPS (FPS.smulQ a (FPS.X : FPS QMod))) p)
                (FPS.expFPS (FPS.smulQ (a * RatQ.ofNat p) FPS.X)) := by
      intro a p
      induction p with
      | zero =>
        change FPS.Eqv (FPS.one : FPS QMod) (FPS.expFPS (FPS.smulQ (a * 0) FPS.X))
        rw [RatQ.mul_zero]
        have hz : FPS.Eqv (FPS.smulQ 0 (FPS.X : FPS QMod)) FPS.zero := fun n => QMod.zero_smulQ _
        exact ((FPS.expFPS_congr hz).trans FPS.expFPS_zero).symm
      | succ p ih =>
        refine (FPS.mul_congr (FPS.Eqv.refl _) ih).trans ((FPS.expFPS_add _ _).symm.trans (FPS.expFPS_congr ?_))
        intro n
        change QMod.add (QMod.smulQ a (FPS.X n)) (QMod.smulQ (a * RatQ.ofNat p) (FPS.X n)) =
            QMod.smulQ (a * RatQ.ofNat (p + 1)) (FPS.X n)
        have h1 : RatQ.ofNat 1 = 1 := rfl
        rw [← QMod.add_smulQ, RatQ.ofNat_add p 1, h1, RatQ.left_distrib, RatQ.mul_one, RatQ.add_comm]
    have hpow_invU : FPS.Eqv (FPS.pow (FPS.invUnit (uQM r)) (m + 1))
        (FPS.mul (FPS.expFPS (FPS.smulQ ((r + RatQ.ofFrac 1 2) * RatQ.ofNat (m + 1)) (FPS.X : FPS QMod)))
                 (embedEven (FPS.pow (FPS.invUnit hQM) (m + 1)))) := by
      refine (FPS.pow_congr hinvU (m + 1)).trans ((FPS.pow_mul_distrib _ _ (m + 1)).trans ?_)
      exact FPS.mul_congr (hexp_pow _ (m + 1)) (embedEven_pow (FPS.invUnit hQM) (m + 1)).symm
    -- Combine `exp(X) * exp((r+1/2)(m+1) X) = exp(betaK r (m+1) · X)`:
    have hbeta_eq : (1 : RatQ) + (r + RatQ.ofFrac 1 2) * RatQ.ofNat (m + 1) = betaK r (m + 1) := by
      unfold betaK
      rw [RatQ.right_distrib, ofFrac_add_two_half (m + 1), RatQ.add_comm 1, RatQ.add_assoc]
    have hprod_eqv : FPS.Eqv
        (FPS.mul (FPS.deriv (FPS.expFPS (FPS.X : FPS QMod))) (FPS.pow (FPS.invUnit (uQM r)) (m + 1)))
        (FPS.mul (FPS.expFPS (FPS.smulQ (betaK r (m + 1)) FPS.X))
                 (embedEven (FPS.pow (FPS.invUnit hQM) (m + 1)))) := by
      refine (FPS.mul_congr hdExp hpow_invU).trans ((FPS.mul_assoc _ _ _).symm.trans (FPS.mul_congr ?_ (FPS.Eqv.refl _)))
      have h1X : FPS.Eqv (FPS.X : FPS QMod) (FPS.smulQ 1 FPS.X) := fun n => (CommQAlg.one_smulQ _).symm
      refine (FPS.mul_congr (FPS.expFPS_congr h1X) (FPS.Eqv.refl _)).trans
        ((FPS.expFPS_add _ _).symm.trans (FPS.expFPS_congr ?_))
      intro n
      change QMod.add (QMod.smulQ 1 (FPS.X n)) (QMod.smulQ ((r + RatQ.ofFrac 1 2) * RatQ.ofNat (m + 1)) (FPS.X n)) =
          QMod.smulQ (betaK r (m + 1)) (FPS.X n)
      rw [← QMod.add_smulQ, hbeta_eq]
    rw [hprod_eqv m] at hLB
    -- Cancel `m + 1` on LHS:
    have hFr_m1 : Fr (m + 1) = QMod.smulQ (RatQ.inv (RatQ.ofNat (m + 1)))
        (FPS.mul (FPS.expFPS (FPS.smulQ (betaK r (m + 1)) FPS.X))
                 (embedEven (FPS.pow (FPS.invUnit hQM) (m + 1))) m) := by
      have hc := congrArg (QMod.smulQ (RatQ.inv (RatQ.ofNat (m + 1)))) hLB
      change QMod.smulQ (RatQ.inv (RatQ.ofNat (m + 1))) (QMod.smulQ (RatQ.ofNat (m + 1)) (Fr (m + 1))) = _ at hc
      rw [← QMod.mul_smulQ, RatQ.ofNat_inv_mul (m + 1) (Nat.succ_pos m), QMod.one_smulQ] at hc
      exact hc
    rw [hFr_m1]
    -- Reverse convolution so `embedEven` is indexed by `i = 0 .. m`, then keep only even `i = 2j`:
    rw [FPS.mul_comm _ _ m]
    change QMod.smulQ (RatQ.inv (RatQ.ofNat (m + 1)))
        (CommQAlg.finSum (m + 1) (fun i =>
          QMod.mul (embedEven (FPS.pow (FPS.invUnit hQM) (m + 1)) i)
                   (FPS.expFPS (FPS.smulQ (betaK r (m + 1)) FPS.X) (m - i)))) =
        CommQAlg.finSum (m / 2 + 1) (fun j =>
          QMod.smulQ ((betaK r (m + 1) ^ (m - 2 * j)) * RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))))
            (psiCoeff (m + 1) j))
    -- Helper: sum over `i = 0..m` of function vanishing on odd `i` equals sum over `j = 0..m/2` of `f(2j)`!
    have hsum_even_any : ∀ (N : Nat) (h : Nat → QMod),
        (∀ i, i % 2 = 1 → h i = QMod.zero) →
        CommQAlg.finSum (N + 1) h = CommQAlg.finSum (N / 2 + 1) (fun j => h (2 * j)) := by
      intro N h hodd
      have hdm := Nat.div_add_mod N 2
      have hmodlt := Nat.mod_lt N (Nat.succ_pos 1)
      have hN_cases : N = 2 * (N / 2) ∨ N = 2 * (N / 2) + 1 := by
        cases hmr : N % 2 with
        | zero => rw [hmr, Nat.add_zero] at hdm; exact Or.inl hdm.symm
        | succ t =>
          cases t with
          | zero => rw [hmr] at hdm; exact Or.inr hdm.symm
          | succ t' =>
            rw [hmr] at hmodlt
            exact False.elim (Nat.not_lt_zero t' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hmodlt)))
      have hev_base : ∀ (t : Nat),
          CommQAlg.finSum (2 * t + 1) h = CommQAlg.finSum (t + 1) (fun j => h (2 * j)) := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          have h2t : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by
            rw [Nat.mul_add 2 t 1, Nat.mul_one, Nat.add_assoc]
          rw [h2t, CommQAlg.finSum_succ, CommQAlg.finSum_succ, iht, CommQAlg.finSum_succ]
          have ho : (2 * t + 1) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
          have haddz : ∀ x : QMod, CommQAlg.add x QMod.zero = x := QMod.add_zero
          rw [hodd (2 * t + 1) ho, haddz]
          have heq2 : 2 * t + 1 + 1 = 2 * (t + 1) := by
            rw [Nat.mul_add 2 t 1, Nat.mul_one, Nat.add_assoc]
          rw [heq2]; rfl
      rcases hN_cases with hev | hod
      · have hd1 : (2 * (N / 2)) / 2 = N / 2 := Nat.mul_div_cancel_left (N / 2) (Nat.succ_pos 1)
        rw [hev, hd1]; exact hev_base (N / 2)
      · have hd2 : (2 * (N / 2) + 1) / 2 = N / 2 := by
          have h12 : 1 / 2 = 0 := rfl
          rw [Nat.add_comm, Nat.add_mul_div_left 1 (N / 2) (Nat.succ_pos 1), h12, Nat.zero_add]
        rw [hod, hd2, CommQAlg.finSum_succ]
        have ho : (2 * (N / 2) + 1) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
        have haddz : ∀ x : QMod, CommQAlg.add x QMod.zero = x := QMod.add_zero
        rw [hodd (2 * (N / 2) + 1) ho, haddz]
        exact hev_base (N / 2)
    rw [hsum_even_any m _ (fun i hi => by
      unfold embedEven; split
      · rename_i h0; rw [hi] at h0; cases h0
      · exact QMod.zero_mul _)]
    rw [← QMod.finSum_smulQ]
    apply CommQAlg.finSum_congr
    intro j _
    unfold embedEven
    have h2j : (2 * j) % 2 = 0 := Nat.mul_mod_right 2 j
    have hdiv : (2 * j) / 2 = j := Nat.mul_div_cancel_left j (Nat.succ_pos 1)
    have hite : (if (2 * j) % 2 = 0 then FPS.pow (FPS.invUnit hQM) (m + 1) ((2 * j) / 2) else QMod.zero) =
        psiCoeff (m + 1) j := by
      split
      · rw [hdiv]; rfl
      · rename_i hne; exact False.elim (hne h2j)
    rw [hite, expFPS_smulQ_X_coeff]
    change QMod.smulQ (RatQ.inv (RatQ.ofNat (m + 1)))
        (QMod.mul (psiCoeff (m + 1) j)
          (QMod.smulQ ((betaK r (m + 1) ^ (m - 2 * j)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j)))) QMod.one)) =
        QMod.smulQ ((betaK r (m + 1) ^ (m - 2 * j)) * RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))))
          (psiCoeff (m + 1) j)
    rw [QMod.smulQ_mul_right, QMod.mul_one, ← QMod.mul_smulQ]
    apply congrArg (fun q => QMod.smulQ q (psiCoeff (m + 1) j))
    -- Show `inv(m+1) * (β^d * inv(d!)) = β^d * inv((m+1) * d!)`:
    have hinv_prod : RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))) =
        RatQ.inv (RatQ.ofNat (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j))) := by
      have hm1 : RatQ.ofNat (m + 1) ≠ 0 := RatQ.ofNat_ne_zero (Nat.succ_pos m)
      have hfd : RatQ.ofNat (fact (m - 2 * j)) ≠ 0 := RatQ.ofNat_ne_zero (fact_pos (m - 2 * j))
      have hpne : RatQ.ofNat ((m + 1) * fact (m - 2 * j)) ≠ 0 :=
        RatQ.ofNat_ne_zero (Nat.mul_pos (Nat.succ_pos m) (fact_pos (m - 2 * j)))
      have h1 : RatQ.ofNat ((m + 1) * fact (m - 2 * j)) *
          (RatQ.inv (RatQ.ofNat (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j)))) = 1 := by
        rw [RatQ.ofNat_mul]
        calc
          RatQ.ofNat (m + 1) * RatQ.ofNat (fact (m - 2 * j)) *
              (RatQ.inv (RatQ.ofNat (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j))))
              = (RatQ.ofNat (m + 1) * RatQ.inv (RatQ.ofNat (m + 1))) *
                (RatQ.ofNat (fact (m - 2 * j)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j)))) := by
                simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
          _ = 1 * 1 := by rw [RatQ.mul_inv_cancel _ hm1, RatQ.mul_inv_cancel _ hfd]
          _ = 1 := RatQ.one_mul 1
      calc
        RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j)))
            = RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))) * 1 := (RatQ.mul_one _).symm
        _ = RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))) *
            (RatQ.ofNat ((m + 1) * fact (m - 2 * j)) *
              (RatQ.inv (RatQ.ofNat (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j))))) := by rw [h1]
        _ = (RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))) *
              RatQ.ofNat ((m + 1) * fact (m - 2 * j))) *
            (RatQ.inv (RatQ.ofNat (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j)))) := (RatQ.mul_assoc _ _ _).symm
        _ = 1 * (RatQ.inv (RatQ.ofNat (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j)))) := by
            rw [RatQ.inv_mul_cancel _ hpne]
        _ = RatQ.inv (RatQ.ofNat (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j))) := RatQ.one_mul _
    rw [hinv_prod]
    simp only [RatQ.mul_left_comm]

/-! #### Four Unconditional Corollaries of the Master Formula -/

/-- **Corollary 1 (All-`k`, All-`r` Quasimodular Closure & Weight Bound):**
    For EVERY `k ≥ 1` and EVERY `r ∈ ℚ`, `F_{r,k} = (ℒ_r Φ_qm)_k ∈ ℚ[E₂, E₄, E₆]` has modular
    weight `≤ 2 ⌊(k - 1) / 2⌋`! -/
theorem masterFormula_weight_bound (r : RatQ) (m : Nat) :
    QMod.isWeightLe (2 * (m / 2)) (masterFormula r (m + 1)) := by
  unfold masterFormula
  apply QMod.isWeightLe_finSum
  intro j hj
  exact QMod.isWeightLe_smulQ _
    (QMod.isWeightLe_of_isHomog (psiCoeff_isHomog (m + 1) j)
      (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hj)))

/-- **Corollary 2 (Universal `β_k`-Monomial Theorem — Structural Resolution of Mystery A):**
    For EVERY `k = m + 1 ≥ 1`, EVERY weight slice `2j ≤ m` (`j ≤ m / 2`), and EVERY `r ∈ ℚ`,
    the homogeneous weight-`2j` projection of `F_{r, k}` is an EXACT scalar multiple of
    `β_k(r)^{k - 1 - 2j} · Ψ_{k, j}`! -/
theorem masterFormula_weight_slice (r : RatQ) (m j : Nat) (hj : j ≤ m / 2) :
    QMod.weightProj (2 * j) (masterFormula r (m + 1)) =
      QMod.smulQ ((betaK r (m + 1) ^ (m - 2 * j)) * RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))))
        (psiCoeff (m + 1) j) := by
  unfold masterFormula
  rw [QMod.weightProj_finSum]
  rw [CommQAlg.finSum_single (R := QMod) (m := j) (Nat.lt_succ_of_le hj)]
  · rw [QMod.weightProj_smulQ, QMod.weightProj_eq_self_of_isHomog (psiCoeff_isHomog (m + 1) j)]
  · intro i _ hne
    rw [QMod.weightProj_smulQ]
    have h2ne : 2 * i ≠ 2 * j := by
      intro heq
      apply hne
      have h1 := congrArg (· / 2) heq
      rw [Nat.mul_div_cancel_left i (Nat.succ_pos 1), Nat.mul_div_cancel_left j (Nat.succ_pos 1)] at h1
      exact h1
    rw [QMod.weightProj_eq_zero_of_isHomog_ne (psiCoeff_isHomog (m + 1) i) h2ne, QMod.smulQ_zero]; rfl

/-- Helper: `β_k(-(1/2) - 1/k) = 0` for all `k ≥ 1`. -/
theorem betaK_root (k : Nat) (hk : 0 < k) :
    betaK (-(RatQ.ofFrac 1 2) - RatQ.inv (RatQ.ofNat k)) k = 0 := by
  unfold betaK
  change (-(RatQ.ofFrac 1 2) + (-(RatQ.inv (RatQ.ofNat k)))) * RatQ.ofNat k +
      RatQ.ofFrac ((k + 2 : Nat) : Int) 2 = 0
  rw [RatQ.right_distrib, RatQ.neg_mul, RatQ.neg_mul, RatQ.ofNat_inv_mul k hk, ofFrac_add_two_half k]
  let a := RatQ.ofFrac 1 2 * RatQ.ofNat k
  change (-(a) + (-1)) + (a + 1) = 0
  calc
    ((-a) + (-1)) + (a + 1)
        = (-a) + (((-1) + a) + 1) := by simp only [RatQ.add_assoc]
    _ = (-a) + ((a + (-1)) + 1) := by rw [RatQ.add_comm (-1) a]
    _ = ((-a) + a) + ((-1) + 1) := by simp only [RatQ.add_assoc]
    _ = 0 + 0 := by rw [RatQ.neg_add_cancel, RatQ.neg_add_cancel]
    _ = 0 := RatQ.zero_add 0

/-- **Corollary 3a (Universal Even-`k` Total Vanishing):**
    At every even column `k = 2(m + 1) ≥ 2` and `r = -1/2 - 1/(2(m+1))`,
    `F_{r, 2(m+1)} = 0` IDENTICALLY in `ℚ[E₂, E₄, E₆]`! -/
theorem masterFormula_even_vanish (m : Nat) :
    let k := 2 * (m + 1)
    masterFormula (-(RatQ.ofFrac 1 2) - RatQ.inv (RatQ.ofNat k)) k = QMod.zero := by
  intro k
  have hk_eq : k = (2 * m + 1) + 1 := by
    show 2 * (m + 1) = 2 * m + 1 + 1
    rw [Nat.mul_add 2 m 1, Nat.mul_one, Nat.add_assoc]
  have hroot : betaK (-(RatQ.ofFrac 1 2) - RatQ.inv (RatQ.ofNat k)) k = 0 :=
    betaK_root k (Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos m))
  rw [hk_eq]
  unfold masterFormula; dsimp only
  rw [← hk_eq, hroot]
  have hdiv : (2 * m + 1) / 2 = m := by
    have h1 : 2 * m + 1 = 1 + 2 * m := Nat.add_comm (2 * m) 1
    have h12 : 1 / 2 = 0 := rfl
    rw [h1, Nat.add_mul_div_left 1 m (Nat.succ_pos 1), h12, Nat.zero_add]
  rw [CommQAlg.finSum_congr (g := fun _ => (CommQAlg.zero : QMod)) (fun j hj => by
    have hjle : j ≤ m := by rw [hdiv] at hj; exact Nat.le_of_lt_succ hj
    have hpos : 0 < (2 * m + 1) - 2 * j := by
      have hle2 : 2 * j ≤ 2 * m := Nat.mul_le_mul_left 2 hjle
      exact Nat.sub_pos_of_lt (Nat.lt_succ_of_le hle2)
    cases hd : (2 * m + 1) - 2 * j with
    | zero => rw [hd] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
    | succ d' =>
      change QMod.smulQ ((0 * (0 : RatQ) ^ d') * _) _ = QMod.zero
      rw [RatQ.zero_mul, RatQ.zero_mul, QMod.zero_smulQ])]
  exact CommQAlg.finSum_zero_fn (R := QMod) _

/-- **Corollary 3b (Universal Odd-`k` Pure Top-Weight Collapse):**
    At every odd column `k = 2m + 1` and `r = -1/2 - 1/(2m+1)`, ALL lower weights vanish and
    `F_{r, 2m+1} = (1 / (2m+1)) · Ψ_{2m+1, m}` is PURE homogeneous weight `2m`! -/
theorem masterFormula_odd_pure_top (m : Nat) :
    let k := 2 * m + 1
    masterFormula (-(RatQ.ofFrac 1 2) - RatQ.inv (RatQ.ofNat k)) k =
      QMod.smulQ (RatQ.inv (RatQ.ofNat k)) (psiCoeff k m) := by
  intro k
  have hroot : betaK (-(RatQ.ofFrac 1 2) - RatQ.inv (RatQ.ofNat k)) k = 0 :=
    betaK_root k (Nat.succ_pos (2 * m))
  dsimp only [k] at hroot ⊢
  unfold masterFormula; dsimp only
  rw [hroot]
  have hdiv : (2 * m) / 2 = m := Nat.mul_div_cancel_left m (Nat.succ_pos 1)
  rw [hdiv]
  rw [CommQAlg.finSum_single (R := QMod) (m := m) (Nat.lt_succ_self m)]
  · rw [Nat.sub_self]
    have h1 : ((0 : RatQ) ^ 0) * RatQ.inv (RatQ.ofNat ((2 * m + 1) * fact 0)) =
        RatQ.inv (RatQ.ofNat (2 * m + 1)) := by
      change 1 * RatQ.inv (RatQ.ofNat ((2 * m + 1) * 1)) = RatQ.inv (RatQ.ofNat (2 * m + 1))
      rw [Nat.mul_one, RatQ.one_mul]
    rw [h1]
  · intro j hj hne
    have hjlt : j < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne
    have hpos : 0 < 2 * m - 2 * j := Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left hjlt (Nat.succ_pos 1))
    cases hd : 2 * m - 2 * j with
    | zero => rw [hd] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
    | succ d' =>
      change QMod.smulQ ((0 * (0 : RatQ) ^ d') * _) _ = QMod.zero
      rw [RatQ.zero_mul, RatQ.zero_mul, QMod.zero_smulQ]

theorem masterFormula_odd_pure_top_isHomog (m : Nat) :
    let k := 2 * m + 1
    QMod.isHomog (2 * m) (masterFormula (-(RatQ.ofFrac 1 2) - RatQ.inv (RatQ.ofNat k)) k) := by
  intro k
  rw [masterFormula_odd_pure_top m]
  exact QMod.isHomog_smulQ _ (psiCoeff_isHomog k m)

/-! ### 6. Fast Truncated-List Evaluator for `Ψ_{k, j}` (Kernel-Verified Soundness) -/

/-- Truncated list convolution of length `M + 1` over `QMod`. -/
def truncMul (M : Nat) (A B : List QMod) : List QMod :=
  (List.range (M + 1)).map fun n =>
    CommQAlg.finSum (n + 1) (fun i => QMod.mul (A.getD i QMod.zero) (B.getD (n - i) QMod.zero))

/-- Truncated prefix of `invUnit hQM` of length `M + 1` (computed in `O(M²)` without recomputation!). -/
def hQMList (M : Nat) : List QMod := (List.range (M + 1)).map hQM

def hQMInvListAux (H : List QMod) : Nat → List QMod
  | 0 => [QMod.one]
  | k + 1 =>
      let prev := hQMInvListAux H k
      let next := QMod.neg (CommQAlg.finSum (k + 1) (fun j =>
        QMod.mul (H.getD (k + 1 - j) QMod.zero) (prev.getD j QMod.zero)))
      prev ++ [next]

/-- Truncated list of `[Ψ_{k, 0}, ..., Ψ_{k, M}]` via memoized inverse + binary/linear power. -/
def truncPow (M : Nat) (A : List QMod) : Nat → List QMod
  | 0 => QMod.one :: List.replicate M QMod.zero
  | k + 1 => truncMul M A (truncPow M A k)

def hQMInvPowTrunc (k M : Nat) : List QMod :=
  truncPow M (hQMInvListAux (hQMList M) M) k

private theorem getD_append_left {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  induction l₁ generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem getD_append_last {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  induction l with
  | nil => rfl
  | cons a t ih => exact ih

private theorem getD_map {α β : Type} (l : List α) (f : α → β) (i : Nat) (d : α) (db : β)
    (hi : i < l.length) : (l.map f).getD i db = f (l.getD i d) := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem getD_range (n j : Nat) (hj : j < n) :
    (List.range n).getD j 0 = j := by
  induction n generalizing j with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
    rw [List.range_succ]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hlt =>
      have hlen : j < (List.range m).length := by rw [List.length_range]; exact hlt
      rw [getD_append_left (List.range m) [m] j 0 hlen]
      exact ih j hlt
    | inr heq =>
      subst heq
      have h := getD_append_last (List.range j) j 0
      rw [List.length_range] at h
      exact h

private theorem getD_map_range (n j : Nat) (f : Nat → QMod) (hj : j < n) :
    ((List.range n).map f).getD j QMod.zero = f j := by
  have hlen : j < (List.range n).length := by rw [List.length_range]; exact hj
  rw [getD_map (List.range n) f j 0 QMod.zero hlen, getD_range n j hj]

private theorem getD_replicate {α : Type} (n i : Nat) (a d : α) (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem length_hQMInvListAux (H : List QMod) (m : Nat) :
    (hQMInvListAux H m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ k ih => unfold hQMInvListAux; rw [List.length_append, ih]; rfl

private theorem hQMInvListAux_eq (M m : Nat) (hm : m ≤ M) :
    ∀ j, j ≤ m → (hQMInvListAux (hQMList M) m).getD j QMod.zero = FPS.invUnit hQM j := by
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0; rfl
  | succ k ih =>
    intro j hj
    have hkM : k ≤ M := Nat.le_trans (Nat.le_succ k) hm
    cases Nat.lt_or_eq_of_le hj with
    | inl hlt =>
      have hjle : j ≤ k := Nat.le_of_lt_succ hlt
      have hjlen : j < (hQMInvListAux (hQMList M) k).length := by
        rw [length_hQMInvListAux]; exact Nat.lt_succ_of_le hjle
      unfold hQMInvListAux
      rw [getD_append_left _ _ j _ hjlen]
      exact ih hkM j hjle
    | inr heq =>
      subst heq
      unfold hQMInvListAux
      have hlen : (hQMInvListAux (hQMList M) k).length = k + 1 := length_hQMInvListAux _ k
      rw [← hlen, getD_append_last, hlen, FPS.invUnit_succ]
      apply congrArg QMod.neg
      apply CommQAlg.finSum_congr
      intro i hi
      have hsubM : k + 1 - i < M + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le (k + 1) i) hm)
      have hik : i ≤ k := Nat.le_of_lt_succ hi
      have hget : (hQMList M).getD (k + 1 - i) QMod.zero = hQM (k + 1 - i) :=
        getD_map_range (M + 1) (k + 1 - i) hQM hsubM
      rw [hget, ih hkM i hik]; rfl

theorem hQMInvPowTrunc_eq_psiCoeff (k M j : Nat) (hj : j ≤ M) :
    (hQMInvPowTrunc k M).getD j QMod.zero = psiCoeff k j := by
  unfold hQMInvPowTrunc psiCoeff
  induction k generalizing j with
  | zero =>
    unfold truncPow
    cases j with
    | zero => rfl
    | succ j' =>
      change (List.replicate M QMod.zero).getD j' QMod.zero = QMod.zero
      exact getD_replicate M j' QMod.zero QMod.zero (Nat.lt_of_succ_le hj)
  | succ k ih =>
    unfold truncPow truncMul
    rw [getD_map_range (M + 1) j _ (Nat.lt_succ_of_le hj)]
    apply CommQAlg.finSum_congr
    intro i hi
    have hiM : i ≤ M := Nat.le_trans (Nat.le_of_lt_succ hi) hj
    have hjiM : j - i ≤ M := Nat.le_trans (Nat.sub_le j i) hj
    rw [hQMInvListAux_eq M M (Nat.le_refl M) i hiM, ih (j - i) hjiM]; rfl

/-! ### 7. Gap-3 Bridge Between Theorem 1 (`LagrangeBurgers`) and Theorem 2 (`Quasimodular`) -/

/-- Divisor-sum generator `Σ₁ = (1 - E₂) / 24 ∈ QMod`. -/
def Sigma1 : QMod := QMod.smulQ (RatQ.ofFrac 1 24) (QMod.sub QMod.one QMod.E2)

/-- Divisor-sum generator `Σ₃ = (E₄ - 1) / 240 ∈ QMod`. -/
def Sigma3 : QMod := QMod.smulQ (RatQ.ofFrac 1 240) (QMod.sub QMod.E4 QMod.one)

/-- Divisor-sum generator `Σ₅ = (1 - E₆) / 504 ∈ QMod`. -/
def Sigma5 : QMod := QMod.smulQ (RatQ.ofFrac 1 504) (QMod.sub QMod.one QMod.E6)

/-- Perturbation `E_qm(u) := Φ_qm(u) - (1 - u)^{-1} ∈ QMod[[u]]`. -/
def eQM : FPS QMod := FPS.sub phiQM (FPS.oneSubInvPow 1)

theorem phiQM_eq_oneSubInv_add_eQM :
    FPS.Eqv phiQM (FPS.add (FPS.oneSubInvPow 1) eQM) := fun n => by
  unfold eQM
  change phiQM n = QMod.add (FPS.oneSubInvPow 1 n) (QMod.add (phiQM n) (QMod.neg (FPS.oneSubInvPow 1 n)))
  rw [QMod.add_comm (phiQM n), ← QMod.add_assoc]
  have hcancel : QMod.add (FPS.oneSubInvPow 1 n) (QMod.neg (FPS.oneSubInvPow 1 n)) = QMod.zero :=
    CommQAlg.add_neg (FPS.oneSubInvPow 1 n)
  rw [hcancel, QMod.zero_add]

theorem phiQM_coeff_eq_masterFormula_zero (k : Nat) : phiQM k = masterFormula 0 k := by
  have h0 : FPS.Eqv (LagrangeBurgers.lagrangeFlow 0 phiQM) phiQM :=
    LagrangeBurgers.lagrangeFlow_zero phiQM phiQM_zero_at
  exact (h0 k).symm.trans (masterFormula_eq_lagrangeFlow 0 k)

private theorem psiCoeff_fast_1_0 : psiCoeff 1 0 = QMod.one := by
  rw [← hQMInvPowTrunc_eq_psiCoeff 1 0 0 (Nat.le_refl 0)]; decide

private theorem psiCoeff_fast_2_0 : psiCoeff 2 0 = QMod.one := by
  rw [← hQMInvPowTrunc_eq_psiCoeff 2 0 0 (Nat.le_refl 0)]; decide

private theorem psiCoeff_fast_3_0 : psiCoeff 3 0 = QMod.one := by
  rw [← hQMInvPowTrunc_eq_psiCoeff 3 1 0 (Nat.zero_le 1)]; decide

private theorem psiCoeff_fast_3_1 : psiCoeff 3 1 = QMod.smulQ (RatQ.ofFrac (-1) 8) QMod.E2 := by
  rw [← hQMInvPowTrunc_eq_psiCoeff 3 1 1 (Nat.le_refl 1)]; decide

/-- **Spectral Gap `g = 3` of `Φ_qm`:**
    `Φ_qm(u) = (1 - u)^{-1} + E_qm(u)` where `E_qm` vanishes below degree `3` and `E_qm(3) = Σ₁`! -/
theorem eQM_vanishesBelow3 : FPS.VanishesBelow 3 eQM := by
  intro k hk
  unfold eQM
  change QMod.add (phiQM k) (QMod.neg (FPS.oneSubInvPow 1 k)) = QMod.zero
  rw [phiQM_coeff_eq_masterFormula_zero k, FPS.oneSubInvPow_one k]
  cases k with
  | zero => exact CommQAlg.add_neg QMod.one
  | succ k =>
    cases k with
    | zero =>
      have h1 : masterFormula 0 1 = QMod.one := by
        unfold masterFormula; dsimp only
        rw [CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_fast_1_0]
        decide
      rw [h1]; exact CommQAlg.add_neg QMod.one
    | succ k =>
      cases k with
      | zero =>
        have h2 : masterFormula 0 2 = QMod.one := by
          unfold masterFormula; dsimp only
          rw [CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_fast_2_0]
          decide
        rw [h2]; exact CommQAlg.add_neg QMod.one
      | succ k =>
        exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))))

theorem eQM_3_eq_Sigma1 : eQM 3 = Sigma1 := by
  unfold eQM
  change QMod.add (phiQM 3) (QMod.neg (FPS.oneSubInvPow 1 3)) = Sigma1
  rw [phiQM_coeff_eq_masterFormula_zero 3, FPS.oneSubInvPow_one 3]
  unfold masterFormula; dsimp only
  rw [CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add,
      psiCoeff_fast_3_0, psiCoeff_fast_3_1]
  decide

/-- **Unified Theorem 1 + Theorem 2 Bridge at `k = 6`:**
    Applying Theorem 1's gap-3 quadratic onset (`lagrangeFlow_gap3_k6`) directly to `Φ_qm`
    yields `masterFormula r 6 = C_6^{(r+1)} + [u^6]((1-u)^{-6r} E_qm) + 3r · Σ₁²`! -/
theorem masterFormula_6_eq_lagrangeBurgers_gap3 (r : RatQ) :
    masterFormula r 6 =
      QMod.add
        (QMod.add
          (QMod.smulQ (fussCatalan r 6) QMod.one)
          (FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat 6)) eQM 6))
        (QMod.smulQ (RatQ.ofNat 3 * r) (QMod.mul Sigma1 Sigma1)) := by
  rw [← masterFormula_eq_lagrangeFlow r 6]
  have hcongr : LagrangeBurgers.lagrangeFlow r phiQM 6 =
      LagrangeBurgers.lagrangeFlow r (FPS.add (FPS.oneSubInvPow 1) eQM) 6 :=
    LagrangeBurgers.lagrangeFlow_congr r phiQM_eq_oneSubInv_add_eQM phiQM_zero_at 6
  rw [hcongr, LagrangeBurgers.lagrangeFlow_gap3_k6 r eQM eQM_vanishesBelow3, eQM_3_eq_Sigma1]; rfl

/-- **Unified Theorem 1 + Theorem 2 Bridge at `k = 9`:**
    Applying Theorem 1's gap-3 cubic onset (`lagrangeFlow_gap3_k9`) directly to `Φ_qm`
    yields the exact cubic Burgers harmonic `(3r(9r - 1)/2) · Σ₁³`! -/
theorem masterFormula_9_eq_lagrangeBurgers_gap3 (r : RatQ) :
    masterFormula r 9 =
      QMod.add
        (QMod.add
          (QMod.add
            (QMod.smulQ (fussCatalan r 9) QMod.one)
            (FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat 9)) eQM 9))
          (QMod.smulQ (lagrangeWeight (r * RatQ.ofNat 9) 2)
            (FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat 9 - 1)) (FPS.pow eQM 2) 9)))
        (QMod.smulQ (RatQ.ofFrac 3 2 * r * (RatQ.ofNat 9 * r - 1))
          (CommQAlg.pow Sigma1 3)) := by
  rw [← masterFormula_eq_lagrangeFlow r 9]
  have hcongr : LagrangeBurgers.lagrangeFlow r phiQM 9 =
      LagrangeBurgers.lagrangeFlow r (FPS.add (FPS.oneSubInvPow 1) eQM) 9 :=
    LagrangeBurgers.lagrangeFlow_congr r phiQM_eq_oneSubInv_add_eQM phiQM_zero_at 9
  rw [hcongr, LagrangeBurgers.lagrangeFlow_gap3_k9 r eQM eQM_vanishesBelow3, eQM_3_eq_Sigma1]; rfl

/-! ### 8. Symbolic Univariate Polynomials `PolyQMod` (`QMod[r]`) for Universal All-`r` Identities -/

/-- Univariate polynomial in `r` with coefficients in `QMod = ℚ[E₂, E₄, E₆]`,
    represented as a list `[c_0, c_1, ..., c_d]` (trimmed to canonical form for `DecidableEq`). -/
abbrev PolyQMod := List QMod

namespace PolyQMod

/-- Trim trailing `QMod.zero` entries so representation is canonical. -/
def trim : List QMod → List QMod
  | [] => []
  | a :: rest =>
      let t := trim rest
      match t with
      | [] => if a = QMod.zero then [] else [a]
      | _ => a :: t

def zero : PolyQMod := []
def const (c : QMod) : PolyQMod := if c = QMod.zero then [] else [c]
def one : PolyQMod := [QMod.one]
def varR : PolyQMod := [QMod.zero, QMod.one]

def addRaw : List QMod → List QMod → List QMod
  | [], q => q
  | p, [] => p
  | a :: pt, b :: qt => QMod.add a b :: addRaw pt qt

def add (p q : PolyQMod) : PolyQMod := trim (addRaw p q)
def neg (p : PolyQMod) : PolyQMod := trim (p.map QMod.neg)
def sub (p q : PolyQMod) : PolyQMod := add p (neg q)
def smulQ (q : RatQ) (p : PolyQMod) : PolyQMod := trim (p.map (QMod.smulQ q))
def smulQMod (c : QMod) (p : PolyQMod) : PolyQMod := trim (p.map (QMod.mul c))

def mulRaw : List QMod → List QMod → List QMod
  | [], _ => []
  | a :: pt, q => addRaw (q.map (QMod.mul a)) (QMod.zero :: mulRaw pt q)

def mul (p q : PolyQMod) : PolyQMod := trim (mulRaw p q)

def pow (p : PolyQMod) : Nat → PolyQMod
  | 0 => one
  | n + 1 => mul p (pow p n)

/-- Horner evaluation `eval p r = ∑ c_i · r^i ∈ QMod`. -/
def eval (p : PolyQMod) (r : RatQ) : QMod :=
  match p with
  | [] => QMod.zero
  | a :: rest => QMod.add a (QMod.smulQ r (eval rest r))

theorem eval_trim (p : PolyQMod) (r : RatQ) : eval (trim p) r = eval p r := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    unfold trim
    dsimp only
    cases ht : trim rest with
    | nil =>
      rw [ht] at ih
      change QMod.zero = eval rest r at ih
      dsimp only
      split
      · rename_i ha0; subst ha0
        simp only [eval]; rw [← ih, QMod.smulQ_zero, QMod.add_zero]
      · simp only [eval]; rw [← ih, QMod.smulQ_zero, QMod.add_zero]
    | cons b t =>
      dsimp only
      unfold eval
      rw [← ht, ih]

theorem eval_const (c : QMod) (r : RatQ) : eval (const c) r = c := by
  unfold const
  split
  · rename_i h; subst h; rfl
  · simp only [eval]; rw [QMod.smulQ_zero, QMod.add_zero]

theorem eval_one (r : RatQ) : eval one r = QMod.one := by
  simp only [one, eval]; rw [QMod.smulQ_zero, QMod.add_zero]

theorem eval_varR (r : RatQ) : eval varR r = QMod.smulQ r QMod.one := by
  simp only [varR, eval]; rw [QMod.smulQ_zero, QMod.add_zero, QMod.zero_add]

theorem eval_addRaw (p q : PolyQMod) (r : RatQ) :
    eval (addRaw p q) r = QMod.add (eval p r) (eval q r) := by
  induction p generalizing q with
  | nil => exact (QMod.zero_add _).symm
  | cons a pt ih =>
    cases q with
    | nil => exact (QMod.add_zero _).symm
    | cons b qt =>
      unfold addRaw eval
      rw [ih qt, QMod.smulQ_add]
      calc
        QMod.add (QMod.add a b) (QMod.add (QMod.smulQ r (eval pt r)) (QMod.smulQ r (eval qt r)))
            = QMod.add a (QMod.add (QMod.add b (QMod.smulQ r (eval pt r))) (QMod.smulQ r (eval qt r))) := by
              simp only [QMod.add_assoc]
        _ = QMod.add a (QMod.add (QMod.add (QMod.smulQ r (eval pt r)) b) (QMod.smulQ r (eval qt r))) := by
              rw [QMod.add_comm b]
        _ = QMod.add (QMod.add a (QMod.smulQ r (eval pt r))) (QMod.add b (QMod.smulQ r (eval qt r))) := by
              simp only [QMod.add_assoc]

theorem eval_add (p q : PolyQMod) (r : RatQ) : eval (add p q) r = QMod.add (eval p r) (eval q r) := by
  unfold add; rw [eval_trim, eval_addRaw]

theorem eval_map_smulQ (c : RatQ) (p : PolyQMod) (r : RatQ) :
    eval (p.map (QMod.smulQ c)) r = QMod.smulQ c (eval p r) := by
  induction p with
  | nil => exact (QMod.smulQ_zero c).symm
  | cons a pt ih =>
    unfold List.map eval
    rw [ih, QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ, RatQ.mul_comm r c]

theorem eval_smulQ (c : RatQ) (p : PolyQMod) (r : RatQ) :
    eval (smulQ c p) r = QMod.smulQ c (eval p r) := by
  unfold smulQ; rw [eval_trim, eval_map_smulQ]

theorem eval_map_mul (c : QMod) (p : PolyQMod) (r : RatQ) :
    eval (p.map (QMod.mul c)) r = QMod.mul c (eval p r) := by
  induction p with
  | nil => exact (QMod.mul_zero c).symm
  | cons a pt ih =>
    unfold List.map eval
    rw [ih, QMod.left_distrib, QMod.smulQ_mul_right]

theorem eval_smulQMod (c : QMod) (p : PolyQMod) (r : RatQ) :
    eval (smulQMod c p) r = QMod.mul c (eval p r) := by
  unfold smulQMod; rw [eval_trim, eval_map_mul]

theorem eval_neg (p : PolyQMod) (r : RatQ) : eval (neg p) r = QMod.neg (eval p r) := by
  unfold neg; rw [eval_trim]
  induction p with
  | nil =>
    change QMod.zero = QMod.neg QMod.zero
    rw [QMod.neg_eq_smulQ, QMod.smulQ_zero]
  | cons a pt ih =>
    unfold List.map eval
    rw [ih, QMod.neg_add_distrib, QMod.neg_eq_smulQ (eval pt r),
        QMod.neg_eq_smulQ (QMod.smulQ r (eval pt r)), ← QMod.mul_smulQ,
        ← QMod.mul_smulQ, RatQ.mul_comm r (-1)]

theorem eval_sub (p q : PolyQMod) (r : RatQ) : eval (sub p q) r = QMod.sub (eval p r) (eval q r) := by
  unfold sub; rw [eval_add, eval_neg]; rfl

theorem eval_mulRaw (p q : PolyQMod) (r : RatQ) :
    eval (mulRaw p q) r = QMod.mul (eval p r) (eval q r) := by
  induction p with
  | nil => exact (QMod.zero_mul _).symm
  | cons a pt ih =>
    unfold mulRaw
    rw [eval_addRaw, eval_map_mul]
    change QMod.add (QMod.mul a (eval q r)) (QMod.add QMod.zero (QMod.smulQ r (eval (mulRaw pt q) r))) =
        QMod.mul (QMod.add a (QMod.smulQ r (eval pt r))) (eval q r)
    rw [QMod.zero_add, ih, QMod.right_distrib, QMod.smulQ_mul_left]

theorem eval_mul (p q : PolyQMod) (r : RatQ) : eval (mul p q) r = QMod.mul (eval p r) (eval q r) := by
  unfold mul; rw [eval_trim, eval_mulRaw]

theorem eval_pow (p : PolyQMod) (n : Nat) (r : RatQ) :
    eval (pow p n) r = CommQAlg.pow (eval p r) n := by
  induction n with
  | zero => exact eval_one r
  | succ n ih => unfold pow; rw [eval_mul, ih]; rfl

/-- Symbolic `β_k(r) = k·r + (k + 2)/2` as a `PolyQMod`. -/
def betaPoly (k : Nat) : PolyQMod :=
  trim [QMod.smulQ (RatQ.ofFrac ((k + 2 : Nat) : Int) 2) QMod.one, QMod.smulQ (RatQ.ofNat k) QMod.one]

theorem eval_betaPoly (k : Nat) (r : RatQ) :
    eval (betaPoly k) r = QMod.smulQ (betaK r k) QMod.one := by
  unfold betaPoly betaK
  rw [eval_trim]
  simp only [eval]
  rw [QMod.smulQ_zero, QMod.add_zero, ← QMod.mul_smulQ,
      ← QMod.add_smulQ, RatQ.add_comm]

theorem eval_betaPoly_pow (k d : Nat) (r : RatQ) :
    eval (pow (betaPoly k) d) r = QMod.smulQ (betaK r k ^ d) QMod.one := by
  rw [eval_pow, eval_betaPoly]
  induction d with
  | zero =>
    change QMod.one = QMod.smulQ 1 QMod.one
    exact (QMod.one_smulQ QMod.one).symm
  | succ d ih =>
    change QMod.mul (QMod.smulQ (betaK r k) QMod.one) (CommQAlg.pow (QMod.smulQ (betaK r k) QMod.one) d) =
        QMod.smulQ (betaK r k * (betaK r k ^ d)) QMod.one
    rw [ih, QMod.smulQ_mul_left, QMod.one_mul, ← QMod.mul_smulQ]

/-- Sum of a `List PolyQMod`. -/
def sumList : List PolyQMod → PolyQMod
  | [] => zero
  | p :: rest => add p (sumList rest)

/-- Symbolic Master Formula polynomial `masterFormulaPoly k ∈ QMod[r]` for `k = m + 1`,
    computed via `hQMInvPowTrunc` so Lean kernel `decide` reduces in milliseconds! -/
def masterFormulaPoly (k : Nat) : PolyQMod :=
  match k with
  | 0 => one
  | m + 1 =>
      let M := m / 2
      let psis := hQMInvPowTrunc (m + 1) M
      let rec go : Nat → PolyQMod
        | 0 => zero
        | n + 1 =>
            let deg := m - 2 * n
            let term := smulQ (RatQ.inv (RatQ.ofNat ((m + 1) * fact deg)))
              (smulQMod (psis.getD n QMod.zero) (pow (betaPoly (m + 1)) deg))
            add (go n) term
      go (M + 1)

theorem eval_masterFormulaPoly (k : Nat) (r : RatQ) :
    eval (masterFormulaPoly k) r = masterFormula r k := by
  cases k with
  | zero => exact eval_one r
  | succ m =>
    unfold masterFormulaPoly masterFormula
    dsimp only
    let M := m / 2
    let psis := hQMInvPowTrunc (m + 1) M
    have hgo : ∀ n, n ≤ M + 1 →
        eval (masterFormulaPoly.go m psis n) r =
          CommQAlg.finSum n (fun j =>
            QMod.smulQ ((betaK r (m + 1) ^ (m - 2 * j)) * RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))))
              (psiCoeff (m + 1) j)) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hle
        unfold masterFormulaPoly.go
        rw [eval_add, ih (Nat.le_trans (Nat.le_succ n) hle), CommQAlg.finSum_succ]
        apply congrArg (QMod.add _)
        rw [eval_smulQ, eval_smulQMod, eval_betaPoly_pow,
            hQMInvPowTrunc_eq_psiCoeff (m + 1) M n (Nat.le_of_succ_le_succ hle),
            QMod.smulQ_mul_right, QMod.mul_one, ← QMod.mul_smulQ, RatQ.mul_comm]
    exact hgo (M + 1) (Nat.le_refl (M + 1))

end PolyQMod

end Quasimodular

end AllRFussCatalan
