import QldpcHook.Averaging
import QldpcHook.Subgroup

/-!
# Two-block codes: bicycle codes, bivariate bicycle codes and the gross code

A `1 × 1` lifted product is a two-block group code with `H_X = [A | B]` and `H_Z = [Bᵀ | Aᵀ]`.  Over a
commutative group this is a generalized bicycle code, and over `ℤ_ℓ × ℤ_m` a bivariate bicycle code.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

section
variable {G : Type} [FinGrp G] [DecidableEq G] {m n : Nat}

/-- The `1 × 1` matrix with entry `a₀ + a₁ + …`. -/
def poly (a : Fin m → G) : Proto 1 1 m G := ⟨fun _ => 0, fun _ => 0, a⟩

/-- The two-block code of two elements of the group algebra. -/
abbrev bicycle (a : Fin m → G) (b : Fin n → G) : Tanner (Gate 1 1 m 1 1 n × G) (Chk 1 1 1 1 × G) (Dat 1 1 1 1 × G) :=
  lp (poly a) (poly b)

omit [FinGrp G] [DecidableEq G] in
theorem poly_regular (a : Fin m → G) : Regular (poly a) m := by
  have h : ∀ i : Fin 1, (sum (fins m) fun _ => ind (decide ((0 : Fin 1) = i))) = m := by
    intro i
    rw [show decide ((0 : Fin 1) = i) = true from decide_eq_true
      ((show ∀ x : Fin 1, (0 : Fin 1) = x by decide) i), sum_const, length_fins]
    exact Nat.mul_one m
  exact ⟨h, h⟩

omit [FinGrp G] [DecidableEq G] in
theorem poly_colours (a : Fin m → G) : Colours (poly a) (fun s : Fin m => s) := fun _ _ h _ => h

/-- The `m n` products `a_s b_t` are pairwise different. -/
def DistinctProducts (a : Fin m → G) (b : Fin n → G) : Prop :=
  ∀ s t s' t', a s * b t = a s' * b t' → s = s' ∧ t = t'

omit [DecidableEq G] in
theorem squareFree_of_distinct (hG : ∀ x y : G, x * y = y * x) {a : Fin m → G} {b : Fin n → G}
    (h : DistinctProducts a b) : SquareFree (poly a) (poly b) := by
  intro s t s' t' g _ _ _ _ he
  have he : a s * g * b t = a s' * g * b t' := he
  rw [hG (a s), hG (a s'), assoc, assoc] at he
  exact h s t s' t' (mul_left_cancel he)

/-- **Exact depth of two-block codes over any finite group.**  If no two pairs `(s, t)` join the same pair of
checks, a collision-free commuting schedule of depth `D`, of any kind, exists exactly when
`m + n + (m n mod 2) ≤ D`. -/
theorem two_block_exact_depth {a : Fin m → G} {b : Fin n → G} (hf : SquareFree (poly a) (poly b)) (D : Nat) :
    Schedulable (bicycle a b) D ↔ m + n + m * n % 2 ≤ D :=
  lp_exact_depth (by decide) (by decide) (poly_regular a) (poly_regular b) hf (poly_colours a) (poly_colours b) D

/-- **Generalized bicycle codes.**  The same over a commutative group with distinct products `a_s b_t`. -/
theorem bicycle_exact_depth (hG : ∀ x y : G, x * y = y * x) {a : Fin m → G} {b : Fin n → G}
    (h : DistinctProducts a b) (D : Nat) : Schedulable (bicycle a b) D ↔ m + n + m * n % 2 ≤ D :=
  two_block_exact_depth (squareFree_of_distinct hG h) D

/-! ### Block-ordered checks -/

/-- X-checks first do `A`, then `B`; Z-checks start with `Bᵀ` when the X-checks reach `B`, then do `Aᵀ`. -/
def seqSched (m n : Nat) : Lab m n → Nat
  | .xl s => s.val
  | .xr t => m + t.val
  | .zl t => m + t.val
  | .zr s => m + n + s.val

theorem seqSched_ok (m n : Nat) : LabProper (seqSched m n) ∧ Depth (seqSched m n) (m + n + m) ∧
    Paired (seqSched m n) := by
  have l1 : ∀ (s : Fin m) (t : Fin n), s.val < m + t.val := fun s t =>
    Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right _ _)
  have l2 : ∀ (s : Fin m) (t : Fin n), m + t.val < m + n + s.val := fun s t =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt m) (Nat.le_add_right _ _)
  refine ⟨⟨fun _ _ h => Fin.ext h, fun _ _ h => Fin.ext (Nat.add_left_cancel h),
    fun _ _ h => Fin.ext (Nat.add_left_cancel h), fun _ _ h => Fin.ext (Nat.add_left_cancel h),
    fun s t => Nat.ne_of_lt (l1 s t), fun s t => (Nat.ne_of_lt (l2 s t)).symm, fun s t => Nat.ne_of_lt (l1 s t),
    fun s t => (Nat.ne_of_lt (l2 s t)).symm⟩, fun e => ?_, fun s t => ⟨fun _ => l2 s t, fun _ => l1 s t⟩⟩
  cases e with
  | xl s => exact Nat.lt_of_lt_of_le s.isLt (Nat.le_add_left _ _)
  | xr t => exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt m) (Nat.le_add_right _ _)
  | zl t => exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt m) (Nat.le_add_right _ _)
  | zr s => exact Nat.add_lt_add_left s.isLt _

/-- **The price of block order.**  Let `A` have two terms, let `B` have `n ≥ 2` terms, and let no two squares
join the same checks.  Depth `D` allows a commuting schedule in which some X-check does all of one block before
the other if and only if `D ≥ n + 4`, two rounds more than the least depth `n + 2`.  At depth `n + 4` every
check can be block-ordered at once. -/
theorem block_order_exact {a : Fin 2 → G} {b : Fin n → G} (hn : 2 ≤ n) (hf : SquareFree (poly a) (poly b)) (D : Nat) :
    ((∃ σ, (bicycle a b).Proper σ ∧ Depth σ D ∧ (bicycle a b).Commutes σ ∧ ∃ i k g, XBlock (poly a) (poly b) σ i k g) ↔
      2 + n + 2 ≤ D) ∧
    (2 + n + 2 ≤ D → ∃ σ, (bicycle a b).Proper σ ∧ Depth σ D ∧ (bicycle a b).Commutes σ ∧
      (∀ i k g, XBlock (poly a) (poly b) σ i k g) ∧ ∀ j l g, ZBlock (poly a) (poly b) σ j l g) := by
  have suf : 2 + n + 2 ≤ D → ∃ σ, (bicycle a b).Proper σ ∧ Depth σ D ∧ (bicycle a b).Commutes σ ∧
      (∀ i k g, XBlock (poly a) (poly b) σ i k g) ∧ ∀ j l g, ZBlock (poly a) (poly b) σ j l g := by
    intro h
    obtain ⟨h1, h2, h3⟩ := seqSched_ok 2 n
    obtain ⟨g1, g2, g3⟩ := colour_schedule (poly_colours a) (poly_colours b) h1 h2 h3
    refine ⟨_, g1, Depth.mono g2 h, g3, fun i k g => Or.inl fun s t _ _ => ?_, fun j l g => Or.inr fun s t _ _ => ?_⟩
    · exact Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt 2) (Nat.le_add_right _ _)
  refine ⟨⟨?_, fun h => ?_⟩, suf⟩
  · rintro ⟨σ, h1, h2, h3, i, k, g, h4⟩
    exact block_order_depth (poly_regular a) (poly_regular b) (Nat.le_refl 2) hn (paired_of_commutes hf h3) h1 h2
      (Or.inl ⟨i, k, g, h4⟩)
  · obtain ⟨σ, h1, h2, h3, h4, _⟩ := suf h
    exact ⟨σ, h1, h2, h3, 0, 0, one, h4 _ _ _⟩

/-! ### Weight four: every shallow schedule has mixed hooks -/

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- Finite check: if neither pair comes entirely before the other, the last two gates are one of each. -/
theorem mixed_cut : ∀ x0 x1 y0 y1 : Fin 5, x0 ≠ x1 → x0 ≠ y0 → x0 ≠ y1 → x1 ≠ y0 → x1 ≠ y1 → y0 ≠ y1 →
    ¬ (x0 < y0 ∧ x0 < y1 ∧ x1 < y0 ∧ x1 < y1) → ¬ (y0 < x0 ∧ y1 < x0 ∧ y0 < x1 ∧ y1 < x1) →
    ∃ (t : Fin 5) (i j : Fin 2), (t.val ≤ x0.val ↔ 0 = i) ∧ (t.val ≤ x1.val ↔ 1 = i) ∧
      (t.val ≤ y0.val ↔ 0 = j) ∧ (t.val ≤ y1.val ↔ 1 = j) := by decide +kernel

theorem mixed_cut_fun {f h : Fin 2 → Nat} (hf : ∀ s, f s < 5) (hh : ∀ s, h s < 5) (h1 : f 0 ≠ f 1) (h2 : h 0 ≠ h 1)
    (h3 : ∀ s t, f s ≠ h t) (h4 : ¬ ∀ s t, f s < h t) (h5 : ¬ ∀ s t, h t < f s) :
    ∃ t i j, (∀ s, t ≤ f s ↔ s = i) ∧ ∀ s, t ≤ h s ↔ s = j := by
  have ne : ∀ {p r : Fin 5}, p.val ≠ r.val → p ≠ r := fun h he => h (congrArg Fin.val he)
  have two : ∀ {P : Fin 2 → Prop}, P 0 → P 1 → ∀ s, P s := fun a b s => by
    rcases (show ∀ s : Fin 2, s = 0 ∨ s = 1 by decide) s with rfl | rfl
    · exact a
    · exact b
  obtain ⟨t, i, j, g1, g2, g3, g4⟩ := mixed_cut ⟨f 0, hf 0⟩ ⟨f 1, hf 1⟩ ⟨h 0, hh 0⟩ ⟨h 1, hh 1⟩ (ne h1)
    (ne (h3 0 0)) (ne (h3 0 1)) (ne (h3 1 0)) (ne (h3 1 1)) (ne h2)
    (fun g => h4 (two (two g.1 g.2.1) (two g.2.2.1 g.2.2.2)))
    (fun g => h5 (two (two g.1 g.2.1) (two g.2.2.1 g.2.2.2)))
  exact ⟨t.val, i, j, two g1 g2, two g3 g4⟩

/-- **Mixed hooks.**  In a two-block code with two and two terms and no colliding squares, over any finite
group, every commuting schedule of depth at most five has at every check a round after which exactly one
gate of each block is left. -/
theorem mixed_hook {a b : Fin 2 → G} (hf : SquareFree (poly a) (poly b)) {σ : Gate 1 1 2 1 1 2 × G → Nat} {D : Nat}
    (hp : (bicycle a b).Proper σ) (hD : Depth σ D) (h5 : D ≤ 5) (hc : (bicycle a b).Commutes σ) (g : G) :
    (∃ t i j, (∀ s, t ≤ σ (.xl s 0, g) ↔ s = i) ∧ ∀ s, t ≤ σ (.xr s 0, g) ↔ s = j) ∧
      ∃ t i j, (∀ s, t ≤ σ (.zl s 0, g) ↔ s = i) ∧ ∀ s, t ≤ σ (.zr s 0, g) ↔ s = j := by
  have hq := paired_of_commutes hf hc
  have hD := Depth.mono hD h5
  have hno : ¬ ((∃ i k g, XBlock (poly a) (poly b) σ i k g) ∨ ∃ j l g, ZBlock (poly a) (poly b) σ j l g) := fun h =>
    absurd (block_order_depth (poly_regular a) (poly_regular b) (Nat.le_refl 2) (Nat.le_refl 2) hq hp hD h) (by decide)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · refine mixed_cut_fun (f := fun s => σ (.xl s 0, g)) (h := fun s => σ (.xr s 0, g)) (fun _ => hD _) (fun _ => hD _)
      (hp _ _ (fun h => h01 (Gate.xl.inj (Prod.mk.inj h).1).1) (Or.inl ⟨rfl, rfl⟩))
      (hp _ _ (fun h => h01 (Gate.xr.inj (Prod.mk.inj h).1).1) (Or.inl ⟨rfl, rfl⟩))
      (fun s t => hp _ _ (fun h => by cases (Prod.mk.inj h).1) (Or.inl ⟨rfl, rfl⟩))
      (fun h => hno (Or.inl ⟨0, 0, g, Or.inl fun s t _ _ => h s t⟩))
      (fun h => hno (Or.inl ⟨0, 0, g, Or.inr fun s t _ _ => h s t⟩))
  · refine mixed_cut_fun (f := fun s => σ (.zl s 0, g)) (h := fun s => σ (.zr s 0, g)) (fun _ => hD _) (fun _ => hD _)
      (hp _ _ (fun h => h01 (Gate.zl.inj (Prod.mk.inj h).1).1) (Or.inl ⟨rfl, rfl⟩))
      (hp _ _ (fun h => h01 (Gate.zr.inj (Prod.mk.inj h).1).1) (Or.inl ⟨rfl, rfl⟩))
      (fun s t => hp _ _ (fun h => by cases (Prod.mk.inj h).1) (Or.inl ⟨rfl, rfl⟩))
      (fun h => hno (Or.inr ⟨0, 0, g, Or.inr fun s t _ _ => h t s⟩))
      (fun h => hno (Or.inr ⟨0, 0, g, Or.inl fun s t _ _ => h t s⟩))

end

/-! ### The gross code -/

/-- The group `ℤ₁₂ × ℤ₆`. -/
abbrev GrossGroup : Type := Cyc 11 × Cyc 5

/-- `x^i y^j`. -/
def xy (i j : Nat) : GrossGroup := (.of 11 i, .of 5 j)

/-- `A = x³ + y + y²`. -/
def grossA (s : Fin 3) : GrossGroup := if s = 0 then xy 3 0 else if s = 1 then xy 0 1 else xy 0 2

/-- `B = y³ + x + x²`. -/
def grossB (t : Fin 3) : GrossGroup := if t = 0 then xy 0 3 else if t = 1 then xy 1 0 else xy 2 0

theorem cyc_comm {N : Nat} (x y : Cyc N) : x * y = y * x := by
  show Cyc.of N (x.val + y.val) = Cyc.of N (y.val + x.val)
  rw [Nat.add_comm]

theorem gross_comm (x y : GrossGroup) : x * y = y * x := Prod.ext (cyc_comm _ _) (cyc_comm _ _)

theorem gross_distinct : DistinctProducts grossA grossB := by unfold DistinctProducts; decide +kernel

/-- **The gross code needs seven rounds.**  For the code with `H_X = [A | B]`, `A = x³ + y + y²` and
`B = y³ + x + x²` over `ℤ₁₂ × ℤ₆`, collision-free commuting schedules of depth `D` exist exactly for `D ≥ 7`.
So the check weight six is not reached, with or without translation symmetry. -/
theorem gross_depth (D : Nat) : Schedulable (bicycle grossA grossB) D ↔ 7 ≤ D :=
  bicycle_exact_depth gross_comm gross_distinct D

end QldpcHook
