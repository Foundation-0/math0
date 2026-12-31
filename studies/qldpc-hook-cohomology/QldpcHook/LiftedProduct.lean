import QldpcHook.Balance
import QldpcHook.Base.Local

/-!
# Lifted products of two matrices over a group algebra

`A` is an `r × c` matrix and `B` an `r' × c'` matrix, both with entries in `F₂[G]` written as sums of
group elements.  `A` acts on the left and `B` on the right, so `G` need not be commutative.  The check
matrices are `H_X = [A ⊗ I | I ⊗ B]` and `H_Z = [I ⊗ B* | A* ⊗ I]`.  Two-block and bivariate bicycle codes
are the case where both matrices are `1 × 1`; hypergraph products are the case where `G` is trivial.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

/-- An `r × c` matrix over `F₂[G]` with `p` terms: the term `s` is the group element `volt s` in the
entry `(row s, col s)`. -/
structure Proto (r c p : Nat) (G : Type) where
  row : Fin p → Fin r
  col : Fin p → Fin c
  volt : Fin p → G

/-- Gate labels.  `xl s k` and `zr s l` come from the term `s` of `A`; `xr t i` and `zl t j` come from the
term `t` of `B`. -/
inductive Gate (r c p r' c' q : Nat) : Type
  | xl (s : Fin p) (k : Fin r')
  | xr (t : Fin q) (i : Fin r)
  | zl (t : Fin q) (j : Fin c)
  | zr (s : Fin p) (l : Fin c')
  deriving DecidableEq

section
variable {r c p r' c' q : Nat}

/-- All gate labels. -/
def gates (r c p r' c' q : Nat) : List (Gate r c p r' c' q) :=
  (pairs (fins p) (fins r')).map (fun x => .xl x.1 x.2) ++
    ((pairs (fins q) (fins r)).map (fun x => .xr x.1 x.2) ++
      ((pairs (fins q) (fins c)).map (fun x => .zl x.1 x.2) ++
        (pairs (fins p) (fins c')).map (fun x => .zr x.1 x.2)))

theorem mem_gates (e : Gate r c p r' c' q) : e ∈ gates r c p r' c' q := by
  unfold gates
  rw [List.mem_append, List.mem_append, List.mem_append]
  cases e with
  | xl s k => exact Or.inl (List.mem_map.mpr ⟨(s, k), mem_pairs.mpr ⟨mem_fins _, mem_fins _⟩, rfl⟩)
  | xr t i => exact Or.inr (Or.inl (List.mem_map.mpr ⟨(t, i), mem_pairs.mpr ⟨mem_fins _, mem_fins _⟩, rfl⟩))
  | zl t j =>
    exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨(t, j), mem_pairs.mpr ⟨mem_fins _, mem_fins _⟩, rfl⟩)))
  | zr s l =>
    exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨(s, l), mem_pairs.mpr ⟨mem_fins _, mem_fins _⟩, rfl⟩)))

theorem nodup_gates (r c p r' c' q : Nat) : (gates r c p r' c' q).Nodup := by
  have np : ∀ a b : Nat, (pairs (fins a) (fins b)).Nodup := fun a b => nodup_pairs (nodup_fins a) (nodup_fins b)
  unfold gates
  refine nodup_append (nodup_map (np _ _) fun _ _ e => Prod.ext (Gate.xl.inj e).1 (Gate.xl.inj e).2)
    (nodup_append (nodup_map (np _ _) fun _ _ e => Prod.ext (Gate.xr.inj e).1 (Gate.xr.inj e).2)
      (nodup_append (nodup_map (np _ _) fun _ _ e => Prod.ext (Gate.zl.inj e).1 (Gate.zl.inj e).2)
        (nodup_map (np _ _) fun _ _ e => Prod.ext (Gate.zr.inj e).1 (Gate.zr.inj e).2) ?_) ?_) ?_
  all_goals
    intro e h1 h2
    simp only [List.mem_append, List.mem_map] at h1 h2
    obtain ⟨i, _, rfl⟩ := h1
  · obtain ⟨j, _, h⟩ := h2; cases h
  · rcases h2 with ⟨j, _, h⟩ | ⟨j, _, h⟩ <;> cases h
  · rcases h2 with ⟨j, _, h⟩ | ⟨j, _, h⟩ | ⟨j, _, h⟩ <;> cases h

/-- Checks: X-checks `(i, k)` and Z-checks `(j, l)`. -/
abbrev Chk (r c r' c' : Nat) : Type := (Fin r × Fin r') ⊕ (Fin c × Fin c')

/-- Data qubits: left block `(j, k)` and right block `(i, l)`. -/
abbrev Dat (r c r' c' : Nat) : Type := (Fin c × Fin r') ⊕ (Fin r × Fin c')

variable {G : Type} [FinGrp G] [DecidableEq G]

/-- The Tanner graph of the lifted product.  The edge `(e, g)` is the gate with label `e` at the check
copy numbered `g`. -/
def lp (A : Proto r c p G) (B : Proto r' c' q G) :
    Tanner (Gate r c p r' c' q × G) (Chk r c r' c' × G) (Dat r c r' c' × G) where
  kind := fun x => match x.1 with
    | .xl _ _ => true
    | .xr _ _ => true
    | .zl _ _ => false
    | .zr _ _ => false
  chk := fun x => match x.1 with
    | .xl s k => (.inl (A.row s, k), x.2)
    | .xr t i => (.inl (i, B.row t), x.2)
    | .zl t j => (.inr (j, B.col t), x.2)
    | .zr s l => (.inr (A.col s, l), x.2)
  qub := fun x => match x.1 with
    | .xl s k => (.inl (A.col s, k), A.volt s * x.2)
    | .xr t i => (.inr (i, B.col t), x.2 * B.volt t)
    | .zl t j => (.inl (j, B.row t), x.2 * (B.volt t)⁻¹ᵍ)
    | .zr s l => (.inr (A.row s, l), (A.volt s)⁻¹ᵍ * x.2)
  elems := pairs (gates r c p r' c' q) FinGrp.elems
  nodup := nodup_pairs (nodup_gates ..) FinGrp.nodup
  complete := fun _ => mem_pairs.mpr ⟨mem_gates _, FinGrp.complete _⟩

/-! ## Squares

A term `s` of `A`, a term `t` of `B` and a group element `g` give an X-check copy `g` and a Z-check copy
`a_s g b_t` that share one left and one right data qubit. -/

/-- The number `a_s g b_t` of the Z-check copy in the square `(s, t, g)`. -/
def far (A : Proto r c p G) (B : Proto r' c' q G) (s : Fin p) (t : Fin q) (g : G) : G :=
  A.volt s * g * B.volt t

/-- The two paths of a square: through the left data qubit (`true`) or the right one (`false`). -/
def corner (A : Proto r c p G) (B : Proto r' c' q G) (y : Bool × (Fin p × Fin q) × G) :
    (Gate r c p r' c' q × G) × (Gate r c p r' c' q × G) :=
  if y.1 = true then ((.xl y.2.1.1 (B.row y.2.1.2), y.2.2), (.zl y.2.1.2 (A.col y.2.1.1), far A B y.2.1.1 y.2.1.2 y.2.2))
  else ((.xr y.2.1.2 (A.row y.2.1.1), y.2.2), (.zr y.2.1.1 (B.col y.2.1.2), far A B y.2.1.1 y.2.1.2 y.2.2))

/-- The square `(s, t, g)` joins the X-check `x` and the Z-check `z`. -/
def joins (A : Proto r c p G) (B : Proto r' c' q G) (x z : Chk r c r' c' × G) (y : (Fin p × Fin q) × G) : Bool :=
  decide ((Sum.inl (A.row y.1.1, B.row y.1.2), y.2) = x) &&
    decide ((Sum.inr (A.col y.1.1, B.col y.1.2), far A B y.1.1 y.1.2 y.2) = z)

theorem corner_inj (A : Proto r c p G) (B : Proto r' c' q G) (y y' : Bool × (Fin p × Fin q) × G)
    (h : corner A B y = corner A B y') : y = y' := by
  obtain ⟨b, ⟨s, t⟩, g⟩ := y
  obtain ⟨b', ⟨s', t'⟩, g'⟩ := y'
  cases b <;> cases b'
  · have h1 := (Prod.mk.inj (Prod.mk.inj h).1)
    have h2 := (Prod.mk.inj (Prod.mk.inj h).2)
    have e1 : t = t' := (Gate.xr.inj h1.1).1
    have e2 : s = s' := (Gate.zr.inj h2.1).1
    have e3 : g = g' := h1.2
    rw [e1, e2, e3]
  · exact absurd (Prod.mk.inj (Prod.mk.inj h).1).1 (fun h => by cases h)
  · exact absurd (Prod.mk.inj (Prod.mk.inj h).1).1 (fun h => by cases h)
  · have h1 := (Prod.mk.inj (Prod.mk.inj h).1)
    have h2 := (Prod.mk.inj (Prod.mk.inj h).2)
    have e1 : s = s' := (Gate.xl.inj h1.1).1
    have e2 : t = t' := (Gate.zl.inj h2.1).1
    have e3 : g = g' := h1.2
    rw [e1, e2, e3]

/-- The two-step paths of the lifted product are the corners of its squares. -/
theorem path_iff_corner (A : Proto r c p G) (B : Proto r' c' q G) (x z : Chk r c r' c' × G)
    (e f : Gate r c p r' c' q × G) : (lp A B).path x z e f = true ↔
      ∃ y : Bool × (Fin p × Fin q) × G, corner A B y = (e, f) ∧ joins A B x z y.2 = true := by
  rw [Tanner.path_iff]
  unfold joins
  simp only [Bool.and_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨e, g⟩ := e
    obtain ⟨f, h⟩ := f
    cases e with
    | zl => exact absurd (show false = true from h1) (by decide)
    | zr => exact absurd (show false = true from h1) (by decide)
    | xl s k => cases f with
      | xl => exact absurd (show true = false from h2) (by decide)
      | xr => exact absurd (show true = false from h2) (by decide)
      | zr => exact absurd (Prod.mk.inj h5).1 (fun h => by cases h)
      | zl t j =>
        have h5 : ((Sum.inl (A.col s, k), A.volt s * g) : Dat r c r' c' × G) =
          (Sum.inl (j, B.row t), h * (B.volt t)⁻¹ᵍ) := h5
        have a := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj h5).1)
        have b := eq_mul_inv_iff.mp (Prod.mk.inj h5).2
        obtain ⟨rfl, rfl⟩ := a
        subst b
        exact ⟨(true, (s, t), g), rfl, h3, h4⟩
    | xr t i => cases f with
      | xl => exact absurd (show true = false from h2) (by decide)
      | xr => exact absurd (show true = false from h2) (by decide)
      | zl => exact absurd (Prod.mk.inj h5).1 (fun h => by cases h)
      | zr s l =>
        have h5 : ((Sum.inr (i, B.col t), g * B.volt t) : Dat r c r' c' × G) =
          (Sum.inr (A.row s, l), (A.volt s)⁻¹ᵍ * h) := h5
        have a := Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h5).1)
        have b := eq_inv_mul_iff.mp (Prod.mk.inj h5).2
        obtain ⟨rfl, rfl⟩ := a
        rw [← assoc] at b
        subst b
        exact ⟨(false, (s, t), g), rfl, h3, h4⟩
  · rintro ⟨⟨b, ⟨s, t⟩, g⟩, h, h1, h2⟩
    cases b
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨rfl, rfl, h1, h2, Prod.ext rfl ?_⟩
      show g * B.volt t = (A.volt s)⁻¹ᵍ * (A.volt s * g * B.volt t)
      rw [assoc, inv_mul_cancel]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨rfl, rfl, h1, h2, Prod.ext rfl ?_⟩
      show A.volt s * g = A.volt s * g * B.volt t * (B.volt t)⁻¹ᵍ
      rw [mul_inv_cancel_right]

/-- Counting through an injective parametrisation. -/
theorem sum_param {α β : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) (cl : ∀ a, a ∈ l) {m : List β}
    (hm : m.Nodup) (cm : ∀ b, b ∈ m) (φ : β → α) (hφ : ∀ b b', φ b = φ b' → b = b') (P : α → Bool) (R : β → Bool)
    (h : ∀ a, P a = true ↔ ∃ b, φ b = a ∧ R b = true) : (sum l fun a => ind (P a)) = sum m fun b => ind (R b) := by
  have e : ∀ b, ind (R b) = sum l fun a => ind (R b && decide (φ b = a)) := fun b => by
    rw [sum_single hl (cl (φ b)), decide_eq_true rfl, Bool.and_true]
    intro a _ ha
    rw [decide_eq_false fun h => ha h.symm, Bool.and_false]; rfl
  rw [sum_ext e, sum_comm]
  refine sum_ext fun a => ?_
  cases hp : P a with
  | true =>
    obtain ⟨b, h1, h2⟩ := (h a).mp hp
    rw [sum_single hm (cm b), h2, decide_eq_true h1]
    · rfl
    · intro b' _ hb
      rw [decide_eq_false fun h => hb (hφ _ _ (h.trans h1.symm)), Bool.and_false]; rfl
  | false =>
    refine (sum_eq_zero fun b _ => ind_false fun hb => ?_).symm
    rw [Bool.and_eq_true_iff, decide_eq_true_iff] at hb
    exact absurd (hp.symm.trans ((h a).mpr ⟨b, hb.2, hb.1⟩)) Bool.false_ne_true

/-- Counting over the paths between two checks is counting over the squares that join them. -/
theorem lp_count (A : Proto r c p G) (B : Proto r' c' q G) (x z : Chk r c r' c' × G)
    (R : Gate r c p r' c' q × G → Gate r c p r' c' q × G → Bool) :
    ((lp A B).count fun e f => (lp A B).path x z e f && R e f) =
      sum (pairs (pairs (fins p) (fins q)) FinGrp.elems) fun y =>
        ind (joins A B x z y && R (corner A B (true, y)).1 (corner A B (true, y)).2) +
        ind (joins A B x z y && R (corner A B (false, y)).1 (corner A B (false, y)).2) := by
  have hm : (pairs [true, false] (pairs (pairs (fins p) (fins q)) (FinGrp.elems (G := G)))).Nodup :=
    nodup_pairs (by decide) (nodup_pairs (nodup_pairs (nodup_fins p) (nodup_fins q)) FinGrp.nodup)
  have cm : ∀ b, b ∈ pairs [true, false] (pairs (pairs (fins p) (fins q)) (FinGrp.elems (G := G))) := fun b =>
    mem_pairs.mpr ⟨by cases b.1 <;> decide,
      mem_pairs.mpr ⟨mem_pairs.mpr ⟨mem_fins _, mem_fins _⟩, FinGrp.complete _⟩⟩
  have h := sum_param (nodup_pairs (lp A B).nodup (lp A B).nodup)
    (fun a => mem_pairs.mpr ⟨(lp A B).complete _, (lp A B).complete _⟩) hm cm (corner A B) (corner_inj A B)
    (fun a => (lp A B).path x z a.1 a.2 && R a.1 a.2)
    (fun b => joins A B x z b.2 && R (corner A B b).1 (corner A B b).2) (fun a => by
      rw [Bool.and_eq_true_iff, path_iff_corner]
      constructor
      · rintro ⟨⟨y, h1, h2⟩, h3⟩
        exact ⟨y, h1, by rw [Bool.and_eq_true_iff, h1]; exact ⟨h2, h3⟩⟩
      · rintro ⟨y, h1, h2⟩
        rw [Bool.and_eq_true_iff, h1] at h2
        exact ⟨⟨y, h1, h2.1⟩, h2.2⟩)
  unfold Tanner.count
  rw [sum_pairs, sum_pairs] at h
  rw [h, sum_add]
  show _ + (_ + 0) = _
  rw [Nat.add_zero]

theorem ind_twice (c : Bool) : (ind c + ind c) % 2 = 0 := by cases c <;> decide

/-- Every lifted product is a CSS code. -/
theorem lp_orth (A : Proto r c p G) (B : Proto r' c' q G) : (lp A B).Orth := by
  intro x z
  have h := lp_count A B x z fun _ _ => true
  simp only [Bool.and_true] at h
  unfold Tanner.overlap
  rw [h]
  exact sum_even fun y _ => ind_twice _

/-- A schedule is *paired* if in every square the left and the right data qubit see the X gate and the Z
gate in the same order. -/
def SquarePaired (A : Proto r c p G) (B : Proto r' c' q G) (σ : Gate r c p r' c' q × G → Nat) : Prop :=
  ∀ s t g, σ (.xl s (B.row t), g) < σ (.zl t (A.col s), far A B s t g) ↔
    σ (.xr t (A.row s), g) < σ (.zr s (B.col t), far A B s t g)

theorem lp_xFirst (A : Proto r c p G) (B : Proto r' c' q G) (σ : Gate r c p r' c' q × G → Nat)
    (x z : Chk r c r' c' × G) : (lp A B).xFirst σ x z =
      sum (pairs (pairs (fins p) (fins q)) FinGrp.elems) fun y =>
        ind (joins A B x z y && decide (σ (.xl y.1.1 (B.row y.1.2), y.2) < σ (.zl y.1.2 (A.col y.1.1), far A B y.1.1 y.1.2 y.2))) +
        ind (joins A B x z y && decide (σ (.xr y.1.2 (A.row y.1.1), y.2) < σ (.zr y.1.1 (B.col y.1.2), far A B y.1.1 y.1.2 y.2))) :=
  lp_count A B x z fun e f => decide (σ e < σ f)

/-- Paired schedules commute, for every group and all matrices. -/
theorem commutes_of_paired {A : Proto r c p G} {B : Proto r' c' q G} {σ : Gate r c p r' c' q × G → Nat}
    (h : SquarePaired A B σ) : (lp A B).Commutes σ := by
  intro x z
  rw [lp_xFirst]
  refine sum_even fun y _ => ?_
  have e : decide (σ (.xl y.1.1 (B.row y.1.2), y.2) < σ (.zl y.1.2 (A.col y.1.1), far A B y.1.1 y.1.2 y.2)) =
      decide (σ (.xr y.1.2 (A.row y.1.1), y.2) < σ (.zr y.1.1 (B.col y.1.2), far A B y.1.1 y.1.2 y.2)) :=
    decide_eq_decide.mpr (h y.1.1 y.1.2 y.2)
  rw [e]
  exact ind_twice _

/-- Two checks are joined by at most one square.  For `1 × 1` matrices over a commutative group this says
that the products `a_s b_t` are pairwise different. -/
def SquareFree (A : Proto r c p G) (B : Proto r' c' q G) : Prop :=
  ∀ s t s' t' g, A.row s = A.row s' → A.col s = A.col s' → B.row t = B.row t' → B.col t = B.col t' →
    far A B s t g = far A B s' t' g → s = s' ∧ t = t'

/-- If no two squares join the same checks, every commuting schedule is paired. -/
theorem paired_of_commutes {A : Proto r c p G} {B : Proto r' c' q G} (hf : SquareFree A B)
    {σ : Gate r c p r' c' q × G → Nat} (hc : (lp A B).Commutes σ) : SquarePaired A B σ := by
  intro s t g
  have h := hc (.inl (A.row s, B.row t), g) (.inr (A.col s, B.col t), far A B s t g)
  rw [lp_xFirst, sum_single (nodup_pairs (nodup_pairs (nodup_fins p) (nodup_fins q)) FinGrp.nodup)
    (a := ((s, t), g)) (mem_pairs.mpr ⟨mem_pairs.mpr ⟨mem_fins _, mem_fins _⟩, FinGrp.complete _⟩)] at h
  · have hj : joins A B (.inl (A.row s, B.row t), g) (.inr (A.col s, B.col t), far A B s t g) ((s, t), g) = true := by
      unfold joins; rw [decide_eq_true rfl, decide_eq_true rfl]; rfl
    rw [hj, Bool.true_and, Bool.true_and] at h
    exact decide_eq_decide.mp ((show ∀ p q : Bool, (ind p + ind q) % 2 = 0 → p = q by decide) _ _ h)
  · rintro ⟨⟨s', t'⟩, g'⟩ _ hne
    have hj : joins A B (.inl (A.row s, B.row t), g) (.inr (A.col s, B.col t), far A B s t g) ((s', t'), g') = false := by
      refine Bool.eq_false_iff.mpr fun h => hne ?_
      unfold joins at h
      rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at h
      have h1 := Prod.mk.inj h.1
      have h2 := Prod.mk.inj h.2
      have h3 := Prod.mk.inj (Sum.inl.inj h1.1)
      have h4 := Prod.mk.inj (Sum.inr.inj h2.1)
      have hg : g' = g := h1.2
      subst hg
      obtain ⟨rfl, rfl⟩ := hf s' t' s t g' h3.1 h4.1 h3.2 h4.2 h2.2
      rfl
    rw [hj]; rfl

/-! ## Label schedules -/

/-- The pairing rule for a schedule that gives every copy of a gate the same round. -/
def LabelPaired (A : Proto r c p G) (B : Proto r' c' q G) (τ : Gate r c p r' c' q → Nat) : Prop :=
  ∀ s t, τ (.xl s (B.row t)) < τ (.zl t (A.col s)) ↔ τ (.xr t (A.row s)) < τ (.zr s (B.col t))

/-- The same matrix shape with other group elements. -/
def Proto.withVolt {H : Type} (A : Proto r c p G) (v : Fin p → H) : Proto r c p H := ⟨A.row, A.col, v⟩

/-- **Label schedules of `r × c` lifted products.**  Fix the positions of the terms of `A` and `B`.  A
label schedule commutes on the lifted product for every finite group and every choice of the group
elements exactly when it is paired.  One cyclic group of order `p q` already decides this. -/
theorem lp_universal_iff {N : Nat} (hN : N + 1 = p * q) (A : Proto r c p G) (B : Proto r' c' q G)
    (τ : Gate r c p r' c' q → Nat) :
    (LabelPaired A B τ ↔ ∀ (H : Type) [FinGrp H] [DecidableEq H] (a : Fin p → H) (b : Fin q → H),
      (lp (A.withVolt a) (B.withVolt b)).Commutes (pull H τ)) ∧
    (LabelPaired A B τ ↔
      (lp (A.withVolt (testA N p)) (B.withVolt (testB N p q))).Commutes (pull (Cyc N) τ)) := by
  have suf : LabelPaired A B τ → ∀ (H : Type) [FinGrp H] [DecidableEq H] (a : Fin p → H) (b : Fin q → H),
      (lp (A.withVolt a) (B.withVolt b)).Commutes (pull H τ) := fun h H _ _ a b =>
    commutes_of_paired fun s t _ => h s t
  have nec : (lp (A.withVolt (testA N p)) (B.withVolt (testB N p q))).Commutes (pull (Cyc N) τ) →
      LabelPaired A B τ := by
    intro h s t
    refine paired_of_commutes (fun s t s' t' g _ _ _ _ he => ?_) h s t (.of N 0)
    have he : testA N p s * g * testB N p q t = testA N p s' * g * testB N p q t' := he
    have e : ∀ (s : Fin p) (t : Fin q), testA N p s * g * testB N p q t = .of N (g.val + (s.val + p * t.val)) := by
      intro s t
      unfold testA testB
      rw [show (Cyc.of N s.val * g : Cyc N) = .of N s.val * .of N g.val by rw [Cyc.of_val], Cyc.mul_of,
        Cyc.mul_of, Nat.add_comm s.val, Nat.add_assoc]
    rw [e, e, ← Cyc.mul_of N g.val (s.val + p * t.val), ← Cyc.mul_of N g.val (s'.val + p * t'.val)] at he
    have hb : ∀ (s : Fin p) (t : Fin q), s.val + p * t.val < N + 1 := fun s t =>
      hN ▸ mixed_lt s.isLt t.isLt
    have h := mixed_radix s.isLt s'.isLt (Cyc.of_inj (hb s t) (hb s' t') (mul_left_cancel he))
    exact ⟨Fin.ext h.1, Fin.ext h.2⟩
  exact ⟨⟨suf, fun h => nec (h _ _ _)⟩, ⟨fun h => suf h _ _ _, nec⟩⟩

/-- A colouring of the terms of a matrix with `m` colours in which terms in one row, or in one column,
have different colours.  Kőnig's theorem gives one whenever rows and columns have at most `m` terms. -/
def Colours (A : Proto r c p G) {m : Nat} (α : Fin p → Fin m) : Prop :=
  ∀ s s', α s = α s' → A.row s = A.row s' ∨ A.col s = A.col s' → s = s'

/-- A two-block label schedule, applied to the colours of the terms. -/
def colourLabel {m n : Nat} (α : Fin p → Fin m) (β : Fin q → Fin n) (τ : Lab m n → Nat) : Gate r c p r' c' q → Nat
  | .xl s _ => τ (.xl (α s))
  | .xr t _ => τ (.xr (β t))
  | .zl t _ => τ (.zl (β t))
  | .zr s _ => τ (.zr (α s))

/-- **From `1 × 1` to `r × c`.**  A collision-free paired schedule for two-block codes with `m` and `n`
terms gives a collision-free commuting schedule of the same depth for every lifted product of matrices
whose terms are coloured with `m` and `n` colours. -/
theorem colour_schedule {m n D : Nat} {A : Proto r c p G} {B : Proto r' c' q G} {α : Fin p → Fin m}
    {β : Fin q → Fin n} (hα : Colours A α) (hβ : Colours B β) {τ : Lab m n → Nat} (hp : LabProper τ)
    (hD : Depth τ D) (hq : Paired τ) :
    (lp A B).Proper (pull G (colourLabel α β τ)) ∧ Depth (pull G (colourLabel (r := r) (c := c) (r' := r') (c' := c') α β τ)) D ∧
      (lp A B).Commutes (pull G (colourLabel α β τ)) := by
  refine ⟨?_, fun x => ?_, commutes_of_paired fun s t g => hq (α s) (β t)⟩
  · rintro ⟨e, g⟩ ⟨f, h⟩ hne ht
    show colourLabel α β τ e ≠ colourLabel α β τ f
    cases e with
    | xl s k => cases f with
      | xl s' k' =>
        intro he
        have hs := hp.xl _ _ he
        rcases ht with ⟨_, h1⟩ | h1
        · have h2 := Prod.mk.inj h1
          have h3 := Prod.mk.inj (Sum.inl.inj h2.1)
          obtain rfl := hα s s' hs (Or.inl h3.1)
          exact hne (Prod.ext (congrArg (Gate.xl s) h3.2) h2.2)
        · have h2 := Prod.mk.inj h1
          have h3 := Prod.mk.inj (Sum.inl.inj h2.1)
          obtain rfl := hα s s' hs (Or.inr h3.1)
          exact hne (Prod.ext (congrArg (Gate.xl s) h3.2) (mul_left_cancel h2.2))
      | xr t i => exact hp.checkX _ _
      | zl t j => exact hp.qubitL _ _
      | zr s' l =>
        rcases ht with ⟨h1, _⟩ | h1
        · exact absurd (show true = false from h1) (by decide)
        · exact absurd (Prod.mk.inj h1).1 (fun h => by cases h)
    | xr t i => cases f with
      | xl s k => exact (hp.checkX _ _).symm
      | xr t' i' =>
        intro he
        have hs := hp.xr _ _ he
        rcases ht with ⟨_, h1⟩ | h1
        · have h2 := Prod.mk.inj h1
          have h3 := Prod.mk.inj (Sum.inl.inj h2.1)
          obtain rfl := hβ t t' hs (Or.inl h3.2)
          exact hne (Prod.ext (congrArg (Gate.xr t) h3.1) h2.2)
        · have h2 := Prod.mk.inj h1
          have h3 := Prod.mk.inj (Sum.inr.inj h2.1)
          obtain rfl := hβ t t' hs (Or.inr h3.2)
          exact hne (Prod.ext (congrArg (Gate.xr t) h3.1) (mul_right_cancel h2.2))
      | zl t' j =>
        rcases ht with ⟨h1, _⟩ | h1
        · exact absurd (show true = false from h1) (by decide)
        · exact absurd (Prod.mk.inj h1).1 (fun h => by cases h)
      | zr s l => exact (hp.qubitR _ _).symm
    | zl t j => cases f with
      | xl s k => exact (hp.qubitL _ _).symm
      | xr t' i =>
        rcases ht with ⟨h1, _⟩ | h1
        · exact absurd (show false = true from h1) (by decide)
        · exact absurd (Prod.mk.inj h1).1 (fun h => by cases h)
      | zl t' j' =>
        intro he
        have hs := hp.zl _ _ he
        rcases ht with ⟨_, h1⟩ | h1
        · have h2 := Prod.mk.inj h1
          have h3 := Prod.mk.inj (Sum.inr.inj h2.1)
          obtain rfl := hβ t t' hs (Or.inr h3.2)
          exact hne (Prod.ext (congrArg (Gate.zl t) h3.1) h2.2)
        · have h2 := Prod.mk.inj h1
          have h3 := Prod.mk.inj (Sum.inl.inj h2.1)
          obtain rfl := hβ t t' hs (Or.inl h3.2)
          exact hne (Prod.ext (congrArg (Gate.zl t) h3.1) (mul_right_cancel h2.2))
      | zr s l => exact (hp.checkZ _ _).symm
    | zr s l => cases f with
      | xl s' k =>
        rcases ht with ⟨h1, _⟩ | h1
        · exact absurd (show false = true from h1) (by decide)
        · exact absurd (Prod.mk.inj h1).1 (fun h => by cases h)
      | xr t i => exact hp.qubitR _ _
      | zl t j => exact hp.checkZ _ _
      | zr s' l' =>
        intro he
        have hs := hp.zr _ _ he
        rcases ht with ⟨_, h1⟩ | h1
        · have h2 := Prod.mk.inj h1
          have h3 := Prod.mk.inj (Sum.inr.inj h2.1)
          obtain rfl := hα s s' hs (Or.inr h3.1)
          exact hne (Prod.ext (congrArg (Gate.zr s) h3.2) h2.2)
        · have h2 := Prod.mk.inj h1
          have h3 := Prod.mk.inj (Sum.inr.inj h2.1)
          obtain rfl := hα s s' hs (Or.inl h3.1)
          exact hne (Prod.ext (congrArg (Gate.zr s) h3.2) (mul_left_cancel h2.2))
  · obtain ⟨e, g⟩ := x
    cases e <;> exact hD _

end

end QldpcHook
