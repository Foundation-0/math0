import Mathlib

-- uncompiled_source
namespace Keystone

structure GQTS (X A U O R : Type) where
  controls : Finite X
  actions : Finite A
  src : X
  goal : X
  live : X → A → Prop
  step : X → A → X
  d : X → ℚ
  delta : X → A → ℚ
  fee : X → A → ℚ
  price : X → ℚ
  origin : U
  base : U → ℚ
  pair : U → U → ℚ
  P : X → U → ℚ
  D : X → U → ℚ
  gamma : ℚ
  op : X → A → U → U
  adj : X → A → U → U
  obs : X → O
  guard : X → A → Prop
  save : X → A → U → R
  undo : A → R → X × U → X × U

namespace GQTS
variable {X A U O R : Type} (q : GQTS X A U O R)

def valid : X → List A → Prop
  | _, [] => True
  | x, a :: w => q.live x a ∧ valid (q.step x a) w

def stop : X → List A → X
  | x, [] => x
  | x, a :: w => stop (q.step x a) w

def total (f : X → A → ℚ) : X → List A → ℚ
  | _, [] => 0
  | x, a :: w => f x a + total f (q.step x a) w

def push : X → List A → U → U
  | _, [], u => u
  | x, a :: w, u => push (q.step x a) w (q.op x a u)

def pull : X → List A → U → U
  | _, [], v => v
  | x, a :: w, v => q.adj x a (pull (q.step x a) w v)

def armed : X → List A → Prop
  | _, [] => True
  | x, a :: w => q.guard x a ∧ armed (q.step x a) w

def journal : X → List A → U → List (A × R)
  | _, [], _ => []
  | x, a :: w, u => (a, q.save x a u) :: journal (q.step x a) w (q.op x a u)

def rewind (l : List (A × R)) (z : X × U) : X × U :=
  l.foldr (fun ar state => q.undo ar.1 ar.2 state) z

def tight : X → List A → Prop
  | _, [] => True
  | x, a :: w => q.price (q.step x a) = q.price x + q.fee x a ∧
      tight (q.step x a) w

def threshold : ℚ := q.price q.goal - q.price q.src

def feasible (b : ℚ) : Prop :=
  ∃ w, q.valid q.src w ∧ q.stop q.src w = q.goal ∧ q.total q.fee q.src w ≤ b

structure A1 : Prop where
  barrier : ∀ x, 0 ≤ q.d x
  local_eq : ∀ x a, q.live x a → q.d (q.step x a) = q.d x + q.delta x a

structure A2 : Prop where
  positive : 0 < q.gamma
  nonneg : ∀ u, 0 ≤ q.base u
  definite : ∀ u, q.base u = 0 ↔ u = q.origin
  bounds : ∀ x u, q.base u ≤ q.P x u ∧ q.P x u ≤ q.gamma * q.base u
  young : ∀ x u v, 2 * q.pair u v ≤ q.P x u + q.D x v
  contact : ∀ x v, ∃ u, 2 * q.pair u v = q.P x u + q.D x v
  transpose : ∀ x a, q.live x a → ∀ u v, q.pair (q.op x a u) v = q.pair u (q.adj x a v)
  schur : ∀ x a, q.live x a → ∀ u, q.P (q.step x a) (q.op x a u) ≤ q.P x u

structure A3 : Prop where
  readout : ∀ x y, q.obs x = q.obs y → q.d x = q.d y ∧ (x = q.goal ↔ y = q.goal)
  enabled : ∀ x y, q.obs x = q.obs y → ∀ a, q.live x a ↔ q.live y a
  square : ∀ x y, q.obs x = q.obs y → ∀ a, q.live x a →
    q.obs (q.step x a) = q.obs (q.step y a) ∧ q.fee x a = q.fee y a ∧
    (q.guard x a ↔ q.guard y a)
  recover : ∀ x a, q.live x a → q.guard x a → ∀ u,
    q.undo a (q.save x a u) (q.step x a, q.op x a u) = (x, u)

structure A4 : Prop where
  dual : ∀ x a, q.live x a → q.price (q.step x a) ≤ q.price x + q.fee x a
  path : ∃ w, q.valid q.src w ∧ q.stop q.src w = q.goal ∧ q.tight q.src w

theorem balance (h : q.A1) (x : X) (w : List A) (hw : q.valid x w) :
    q.d (q.stop x w) = q.d x + q.total q.delta x w := by
  induction w generalizing x with
  | nil => simp [stop, total]
  | cons a w ih =>
    change q.live x a ∧ q.valid (q.step x a) w at hw
    simp only [stop, total, ih _ hw.2, h.local_eq x a hw.1, add_assoc]

theorem cycle_zero (h : q.A1) (x : X) (w : List A) (hw : q.valid x w)
    (hc : q.stop x w = x) : q.total q.delta x w = 0 := by
  have e := q.balance h x w hw
  rw [hc] at e
  linarith

theorem dual_step (h : q.A2) (x : X) (a : A) (ha : q.live x a) (v : U) :
    q.D x (q.adj x a v) ≤ q.D (q.step x a) v := by
  obtain ⟨u, hu⟩ := h.contact x (q.adj x a v)
  rw [← h.transpose x a ha u v] at hu
  linarith [h.young (q.step x a) (q.op x a u) v, h.schur x a ha u]

theorem two_sided (h : q.A2) (x : X) (w : List A) (hw : q.valid x w) (u v : U) :
    q.P (q.stop x w) (q.push x w u) ≤ q.P x u ∧
    q.D x (q.pull x w v) ≤ q.D (q.stop x w) v := by
  induction w generalizing x u with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons a w ih =>
    change q.live x a ∧ q.valid (q.step x a) w at hw
    obtain ⟨hp, hd⟩ := ih (x := q.step x a) (u := q.op x a u) hw.2
    exact ⟨hp.trans (h.schur x a hw.1 u), (q.dual_step h x a hw.1 _).trans hd⟩

def exposed : Prop :=
  ∃ x a u, q.live x a ∧ 0 < q.base u ∧ q.P x u = q.gamma * q.base u ∧
    q.P (q.step x a) (q.op x a u) = q.P x u ∧
    q.P (q.step x a) (q.op x a u) = q.base (q.op x a u)

theorem sharp_uniform (h : q.A2) (hc : q.exposed) (b : ℚ) :
    (∀ x w, q.valid x w → ∀ u, q.base (q.push x w u) ≤ b * q.base u) ↔
      q.gamma ≤ b := by
  constructor
  · intro hb
    obtain ⟨x, a, u, ha, hu, hin, hs, hout⟩ := hc
    have p := hb x [a] ⟨ha, trivial⟩ u
    change q.base (q.op x a u) ≤ b * q.base u at p
    rw [← hout, hs, hin] at p
    by_contra! hlt
    exact (not_lt_of_ge p) (mul_lt_mul_of_pos_right hlt hu)
  · intro hb x w hw u
    have p := (q.two_sided h x w hw u u).1
    exact (h.bounds _ _).1.trans (p.trans ((h.bounds _ _).2.trans
      (mul_le_mul_of_nonneg_right hb (h.nonneg u))))

theorem lift_word (h : q.A3) (x y : X) (he : q.obs x = q.obs y)
    (w : List A) (hw : q.valid x w) :
    q.valid y w ∧ q.obs (q.stop x w) = q.obs (q.stop y w) ∧
    q.total q.fee x w = q.total q.fee y w ∧ (q.armed x w ↔ q.armed y w) := by
  induction w generalizing x y with
  | nil => exact ⟨trivial, he, rfl, Iff.rfl⟩
  | cons a w ih =>
    change q.live x a ∧ q.valid (q.step x a) w at hw
    obtain ⟨hs, hf, hg⟩ := h.square x y he a hw.1
    obtain ⟨hl, ho, hc, ht⟩ := ih _ _ hs hw.2
    exact ⟨⟨(h.enabled x y he a).mp hw.1, hl⟩, ho,
      congrArg₂ (· + ·) hf hc, and_congr hg ht⟩

theorem rollback (h : q.A3) (x : X) (w : List A) (hw : q.valid x w)
    (hg : q.armed x w) (u : U) :
    q.rewind (q.journal x w u) (q.stop x w, q.push x w u) = (x, u) := by
  induction w generalizing x u with
  | nil => rfl
  | cons a w ih =>
    change q.live x a ∧ q.valid (q.step x a) w at hw
    change q.guard x a ∧ q.armed (q.step x a) w at hg
    change q.undo a (q.save x a u)
      (q.rewind (q.journal (q.step x a) w (q.op x a u))
        (q.stop (q.step x a) w, q.push (q.step x a) w (q.op x a u))) = _
    rw [ih (x := q.step x a) (u := q.op x a u) hw.2 hg.2, h.recover x a hw.1 hg.1]

theorem global_uniform_conservation (h₁ : q.A1) (h₂ : q.A2) (h₃ : q.A3)
    (x : X) (w : List A) (hw : q.valid x w) (u v : U) :
    q.d (q.stop x w) = q.d x + q.total q.delta x w ∧
    0 ≤ q.d x + q.total q.delta x w ∧
    q.base (q.push x w u) ≤ q.gamma * q.base u ∧
    q.D x (q.pull x w v) ≤ q.D (q.stop x w) v ∧
    (∀ y, q.obs x = q.obs y → q.valid y w ∧ q.d (q.stop x w) = q.d (q.stop y w)) ∧
    (q.armed x w → q.rewind (q.journal x w u) (q.stop x w, q.push x w u) = (x, u)) := by
  have b := q.balance h₁ x w hw
  obtain ⟨p, d⟩ := q.two_sided h₂ x w hw u v
  refine ⟨b, ?_, (h₂.bounds _ _).1.trans (p.trans (h₂.bounds _ _).2), d, ?_,
    fun hg => q.rollback h₃ x w hw hg u⟩
  · rw [← b]
    exact h₁.barrier _
  · intro y hy
    have t := q.lift_word h₃ x y hy w hw
    exact ⟨t.1, (h₃.readout _ _ t.2.1).1⟩

theorem price_bound (h : q.A4) (x : X) (w : List A) (hw : q.valid x w) :
    q.price (q.stop x w) ≤ q.price x + q.total q.fee x w ∧
    (q.price (q.stop x w) = q.price x + q.total q.fee x w ↔ q.tight x w) := by
  induction w generalizing x with
  | nil => simp [stop, total, tight]
  | cons a w ih =>
    change q.live x a ∧ q.valid (q.step x a) w at hw
    obtain ⟨hb, ht⟩ := ih _ hw.2
    have ha := h.dual x a hw.1
    simp only [stop, total, tight, ← ht]
    constructor
    · linarith
    · constructor
      · intro e
        constructor <;> linarith
      · rintro ⟨e, f⟩
        linarith

theorem sharp_threshold (h : q.A4) (b : ℚ) : q.feasible b ↔ q.threshold ≤ b := by
  unfold threshold
  constructor
  · rintro ⟨w, hw, he, hb⟩
    have p := (q.price_bound h _ w hw).1
    rw [he] at p
    linarith
  · intro hb
    obtain ⟨w, hw, he, ht⟩ := h.path
    have p := (q.price_bound h _ w hw).2.mpr ht
    rw [he] at p
    exact ⟨w, hw, he, by linarith⟩

end GQTS

def bit (b : Bool) : ℚ := if b then 1 else 0

def reset (badLedger badGain blind free : Bool) : GQTS Bool Bool ℚ Bool Bool where
  controls := inferInstance
  actions := inferInstance
  src := false
  goal := true
  live := fun _ _ => True
  step := fun _ _ => true
  d := bit
  delta := fun x _ => if badLedger then 1 else 1 - bit x
  fee := fun x a => if free && !a then 0 else 1 - bit x
  price := bit
  origin := 0
  base := fun u => u ^ 2
  pair := (· * ·)
  P := fun _ u => u ^ 2
  D := fun _ u => u ^ 2
  gamma := 1
  op := fun _ _ u => if badGain then 2 * u else u
  adj := fun _ _ u => if badGain then 2 * u else u
  obs := fun x => if blind then false else x
  guard := fun _ _ => True
  save := fun x _ _ => if blind then false else x
  undo := fun _ r z => (r, if badGain then z.2 / 2 else z.2)

theorem reset_A1 (g b f : Bool) : (reset false g b f).A1 := by
  constructor
  · intro x
    cases x <;> norm_num [reset, bit]
  · intro x a _
    cases x <;> norm_num [reset, bit]

theorem reset_A2 (l b f : Bool) : (reset l false b f).A2 := by
  constructor
  · norm_num [reset]
  · exact fun u => sq_nonneg u
  · intro u
    simp [reset]
  · intro x u
    simp [reset]
  · intro x u v
    change 2 * (u * v) ≤ u ^ 2 + v ^ 2
    nlinarith [sq_nonneg (u - v)]
  · intro x v
    refine ⟨v, ?_⟩
    change 2 * (v * v) = v ^ 2 + v ^ 2
    ring
  · exact fun _ _ _ _ _ => rfl
  · exact fun _ _ _ _ => le_rfl

theorem reset_A3 (l g f : Bool) : (reset l g false f).A3 := by
  constructor
  · intro x y e
    change x = y at e
    subst y
    exact ⟨rfl, Iff.rfl⟩
  · exact fun _ _ _ _ => Iff.rfl
  · intro x y e a _
    change x = y at e
    subst y
    exact ⟨rfl, rfl, Iff.rfl⟩
  · intro x a _ _ u
    cases g
    · rfl
    · change (x, 2 * u / 2) = (x, u)
      rw [show (2 : ℚ) * u / 2 = u by ring]

theorem reset_A4 (l g b : Bool) : (reset l g b false).A4 := by
  constructor
  · intro x a _
    cases x <;> cases a <;> norm_num [reset, bit]
  · refine ⟨[true], ?_⟩
    norm_num [reset, bit, GQTS.valid, GQTS.stop, GQTS.tight]

def q1 := reset true false false false
def q2 := reset false true false false
def q3 := reset false false true false
def q4 := reset false false false true

theorem drop_A1_counterexample :
    q1.A2 ∧ q1.A3 ∧ q1.A4 ∧ ¬ q1.A1 ∧ q1.valid true [true] ∧
    q1.stop true [true] = true ∧ q1.total q1.delta true [true] = 1 := by
  refine ⟨reset_A2 true false false, reset_A3 true false false,
    reset_A4 true false false, ?_, ⟨trivial, trivial⟩, rfl, ?_⟩
  · intro h
    have bad := h.local_eq true true trivial
    norm_num [q1, reset, bit] at bad
  · norm_num [q1, reset, GQTS.total]

theorem drop_A2_counterexample :
    q2.A1 ∧ q2.A3 ∧ q2.A4 ∧ ¬ q2.A2 ∧ q2.valid false [true] ∧
    q2.gamma * q2.base 1 < q2.base (q2.push false [true] 1) := by
  refine ⟨reset_A1 true false false, reset_A3 false true false,
    reset_A4 false true false, ?_, ⟨trivial, trivial⟩, ?_⟩
  · intro h
    have bad := h.schur false true trivial 1
    norm_num [q2, reset] at bad
  · norm_num [q2, reset, GQTS.push]

theorem drop_A3_counterexample :
    q3.A1 ∧ q3.A2 ∧ q3.A4 ∧ ¬ q3.A3 ∧ q3.valid true [true] ∧ q3.armed true [true] ∧
    q3.obs false = q3.obs true ∧ q3.d false ≠ q3.d true ∧
    q3.rewind (q3.journal true [true] 1) (q3.stop true [true], q3.push true [true] 1)
      ≠ (true, 1) := by
  refine ⟨reset_A1 false true false, reset_A2 false true false,
    reset_A4 false false true, ?_, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, rfl, ?_, ?_⟩
  · intro h
    have bad := (h.readout false true rfl).1
    norm_num [q3, reset, bit] at bad
  · norm_num [q3, reset, bit]
  · intro he
    have bad := congrArg Prod.fst he
    change false = true at bad
    cases bad

theorem drop_A4_counterexample :
    q4.A1 ∧ q4.A2 ∧ q4.A3 ∧ ¬ q4.A4 ∧ q4.feasible 0 ∧ q4.threshold = 1 := by
  refine ⟨reset_A1 false false true, reset_A2 false false true,
    reset_A3 false false true, ?_, ⟨[false], ⟨trivial, trivial⟩, rfl, ?_⟩, ?_⟩
  · intro h
    have bad := h.dual false false trivial
    norm_num [q4, reset, bit] at bad
  · norm_num [q4, reset, GQTS.total]
  · norm_num [q4, reset, bit, GQTS.threshold]

-- One occupied bit, with the old bit in the transaction record.
def cell := reset false false false false

theorem guarded_bit_specialization (b : ℚ) (x : Bool) (u : ℚ) :
    cell.A1 ∧ cell.A2 ∧ cell.A3 ∧ cell.A4 ∧ cell.exposed ∧ (cell.feasible b ↔ 1 ≤ b) ∧
    cell.rewind (cell.journal x [true] u) (true, u) = (x, u) := by
  have h : cell.A4 := reset_A4 false false false
  refine ⟨reset_A1 false false false, reset_A2 false false false,
    reset_A3 false false false, h, ?_, ?_, rfl⟩
  · refine ⟨false, true, 1, ?_⟩
    norm_num [cell, reset]
  rw [cell.sharp_threshold h]
  norm_num [cell, reset, bit, GQTS.threshold]

-- Ordered rank-one legs +1,-1 with a paid first crossing.
def legs : GQTS (Option Bool) Unit ℚ (Option Bool) (Option Bool) where
  controls := inferInstance
  actions := inferInstance
  src := none
  goal := some true
  live := fun _ _ => True
  step := fun x _ => some x.isSome
  d := fun x => if x = some false then 1 else 0
  delta := fun x _ => match x with
    | none => 1
    | some false => -1
    | some true => 0
  fee := fun x _ => 1 - bit x.isSome
  price := fun x => bit x.isSome
  origin := 0
  base := fun u => u ^ 2
  pair := (· * ·)
  P := fun _ u => u ^ 2
  D := fun _ u => u ^ 2
  gamma := 1
  op := fun _ _ u => u
  adj := fun _ _ u => u
  obs := id
  guard := fun _ _ => True
  save := fun x _ _ => x
  undo := fun _ r z => (r, z.2)

theorem shtuka_specialization (b : ℚ) :
    legs.A1 ∧ legs.A2 ∧ legs.A3 ∧ legs.A4 ∧ legs.exposed ∧ (legs.feasible b ↔ 1 ≤ b) ∧
    legs.total legs.delta none [(), ()] = 0 := by
  have hp : legs.A4 := by
    constructor
    · intro x a _
      cases x <;> norm_num [legs, bit]
    · refine ⟨[(), ()], ?_⟩
      norm_num [legs, bit, GQTS.valid, GQTS.stop, GQTS.tight]
  refine ⟨?_, ?_, ?_, hp, ?_, ?_, ?_⟩
  · constructor
    · intro x
      cases x with
      | none => norm_num [legs]
      | some b => cases b <;> norm_num [legs]
    · intro x a _
      cases x with
      | none => norm_num [legs]
      | some b => cases b <;> norm_num [legs]
  · have k := reset_A2 false false false
    exact ⟨k.positive, k.nonneg, k.definite, fun _ => k.bounds false,
      fun _ => k.young false, fun _ => k.contact false,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩
  · constructor
    · intro x y he
      change x = y at he
      subst y
      exact ⟨rfl, Iff.rfl⟩
    · exact fun _ _ _ _ => Iff.rfl
    · intro x y he a _
      change x = y at he
      subst y
      exact ⟨rfl, rfl, Iff.rfl⟩
    · exact fun _ _ _ _ _ => rfl
  · refine ⟨none, (), 1, ?_⟩
    norm_num [legs]
  · rw [legs.sharp_threshold hp]
    norm_num [legs, GQTS.threshold, bit]
  · norm_num [legs, GQTS.total]

end Keystone
