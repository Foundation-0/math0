/-
Rational abstract interpretation soundness • Lean 4.37.1
This companion uses Init.Rat. Its statements concern mathematical rationals.
The Newton lemma assumes a certified divided difference at a root. Analytic
existence and the soundness of any concrete parser are outside the statements.
-/
import Init

set_option autoImplicit false
namespace RationalAbsInt

structure Box where
  lo : Rat
  hi : Rat

-- Reversed endpoints denote the empty set.
def Box.mem (b : Box) (x : Rat) : Prop := b.lo ≤ x ∧ x ≤ b.hi
def SetIncl (s t : Rat → Prop) : Prop := ∀ x, s x → t x

/- Semantic completion by intersections of finite rational boxes. A set
unbounded on either side has no finite enclosure and abstracts to top. -/
def hull (s : Rat → Prop) (x : Rat) : Prop :=
  ∀ b : Box, SetIncl s b.mem → b.mem x

structure Domain where
  gamma : Rat → Prop
  closed : SetIncl (hull gamma) gamma

def alpha (s : Rat → Prop) : Domain where
  gamma := hull s
  closed := fun _ hx b hb => hx b (fun _ hy => hy b hb)

def boxDomain (b : Box) : Domain where
  gamma := b.mem
  closed := fun _ hx => hx b (fun _ hy => hy)

theorem extensive (s : Rat → Prop) : SetIncl s (alpha s).gamma :=
  fun x hx _b hb => hb x hx

theorem adjunction (s : Rat → Prop) (a : Domain) :
    SetIncl (alpha s).gamma a.gamma ↔ SetIncl s a.gamma := by
  constructor
  · exact fun h x hx => h x (extensive s x hx)
  · exact fun h x hx => a.closed x (fun b hb => hx b (fun y hy => hb y (h y hy)))

def Refines (a b : Domain) := SetIncl a.gamma b.gamma
def join (a b : Domain) := alpha (fun x => a.gamma x ∨ b.gamma x)
def meet (a b : Domain) : Domain where
  gamma := fun x => a.gamma x ∧ b.gamma x
  closed := fun x hx =>
    ⟨a.closed x (fun c hc => hx c (fun y hy => hc y hy.1)),
     b.closed x (fun c hc => hx c (fun y hy => hc y hy.2))⟩

theorem join_le (a b c : Domain) :
    Refines (join a b) c ↔ Refines a c ∧ Refines b c := by
  unfold Refines join
  rw [adjunction]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
         fun h x hx => Or.elim hx (h.1 x) (h.2 x)⟩

theorem le_meet (a b c : Domain) :
    Refines a (meet b c) ↔ Refines a b ∧ Refines a c :=
  ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
   fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem join_mono {a b c d : Domain} (ha : Refines a c) (hb : Refines b d) :
    Refines (join a b) (join c d) := by
  have h := (join_le c d (join c d)).mp (fun _ hx => hx)
  exact (join_le a b (join c d)).mpr
    ⟨fun x hx => h.1 x (ha x hx), fun x hx => h.2 x (hb x hx)⟩

theorem meet_mono {a b c d : Domain} (ha : Refines a c) (hb : Refines b d) :
    Refines (meet a b) (meet c d) :=
  fun x hx => ⟨ha x hx.1, hb x hx.2⟩

-- Keep old on a contained proposal. A strict escape goes to top in one step.
def widen (old proposal : Domain) :=
  alpha (fun x => old.gamma x ∨ ¬ Refines proposal old)

theorem widen_old (old proposal : Domain) : Refines old (widen old proposal) :=
  fun x hx => extensive (fun y => old.gamma y ∨ ¬ Refines proposal old) x (.inl hx)

theorem widen_next (old proposal : Domain) : Refines proposal (widen old proposal) := by
  intro x hx
  apply extensive (fun y => old.gamma y ∨ ¬ Refines proposal old) x
  by_cases h : Refines proposal old
  · exact .inl (h x hx)
  · exact .inr h

theorem widen_stable {old proposal : Domain} (h : Refines proposal old) :
    Refines (widen old proposal) old := by
  apply (adjunction (fun y => old.gamma y ∨ ¬ Refines proposal old) old).mpr
  intro x hx
  exact Or.elim hx (fun p => p) (fun p => False.elim (p h))

theorem widen_escape {old proposal : Domain} (h : ¬ Refines proposal old) (x : Rat) :
    (widen old proposal).gamma x :=
  extensive (fun y => old.gamma y ∨ ¬ Refines proposal old) x (.inr h)

def narrow (old proposal : Domain) := meet old proposal

theorem narrow_sound {old proposal : Domain} {s : Rat → Prop}
    (ho : SetIncl s old.gamma) (hn : SetIncl s proposal.gamma) :
    SetIncl s (narrow old proposal).gamma ∧ Refines (narrow old proposal) old :=
  ⟨fun x hx => ⟨ho x hx, hn x hx⟩, fun _ hx => hx.1⟩

private theorem min_l (a b : Rat) : min a b ≤ a := by
  rw [Rat.min_def]
  split
  · exact Rat.le_refl
  · rename_i h
    exact Rat.le_of_lt (Rat.not_le.mp h)

private theorem min_r (a b : Rat) : min a b ≤ b := by
  rw [Rat.min_def]
  split
  · assumption
  · exact Rat.le_refl

private theorem max_l (a b : Rat) : a ≤ max a b := by
  rw [Rat.max_def]
  split
  · assumption
  · exact Rat.le_refl

private theorem max_r (a b : Rat) : b ≤ max a b := by
  rw [Rat.max_def]
  split
  · exact Rat.le_refl
  · rename_i h
    exact Rat.le_of_lt (Rat.not_le.mp h)

private theorem le_minimum {a b x : Rat} (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ min a b := by
  rw [Rat.min_def]
  split <;> assumption

private theorem maximum_le {a b x : Rat} (ha : a ≤ x) (hb : b ≤ x) :
    max a b ≤ x := by
  rw [Rat.max_def]
  split <;> assumption

private theorem plus_mono {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h)
    ((Rat.add_le_add_left (c := b)).mpr k)

namespace Box

def point (x : Rat) : Box := ⟨x, x⟩
def cover (a b : Box) : Box := ⟨min a.lo b.lo, max a.hi b.hi⟩
def cut (a b : Box) : Box := ⟨max a.lo b.lo, min a.hi b.hi⟩

theorem at_point (x : Rat) : (point x).mem x := ⟨Rat.le_refl, Rat.le_refl⟩

theorem cover_left {a b : Box} {x : Rat} (h : a.mem x) : (cover a b).mem x :=
  ⟨Rat.le_trans (min_l a.lo b.lo) h.1, Rat.le_trans h.2 (max_l a.hi b.hi)⟩

theorem cover_right {a b : Box} {x : Rat} (h : b.mem x) : (cover a b).mem x :=
  ⟨Rat.le_trans (min_r a.lo b.lo) h.1, Rat.le_trans h.2 (max_r a.hi b.hi)⟩

-- The finite join formula only applies to two nonempty inputs.
theorem cover_exact {a b : Box} (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) (x : Rat) :
    (cover a b).mem x ↔ (join (boxDomain a) (boxDomain b)).gamma x := by
  constructor
  · intro hx c hc
    have l := hc a.lo (.inl ⟨Rat.le_refl, ha⟩)
    have r := hc a.hi (.inl ⟨ha, Rat.le_refl⟩)
    have s := hc b.lo (.inr ⟨Rat.le_refl, hb⟩)
    have t := hc b.hi (.inr ⟨hb, Rat.le_refl⟩)
    exact ⟨Rat.le_trans (le_minimum l.1 s.1) hx.1,
           Rat.le_trans hx.2 (maximum_le r.2 t.2)⟩
  · intro hx
    exact hx (cover a b) (fun _ hy =>
      Or.elim hy (cover_left (a := a) (b := b)) (cover_right (a := a) (b := b)))

theorem cut_exact {a b : Box} {x : Rat} :
    (cut a b).mem x ↔ a.mem x ∧ b.mem x := by
  constructor
  · intro h
    exact ⟨⟨Rat.le_trans (max_l a.lo b.lo) h.1, Rat.le_trans h.2 (min_l a.hi b.hi)⟩,
           ⟨Rat.le_trans (max_r a.lo b.lo) h.1, Rat.le_trans h.2 (min_r a.hi b.hi)⟩⟩
  · intro h
    exact ⟨maximum_le h.1.1 h.2.1, le_minimum h.1.2 h.2.2⟩

def add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def sub (a b : Box) : Box := add a (neg b)

theorem add_sound {a b : Box} {x y : Rat} (hx : a.mem x) (hy : b.mem y) :
    (add a b).mem (x + y) :=
  ⟨plus_mono hx.1 hy.1, plus_mono hx.2 hy.2⟩

theorem neg_sound {a : Box} {x : Rat} (hx : a.mem x) :
    (neg a).mem (-x) :=
  ⟨Rat.neg_le_neg hx.2, Rat.neg_le_neg hx.1⟩

theorem sub_sound {a b : Box} {x y : Rat} (hx : a.mem x) (hy : b.mem y) :
    (sub a b).mem (x - y) := by
  rw [Rat.sub_eq_add_neg]
  exact add_sound hx (neg_sound hy)

private theorem line {a c : Box} {x k : Rat} (hx : a.mem x)
    (hl : c.mem (k * a.lo)) (hr : c.mem (k * a.hi)) : c.mem (k * x) := by
  cases Rat.nonneg_total k with
  | inl h =>
    exact ⟨Rat.le_trans hl.1 (Rat.mul_le_mul_of_nonneg_left hx.1 h),
           Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hx.2 h) hr.2⟩
  | inr h =>
    have l := Rat.mul_le_mul_of_nonneg_left hx.1 h
    have r := Rat.mul_le_mul_of_nonneg_left hx.2 h
    rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_le_neg_iff] at l r
    exact ⟨Rat.le_trans hr.1 r, Rat.le_trans l hl.2⟩

theorem corners {a b c : Box} {x y : Rat} (hx : a.mem x) (hy : b.mem y)
    (ll : c.mem (a.lo * b.lo)) (lh : c.mem (a.lo * b.hi))
    (hl : c.mem (a.hi * b.lo)) (hh : c.mem (a.hi * b.hi)) :
    c.mem (x * y) := by
  have l := line hy ll lh
  have r := line hy hl hh
  rw [Rat.mul_comm] at l r ⊢
  exact line hx l r

def mul (a b : Box) : Box :=
  cover (cover (point (a.lo * b.lo)) (point (a.lo * b.hi)))
        (cover (point (a.hi * b.lo)) (point (a.hi * b.hi)))

theorem mul_sound {a b : Box} {x y : Rat} (hx : a.mem x) (hy : b.mem y) :
    (mul a b).mem (x * y) := by
  unfold mul
  apply corners hx hy
  · exact cover_left (cover_left (at_point _))
  · exact cover_left (cover_right (at_point _))
  · exact cover_right (cover_left (at_point _))
  · exact cover_right (cover_right (at_point _))

def away (b : Box) : Prop := 0 < b.lo ∨ b.hi < 0
def inv (b : Box) : Box := ⟨b.hi⁻¹, b.lo⁻¹⟩
def div (a b : Box) : Box := mul a (inv b)

private theorem signs {b : Box} {x : Rat} (hx : b.mem x) :
    (0 < b.lo → 0 < x) ∧ (b.hi < 0 → x < 0) :=
  ⟨fun h => Rat.not_le.mp (fun k => Rat.not_le.mpr h (Rat.le_trans hx.1 k)),
   fun h => Rat.not_le.mp (fun k => Rat.not_le.mpr h (Rat.le_trans k hx.2))⟩

theorem nonzero {b : Box} {x : Rat} (g : b.away) (hx : b.mem x) : x ≠ 0 :=
  Or.elim g (fun h => Rat.ne_of_gt ((signs hx).1 h))
    (fun h => Rat.ne_of_lt ((signs hx).2 h))

private theorem inv_rev {b : Box} {x y : Rat}
    (g : b.away) (hx : b.mem x) (hy : b.mem y) (h : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have p : 0 < x * y := by
    cases g with
    | inl hp => exact Rat.mul_pos ((signs hx).1 hp) ((signs hy).1 hp)
    | inr hn =>
      have l := Rat.neg_lt_neg ((signs hx).2 hn)
      have r := Rat.neg_lt_neg ((signs hy).2 hn)
      rw [Rat.neg_zero] at l r
      have t := Rat.mul_pos l r
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at t
      exact t
  refine Rat.le_of_mul_le_mul_left (c := x * y) ?_ p
  rw [Rat.mul_assoc x y, Rat.mul_inv_cancel y (nonzero g hy), Rat.mul_one,
      Rat.mul_comm x y, Rat.mul_assoc y x, Rat.mul_inv_cancel x (nonzero g hx), Rat.mul_one]
  exact h

theorem inv_sound {b : Box} {x : Rat} (g : b.away) (hx : b.mem x) :
    (inv b).mem (x⁻¹) := by
  have h := Rat.le_trans hx.1 hx.2
  exact ⟨inv_rev g hx ⟨h, Rat.le_refl⟩ hx.2, inv_rev g ⟨Rat.le_refl, h⟩ hx hx.1⟩

theorem div_sound {a b : Box} {x y : Rat} (g : b.away) (hx : a.mem x) (hy : b.mem y) :
    (div a b).mem (x / y) := by
  rw [Rat.div_def]
  exact mul_sound hx (inv_sound g hy)

def newton (i d : Box) (m fm : Rat) : Box :=
  cut i (sub (point m) (div (point fm) d))

-- A rational divided difference gives a direct algebraic proof of retention.
theorem newton_retains {i d : Box} {m fm x q : Rat}
    (hx : i.mem x) (g : d.away) (hq : d.mem q) (eqn : fm = (m - x) * q) :
    (newton i d m fm).mem x := by
  have h := sub_sound (at_point m) (div_sound g (at_point fm) hq)
  have e : m - fm / q = x := by
    rw [eqn, Rat.mul_div_cancel (nonzero g hq), Rat.sub_eq_add_neg m (m - x),
        Rat.neg_sub, Rat.add_comm, Rat.sub_add_cancel]
  rw [e] at h
  exact cut_exact.mpr ⟨hx, h⟩

end Box

/- Affine arithmetic. The same noise assignment is shared by all inputs.
The output of a product extends this assignment at one unused index. -/
def Band (r x : Rat) := -r ≤ x ∧ x ≤ r

namespace Band

theorem nonneg {r x : Rat} (h : Band r x) : 0 ≤ r :=
  Or.elim (Rat.nonneg_total x) (fun p => Rat.le_trans p h.2)
    (fun p => Rat.le_trans p (Rat.neg_le_iff.mp h.1))

theorem upper {r : Rat} (h : 0 ≤ r) : Band r r := by
  have n := Rat.neg_le_neg h
  rw [Rat.neg_zero] at n
  exact ⟨Rat.le_trans n h, Rat.le_refl⟩

theorem lower {r : Rat} (h : 0 ≤ r) : Band r (-r) :=
  ⟨Rat.le_refl, (upper h).1⟩

theorem abs_bound (x : Rat) : Band x.abs x := by
  cases Rat.le_total (a := 0) (b := x) with
  | inl h =>
    rw [Rat.abs_of_nonneg h]
    exact upper h
  | inr h =>
    rw [Rat.abs_of_nonpos h]
    have n := Rat.neg_le_neg h
    rw [Rat.neg_zero] at n
    have l := lower n
    rw [Rat.neg_neg] at l
    exact l

theorem plus {r s x y : Rat} (hx : Band r x) (hy : Band s y) :
    Band (r + s) (x + y) := by
  unfold Band
  rw [Rat.neg_add]
  exact ⟨plus_mono hx.1 hy.1, plus_mono hx.2 hy.2⟩

theorem times {r s x y : Rat} (hx : Band r x) (hy : Band s y) :
    Band (r * s) (x * y) := by
  have p := Rat.mul_nonneg (nonneg hx) (nonneg hy)
  have a : Box.mem ⟨-r, r⟩ x := hx
  have b : Box.mem ⟨-s, s⟩ y := hy
  have ll : Band (r * s) (-r * -s) := by
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    exact upper p
  have lh : Band (r * s) (-r * s) := by
    rw [Rat.neg_mul]
    exact lower p
  have hl : Band (r * s) (r * -s) := by
    rw [Rat.mul_neg]
    exact lower p
  exact Box.corners (c := ⟨-(r * s), r * s⟩) a b ll lh hl (upper p)

-- Factor any residual through a fresh unit noise, including radius zero.
theorem factor {r x : Rat} (hx : Band r x) :
    ∃ u : Rat, Band 1 u ∧ r * u = x := by
  by_cases h : r = 0
  · subst r
    have l := hx.1
    rw [Rat.neg_zero] at l
    exact ⟨1, upper (by decide), (Rat.zero_mul 1).trans (Rat.le_antisymm l hx.2)⟩
  · have p := Rat.lt_of_le_of_ne (nonneg hx) (Ne.symm h)
    have e : r * (x / r) = x := (Rat.mul_comm _ _).trans (Rat.div_mul_cancel h)
    refine ⟨x / r, ⟨?_, ?_⟩, e⟩
    · refine Rat.le_of_mul_le_mul_left (c := r) ?_ p
      rw [e, Rat.mul_neg, Rat.mul_one]
      exact hx.1
    · refine Rat.le_of_mul_le_mul_left (c := r) ?_ p
      rw [e, Rat.mul_one]
      exact hx.2

end Band

abbrev Noise := Nat → Rat
def Admissible (e : Noise) := ∀ j, Band 1 (e j)
def put (e : Noise) (j : Nat) (u : Rat) : Noise := fun k => if k = j then u else e k

theorem put_ok {e : Noise} {u : Rat} (he : Admissible e) (hu : Band 1 u) (j : Nat) :
    Admissible (put e j u) := by
  intro k
  unfold put
  split
  · exact hu
  · exact he k

abbrev Terms := List (Nat × Rat)

namespace Terms

def valAt (e : Noise) : Terms → Rat
  | [] => 0
  | t :: ts => t.2 * e t.1 + valAt e ts

def rad : Terms → Rat
  | [] => 0
  | t :: ts => t.2.abs + rad ts

def fresh (j : Nat) : Terms → Prop
  | [] => True
  | t :: ts => t.1 ≠ j ∧ fresh j ts

theorem unchanged {j : Nat} (ts : Terms) (e : Noise) (u : Rat) (h : fresh j ts) :
    valAt (put e j u) ts = valAt e ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.1 ≠ j ∧ fresh j ts at h
    have k : put e j u t.1 = e t.1 := by simp only [put, ite_eq_right h.1]
    simp only [valAt, k, ih h.2]

theorem enclosure {e : Noise} (he : Admissible e) (ts : Terms) :
    Band (rad ts) (valAt e ts) := by
  induction ts with
  | nil => exact Band.upper (r := 0) Rat.le_refl
  | cons t ts ih =>
    have p := Band.times (Band.abs_bound t.2) (he t.1)
    rw [Rat.mul_one] at p
    exact Band.plus p ih

def scale (c : Rat) : Terms → Terms
  | [] => []
  | t :: ts => (t.1, c * t.2) :: scale c ts

theorem scale_value (e : Noise) (c : Rat) (ts : Terms) :
    valAt e (scale c ts) = c * valAt e ts := by
  induction ts with
  | nil => exact (Rat.mul_zero c).symm
  | cons t ts ih =>
    simp only [scale, valAt, ih, Rat.mul_add, Rat.mul_assoc]

-- Combining equal indices is exact even for coefficients of opposite sign.
def insertTerm (j : Nat) (a : Rat) : Terms → Terms
  | [] => [(j, a)]
  | t :: ts =>
    if t.1 = j then (j, a + t.2) :: ts else t :: insertTerm j a ts

theorem insert_value (e : Noise) (j : Nat) (a : Rat) (ts : Terms) :
    valAt e (insertTerm j a ts) = a * e j + valAt e ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [insertTerm]
    by_cases h : t.1 = j
    · rw [ite_eq_left h]
      simp only [valAt, h, Rat.add_mul, Rat.add_assoc]
    · simp only [ite_eq_right h, valAt, ih]
      rw [Rat.add_left_comm (t.2 * e t.1)]

def mergeTerms : Terms → Terms → Terms
  | [], ys => ys
  | t :: xs, ys => insertTerm t.1 t.2 (mergeTerms xs ys)

theorem merge_value (e : Noise) (xs ys : Terms) :
    valAt e (mergeTerms xs ys) = valAt e xs + valAt e ys := by
  induction xs with
  | nil => exact (Rat.zero_add _).symm
  | cons t ts ih =>
    simp only [mergeTerms, insert_value, ih, valAt, Rat.add_assoc]

end Terms

structure Form where
  center : Rat
  terms : Terms

namespace Form
open Terms

def value (a : Form) (e : Noise) : Rat := a.center + valAt e a.terms

def rangeBox (a : Form) : Box :=
  ⟨a.center - rad a.terms, a.center + rad a.terms⟩

theorem range_sound {e : Noise} (he : Admissible e) (a : Form) :
    (rangeBox a).mem (value a e) := by
  have h := enclosure he a.terms
  have l := (Rat.add_le_add_left (c := a.center)).mpr h.1
  rw [← Rat.sub_eq_add_neg] at l
  exact ⟨l, (Rat.add_le_add_left (c := a.center)).mpr h.2⟩

def plus (a b : Form) : Form :=
  ⟨a.center + b.center, mergeTerms a.terms b.terms⟩

def smul (k : Rat) (a : Form) : Form := ⟨k * a.center, scale k a.terms⟩

theorem plus_exact (a b : Form) (e : Noise) :
    value (plus a b) e = value a e + value b e := by
  change a.center + b.center + valAt e (mergeTerms a.terms b.terms) =
    a.center + valAt e a.terms + (b.center + valAt e b.terms)
  rw [merge_value, Rat.add_assoc, Rat.add_assoc a.center (valAt e a.terms),
      Rat.add_left_comm b.center]

theorem smul_exact (k : Rat) (a : Form) (e : Noise) :
    value (smul k a) e = k * value a e := by
  change k * a.center + valAt e (scale k a.terms) = k * (a.center + valAt e a.terms)
  rw [scale_value, Rat.mul_add]

def product (a b : Form) (j : Nat) : Form :=
  ⟨a.center * b.center, (j, rad a.terms * rad b.terms) ::
    mergeTerms (scale a.center b.terms) (scale b.center a.terms)⟩

private theorem expand (a b x y : Rat) :
    a * b + (x * y + (a * y + b * x)) = (a + x) * (b + y) := by
  rw [Rat.add_mul, Rat.mul_add a, Rat.mul_add x, Rat.mul_comm x b,
      Rat.add_assoc (a * b) (a * y), Rat.add_left_comm (x * y),
      Rat.add_comm (x * y) (b * x)]

theorem product_sound {e : Noise} (he : Admissible e)
    (a b : Form) (j : Nat) (ha : fresh j a.terms) (hb : fresh j b.terms) :
    ∃ u : Rat, Admissible (put e j u) ∧
      value (product a b j) (put e j u) = value a e * value b e := by
  obtain ⟨u, hu, eqn⟩ := Band.factor
    (Band.times (enclosure he a.terms) (enclosure he b.terms))
  refine ⟨u, put_ok he hu j, ?_⟩
  have k : put e j u j = u := by simp [put]
  change a.center * b.center +
    (rad a.terms * rad b.terms * put e j u j +
      valAt (put e j u) (mergeTerms (scale a.center b.terms) (scale b.center a.terms))) =
        value a e * value b e
  rw [k, eqn, merge_value, scale_value, scale_value,
      unchanged b.terms e u hb, unchanged a.terms e u ha]
  exact expand a.center b.center (valAt e a.terms) (valAt e b.terms)

end Form
end RationalAbsInt
