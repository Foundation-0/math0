import Init

/-!
# Classification of Shtuka conditions
All scales are positive. A dilation is written as the pair x, x*t, so
a window (a,t*a] means precisely x ≤ a < x*t. The order is Archimedean.
Lists store the initial vertex separately and one successor per leg.
-/

set_option autoImplicit false
namespace ShtukaG2.Classification

theorem branch_yes {p : Prop} {d : Decidable p} (h : p) {α : Sort _} {a b : α} :
    (@ite α p d a b) = a := by split <;> first | rfl | contradiction

theorem branch_no {p : Prop} {d : Decidable p} (h : ¬p) {α : Sort _} {a b : α} :
    (@ite α p d a b) = b := by split <;> first | rfl | contradiction

def grow {R : Type} [Mul R] (x t : R) : Nat → R
  | 0 => x
  | n+1 => grow x t n * t

class OrderedScale (R : Type) [LE R] [LT R] [OfNat R 1] [Mul R] [Div R]
    extends Std.IsLinearOrder R, Std.LawfulOrderLT R where
  unit : ∀ x : R, x * 1 = x
  comm : ∀ x y : R, x * y = y * x
  assoc : ∀ x y z : R, x * y * z = x * (y * z)
  cancel : ∀ x y : R, x / y * y = x
  mul_lt : ∀ x y z : R, x * z < y * z ↔ x < y
  between : ∀ x y : R, x < y → ∃ z, x < z ∧ z < y
  large : ∀ x : R, ∃ y, x < y
  small : ∀ x : R, ∃ y, y < x
  arch : ∀ x t y : R, 1 < t → ∃ n, y ≤ grow x t n

abbrev Qpos := {x : Rat // 0 < x}

instance : OfNat Qpos 1 := ⟨⟨1, by decide⟩⟩
instance : Mul Qpos := ⟨fun x y => ⟨x.val * y.val, Rat.mul_pos x.property y.property⟩⟩
instance : Div Qpos := ⟨fun x y =>
  ⟨x.val / y.val, Rat.mul_pos x.property (Rat.inv_pos.mpr y.property)⟩⟩

theorem nat_above_rat (r : Rat) : ∃ n : Nat, r < (n : Rat) := by
  refine ⟨(r.floor + 1).toNat, ?_⟩
  have h := Rat.lt_floor_add_one r
  have hi : r.floor + 1 ≤ ((r.floor + 1).toNat : Int) := by omega
  have := Rat.intCast_le_intCast.mpr hi
  rw [Rat.intCast_natCast] at this
  grind

theorem rational_arch (x t y : Qpos) (ht : 1 < t) : ∃ n, y ≤ grow x t n := by
  change (1 : Rat) < t.val at ht
  let d := x.val * (t.val - 1)
  have hd : 0 < d := Rat.mul_pos x.property ((Rat.lt_iff_sub_pos _ _).mp ht)
  have bound (n : Nat) : x.val + (n : Rat) * d ≤ (grow x t n).val := by
    induction n with
    | zero => simp [grow, Rat.add_zero]
    | succ n ih =>
      change x.val + ((n+1 : Nat) : Rat) * d ≤ (grow x t n).val * t.val
      have h0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt hd)
      have hx : x.val ≤ (grow x t n).val := by grind
      have hh := Rat.mul_le_mul_of_nonneg_right hx
        (Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mp ht))
      rw [Rat.natCast_add]
      dsimp [d] at *
      grind
  obtain ⟨n,hn⟩ := nat_above_rat (y.val / d)
  have := (Rat.div_lt_iff hd).mp hn
  have := bound n
  have := x.property
  exact ⟨n, show y.val ≤ (grow x t n).val by grind⟩

instance : OrderedScale Qpos where
  unit x := Subtype.ext (Rat.mul_one x.val)
  comm x y := Subtype.ext (Rat.mul_comm x.val y.val)
  assoc x y z := Subtype.ext (Rat.mul_assoc x.val y.val z.val)
  cancel x y := Subtype.ext (Rat.div_mul_cancel (Rat.ne_of_gt y.property))
  mul_lt _ _ z := Rat.mul_lt_mul_right z.property
  between x y h := by
    change x.val < y.val at h
    have := x.property
    exact ⟨⟨(x.val + y.val)/2, by grind⟩, show x.val < (x.val+y.val)/2 by grind,
      show (x.val+y.val)/2 < y.val by grind⟩
  large x := by
    have := x.property
    exact ⟨⟨x.val+1, by grind⟩, show x.val < x.val+1 by grind⟩
  small x := by
    have := x.property
    exact ⟨⟨x.val/2, by grind⟩, show x.val/2 < x.val by grind⟩
  arch := rational_arch

structure Geometry (X L : Type) where
  base : X
  zero : L
  pos : X → X → L
  self : ∀ p q, pos p q = zero ↔ p = q

section Classification
variable {R X L : Type} [LE R] [LT R] [OfNat R 1] [Mul R] [Div R] [OrderedScale R]
open OrderedScale

structure Subgroup (R : Type) [OfNat R 1] [Mul R] [Div R] where
  mem : R → Prop
  one : mem 1
  mul : ∀ {x y}, mem x → mem y → mem (x * y)
  div : ∀ {x y}, mem x → mem y → mem (x / y)

def Dense (H : Subgroup R) : Prop := ∀ x y : R, x < y → ∃ t, H.mem t ∧ x < t ∧ t < y

def full (R : Type) [OfNat R 1] [Mul R] [Div R] : Subgroup R :=
  ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ _ => trivial⟩

theorem full_dense : Dense (full R) := by
  intro x y h
  obtain ⟨t,ht⟩ := between x y h
  exact ⟨t, trivial, ht⟩

theorem rises (x : R) {t : R} (ht : 1 < t) : x < x*t := by
  have h := (mul_lt 1 t x).mpr ht
  rwa [comm 1, unit, comm t] at h

theorem gap {x y : R} (h : x < y) : 1 < y/x := by
  apply (mul_lt _ _ x).mp
  rwa [cancel, comm 1, unit]

theorem below_gap {x y t : R} (h : t < y/x) : x*t < y := by
  have ht := (mul_lt _ _ x).mpr h
  rwa [cancel, comm t] at ht

theorem lower_pair {a b c : R} (h : a < b) (k : a < c) :
    ∃ d, a < d ∧ d ≤ b ∧ d ≤ c := by
  by_cases hb : b ≤ c
  · exact ⟨b, h, by grind⟩
  · exact ⟨c, k, by grind⟩

theorem upper_pair {a b c : R} (h : a < c) (k : b < c) :
    ∃ d, d < c ∧ a ≤ d ∧ b ≤ d := by
  by_cases hb : a ≤ b
  · exact ⟨b, k, by grind⟩
  · exact ⟨a, h, by grind⟩

abbrev Legs (R L : Type) := List (R × L)
def Ordered (l : Legs R L) := l.Pairwise fun i j => i.1 < j.1
def Genuine (g : Geometry X L) (l : Legs R L) := ∀ i ∈ l, i.2 ≠ g.zero
def Compact (p : X) (T : R → X) :=
  ∃ a b : R, ∀ x, x < a ∨ b < x → T x = p
def LeftConst (T : R → X) :=
  ∀ x, ∃ v, v < x ∧ ∀ z, v < z → z ≤ x → T z = T x
def Clear (l : Legs R L) (x y : R) := ∀ i ∈ l, ¬(x ≤ i.1 ∧ i.1 < y)
def Step (g : Geometry X L) (T : R → X) (l : Legs R L) (x y : R) :=
  (Clear l x y → T x = T y) ∧ ∀ i ∈ l, x ≤ i.1 → i.1 < y → g.pos (T x) (T y) = i.2
def Modification (g : Geometry X L) (H : Subgroup R) (T : R → X) (l : Legs R L) :=
  ∃ e : R, 1 < e ∧ ∀ t, H.mem t → 1 < t → t < e → ∀ x, Step g T l x (x*t)

structure ShtukaCondition (g : Geometry X L) (H : Subgroup R) (T : R → X)
    (l : Legs R L) : Prop where
  dense : Dense H
  compact : Compact g.base T
  left_const : LeftConst T
  strict : Ordered l
  nonzero : Genuine g l
  modification : Modification g H T l

def Path (g : Geometry X L) : X → List L → List X → Prop
  | p, [], [] => p = g.base
  | p, a::as, q::qs => g.pos p q = a ∧ Path g q as qs
  | _, _, _ => False

noncomputable def band (p : X) (l : Legs R L) (ps : List X) (x : R) : X :=
  open Classical in
  match l, ps with
  | i::is, q::qs => if i.1 < x then band q is qs x else p
  | _, _ => p

def Chain (g : Geometry X L) (T : R → X) (l : Legs R L) :=
  ∃ ps, Path g g.base (l.map Prod.snd) ps ∧ T = band g.base l ps

variable {g : Geometry X L} {H : Subgroup R} {T : R → X} {l : Legs R L}

theorem clear_left (l : Legs R L) (x : R) :
    ∃ v, v < x ∧ ∀ z, v < z → Clear l z x := by
  induction l with
  | nil =>
    obtain ⟨v,hv⟩ := small x
    exact ⟨v,hv,by simp [Clear]⟩
  | cons i is ih =>
    obtain ⟨v,hv,h⟩ := ih
    by_cases hi : i.1 < x
    · obtain ⟨d,hd,hv',hi'⟩ := upper_pair hv hi
      refine ⟨d,hd,fun z hz j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · grind
      · exact h z (by grind) j hj
    · refine ⟨v,hv,fun z hz j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · grind
      · exact h z hz j hj

theorem uniform_bound {A : Type} (as : List A) (P : A → R → Prop)
    (h : ∀ a ∈ as, ∃ e : R, 1 < e ∧ ∀ t, t < e → P a t) :
    ∃ e : R, 1 < e ∧ ∀ t, t < e → ∀ a ∈ as, P a t := by
  induction as with
  | nil =>
    obtain ⟨e,he⟩ := large (1 : R)
    exact ⟨e,he,by simp⟩
  | cons a as ih =>
    obtain ⟨b,hb,hb'⟩ := h a (by simp)
    obtain ⟨c,hc,hc'⟩ := ih (fun i hi => h i (by simp [hi]))
    obtain ⟨d,hd,db,dc⟩ := lower_pair hb hc
    refine ⟨d,hd,fun t ht i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hb' t (by grind)
    · exact hc' t (by grind) i hi

def Separated (l : Legs R L) (t : R) :=
  ∀ i ∈ l, ∀ j ∈ l, i.1 < j.1 → i.1*t < j.1

theorem separate (l : Legs R L) : ∃ e : R, 1 < e ∧ ∀ t, t < e → Separated l t := by
  apply uniform_bound l (fun i t => ∀ j ∈ l, i.1 < j.1 → i.1*t < j.1)
  intro i _
  apply uniform_bound l (fun j t => i.1 < j.1 → i.1*t < j.1)
  intro j _
  by_cases hij : i.1 < j.1
  · exact ⟨_, gap hij, fun _ ht _ => below_gap ht⟩
  · obtain ⟨e,he⟩ := large (1 : R)
    exact ⟨e, he, fun _ _ h => (hij h).elim⟩

def Flat (T : R → X) (l : Legs R L) :=
  ∀ x y, x ≤ y → Clear l x y → T x = T y

/-- Take one fixed small dilation, then descend from y until reaching the
left neighbourhood of x. This works even on disconnected rational intervals. -/
theorem constant_on_bands (h : ShtukaCondition g H T l) : Flat T l := by
  intro x y hxy hc
  obtain ⟨e,he,step⟩ := h.modification
  obtain ⟨v,hv,lc⟩ := h.left_const x
  obtain ⟨u,hu,cl⟩ := clear_left l x
  obtain ⟨w,hw,vw,uw⟩ := upper_pair hv hu
  obtain ⟨d,hd,de,dg⟩ := lower_pair he (gap hw)
  obtain ⟨t,hm,ht,td⟩ := h.dense 1 d hd
  have st := step t hm ht (by grind)
  have wt : w*t < x := below_gap (by grind)
  obtain ⟨n,hn⟩ := arch x t y ht
  induction n generalizing y with
  | zero =>
    rw [grow] at hn
    rw [show x = y by grind]
  | succ n ih =>
    rw [grow] at hn
    let z := y/t
    have zy : z*t = y := cancel y t
    have lt : z < y := zy ▸ rises z ht
    have wz : w < z := (mul_lt _ _ t).mp (by rw [zy]; grind)
    have cz : Clear l z y := by
      intro i hi hi'
      have := hc i hi
      have := cl z (by grind) i hi
      grind
    have eq := st z
    rw [zy] at eq
    refine Eq.trans ?_ (eq.1 cz)
    by_cases xz : x ≤ z
    · have zn : z ≤ grow x t n := by
        have := mul_lt (grow x t n) z t
        grind
      exact ih z xz (fun i hi => by have := hc i hi; grind) zn
    · exact (lc z (by grind) (by grind)).symm

def Jumps (g : Geometry X L) (T : R → X) (l : Legs R L) :=
  ∀ i ∈ l, ∃ y, i.1 < y ∧ (∀ j ∈ l, i.1 < j.1 → y ≤ j.1) ∧
    g.pos (T i.1) (T y) = i.2

theorem prescribed_jumps (h : ShtukaCondition g H T l) : Jumps g T l := by
  obtain ⟨e,he,st⟩ := h.modification
  obtain ⟨b,hb,sep⟩ := separate l
  obtain ⟨d,hd,de,db⟩ := lower_pair he hb
  obtain ⟨t,hm,ht,td⟩ := h.dense 1 d hd
  intro i hi
  have hy := rises i.1 ht
  refine ⟨i.1*t,hy,fun j hj hij => ?_,
    (st t hm ht (by grind) i.1).2 i hi (by grind) hy⟩
  have := sep t (by grind) i hi j hj hij
  grind

/-- An upward ray, including the entire scale, with a sample before its first cut. -/
structure Ray (D : R → Prop) (l : Legs R L) : Prop where
  up : ∀ x y, D x → x ≤ y → D y
  sample : ∃ x, D x ∧ ∀ i ∈ l, x ≤ i.1

theorem first_sample (l : Legs R L) (b : R) : ∃ x, x < b ∧ ∀ i ∈ l, x ≤ i.1 := by
  induction l with
  | nil =>
    obtain ⟨x,hx⟩ := small b
    exact ⟨x,hx,by simp⟩
  | cons i is ih =>
    obtain ⟨x,hx,h⟩ := ih
    by_cases hi : x ≤ i.1
    · exact ⟨x,hx,fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ hi) (h j)⟩
    · refine ⟨i.1,by grind,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · grind
      · have := h j hj; grind

theorem extract_path (g : Geometry X L) (T : R → X) (l : Legs R L)
    (ord : Ordered l) (endpt : ∃ b, ∀ y, b < y → T y = g.base) (jp : Jumps g T l)
    (D : R → Prop) (ray : Ray D l)
    (flat : ∀ x y, D x → x ≤ y → Clear l x y → T x = T y)
    (p : X) (start : ∀ x, D x → (∀ i ∈ l, x ≤ i.1) → T x = p) :
    ∃ ps, Path g p (l.map Prod.snd) ps ∧ ∀ x, D x → T x = band p l ps x := by
  induction l generalizing D p with
  | nil =>
    obtain ⟨x,hx,_⟩ := ray.sample
    obtain ⟨b,hb⟩ := endpt
    obtain ⟨y,hy⟩ := large b
    have hp : p = g.base := by
      by_cases h : x ≤ y
      · exact (start y (ray.up x y hx h) (by simp)).symm.trans (hb y hy)
      · exact (start x hx (by simp)).symm.trans (hb x (by grind))
    exact ⟨[],hp,fun x hx => start x hx (by simp)⟩
  | cons i is ih =>
    obtain ⟨lt,ord'⟩ := List.pairwise_cons.mp ord
    obtain ⟨s,hs,hs'⟩ := ray.sample
    have di : D i.1 := ray.up s _ hs (hs' i (by simp))
    have ti : T i.1 = p := by
      apply start _ di
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · grind
      · have := lt j hj; grind
    obtain ⟨y,hy,hy',ty⟩ := jp i (by simp)
    rw [ti] at ty
    have ry : Ray (fun x => i.1 < x) is :=
      ⟨by intros; grind, y, hy, fun j hj => hy' j (by simp [hj]) (lt j hj)⟩
    have jp' : Jumps g T is := by
      intro j hj
      obtain ⟨z,hz,hz',tz⟩ := jp j (by simp [hj])
      exact ⟨z,hz,fun k hk => hz' k (by simp [hk]),tz⟩
    have fl : ∀ x z, i.1 < x → x ≤ z → Clear is x z → T x = T z := by
      intro x z hx hxz cl
      apply flat _ _ (ray.up _ _ di (by grind)) hxz
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · grind
      · exact cl j hj
    have start' : ∀ x, i.1 < x → (∀ j ∈ is, x ≤ j.1) → T x = T y := by
      intro x hx h
      by_cases xy : x ≤ y
      · apply fl _ _ hx xy
        intro j hj
        have := hy' j (by simp [hj]) (lt j hj)
        grind
      · symm
        apply fl _ _ hy (by grind)
        intro j hj
        have := h j hj
        grind
    obtain ⟨ps,path,eq⟩ := ih ord' jp' _ ry fl (T y) start'
    refine ⟨T y :: ps, ⟨ty,path⟩, fun x hx => ?_⟩
    rw [band]
    split
    · exact eq x (by assumption)
    · apply start x hx
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · grind
      · have := lt j hj; grind

theorem chain_of_condition (h : ShtukaCondition g H T l) : Chain g T l := by
  obtain ⟨a,b,hc⟩ := h.compact
  obtain ⟨s,hs,hs'⟩ := first_sample l a
  have r : Ray (fun _ => True) l := ⟨by simp, s,trivial,hs'⟩
  have st : ∀ x, True → (∀ i ∈ l, x ≤ i.1) → T x = g.base := by
    intro x _ hx
    by_cases sx : s ≤ x
    · have cl : Clear l s x := fun i hi => by have := hx i hi; grind
      exact (constant_on_bands h s x sx cl).symm.trans (hc s (.inl hs))
    · exact hc x (.inl (by grind))
  obtain ⟨ps,path,eq⟩ := extract_path g T l h.strict ⟨b,fun y hy => hc y (.inr hy)⟩
    (prescribed_jumps h) _ r (fun x y _ => constant_on_bands h x y) g.base st
  exact ⟨ps,path,funext fun x => eq x trivial⟩

theorem band_initial {x : R} (p : X) (ps : List X) (h : ∀ i ∈ l, x ≤ i.1) :
    band p l ps x = p := by
  cases l with
  | nil => rfl
  | cons i is =>
    have hi := h i (by simp)
    cases ps with
    | nil => rfl
    | cons q qs => rw [band, branch_no (by grind)]

omit [LE R] [OfNat R 1] [Mul R] [Div R] [OrderedScale R] in
theorem band_final {p : X} {ps : List X} {x : R}
    (path : Path g p (l.map Prod.snd) ps) (h : ∀ i ∈ l, i.1 < x) :
    band p l ps x = g.base := by
  induction l generalizing p ps with
  | nil => cases ps <;> simp [Path,band] at * <;> assumption
  | cons i is ih =>
    cases ps with
    | nil => simp [Path] at path
    | cons q qs =>
      rw [band, branch_yes (h i (by simp))]
      exact ih path.2 (fun j hj => h j (by simp [hj]))

theorem last_bound (l : Legs R L) : ∃ b : R, ∀ i ∈ l, i.1 ≤ b := by
  induction l with
  | nil => exact ⟨1,by simp⟩
  | cons i is ih =>
    obtain ⟨b,hb⟩ := ih
    by_cases h : i.1 ≤ b
    · exact ⟨b,fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ h) (hb j)⟩
    · refine ⟨i.1,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · grind
      · have := hb j hj; grind

theorem band_flat (p : X) (l : Legs R L) (ps : List X) : Flat (band p l ps) l := by
  intro x y xy cl
  induction l generalizing p ps with
  | nil => rfl
  | cons i is ih =>
    cases ps with
    | nil => rfl
    | cons q qs =>
      have hi := cl i (by simp)
      have cc : Clear is x y := fun j hj => cl j (by simp [hj])
      by_cases h : i.1 < x
      · rw [band, band, branch_yes h, branch_yes (show i.1 < y by grind)]
        exact ih q qs cc
      · rw [band, band, branch_no h, branch_no (show ¬i.1 < y by grind)]

theorem band_step {p : X} {ps : List X} {x y : R}
    (path : Path g p (l.map Prod.snd) ps) (ord : Ordered l) (xy : x ≤ y)
    (sep : ∀ i ∈ l, ∀ j ∈ l, x ≤ i.1 → i.1 < j.1 → y ≤ j.1) :
    Step g (band p l ps) l x y := by
  refine ⟨band_flat p l ps x y xy, ?_⟩
  induction l generalizing p ps with
  | nil => simp
  | cons i is ih =>
    obtain ⟨lt,ord'⟩ := List.pairwise_cons.mp ord
    cases ps with
    | nil => simp [Path] at path
    | cons q qs =>
      intro j hj xj jy
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [band, band, branch_no (show ¬j.1 < x by grind), branch_yes jy]
        rw [band_initial q qs (fun k hk => sep j (by simp) k (by simp [hk]) xj (lt k hk))]
        exact path.1
      · have ij := lt j hj
        have ix : i.1 < x := by
          have := sep i (by simp) j (by simp [hj])
          grind
        rw [band, band, branch_yes ix, branch_yes (show i.1 < y by grind)]
        exact ih path.2 ord' (fun a ha b hb => sep a (by simp [ha]) b (by simp [hb])) j hj xj jy

theorem condition_of_chain (hd : Dense H) (ord : Ordered l) (ne : Genuine g l)
    (h : Chain g T l) : ShtukaCondition g H T l := by
  obtain ⟨ps,path,rfl⟩ := h
  refine ⟨hd,?_,?_,ord,ne,?_⟩
  · obtain ⟨a,_,ha⟩ := first_sample l 1
    obtain ⟨b,hb⟩ := last_bound l
    refine ⟨a,b,fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact band_initial _ _ (fun i hi => by have := ha i hi; grind)
    · exact band_final path (fun i hi => by have := hb i hi; grind)
  · intro x
    obtain ⟨v,hv,cl⟩ := clear_left l x
    exact ⟨v,hv,fun z hz zx => band_flat _ _ _ z x zx (cl z hz)⟩
  · obtain ⟨e,he,sep⟩ := separate l
    refine ⟨e,he,fun t _ ht te x => band_step path ord (by have := rises x ht; grind) ?_⟩
    intro i hi j hj xi ij
    have := sep t te i hi j hj ij
    have := mul_lt i.1 x t
    grind

theorem shtukaCondition_iff_chain :
    ShtukaCondition g H T l ↔ Dense H ∧ Ordered l ∧ Genuine g l ∧ Chain g T l :=
  ⟨fun h => ⟨h.dense,h.strict,h.nonzero,chain_of_condition h⟩,
   fun ⟨hd,ho,hn,hc⟩ => condition_of_chain hd ho hn hc⟩

theorem independent_of_dense_subgroup {H' : Subgroup R} (h : ShtukaCondition g H T l)
    (hd : Dense H') : ShtukaCondition g H' T l :=
  shtukaCondition_iff_chain.mpr ⟨hd,(shtukaCondition_iff_chain.mp h).2⟩

theorem no_legs_trivial (h : ShtukaCondition g H T []) : T = fun _ => g.base := by
  obtain ⟨ps,_,eq⟩ := chain_of_condition h
  exact eq

theorem unique_band {p q : X} {ps qs : List X}
    (hp : Path g p (l.map Prod.snd) ps) (hq : Path g q (l.map Prod.snd) qs)
    (ord : Ordered l) (D : R → Prop) (ray : Ray D l)
    (eq : ∀ x, D x → band p l ps x = band q l qs x) : p = q ∧ ps = qs := by
  obtain ⟨s,hs,hs'⟩ := ray.sample
  have pq := eq s hs
  rw [band_initial _ _ hs',band_initial _ _ hs'] at pq
  refine ⟨pq,?_⟩
  clear pq hs hs' s
  induction l generalizing p q ps qs D with
  | nil => cases ps <;> cases qs <;> simp [Path] at *
  | cons i is ih =>
    cases ps with
    | nil => simp [Path] at hp
    | cons u us =>
      cases qs with
      | nil => simp [Path] at hq
      | cons v vs =>
        obtain ⟨s,hs,hs'⟩ := ray.sample
        obtain ⟨lt,ord'⟩ := List.pairwise_cons.mp ord
        obtain ⟨b,hb,sep⟩ := separate (i::is)
        obtain ⟨t,ht,tb⟩ := between _ _ hb
        have ry : Ray (fun x => i.1 < x) is := by
          refine ⟨by intros; grind, i.1*t,rises _ ht,fun j hj => ?_⟩
          have := sep t tb i (by simp) j (by simp [hj]) (lt j hj)
          grind
        have ee : ∀ x, i.1 < x → band u is us x = band v is vs x := by
          intro x hx
          have si := hs' i (by simp)
          have ex := eq x (ray.up s x hs (by grind))
          rwa [band, band, branch_yes hx, branch_yes hx] at ex
        obtain ⟨z,hz,hz'⟩ := ry.sample
        have uv := ee z hz
        rw [band_initial _ _ hz',band_initial _ _ hz'] at uv
        have tails := ih hp.2 hq.2 ord' _ ry ee
        rw [uv,tails]

abbrev Solutions (g : Geometry X L) (H : Subgroup R) (l : Legs R L) :=
  {T : R → X // ShtukaCondition g H T l}

noncomputable def vertices (s : Solutions g H l) := Classical.choose (chain_of_condition s.property)

theorem vertices_spec (s : Solutions g H l) :
    Path g g.base (l.map Prod.snd) (vertices s) ∧ s.val = band g.base l (vertices s) :=
  Classical.choose_spec (chain_of_condition s.property)

variable {l' : Legs R L}

noncomputable def moveLegs (ho : Ordered l') (hn : Genuine g l')
    (same : l.map Prod.snd = l'.map Prod.snd) (s : Solutions g H l) : Solutions g H l' :=
  ⟨band g.base l' (vertices s),condition_of_chain s.property.dense ho hn
    ⟨vertices s,same ▸ (vertices_spec s).1,rfl⟩⟩

theorem move_preserves_vertices (ho : Ordered l') (hn : Genuine g l')
    (same : l.map Prod.snd = l'.map Prod.snd) (s : Solutions g H l) :
    vertices (moveLegs ho hn same s) = vertices s := by
  obtain ⟨_,_,hs⟩ := first_sample l' 1
  have spec := vertices_spec (moveLegs ho hn same s)
  exact (unique_band spec.1 (same ▸ (vertices_spec s).1 : Path g g.base (l'.map Prod.snd)
    (vertices s)) ho (fun _ => True) ⟨by simp,_,trivial,hs⟩
    (fun x _ => congrFun spec.2.symm x)).2

theorem move_back (ho : Ordered l) (hn : Genuine g l) (ho' : Ordered l') (hn' : Genuine g l')
    (same : l.map Prod.snd = l'.map Prod.snd) (s : Solutions g H l) :
    moveLegs ho hn same.symm (moveLegs ho' hn' same s) = s := by
  apply Subtype.ext
  change band g.base l (vertices (moveLegs ho' hn' same s)) = s.val
  rw [move_preserves_vertices, ← (vertices_spec s).2]

theorem order_only_bijection (H : Subgroup R) (ho : Ordered l) (hn : Genuine g l)
    (ho' : Ordered l') (hn' : Genuine g l') (same : l.map Prod.snd = l'.map Prod.snd) :
    ∃ f : Solutions g H l → Solutions g H l', ∃ b : Solutions g H l' → Solutions g H l,
      (∀ s, b (f s) = s) ∧ (∀ s, f (b s) = s) ∧ ∀ s, vertices (f s) = vertices s :=
  ⟨moveLegs ho' hn' same,moveLegs ho hn same.symm,move_back ho hn ho' hn' same,
    move_back ho' hn' ho hn same.symm,move_preserves_vertices ho' hn' same⟩

/-- Coordinate dilations in any number of parameters. A constant wall type
is prescribed on every parallel section with the other coordinates fixed. -/
def vary {I : Type} [DecidableEq I] (u : I → R) (i : I) (x : R) (j : I) :=
  if j = i then x else u j

structure MultiCondition {I : Type} [DecidableEq I] (g : Geometry X L) (H : Subgroup R)
    (F : (I → R) → X) (legs : I → Legs R L) : Prop where
  box : ∃ a b : I → R, ∀ u i, u i < a i ∨ b i < u i → F u = g.base
  sections : ∀ u i, ShtukaCondition g H (fun x => F (vary u i x)) (legs i)

theorem multiparameter_constant_type_no_solutions {I : Type} [DecidableEq I]
    (other : ∀ i : I, ∃ j, j ≠ i) {F : (I → R) → X} {legs : I → Legs R L}
    (has : ∃ i, legs i ≠ []) : ¬ MultiCondition g H F legs := by
  rintro h
  obtain ⟨i,hi⟩ := has
  obtain ⟨j,hj⟩ := other i
  obtain ⟨_,b,hb⟩ := h.box
  obtain ⟨y,hy⟩ := large (b j)
  let u : I → R := fun _ => y
  have zero (x : R) : F (vary u i x) = g.base := hb _ j (.inr (by simp [vary,hj,u,hy]))
  have hs := h.sections u i
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hi
  obtain ⟨z,_,_,hz⟩ := prescribed_jumps hs k hk
  change g.pos (F (vary u i k.1)) (F (vary u i z)) = k.2 at hz
  rw [zero,zero] at hz
  exact hs.nonzero k hk (hz.symm.trans ((g.self _ _).mpr rfl))

theorem multi_trivial {I : Type} [DecidableEq I] (i : I)
    (other : ∀ j : I, ∃ k, k ≠ j) {F : (I → R) → X} {legs : I → Legs R L}
    (h : MultiCondition g H F legs) (u : I → R) : F u = g.base := by
  have hi : legs i = [] := by
    apply Classical.byContradiction
    intro hn
    exact multiparameter_constant_type_no_solutions other ⟨i,hn⟩ h
  have hs := h.sections u i
  rw [hi] at hs
  have e := congrFun (no_legs_trivial hs) (u i)
  have eq : vary u i (u i) = u := by funext j; unfold vary; split <;> grind
  change F (vary u i (u i)) = g.base at e
  rwa [eq] at e

/-- N v U means that U is a neighbourhood of v. The orbit of u under
arbitrarily small allowed twists meets each such U. No finiteness of Γ is needed. -/
structure Idelic {Γ : Type} (g : Geometry X L) (H : Subgroup R) (l : Legs R L)
    (N : Γ → (Γ → Prop) → Prop) (act : R → Γ → Γ) (F : Γ → R → X) : Prop where
  compact : ∀ u, Compact g.base (F u)
  strict : Ordered l
  genuine : Genuine g l
  localConst : ∀ v x, ∃ a U, a < x ∧ N v U ∧ ∀ w, U w → ∀ y, a < y → y ≤ x → F w y = F v x
  orbit : ∀ u v U, N v U → ∀ d : R, 1 < d → ∃ t, H.mem t ∧ 1 < t ∧ t < d ∧ U (act t u)
  twists : ∃ e : R, 1 < e ∧ ∀ t, H.mem t → 1 < t → t < e → ∀ u y,
    (Clear l y (y*t) → F (act t u) y = F u (y*t)) ∧
    ∀ i ∈ l, y ≤ i.1 → i.1 < y*t → g.pos (F (act t u) y) (F u (y*t)) = i.2

theorem idelic_galois_constant {Γ : Type} {N : Γ → (Γ → Prop) → Prop}
    {act : R → Γ → Γ} {F : Γ → R → X} (h : Idelic g H l N act F) (u v : Γ) :
    F u = F v := by
  funext x
  obtain ⟨a,U,ha,nu,lc⟩ := h.localConst v x
  obtain ⟨b,hb,cl⟩ := clear_left l x
  obtain ⟨w,hw,aw,bw⟩ := upper_pair ha hb
  obtain ⟨e,he,tw⟩ := h.twists
  obtain ⟨d,hd,de,dg⟩ := lower_pair he (gap hw)
  obtain ⟨t,hm,ht,td,hu⟩ := h.orbit u v U nu d hd
  let y := x/t
  have yx : y*t = x := cancel _ _
  have lt : y < x := yx ▸ rises y ht
  have wy : w < y := (mul_lt _ _ t).mp (by rw [yx]; exact below_gap (by grind))
  have eq := (tw t hm ht (by grind) u y).1
  rw [yx] at eq
  exact (eq (cl y (by grind))).symm.trans (lc _ hu y (by grind) (by grind))

end Classification

/-! Two-dimensional, one-step jet filtrations. A line is given in the
affine chart (1,s) or by (0,1). The trivial filtration has W¹ = 0. -/
namespace Plane

inductive Line where
  | slope : Rat → Line
  | vertical
  deriving DecidableEq

open Line
abbrev Jet := Option Line
abbrev Weight := Int × Int

def gen : Line → Rat × Rat
  | slope s => (1,s)
  | vertical => (0,1)

def inLine (l : Line) (v : Rat × Rat) : Prop :=
  ∃ c : Rat, v = (c * (gen l).1,c * (gen l).2)

def W (j : Jet) : Nat → (Rat × Rat) → Prop
  | 0 => fun _ => True
  | 1 => fun v => match j with
    | none => v = (0,0)
    | some l => inLine l v
  | _+2 => fun v => v = (0,0)

/-- Sorted weight differences in a basis adapted to the two lines. -/
def position : Jet → Jet → Weight
  | none,none => (0,0)
  | none,some _ => (0,1)
  | some _,none => (-1,0)
  | some a,some b => if a = b then (0,0) else (-1,1)

theorem pos_self_iff (p q : Jet) : position p q = (0,0) ↔ p = q := by
  cases p <;> cases q <;> simp [position] <;> split <;> simp_all

def jets : Geometry Jet Weight := ⟨none,(0,0),position,pos_self_iff⟩

def family (t : Rat) : List Jet :=
  [some (slope 0),some vertical,some (slope 1),some (slope t),none]

def fiveTypes : List Weight := [(0,1),(-1,1),(-1,1),(-1,1),(-1,0)]

theorem family_path (t : Rat) (ht : t ≠ 1) :
    Path jets jets.base fiveTypes (family t) := by
  have h : (1 : Rat) ≠ t := Ne.symm ht
  simp [family,fiveTypes,Path,jets,position,h]

structure GL2 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  det : a*d - b*c ≠ 0

def act (M : GL2) (v : Rat × Rat) := (M.a*v.1 + M.b*v.2,M.c*v.1 + M.d*v.2)

def Carries (M : GL2) : Jet → Jet → Prop
  | none,none => True
  | some l,some k => W (some k) 1 (act M (gen l))
  | _,_ => False

def MapsChain (M : GL2) : List Jet → List Jet → Prop
  | [],[] => True
  | p::ps,q::qs => Carries M p q ∧ MapsChain M ps qs
  | _,_ => False

def Equivalent (ps qs : List Jet) := ∃ M : GL2, MapsChain M ps qs

theorem cross_ratio_moduli_n2_m5 (s t : Rat) (_hs : s ≠ 0) (hs' : s ≠ 1)
    (_ht : t ≠ 0) (ht' : t ≠ 1) (ne : s ≠ t) :
    Path jets jets.base fiveTypes (family s) ∧ Path jets jets.base fiveTypes (family t) ∧
    ¬ Equivalent (family s) (family t) := by
  refine ⟨family_path s hs',family_path t ht',?_⟩
  rintro ⟨M,h⟩
  simp [family,MapsChain, Carries,W,inLine,act,gen] at h
  have d := M.det
  grind

theorem infinite_moduli (i j : Nat) (h : i ≠ j) :
    ¬ Equivalent (family (i+2 : Rat)) (family (j+2 : Rat)) := by
  have := Rat.natCast_nonneg (a := i)
  have := Rat.natCast_nonneg (a := j)
  have : (i : Rat) ≠ (j : Rat) := fun he => h (Rat.natCast_inj.mp he)
  exact (cross_ratio_moduli_n2_m5 _ _ (by grind) (by grind) (by grind) (by grind) (by grind)).2.2

end Plane

/-! Exact Abel summation, including the boundary terms in the induction.
The coefficient ring need not carry an order or a logarithm. -/
section Degree
open Lean.Grind
variable {R L X A : Type} [CommRing A]

def bands (deg : X → A) (w : R → A) : X → A → Legs R L → List X → A
  | p, prev, i::is, q::qs => deg p * (w i.1 - prev) + bands deg w q (w i.1) is qs
  | _, _, _, _ => 0

def jumps (deg : X → A) (w : R → A) : X → Legs R L → List X → A
  | p, i::is, q::qs => (deg q - deg p) * w i.1 + jumps deg w q is qs
  | _, _, _ => 0

theorem abel_boundary {g : Geometry X L} (deg : X → A) (w : R → A)
    (base : deg g.base = 0) (l : Legs R L) (p : X) (ps : List X)
    (path : Path g p (l.map Prod.snd) ps) (prev : A) :
    bands deg w p prev l ps + jumps deg w p l ps = -(deg p * prev) := by
  induction l generalizing p ps prev with
  | nil =>
    cases ps with
    | nil =>
      have e : p = g.base := path
      rw [bands,jumps,e,base] <;> grind
    | cons => simp [Path] at path
  | cons i is ih =>
    cases ps with
    | nil => simp [Path] at path
    | cons q qs =>
      have := ih q qs path.2 (w i.1)
      rw [bands,jumps]
      grind

theorem rk_band_sum_formula {g : Geometry X L} (deg : X → A) (w : R → A)
    (base : deg g.base = 0) (l : Legs R L) (ps : List X)
    (path : Path g g.base (l.map Prod.snd) ps) :
    bands deg w g.base 0 l ps = -jumps deg w g.base l ps := by
  have := abel_boundary deg w base l g.base ps path 0
  grind

end Degree

namespace Split
open Plane Plane.Line

/-- Odd integers of either sign, viewed in the rational field. -/
def odd (k : Int) : Rat := 2*(k : Rat)+1

theorem odd_mul (a b : Int) : odd (2*a*b + a + b) = odd a * odd b := by
  simp [odd]
  grind

def Member (x : Qpos) := ∃ a b : Int, x.val * odd b = odd a

def oddGroup : Subgroup Qpos where
  mem := Member
  one := ⟨0,0,Rat.one_mul _⟩
  mul := by
    rintro x y ⟨a,b,hx⟩ ⟨c,d,hy⟩
    refine ⟨2*a*c+a+c,2*b*d+b+d,?_⟩
    change x.val * y.val * odd _ = _
    rw [odd_mul,odd_mul,← hx,← hy]
    grind
  div := by
    rintro x y ⟨a,b,hx⟩ ⟨c,d,hy⟩
    refine ⟨2*a*d+a+d,2*b*c+b+c,?_⟩
    change x.val / y.val * odd _ = _
    rw [odd_mul,odd_mul,← hx,← hy]
    have := Rat.div_mul_cancel (a := x.val) (Rat.ne_of_gt y.property)
    grind

theorem next_odd (x : Rat) : ∃ k : Int, x < odd k ∧ odd k ≤ x + 2 := by
  let r := (x+1)/2
  have hi := Rat.lt_floor_add_one r
  have lo := Rat.floor_le r
  rw [Rat.intCast_add, Rat.intCast_one] at hi
  refine ⟨r.floor,?_⟩
  unfold odd
  dsimp [r] at *
  grind

theorem odd_dense : Dense oddGroup := by
  intro x y xy
  change x.val < y.val at xy
  have h := (Rat.lt_iff_sub_pos _ _).mp xy
  obtain ⟨b,hb,_⟩ := next_odd (2 / (y.val - x.val))
  have hb0 : 0 < odd b := by
    have := Rat.mul_pos (show (0:Rat) < 2 by decide) (Rat.inv_pos.mpr h)
    rw [Rat.div_def] at hb
    grind
  have gap := (Rat.div_lt_iff h).mp hb
  obtain ⟨a,ha,ha'⟩ := next_odd (x.val * odd b)
  have hx := Rat.mul_pos x.property hb0
  have ha0 : 0 < odd a := by grind
  refine ⟨⟨odd a / odd b,Rat.mul_pos ha0 (Rat.inv_pos.mpr hb0)⟩,
    ⟨a,b,Rat.div_mul_cancel (Rat.ne_of_gt hb0)⟩,
    (Rat.lt_div_iff hb0).mpr ha,(Rat.div_lt_iff hb0).mpr ?_⟩
  have eq : odd b * (y.val - x.val) = y.val * odd b - x.val * odd b := by grind
  grind

def two : Qpos := ⟨2,by decide⟩

theorem two_out : ¬Member two := by
  rintro ⟨a,b,h⟩
  have h' : ((2*(2*b+1) : Int) : Rat) = ((2*a+1 : Int) : Rat) := by
    simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat]
    exact h
  have := Rat.intCast_inj.mp h'
  omega

theorem one_two : (1 : Qpos) < two := show (1 : Rat) < 2 by decide

def cuts : Legs Qpos Weight := [(1,(0,1)),(two,(-1,0))]

noncomputable def color (x : Qpos) : Line :=
  open Classical in if Member x then slope 0 else vertical

noncomputable def splitJet (x : Qpos) : Jet :=
  open Classical in if 1 < x ∧ x ≤ two then some (color x) else none

theorem color_fixed (x t : Qpos) (ht : oddGroup.mem t) : color (x*t) = color x := by
  have iff : Member (x*t) ↔ Member x := by
    refine ⟨fun hm => ?_,fun hx => oddGroup.mul hx ht⟩
    have r : (x*t)/t = x := Subtype.ext (Rat.mul_div_cancel (Rat.ne_of_gt t.property))
    exact r ▸ oddGroup.div hm ht
  unfold color
  split <;> split <;> grind

theorem split_modification : Modification jets oddGroup splitJet cuts := by
  refine ⟨two,one_two,fun t hm ht te x => ?_⟩
  have h12 : (1 : Qpos) < two := one_two
  have rise := rises x ht
  have small : x ≤ 1 → x*t < two := by
    have := OrderedScale.mul_lt 1 x t
    have eq : (1 : Qpos)*t = t := (OrderedScale.comm 1 t).trans (OrderedScale.unit t)
    grind
  have cf := color_fixed x t hm
  constructor
  · intro hc
    have h1 : ¬(x ≤ 1 ∧ 1 < x*t) := hc (1,(0,1)) (by simp [cuts])
    have h2 : ¬(x ≤ two ∧ two < x*t) := hc (two,(-1,0)) (by simp [cuts])
    unfold splitJet
    rw [cf]
    split <;> split <;> grind
  · intro i hi xi iy
    simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · change x ≤ 1 at xi
      change 1 < x*t at iy
      rw [splitJet,splitJet,branch_no (show ¬(1 < x ∧ x ≤ two) by grind),branch_yes (show 1 < x*t ∧ x*t ≤ two by grind)]
      rfl
    · change x ≤ two at xi
      change two < x*t at iy
      rw [splitJet,splitJet,branch_yes (show 1 < x ∧ x ≤ two by grind),branch_no (show ¬(1 < x*t ∧ x*t ≤ two) by grind)]
      rfl

theorem split_not_left : ¬LeftConst splitJet := by
  intro lc
  obtain ⟨v,hv,h⟩ := lc two
  have h12 : (1 : Qpos) < two := one_two
  obtain ⟨w,hw,vw,ow⟩ := upper_pair hv h12
  obtain ⟨t,hm,wt,tt⟩ := odd_dense w two hw
  have eq := h t (by grind) (by grind)
  change Member t at hm
  have h1 : 1 < t ∧ t ≤ two := by grind
  have h2 : 1 < two ∧ two ≤ two := by grind
  rw [splitJet,splitJet,branch_yes h1,branch_yes h2] at eq
  simp [color,two_out,hm] at eq

theorem left_const_necessary_counterexample :
    Dense oddGroup ∧ Ordered cuts ∧ Genuine jets cuts ∧ Compact jets.base splitJet ∧
    Modification jets oddGroup splitJet cuts ∧ ¬ LeftConst splitJet ∧ ¬ Chain jets splitJet cuts := by
  have ho : Ordered cuts := by
    simp [Ordered,cuts]
    exact one_two
  have ne : Genuine jets cuts := by simp [Genuine,cuts,jets]
  refine ⟨odd_dense,ho,ne,⟨1,two,?_⟩,split_modification,split_not_left,fun h =>
    split_not_left (condition_of_chain odd_dense ho ne h).left_const⟩
  intro x hx
  rw [splitJet,branch_no (by grind)]
  rfl

end Split

/-! Elementary linear algebra over the rationals. One extra unknown suffices.
We eliminate one scalar equation by an injective map into its kernel. -/
namespace Linear

abbrev V (n : Nat) := Fin n → Rat
variable {m n : Nat}

def mix (a : Rat) (x : V n) (b : Rat) (y : V n) : V n :=
  fun i => a * x i + b * y i

def Form (f : V n → Rat) :=
  ∀ a x b y, f (mix a x b y) = a * f x + b * f y

def LinearMap (f : V m → V n) :=
  ∀ a x b y, f (mix a x b y) = mix a (f x) b (f y)

def nz (v : V n) := ∃ i, v i ≠ 0
def shift (v : V n) : V (n+1) := Fin.cases 0 v
def head (n : Nat) : V (n+1) := Fin.cases 1 (fun _ => 0)

theorem shift_linear : LinearMap (shift (n := n)) := by
  intro a x b y
  funext i
  cases i using Fin.cases <;> simp [shift,mix,Rat.add_zero]

theorem shift_nz {x : V n} (h : nz x) : nz (shift x) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i.succ,by simp [shift,hi]⟩

theorem decompose (u : V (n+1)) :
    u = mix (u 0) (head n) 1 (shift (fun i => u i.succ)) := by
  funext i
  cases i using Fin.cases <;> simp [head,shift,mix,Rat.add_zero,Rat.zero_add]

theorem pivot {f : V (n+1) → Rat} (hf : Form f) (w : V (n+1)) (hw : f w ≠ 0) :
    ∃ v, v 0 ≠ 0 ∧ f v ≠ 0 := by
  by_cases h : f (head n) = 0
  · by_cases hz : w 0 = 0
    · refine ⟨mix 1 (head n) 1 w, ?_, ?_⟩
      · simp [mix,head,hz,Rat.add_zero]
      · rw [hf,h]
        grind
    · exact ⟨w,hz,hw⟩
  · exact ⟨head n,by simp [head],h⟩

theorem injectIntoKernel (f : V (n+1) → Rat) (hf : Form f) :
    ∃ j : V n → V (n+1), LinearMap j ∧ (∀ x, nz x → nz (j x)) ∧ ∀ x, f (j x) = 0 := by
  by_cases h : ∃ w, f w ≠ 0
  · obtain ⟨w,hw⟩ := h
    obtain ⟨v,hv,hf'⟩ := pivot hf w hw
    let j : V n → V (n+1) := fun x => mix (f v) (shift x) (-(f (shift x))) v
    refine ⟨j,?_,?_,?_⟩
    · intro a x b y
      funext i
      dsimp [j]
      rw [shift_linear a x b y,hf]
      unfold mix
      grind
    · rintro x ⟨i,hi⟩
      by_cases e : f (shift x) = 0
      · refine ⟨i.succ,?_⟩
        dsimp [j,mix]
        rw [e]
        simp only [shift,Fin.cases_succ]
        grind
      · refine ⟨0,?_⟩
        change f v * 0 + -(f (shift x)) * v 0 ≠ 0
        grind
    · intro x
      dsimp [j]
      rw [hf]
      grind
  · exact ⟨shift,shift_linear,fun _ hx => shift_nz hx,fun x =>
      Classical.byContradiction fun he => h ⟨shift x,he⟩⟩

def Bilinear (B : V m → V n → Rat) :=
  (∀ u, Form (B u)) ∧ ∀ v, Form (fun u => B u v)

theorem bilinear_kernel (B : V n → V (n+1) → Rat) (hb : Bilinear B) :
    ∃ v, nz v ∧ ∀ u, B u v = 0 := by
  induction n with
  | zero =>
    refine ⟨head 0,⟨0,by simp [head]⟩,fun u => ?_⟩
    have e : mix 0 u 0 u = u := funext fun i => Fin.elim0 i
    have h := hb.2 (head 0) 0 u 0 u
    rw [e] at h
    grind
  | succ n ih =>
    obtain ⟨j,hj,inj,kill⟩ := injectIntoKernel (B (head n)) (hb.1 _)
    let C : V n → V (n+1) → Rat := fun u v => B (shift u) (j v)
    have hc : Bilinear C := by
      constructor
      · intro u a x b y
        unfold C
        rw [hj, hb.1]
      · intro v a x b y
        dsimp [C]
        rw [shift_linear a x b y]
        exact hb.2 _ _ _ _ _
    obtain ⟨v,hv,hc'⟩ := ih C hc
    refine ⟨j v,inj v hv,fun u => ?_⟩
    have r := hb.2 (j v) (u 0) (head n) 1 (shift (fun i => u i.succ))
    dsimp only at r
    rw [← decompose,kill] at r
    have hh := hc' (fun i => u i.succ)
    unfold C at hh
    rw [hh] at r
    grind

end Linear

/-! Full parabolics [[A,B],[0,D]]. The lower left zero block is implicit. -/
namespace Blocks
open Linear

abbrev Mat (p q : Nat) := Fin p → Fin q → Rat
variable {p q n : Nat}

def total : {n : Nat} → V n → Rat
  | 0, _ => 0
  | _+1, f => f 0 + total (fun i => f i.succ)

theorem total_zero : total (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,Rat.add_zero]

theorem total_factor (f : V n) (b : Rat) :
    total (fun i => f i * b) = total f * b := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,ih (fun i => f i.succ),Rat.add_mul]

theorem total_factor_left (f : V n) (b : Rat) :
    total (fun i => b * f i) = b * total f := by
  rw [Rat.mul_comm b,← total_factor]
  exact congrArg total (funext fun _ => Rat.mul_comm _ _)

structure P (p q : Nat) where
  A : Mat p p
  B : Mat p q
  D : Mat q q

instance : Zero (P p q) := ⟨⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩⟩

theorem ext {x y : P p q} (a : ∀ i j, x.A i j = y.A i j)
    (b : ∀ i j, x.B i j = y.B i j) (d : ∀ i j, x.D i j = y.D i j) : x = y := by
  have ha : x.A = y.A := funext fun i => funext (a i)
  have hb : x.B = y.B := funext fun i => funext (b i)
  have hd : x.D = y.D := funext fun i => funext (d i)
  cases x; cases y
  simp only at ha hb hd
  rw [ha,hb,hd]

def product (x y : P p q) : P p q :=
  ⟨fun i j => total fun k => x.A i k * y.A k j,
   fun i j => (total fun k => x.A i k * y.B k j) + (total fun k => x.B i k * y.D k j),
   fun i j => total fun k => x.D i k * y.D k j⟩

instance : Mul (P p q) := ⟨product⟩

def combine (a : Rat) (x : P p q) (b : Rat) (y : P p q) : P p q :=
  ⟨fun i => mix a (x.A i) b (y.A i),fun i => mix a (x.B i) b (y.B i),
   fun i => mix a (x.D i) b (y.D i)⟩

def Functional (τ : P p q → Rat) :=
  ∀ a x b y, τ (combine a x b y) = a * τ x + b * τ y

/-- The extra scalar occupies all columns of B. Right-kernel test matrices
are supported on the top p rows. The bottom block D vanishes. -/
def rowTest (u : V p) (v : V (p+1)) : P p q :=
  ⟨fun i j => u i * v j.succ,fun i _ => u i * v 0,fun _ _ => 0⟩

/-- Dual construction supported on the final q columns. -/
def colTest (u : V q) (v : V (q+1)) : P p q :=
  ⟨fun _ _ => 0,fun _ j => v 0 * u j,fun i j => v i.succ * u j⟩

theorem row_bilinear {τ : P p q → Rat} (h : Functional τ) :
    Bilinear (fun u v => τ (rowTest u v)) := by
  constructor <;> intro w a x b y <;> dsimp only <;> rw [← h] <;>
    apply congrArg τ <;> apply ext <;> intros <;> simp only [rowTest,combine,mix] <;> grind

theorem col_bilinear {τ : P p q → Rat} (h : Functional τ) :
    Bilinear (fun u v => τ (colTest u v)) := by
  constructor <;> intro w a x b y <;> dsimp only <;> rw [← h] <;>
    apply congrArg τ <;> apply ext <;> intros <;> simp only [colTest,combine,mix] <;> grind

theorem mul_row (z : P p q) (u : V p) (v : V (p+1)) :
    z * rowTest u v = rowTest (fun i => total (fun k => z.A i k * u k)) v := by
  change product _ _ = _
  apply ext <;> intros <;>
    simp [product,rowTest,← Rat.mul_assoc,total_factor,total_zero,Rat.add_zero]

theorem col_mul (z : P p q) (u : V q) (v : V (q+1)) :
    colTest u v * z = colTest (fun j => total (fun k => u k * z.D k j)) v := by
  change product _ _ = _
  apply ext <;> intros <;>
    simp [product,colTest,Rat.mul_assoc,total_factor_left,total_zero,Rat.zero_add]

theorem row_nonzero (hp : 0 < p) (hq : 0 < q) {v : V (p+1)} (hv : nz v) :
    rowTest (q := q) (fun _ => 1) v ≠ (0 : P p q) := by
  intro h
  obtain ⟨i,hi⟩ := hv
  cases i using Fin.cases with
  | zero =>
    have e := congrArg (fun x : P p q => x.B ⟨0,hp⟩ ⟨0,hq⟩) h
    exact hi ((Rat.one_mul _).symm.trans e)
  | succ j =>
    have e := congrArg (fun x : P p q => x.A ⟨0,hp⟩ j) h
    exact hi ((Rat.one_mul _).symm.trans e)

theorem col_nonzero (hp : 0 < p) (hq : 0 < q) {v : V (q+1)} (hv : nz v) :
    colTest (p := p) (fun _ => 1) v ≠ (0 : P p q) := by
  intro h
  obtain ⟨i,hi⟩ := hv
  cases i using Fin.cases with
  | zero =>
    have e := congrArg (fun x : P p q => x.B ⟨0,hp⟩ ⟨0,hq⟩) h
    exact hi ((Rat.mul_one _).symm.trans e)
  | succ j =>
    have e := congrArg (fun x : P p q => x.D j ⟨0,hq⟩) h
    exact hi ((Rat.mul_one _).symm.trans e)

def BothKernels (τ : P p q → Rat) :=
  (∃ x : P p q, x ≠ 0 ∧ ∀ z, τ (z*x) = 0) ∧ (∃ y : P p q, y ≠ 0 ∧ ∀ z, τ (y*z) = 0)

theorem block_parabolic_no_frobenius_form (hp : 0 < p) (hq : 0 < q)
    (τ : P p q → Rat) (h : Functional τ) : BothKernels τ := by
  constructor
  · obtain ⟨v,hv,ker⟩ := bilinear_kernel _ (row_bilinear h)
    refine ⟨_,row_nonzero hp hq hv,fun z => ?_⟩
    rw [mul_row]
    exact ker _
  · obtain ⟨v,hv,ker⟩ := bilinear_kernel _ (col_bilinear h)
    refine ⟨_,col_nonzero hp hq hv,fun z => ?_⟩
    rw [col_mul]
    exact ker _

abbrev B2 := P 1 1
abbrev P21 := P 2 1

theorem kummer_upper2_no_frobenius_form (τ : B2 → Rat) (h : Functional τ) :
    BothKernels τ := block_parabolic_no_frobenius_form (by decide) (by decide) τ h

theorem selmer_parabolic3_no_frobenius_form (τ : P21 → Rat) (h : Functional τ) :
    BothKernels τ := block_parabolic_no_frobenius_form (by decide) (by decide) τ h

def trace (x : P p q) : Rat := total (fun i => x.A i i) + total (fun j => x.D j j)

def Strict (x : P p q) := (∀ i j, x.A i j = 0) ∧ ∀ i j, x.D i j = 0

theorem strict_square_zero {x y : P p q} (hx : Strict x) (hy : Strict y) :
    x*y = 0 := by
  change product x y = _
  apply ext <;> intros <;> simp [product,hx.1,hy.2,total_zero,Rat.add_zero] <;> rfl

theorem dieudonne_nilpotent_trace_zero {x : P p q} (hx : Strict x) (z : P p q) :
    trace (z*x) = 0 ∧ trace (x*z) = 0 := by
  change trace (product z x) = 0 ∧ trace (product x z) = 0
  simp [trace,product,hx.1,hx.2,total_zero,Rat.add_zero]

theorem total_delta (i : Fin n) (f : V n) :
    total (fun j => if j = i then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [total,Fin.succ_ne_zero,total_zero,Rat.add_zero]
    | succ i =>
      simp only [total,Fin.succ_inj,Ne.symm (Fin.succ_ne_zero i),↓reduceIte,Rat.zero_add]
      exact ih i (fun j => f j.succ)

def unitMat (i j : Fin n) : Mat n n :=
  fun k l => if k = i then (if l = j then 1 else 0) else 0

theorem diagonal_test (x : Mat n n) (i j : Fin n) :
    total (fun k => total (fun l => unitMat j i k l * x l k)) = x i j := by
  have row (k : Fin n) : total (fun l => unitMat j i k l * x l k) =
      if k = j then x i k else 0 := by
    by_cases h : k = j
    · have e : (fun l => unitMat j i k l * x l k) =
          (fun l => if l = i then x l k else 0) := by
        funext l
        simp only [unitMat,h,↓reduceIte]
        split <;> simp
      rw [e,branch_yes h]
      exact total_delta i (fun l => x l k)
    · simp [unitMat,h,total_zero]
  simp only [row]
  exact total_delta j (fun k => x i k)

theorem trace_radical_exact (x : P p q) : (∀ z, trace (z*x) = 0) ↔ Strict x := by
  refine ⟨fun h => ⟨?_,?_⟩,fun hx z => (dieudonne_nilpotent_trace_zero hx z).1⟩
  · intro i j
    have e := h ⟨unitMat j i,fun _ _ => 0,fun _ _ => 0⟩
    change trace (product _ x) = 0 at e
    simpa only [trace,product,Rat.zero_mul,total_zero,Rat.add_zero,diagonal_test] using e
  · intro i j
    have e := h ⟨fun _ _ => 0,fun _ _ => 0,unitMat j i⟩
    change trace (product _ x) = 0 at e
    simpa only [trace,product,Rat.zero_mul,total_zero,Rat.zero_add,diagonal_test] using e

/-- Closed-form witnesses in the two small algebras. If the first test
already vanishes use it. Otherwise cancel against the second test. -/
def witness (τ : P p 1 → Rat) (x y : P p 1) :=
  if τ x = 0 then x else combine (τ y) x (-(τ x)) y

theorem witness_zero {τ : P p 1 → Rat} (h : Functional τ) (x y : P p 1) :
    τ (witness τ x y) = 0 := by
  unfold witness
  split
  · assumption
  · rw [h]
    grind

theorem last_column {x : P p 1} (hx : ∀ i j, x.A i j = 0) (z : P p 1) :
    x*z = combine (z.D 0 0) x 0 x := by
  change product x z = _
  apply ext
  · intro i j
    simp [product,hx,combine,mix,total_zero,Rat.add_zero]
  · intro i j
    have hj : j = 0 := by omega
    subst j
    simp [product,hx,combine,mix,total,Rat.add_zero,Rat.zero_add,total_zero,Rat.mul_comm]
  · intro i j
    have hj : j = 0 := by omega
    subst j
    simp [product,combine,mix,total,Rat.add_zero,Rat.mul_comm]

theorem witness_kernel {τ : P p 1 → Rat} (h : Functional τ) {x y : P p 1}
    (hx : ∀ i j, x.A i j = 0) (hy : ∀ i j, y.A i j = 0) (z : P p 1) :
    τ (witness τ x y * z) = 0 := by
  have hw : ∀ i j, (witness τ x y).A i j = 0 := by
    intro i j
    unfold witness
    split <;> simp [combine,mix,hx,hy,Rat.add_zero]
  rw [last_column hw,h,witness_zero h]
  grind

def e12 : B2 := ⟨fun _ _ => 0,fun _ _ => 1,fun _ _ => 0⟩
def e22 : B2 := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 1⟩
def e13 : P21 := ⟨fun _ _ => 0,fun i _ => if i = 0 then 1 else 0,fun _ _ => 0⟩
def e23 : P21 := ⟨fun _ _ => 0,fun i _ => if i = 1 then 1 else 0,fun _ _ => 0⟩

theorem kummer_witness (τ : B2 → Rat) (h : Functional τ) :
    witness τ e12 e22 ≠ 0 ∧ ∀ z, τ (witness τ e12 e22 * z) = 0 := by
  refine ⟨?_,witness_kernel h (fun _ _ => rfl) (fun _ _ => rfl)⟩
  unfold witness
  split
  · intro e
    have eq := congrArg (fun x : B2 => x.B 0 0) e
    exact (by decide : (1 : Rat) ≠ 0) eq
  · intro e
    have eq := congrArg (fun x : B2 => x.D 0 0) e
    change τ e22 * 0 + -(τ e12) * 1 = 0 at eq
    grind

theorem selmer_witness (τ : P21 → Rat) (h : Functional τ) :
    Strict (witness τ e13 e23) ∧ witness τ e13 e23 ≠ 0 ∧
    ∀ z, τ (witness τ e13 e23 * z) = 0 := by
  refine ⟨?_,?_,witness_kernel h (fun _ _ => rfl) (fun _ _ => rfl)⟩
  · unfold witness
    split <;> simp [Strict,combine,mix,e13,e23,Rat.add_zero]
  · unfold witness
    split
    · intro e
      have eq := congrArg (fun x : P21 => x.B 0 0) e
      exact (by decide : (1 : Rat) ≠ 0) eq
    · intro e
      have eq := congrArg (fun x : P21 => x.B 1 0) e
      change τ e23 * 0 + -(τ e13) * 1 = 0 at eq
      grind

end Blocks

/-! Axiom 7(iii). The trace-radical is the RIGHT kernel, with x in the
second slot. Discreteness is a separate hypothesis. -/
structure ShtukaAlgebraInterface {A : Type} [Mul A] (τ : A → Rat) where
  Vec : A → Int → Prop
  BddAt : A → Rat → Int → Prop
  zero_bounded : ∀ z b, BddAt z 0 b
  duality : ∀ x b, Vec x b ↔ ∀ z, BddAt z (τ (z*x)) b

section Duality
variable {A : Type} [Mul A] {τ : A → Rat}

def Radical (τ : A → Rat) (x : A) := ∀ z, τ (z*x) = 0

theorem axiom7_trace_duality_radical_collapse (S : ShtukaAlgebraInterface τ)
    {x : A} (hx : Radical τ x) (b : Int) : S.Vec x b := by
  apply (S.duality x b).mpr
  intro z
  rw [hx z]
  exact S.zero_bounded z b

variable [Zero A]

def Discrete (S : ShtukaAlgebraInterface τ) := ∀ x : A, x ≠ 0 → ∃ b, ¬ S.Vec x b

theorem discrete_trivial_radical (S : ShtukaAlgebraInterface τ) (hd : Discrete S)
    {x : A} (hx : Radical τ x) : x = 0 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨b,hb⟩ := hd x ne
  exact hb (axiom7_trace_duality_radical_collapse S hx b)

theorem radical_obstruction (h : ∃ x, x ≠ 0 ∧ Radical τ x) :
    ¬ ∃ S : ShtukaAlgebraInterface τ, Discrete S := by
  rintro ⟨S,hd⟩
  obtain ⟨x,ne,hx⟩ := h
  exact ne (discrete_trivial_radical S hd hx)

end Duality

open Blocks in
theorem block_parabolic_unsatisfiable {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (τ : P p q → Rat) (h : Functional τ) : ¬ ∃ S : ShtukaAlgebraInterface τ, Discrete S :=
  radical_obstruction (block_parabolic_no_frobenius_form hp hq τ h).1

theorem kummer_unsatisfiable (τ : Blocks.B2 → Rat) (h : Blocks.Functional τ) :
    ¬ ∃ S : ShtukaAlgebraInterface τ, Discrete S :=
  radical_obstruction (Blocks.kummer_upper2_no_frobenius_form τ h).1

theorem selmer_unsatisfiable (τ : Blocks.P21 → Rat) (h : Blocks.Functional τ) :
    ¬ ∃ S : ShtukaAlgebraInterface τ, Discrete S :=
  radical_obstruction (Blocks.selmer_parabolic3_no_frobenius_form τ h).1

/-! General rational matrix representations. We prove nilpotent trace zero
by eliminating a coordinate of the image along a kernel vector. -/
namespace Linear
open Blocks
variable {n : Nat}

def basis (i : Fin n) : V n := fun j => if i = j then 1 else 0
def zeroV (n : Nat) : V n := fun _ => 0

theorem basis_zero : basis (0 : Fin (n+1)) = head n := by
  funext i
  cases i using Fin.cases with
  | zero => simp [basis,head]
  | succ j => simp [basis,head,Ne.symm (Fin.succ_ne_zero j)]

theorem basis_succ (i : Fin n) : basis i.succ = shift (basis i) := by
  funext j
  cases j using Fin.cases <;> simp [basis,shift,Fin.succ_ne_zero]

theorem form_total {f : V n → Rat} (hf : Form f) (v : V n) :
    total (fun i => v i * f (basis i)) = f v := by
  induction n with
  | zero =>
    have eq : mix 0 v 0 v = v := funext fun i => Fin.elim0 i
    have h := hf 0 v 0 v
    rw [eq] at h
    rw [total]
    grind
  | succ n ih =>
    have lin : Form (fun u : V n => f (shift u)) := by
      intro a x b y
      dsimp only
      rw [shift_linear a x b y,hf]
    have h := ih lin (fun i => v i.succ)
    have e := hf (v 0) (head n) 1 (shift (fun i => v i.succ))
    rw [← decompose,Rat.one_mul] at e
    simp only [total,basis_zero,basis_succ]
    exact (congrArg (fun t => v 0 * f (head n) + t) h).trans e.symm

theorem total_sub (f g : V n) :
    total (fun i => f i - g i) = total f - total g := by
  induction n with
  | zero => rw [total,total,total]; grind
  | succ n ih =>
    simp only [total,ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

abbrev End (n : Nat) := V n → V n
def tr (f : End n) := total fun i => f (basis i) i

def power (f : End n) : Nat → End n
  | 0 => fun v => v
  | k+1 => fun v => f (power f k v)

def Nilpotent (f : End n) := ∃ k, ∀ v, power f k v = zeroV n

theorem zero_map {f : End n} (h : LinearMap f) : f (zeroV n) = zeroV n := by
  have e : mix 0 (zeroV n) 0 (zeroV n) = zeroV n := by
    funext i; simp [mix,zeroV,Rat.add_zero]
  have he := h 0 (zeroV n) 0 (zeroV n)
  rw [e] at he
  exact he.trans (by funext i; simp [mix,zeroV,Rat.add_zero])

theorem kernel_in_image {f : End n} (hf : LinearMap f) (nil : Nilpotent f) {u : V n} (hu : f u ≠ zeroV n) :
    ∃ w, f w ≠ zeroV n ∧ f (f w) = zeroV n := by
  obtain ⟨k,hk⟩ := nil
  have stop := hk u
  clear hk
  induction k with
  | zero => exact (hu ((congrArg f stop).trans (zero_map hf))).elim
  | succ k ih =>
    cases k with
    | zero => exact (hu stop).elim
    | succ k =>
      by_cases h : f (power f k u) = zeroV n
      · exact ih h
      · exact ⟨power f k u,h,stop⟩

def proj (v : V n) (i : Fin n) (x : V n) : V n :=
  fun j => x j - v j * (x i / v i)

theorem proj_linear (v : V n) (i : Fin n) : LinearMap (proj v i) := by
  intro a x b y
  funext j
  simp only [proj,mix,Rat.div_def]
  grind

theorem proj_kill {f : End n} (hf : LinearMap f) {v : V n} (h : f v = zeroV n)
    (i : Fin n) (x : V n) : f (proj v i x) = f x := by
  have e : proj v i x = mix 1 x (-(x i / v i)) v := by
    funext j
    simp only [proj,mix]
    grind
  rw [e,hf,h]
  funext j
  simp [mix,zeroV,Rat.add_zero]

theorem proj_nil {f : End n} (hf : LinearMap f) (nil : Nilpotent f)
    {v : V n} (h : f v = zeroV n) (i : Fin n) :
    Nilpotent (fun x => proj v i (f x)) := by
  let g := fun x => proj v i (f x)
  have eq (k : Nat) (u : V n) : power g (k+1) u = proj v i (power f (k+1) u) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change proj v i (f (power g (k+1) u)) = _
      rw [ih,proj_kill hf h]
      rfl
  obtain ⟨k,hk⟩ := nil
  refine ⟨k+1,fun u => ?_⟩
  change power g (k+1) u = _
  rw [eq]
  change proj v i (f (power f k u)) = _
  rw [hk,zero_map hf,zero_map (proj_linear v i)]

theorem proj_trace {f : End n} (hf : LinearMap f) {v : V n} (h : f v = zeroV n)
    (i : Fin n) : tr (fun x => proj v i (f x)) = tr f := by
  have lin : Form (fun x => f x i / v i) := by
    intro a x b y
    dsimp only
    rw [hf]
    simp only [mix,Rat.div_def]
    grind
  have eq := form_total lin v
  rw [h] at eq
  unfold tr proj
  rw [total_sub (fun j => f (basis j) j) (fun j => v j * (f (basis j) i / v i)),eq]
  simp [zeroV,Rat.div_def,Rat.sub_eq_add_neg,Rat.add_zero]

theorem nil_trace_support (k : Nat) (s : List (Fin n)) (len : s.length ≤ k)
    (f : End n) (hf : LinearMap f) (nil : Nilpotent f)
    (supp : ∀ x i, f x i ≠ 0 → i ∈ s) : tr f = 0 := by
  induction k generalizing f s with
  | zero =>
    have he : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst s
    have e : (fun i => f (basis i) i) = zeroV n := by
      funext i
      exact Classical.byContradiction (fun hi => List.not_mem_nil (supp _ _ hi))
    exact (congrArg total e).trans total_zero
  | succ k ih =>
    by_cases h : ∃ u, f u ≠ zeroV n
    · obtain ⟨u,hu⟩ := h
      obtain ⟨w,hw,hk⟩ := kernel_in_image hf nil hu
      have ex : ∃ i, f w i ≠ 0 := by
        apply Classical.byContradiction
        intro hn
        exact hw (funext fun j => Classical.byContradiction fun e => hn ⟨j,e⟩)
      obtain ⟨i,hi⟩ := ex
      have hs := supp w i hi
      rw [← proj_trace hf hk i]
      apply ih (s.erase i) (by rw [List.length_erase_of_mem hs]; omega) _ _
        (proj_nil hf nil hk i)
      · intro x j hj
        unfold proj at hj
        by_cases e : j = i
        · subst j
          have := Rat.div_mul_cancel (a := f x i) hi
          grind
        · apply (List.mem_erase_of_ne e).mpr
          by_cases hx : f x j = 0
          · apply supp w
            intro hw'
            rw [hw',hx] at hj
            grind
          · exact supp x j hx
      · intro a x b y
        dsimp only
        rw [hf,proj_linear _ _ a]
    · have hz (x : V n) : f x = zeroV n := Classical.byContradiction fun he => h ⟨x,he⟩
      simp [tr,hz,zeroV,total_zero]

theorem nilpotent_trace_zero {f : End n} (hf : LinearMap f) (nil : Nilpotent f) :
    tr f = 0 :=
  nil_trace_support n (List.ofFn (fun i : Fin n => i)) (by simp) f hf nil
    (fun _ i _ => List.mem_ofFn.mpr ⟨i,rfl⟩)

end Linear

open Linear in
structure MatrixRepresentation (A : Type) [Mul A] (n : Nat) where
  act : A → Linear.End n
  linear : ∀ x, LinearMap (act x)
  product : ∀ x y v, act (x*y) v = act x (act y v)

namespace MatrixRepresentation
open Linear
variable {A : Type} [Zero A] [Mul A] {n : Nat} (ρ : MatrixRepresentation A n)
def standardTrace (x : A) := tr (ρ.act x)

/-- The nil radical test in a finite-dimensional matrix algebra. -/
def NilRad (x : A) := ∀ z, Nilpotent (ρ.act (z*x))

omit [Zero A] in
theorem nil_radical_in_trace {x : A} (hx : ρ.NilRad x) :
    Radical ρ.standardTrace x :=
  fun z => nilpotent_trace_zero (ρ.linear _) (hx z)

theorem standard_trace_semisimplicity (S : ShtukaAlgebraInterface ρ.standardTrace)
    (hd : Discrete S) {x : A} (hx : ρ.NilRad x) : x = 0 :=
  discrete_trivial_radical S hd (ρ.nil_radical_in_trace hx)

/-- In particular every left ideal consisting of nilpotent operators vanishes. -/
theorem no_nil_left_ideal (S : ShtukaAlgebraInterface ρ.standardTrace) (hd : Discrete S)
    (I : A → Prop) (left : ∀ z x, I x → I (z*x))
    (nil : ∀ x, I x → Nilpotent (ρ.act x)) (x : A) (hx : I x) : x = 0 :=
  ρ.standard_trace_semisimplicity S hd (fun z => nil _ (left z x hx))

end MatrixRepresentation

/-! Jacobson's left-inverse criterion. We show directly that J is killed
by the standard trace pairing, without assuming that J is nilpotent.
A dependence of v, f v, ..., f^n v gives a fixed vector for a left multiple
of f unless one of the iterates already vanishes. -/
namespace Linear
open Blocks
variable {n m : Nat}

def orbitSum (f : End n) : {m : Nat} → V n → V m → V n
  | 0, _, _ => zeroV n
  | _+1, v, c => mix (c 0) v 1 (orbitSum f (f v) (fun i => c i.succ))

theorem orbit_linear (f : End n) (v : V n) : LinearMap (orbitSum f (m := m) v) := by
  induction m generalizing v with
  | zero =>
    intro a x b y
    funext i
    simp [orbitSum,mix,zeroV,Rat.add_zero]
  | succ m ih =>
    intro a x b y
    have e := ih (f v) a (fun i => x i.succ) b (fun i => y i.succ)
    simp only [orbitSum]
    change mix (a*x 0+b*y 0) v 1
      (orbitSum f (f v) (mix a (fun i => x i.succ) b (fun i => y i.succ))) = _
    rw [e]
    funext i
    simp only [mix]
    grind

theorem total_mix (a : Rat) (x : V n) (b : Rat) (y : V n) :
    total (mix a x b y) = a * total x + b * total y := by
  induction n with
  | zero => simp [total,Rat.add_zero]
  | succ n ih =>
    have e := ih (fun i => x i.succ) (fun i => y i.succ)
    simp only [total]
    change (a*x 0 + b*y 0) + total (mix a (fun i => x i.succ) b (fun i => y i.succ)) = _
    rw [e]
    grind

def dot (x y : V n) := total (fun i => x i * y i)

theorem dot_linear (x : V n) : Form (dot x) := by
  intro a u b v
  unfold dot
  rw [← total_mix]
  apply congrArg total
  funext i
  simp only [mix]
  grind

theorem dot_comm (x y : V n) : dot x y = dot y x :=
  congrArg total (funext fun _ => Rat.mul_comm _ _)

theorem orbit_dependence (f : End n) (v : V n) :
    ∃ c : V (n+1), nz c ∧ orbitSum f v c = zeroV n := by
  let B := fun (u : V n) (c : V (n+1)) => dot u (orbitSum f v c)
  have hb : Bilinear B := by
    constructor
    · intro u a x b y
      unfold B
      rw [orbit_linear f v a,dot_linear]
    · intro c a x b y
      dsimp only [B]
      rw [dot_comm (mix _ _ _ _),dot_linear,dot_comm x,dot_comm y]
  obtain ⟨c,hc,h⟩ := bilinear_kernel B hb
  refine ⟨c,hc,?_⟩
  funext i
  have eq := h (basis i)
  change total (fun j => basis i j * orbitSum f v c j) = 0 at eq
  have e : (fun j => basis i j * orbitSum f v c j) =
      (fun j => if j = i then orbitSum f v c j else 0) := by
    funext j
    unfold basis
    by_cases hji : j = i
    · subst j; simp
    · simp [hji,Ne.symm hji]
  rw [e,total_delta i (orbitSum f v c)] at eq
  exact eq

theorem power_zero {f : End n} (hf : LinearMap f) (k : Nat) :
    power f k (zeroV n) = zeroV n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (power f k _) = _
    rw [ih,zero_map hf]

theorem power_next (f : End n) (k : Nat) (v : V n) :
    power f (k+1) v = power f k (f v) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

end Linear

namespace MatrixRepresentation
open Linear
variable {A : Type} [Mul A] {n : Nat} (ρ : MatrixRepresentation A n)

/-- Closure of the represented algebra under identity and rational linear combinations. -/
structure Unital : Prop where
  unit : ∃ e, ∀ v, ρ.act e v = v
  span : ∀ (a : Rat) (x : A) (b : Rat) (y : A), ∃ z, ∀ v,
    ρ.act z v = mix a (ρ.act x v) b (ρ.act y v)

/-- Every 1 - z x has a left inverse in the represented algebra. -/
def Jacobson (x : A) := ∀ z, ∃ b, ∀ v, ρ.act b (mix 1 v (-1) (ρ.act (z*x) v)) = v

theorem orbit_in_algebra (alg : ρ.Unital) (z : A) {m : Nat} (c : V m) :
    ∃ y, ∀ v, ρ.act y v = orbitSum (ρ.act z) v c := by
  obtain ⟨e,he⟩ := alg.unit
  induction m with
  | zero =>
    obtain ⟨y,hy⟩ := alg.span 0 e 0 e
    refine ⟨y,fun v => ?_⟩
    rw [hy]
    funext i
    simp [orbitSum,mix,zeroV,Rat.add_zero]
  | succ m ih =>
    obtain ⟨y,hy⟩ := ih (fun i => c i.succ)
    obtain ⟨w,hw⟩ := alg.span (c 0) e 1 (y*z)
    refine ⟨w,fun v => ?_⟩
    rw [hw,he,ρ.product,hy]
    rfl

theorem jacobson_no_fixed {x : A} (hx : ρ.Jacobson x) (z : A) (v : V n)
    (e : ρ.act (z*x) v = v) : v = zeroV n := by
  obtain ⟨b,hb⟩ := hx z
  have h := hb v
  have zero : mix 1 v (-1) v = zeroV n := by
    funext i
    simp only [mix,zeroV]
    grind
  rw [e,zero,zero_map (ρ.linear b)] at h
  exact h.symm

theorem dependence_vanishes (alg : ρ.Unital) {x : A} (hx : ρ.Jacobson x)
    (z : A) {m : Nat} (v : V n) (c : V m) (hc : nz c)
    (eq : orbitSum (ρ.act (z*x)) v c = zeroV n) :
    power (ρ.act (z*x)) m v = zeroV n := by
  induction m generalizing v with
  | zero =>
    obtain ⟨i,_⟩ := hc
    exact Fin.elim0 i
  | succ m ih =>
    let d : V m := fun i => c i.succ
    change mix (c 0) v 1 (orbitSum (ρ.act (z*x)) (ρ.act (z*x) v) d) = zeroV n at eq
    by_cases h : c 0 = 0
    · have hd : nz d := by
        obtain ⟨i,hi⟩ := hc
        cases i using Fin.cases with
        | zero => contradiction
        | succ j => exact ⟨j,hi⟩
      rw [power_next]
      apply ih _ d hd
      funext i
      have he := congrFun eq i
      simp only [mix,zeroV,h,Rat.zero_mul,Rat.one_mul,Rat.zero_add] at he
      exact he
    · obtain ⟨y,hy⟩ := ρ.orbit_in_algebra alg (z*x) d
      obtain ⟨w,hw⟩ := alg.span (-(c 0)⁻¹) (y*z) 0 y
      have fix : ρ.act (w*x) v = v := by
        rw [ρ.product,hw,ρ.product,← ρ.product z x,hy]
        funext i
        have he := congrFun eq i
        simp only [mix,zeroV] at he ⊢
        have hi := Rat.inv_mul_cancel _ h
        grind
      rw [ρ.jacobson_no_fixed hx w v fix,power_zero (ρ.linear _)]

theorem jacobson_nil_radical (alg : ρ.Unital) {x : A} (hx : ρ.Jacobson x) :
    ρ.NilRad x := by
  intro z
  refine ⟨n+1,fun v => ?_⟩
  obtain ⟨c,hc,eq⟩ := orbit_dependence (ρ.act (z*x)) v
  exact ρ.dependence_vanishes alg hx z v c hc eq

theorem jacobson_trace_zero (alg : ρ.Unital) {x : A} (hx : ρ.Jacobson x) :
    Radical ρ.standardTrace x := ρ.nil_radical_in_trace (ρ.jacobson_nil_radical alg hx)

theorem discrete_standard_trace_jacobson_zero [Zero A] (alg : ρ.Unital)
    (S : ShtukaAlgebraInterface ρ.standardTrace) (hd : Discrete S) {x : A}
    (hx : ρ.Jacobson x) : x = 0 :=
  discrete_trivial_radical S hd (ρ.jacobson_trace_zero alg hx)

end MatrixRepresentation

namespace Blocks
variable {n p q : Nat}

/-- Arbitrarily many blocks indexed by their ordered labels. -/
def upper (r : Fin n → Nat) (a : Mat n n) :=
  ∀ i j, r j < r i → a i j = 0
def strictlyUpper (r : Fin n → Nat) (a : Mat n n) :=
  ∀ i j, r j ≤ r i → a i j = 0
def traceProduct (x y : Mat n n) := total fun i => total fun j => x i j * y j i

theorem all_blocks_trace_zero (r : Fin n → Nat) (x z : Mat n n)
    (hx : strictlyUpper r x) (hz : upper r z) :
    traceProduct z x = 0 ∧ traceProduct x z = 0 := by
  have e (i j) : z i j * x j i = 0 := by
    by_cases h : r i ≤ r j
    · rw [hx j i h,Rat.mul_zero]
    · rw [hz i j (by omega),Rat.zero_mul]
  have e' (i j) : x i j * z j i = 0 := (Rat.mul_comm _ _).trans (e j i)
  simp only [traceProduct,e,e',total_zero,and_self]

theorem trace_functional : Functional (trace (p := p) (q := q)) := by
  intro a x b y
  have ha := Linear.total_mix a (fun i => x.A i i) b (fun i => y.A i i)
  have hd := Linear.total_mix a (fun i => x.D i i) b (fun i => y.D i i)
  simp only [trace,combine,Linear.mix]
  unfold Linear.mix at ha hd
  rw [ha,hd]
  grind

theorem standard_trace_unsatisfiable (hp : 0 < p) (hq : 0 < q) :
    ¬ ∃ S : ShtukaAlgebraInterface (trace (p := p) (q := q)), Discrete S :=
  block_parabolic_unsatisfiable hp hq _ trace_functional

theorem extension_trace_blind (x y : P p q) (a : x.A = y.A) (d : x.D = y.D)
    (z : P p q) : trace x = trace y ∧ trace (z*x) = trace (z*y) ∧ trace (x*z) = trace (y*z) := by
  change trace x = trace y ∧ trace (product z x) = trace (product z y) ∧
    trace (product x z) = trace (product y z)
  simp [trace,product,a,d]

end Blocks

section Specialization
open Lean.Grind
variable {X R L A : Type} [CommRing A]

theorem jump_degrees {g : Geometry X L} (deg : X → A) (typeDeg : L → A)
    (compatible : ∀ p q, typeDeg (g.pos p q) = deg q - deg p) (w : R → A)
    (l : Legs R L) (p : X) (ps : List X) (path : Path g p (l.map Prod.snd) ps) :
    jumps deg w p l ps = (l.map fun i => typeDeg i.2 * w i.1).sum := by
  induction l generalizing p ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons => simp [Path] at path
  | cons i is ih =>
    cases ps with
    | nil => simp [Path] at path
    | cons q qs =>
      have e : g.pos p q = i.2 := path.1
      rw [jumps,← compatible,e,ih _ _ path.2,List.map_cons,List.sum_cons]

variable [LE R] [LT R] [OfNat R 1] [Mul R] [Div R] [OrderedScale R]

theorem rk_formula {g : Geometry X L} {H : Subgroup R} {l : Legs R L}
    (s : Solutions g H l) (deg : X → A) (typeDeg : L → A) (base : deg g.base = 0)
    (compatible : ∀ p q, typeDeg (g.pos p q) = deg q - deg p) (w : R → A) :
    bands deg w g.base 0 l (vertices s) =
      -(l.map fun i => typeDeg i.2 * w i.1).sum := by
  rw [rk_band_sum_formula deg w base l _ (vertices_spec s).1,
      jump_degrees deg typeDeg compatible w l _ _ (vertices_spec s).1]

end Specialization

namespace Plane
def degree : Jet → Int
  | none => 0
  | some _ => 1

theorem degree_compatible (p q : Jet) :
    (jets.pos p q).1 + (jets.pos p q).2 = degree q - degree p := by
  cases p <;> cases q <;> simp [jets,position,degree] <;> split <;> decide

theorem family_solutions {H : Subgroup Qpos} (hd : Dense H) (l : Legs Qpos Weight)
    (ho : Ordered l) (types : l.map Prod.snd = fiveTypes) (t : Rat) (ht : t ≠ 1) :
    ShtukaCondition jets H (band jets.base l (family t)) l := by
  apply condition_of_chain hd ho
  · intro i hi
    have e := List.mem_map_of_mem (f := Prod.snd) hi
    rw [types] at e
    simp [fiveTypes] at e
    change i.2 ≠ (0,0)
    grind
  · exact ⟨family t,by rw [types]; exact family_path t ht,rfl⟩

end Plane


section Products
variable {R X L : Type} [LE R] [LT R] [OfNat R 1] [Mul R] [Div R] [OrderedScale R]
open OrderedScale

/-- Simultaneous dilations in two coordinates. At strip intersections one may
impose additional conditions. The contradiction uses only isolated strips. -/
structure BoxCondition (g : Geometry X L) (H : Subgroup R) (F : R → R → X)
    (l m : Legs R L) : Prop where
  dense : Dense H
  ordered : Ordered l ∧ Ordered m
  genuine : Genuine g l ∧ Genuine g m
  compact : ∃ a b : R, ∀ x y, x < a ∨ b < x ∨ y < a ∨ b < y → F x y = g.base
  left_const : ∀ x y, ∃ u v, u < x ∧ v < y ∧
    ∀ z w, u < z → z ≤ x → v < w → w ≤ y → F z w = F x y
  modify : ∃ e : R, 1 < e ∧
    ∀ t s, H.mem t → H.mem s → 1 < t → t < e → 1 < s → s < e → ∀ x y,
      (Clear l x (x*t) → Clear m y (y*s) → F x y = F (x*t) (y*s)) ∧
      (Clear m y (y*s) → ∀ i ∈ l, x ≤ i.1 → i.1 < x*t →
        g.pos (F x y) (F (x*t) (y*s)) = i.2) ∧
      (Clear l x (x*t) → ∀ j ∈ m, y ≤ j.1 → j.1 < y*s →
        g.pos (F x y) (F (x*t) (y*s)) = j.2)

theorem far_point (b : R) (l : Legs R L) :
    ∃ y, b < y ∧ ∀ z, Clear l y z := by
  obtain ⟨d,hd⟩ := last_bound l
  have ex : ∃ y, b < y ∧ d < y := by
    by_cases h : b ≤ d
    · obtain ⟨y,hy⟩ := large d
      exact ⟨y,by grind⟩
    · obtain ⟨y,hy⟩ := large b
      exact ⟨y,by grind⟩
  obtain ⟨y,hy,dy⟩ := ex
  exact ⟨y,hy,fun _ i hi => by have := hd i hi; grind⟩

variable {g : Geometry X L} {H : Subgroup R} {F : R → R → X} {l m : Legs R L}

theorem simultaneous_box_no_walls (h : BoxCondition g H F l m) : l = [] ∧ m = [] := by
  obtain ⟨_,b,hb⟩ := h.compact
  obtain ⟨e,he,law⟩ := h.modify
  obtain ⟨t,ht,one,te⟩ := h.dense 1 e he
  have step := law t t ht ht one te one te
  constructor
  · apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨y,hy,cl⟩ := far_point b m
    have eq := (step i.1 y).2.1 (cl _) i hi (by grind) (rises _ one)
    have ry := rises y one
    rw [hb i.1 y (by grind),hb (i.1*t) (y*t) (by grind)] at eq
    exact h.genuine.1 i hi (eq.symm.trans ((g.self _ _).mpr rfl))
  · apply Classical.byContradiction
    intro hn
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨x,hx,cl⟩ := far_point b l
    have eq := (step x j.1).2.2 (cl _) j hj (by grind) (rises _ one)
    have rx := rises x one
    rw [hb x j.1 (by grind),hb (x*t) (j.1*t) (by grind)] at eq
    exact h.genuine.2 j hj (eq.symm.trans ((g.self _ _).mpr rfl))

theorem simultaneous_box_trivial (h : BoxCondition g H F l m) (x y : R) : F x y = g.base := by
  obtain ⟨rfl,rfl⟩ := simultaneous_box_no_walls h
  obtain ⟨_,b,hb⟩ := h.compact
  obtain ⟨e,he,law⟩ := h.modify
  obtain ⟨t,ht,one,te⟩ := h.dense 1 e he
  have step (u v : R) : F u v = F (u*t) (v*t) :=
    (law t t ht ht one te one te u v).1 (by simp [Clear]) (by simp [Clear])
  have same (n : Nat) : F x y = F (grow x t n) (grow y t n) := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (step _ _)
  obtain ⟨c,hc⟩ := large b
  obtain ⟨n,hn⟩ := arch x t c one
  exact (same n).trans (hb _ _ (.inr (.inl (by grind))))

/- For an independent no-leg action, local constancy and dense orbits
suffice. D indexes the acting subgroup. -/
omit [LE R] [LT R] [OfNat R 1] [Mul R] [Div R] [OrderedScale R] in
theorem idelic_untwisted_constant {Γ D : Type} (N : Γ → (Γ → Prop) → Prop)
    (act : D → Γ → Γ) (T : Γ → R → X)
    (orbit : ∀ u v U, N v U → ∃ d, U (act d u))
    (lc : ∀ v x, ∃ U, N v U ∧ ∀ w, U w → T w x = T v x)
    (invariant : ∀ d u, T (act d u) = T u) (u v : Γ) : T u = T v := by
  funext x
  obtain ⟨U,hu,h⟩ := lc v x
  obtain ⟨d,hd⟩ := orbit u v U hu
  exact (congrFun (invariant d u) x).symm.trans (h _ hd)

end Products
end ShtukaG2.Classification

