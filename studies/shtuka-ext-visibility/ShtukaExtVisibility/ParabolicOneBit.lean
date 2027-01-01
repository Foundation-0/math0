import Init

/-! Trace data, generated rational algebras and the block trace pairing. -/
namespace ShtukaExtVisibility

structure Upper (K : Type) where
  a : K
  c : K
  d : K
  deriving DecidableEq

namespace Upper

variable {K : Type}

def trace [Add K] (x : Upper K) := x.a + x.d

/-- Coefficients of det(TI - X), in ascending order. -/
def characteristic [One K] [Mul K] [Add K] [Neg K] (x : Upper K) : K × K × K :=
  (x.a * x.d, -trace x, 1)

/-- Evaluation of those three coefficients really is the determinant of TI - X. -/
theorem characteristic_eval [Lean.Grind.CommRing K] (x : Upper K) (t : K) :
    (t-x.a)*(t-x.d) - (-x.c)*0 =
      (characteristic x).1 + (characteristic x).2.1*t + (characteristic x).2.2*t*t := by
  simp only [characteristic, trace]
  grind

def mul [Mul K] [Add K] (x y : Upper K) : Upper K :=
  ⟨x.a * y.a, x.a * y.c + x.c * y.d, x.d * y.d⟩

def erase [Zero K] (x : Upper K) : Upper K := ⟨x.a, 0, x.d⟩

theorem trace_blind [Add K] (a d c c' : K) :
    trace ⟨a,c,d⟩ = trace ⟨a,c',d⟩ := rfl

theorem characteristic_blind [One K] [Mul K] [Add K] [Neg K] (a d c c' : K) :
    characteristic ⟨a,c,d⟩ = characteristic ⟨a,c',d⟩ := rfl

def word [One K] [Zero K] [Mul K] [Add K] : List (Upper K) → Upper K
  | [] => ⟨1,0,1⟩
  | x :: xs => x.mul (word xs)

theorem word_blind [One K] [Zero K] [Mul K] [Add K] [Neg K] (xs : List (Upper K)) :
    trace (word xs) = trace (word (xs.map erase)) ∧
    characteristic (word xs) = characteristic (word (xs.map erase)) := by
  have h : (word xs).a = (word (xs.map erase)).a ∧ (word xs).d = (word (xs.map erase)).d := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih => simp only [List.map_cons, word, mul, erase, ih.1, ih.2, and_self]
  simp only [characteristic, trace, h.1, h.2, and_self]

abbrev Q := Upper Rat
attribute [local simp] Rat.add_zero Rat.zero_add

def diag (a d : Rat) : Q := ⟨a,0,d⟩
def add (x y : Q) : Q := ⟨x.a + y.a, x.c + y.c, x.d + y.d⟩
def sub (x y : Q) : Q := ⟨x.a - y.a, x.c - y.c, x.d - y.d⟩
def scale (r : Rat) (x : Q) : Q := ⟨r*x.a, r*x.c, r*x.d⟩

/-- The smallest rational unital algebra containing all the given generators. -/
inductive Generated (G : Q → Prop) : Q → Prop
  | unit : Generated G (diag 1 1)
  | gen {x} : G x → Generated G x
  | add {x y} : Generated G x → Generated G y → Generated G (x.add y)
  | sub {x y} : Generated G x → Generated G y → Generated G (x.sub y)
  | scale (r : Rat) {x} : Generated G x → Generated G (x.scale r)
  | mul {x y} : Generated G x → Generated G y → Generated G (x.mul y)

/-- The diagonal action and a lift with the same diagonal. -/
def Image (a d c : Rat) := Generated (fun x => x = diag a d ∨ x = ⟨a,c,d⟩)

/-- One generator by itself obeys a linear relation even when its entry is nonzero. -/
theorem single_relation {a d c : Rat} {x : Q}
    (h : Generated (fun y => y = ⟨a,c,d⟩) x) :
    (a-d)*x.c = c*(x.a-x.d) := by
  induction h with
  | unit => simp [diag, Rat.sub_self]
  | gen e => subst_vars; exact Rat.mul_comm _ _
  | add _ _ ih jh => simp only [add]; grind
  | sub _ _ ih jh => simp only [sub]; grind
  | scale r _ ih => simp only [scale]; grind
  | mul _ _ ih jh => simp only [mul]; grind

theorem single_misses_unit {a d : Rat} (h : a ≠ d) (c : Rat) :
    ¬ Generated (fun y => y = ⟨a,c,d⟩) ⟨0,1,0⟩ := by
  intro hg
  have := single_relation hg
  simp only [Rat.mul_one, Rat.sub_self, Rat.mul_zero] at this
  grind

theorem split_inclusion {a d : Rat} {x : Q} (h : Image a d 0 x) : x.c = 0 := by
  induction h with
  | unit => rfl
  | gen e => rcases e with rfl | rfl <;> rfl
  | add _ _ ih jh => simp [add, ih, jh]
  | sub _ _ ih jh => simp [sub, ih, jh, Rat.sub_self]
  | scale _ _ ih => simp [scale, ih]
  | mul _ _ ih jh => simp [mul, ih, jh]

theorem diagonal_units {a d : Rat} (h : a ≠ d) (c : Rat) :
    Image a d c (diag 1 0) ∧ Image a d c (diag 0 1) := by
  have ht : Image a d c (diag a d) := .gen (.inl rfl)
  have hi : Image a d c (diag 1 1) := .unit
  have h₁ : Image a d c (diag 1 0) := by
    have he : ((diag a d).sub ((diag 1 1).scale d)).scale (a-d)⁻¹ = diag 1 0 := by
      simp only [diag, sub, scale, Rat.mul_one, Rat.mul_zero, Rat.sub_self,
        Rat.inv_mul_cancel _ (show a - d ≠ 0 by grind)]
    rw [← he]
    exact .scale _ (.sub ht (.scale _ hi))
  refine ⟨h₁, ?_⟩
  have he : (diag 1 1).sub (diag 1 0) = diag 0 1 := by
    simp only [diag, sub, Upper.mk.injEq]; grind
  rw [← he]
  exact .sub hi h₁

theorem extension_entry (a d c : Rat) : Image a d c ⟨0,c,0⟩ := by
  have he : sub ⟨a,c,d⟩ (diag a d) = ⟨0,c,0⟩ := by
    simp only [sub, diag, Rat.sub_self, Upper.mk.injEq]
    grind
  rw [← he]
  exact .sub (.gen (.inr rfl)) (.gen (.inl rfl))

theorem diagonal_span {a d : Rat} (h : a ≠ d) (c u v : Rat) :
    Image a d c (diag u v) := by
  obtain ⟨h₁,h₂⟩ := diagonal_units h c
  have he : add (scale u (diag 1 0)) (scale v (diag 0 1)) = diag u v := by
    simp [add, scale, diag]
  rw [← he]
  exact .add (.scale _ h₁) (.scale _ h₂)

theorem split_image {a d : Rat} (h : a ≠ d) (x : Q) : Image a d 0 x ↔ x.c = 0 := by
  refine ⟨split_inclusion, ?_⟩
  rcases x with ⟨u,w,v⟩
  intro e
  change w = 0 at e
  subst w
  exact diagonal_span h 0 u v

theorem full_image {a d c : Rat} (h : a ≠ d) (hc : c ≠ 0) (x : Q) : Image a d c x := by
  have he : add (diag x.a x.d) (scale (x.c/c) ⟨0,c,0⟩) = x := by
    simp [add, diag, scale, Rat.div_mul_cancel hc]
  rw [← he]
  exact .add (diagonal_span h c _ _) (.scale _ (extension_entry ..))

theorem one_bit {a d : Rat} (h : a ≠ d) (c c' : Rat) :
    Image a d c = Image a d c' ↔ (c = 0 ↔ c' = 0) := by
  constructor
  · intro he
    constructor
    · intro hz
      have ht := extension_entry a d c'
      rw [← he, hz] at ht
      exact split_inclusion ht
    · intro hz
      have ht := extension_entry a d c
      rw [he, hz] at ht
      exact split_inclusion ht
  · intro he
    by_cases hc : c = 0
    · rw [hc, he.mp hc]
    · exact funext fun x => propext ⟨fun _ => full_image h (mt he.mpr hc) x,
                                    fun _ => full_image h hc x⟩

/-- A basis certificate gives a unique expansion for precisely the elements of A. -/
def BasisSize (A : Q → Prop) (n : Nat) : Prop :=
  ∃ f : (Fin n → Rat) → Q,
    (∀ u v, f (fun i => u i + v i) = add (f u) (f v)) ∧
    (∀ r u, f (fun i => r * u i) = scale r (f u)) ∧
    (∀ u v, f u = f v → u = v) ∧ (∀ x, A x ↔ ∃ u, f u = x)

theorem dimension_two {a d : Rat} (h : a ≠ d) : BasisSize (Image a d 0) 2 := by
  refine ⟨fun u => diag (u 0) (u 1), ?_, ?_, ?_, ?_⟩
  · intros; simp [diag, add]
  · intros; simp [diag, scale]
  · intro u v e
    simp only [diag, Upper.mk.injEq] at e
    funext i
    by_cases hi : i = 0
    · exact hi ▸ e.1
    · have hi' : i = 1 := by omega
      exact hi' ▸ e.2.2
  · intro x
    rw [split_image h]
    constructor
    · intro hx
      exact ⟨fun i => if i = 0 then x.a else x.d, by simp [diag, ← hx]⟩
    · rintro ⟨u,rfl⟩
      rfl

theorem dimension_three {a d c : Rat} (h : a ≠ d) (hc : c ≠ 0) :
    BasisSize (Image a d c) 3 := by
  refine ⟨fun u => ⟨u 0, u 1, u 2⟩, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro u v e
    simp only [Upper.mk.injEq] at e
    funext i
    by_cases hi : i = 0
    · exact hi ▸ e.1
    by_cases hj : i = 1
    · exact hj ▸ e.2.1
    have hk : i = 2 := by omega
    exact hk ▸ e.2.2
  · intro x
    exact ⟨fun _ => ⟨fun i => if i = 0 then x.a else if i = 1 then x.c else x.d, by simp⟩,
           fun _ => full_image h hc x⟩

def conjugate (t : Rat) (x : Q) := ((diag t 1).mul x).mul (diag t⁻¹ 1)

theorem conjugation {t : Rat} (ht : t ≠ 0) (x : Q) :
    conjugate t x = ⟨x.a,t*x.c,x.d⟩ := by
  simp [conjugate, diag, mul]
  rw [Rat.mul_comm t, Rat.mul_assoc, Rat.mul_inv_cancel _ ht, Rat.mul_one]

theorem nonzero_conjugation {a d c₁ c₂ : Rat} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    conjugate (c₁/c₂) (diag a d) = diag a d ∧
    conjugate (c₁/c₂) ⟨a,c₂,d⟩ = ⟨a,c₁,d⟩ := by
  have ht : c₁/c₂ ≠ 0 := by
    intro he
    have := Rat.div_mul_cancel (a := c₁) h₂
    rw [he, Rat.zero_mul] at this
    exact h₁ this.symm
  simp [conjugation ht, diag, Rat.div_mul_cancel h₂]

theorem conjugate_image {a d c₁ c₂ : Rat} (h : a ≠ d) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (x : Q) : Image a d c₁ x ↔ ∃ y, Image a d c₂ y ∧ conjugate (c₁/c₂) y = x := by
  refine ⟨fun _ => ⟨⟨x.a,x.c/(c₁/c₂),x.d⟩,full_image h h₂ _,?_⟩,fun _ => full_image h h₁ _⟩
  have hn : c₁/c₂ ≠ 0 := by grind
  rw [conjugation hn, Rat.mul_comm (c₁/c₂), Rat.div_mul_cancel hn]

end Upper

namespace Block

/-- Only the zero and unit laws are needed to separate entries. -/
structure TraceLaws (K : Type) [Zero K] [One K] [Add K] [Mul K] : Prop where
  addZero : ∀ a : K, a + 0 = a
  zeroAdd : ∀ a : K, 0 + a = a
  mulZero : ∀ a : K, a * 0 = 0
  zeroMul : ∀ a : K, 0 * a = 0
  mulOne : ∀ a : K, a * 1 = a

theorem ring_laws (K : Type) [Lean.Grind.CommRing K] : TraceLaws K := by
  constructor <;> intro a <;> grind

theorem rational_laws : TraceLaws Rat :=
  ⟨Rat.add_zero, Rat.zero_add, Rat.mul_zero, Rat.zero_mul, Rat.mul_one⟩

theorem integer_laws : TraceLaws Int :=
  ⟨Int.add_zero, Int.zero_add, Int.mul_zero, Int.zero_mul, Int.mul_one⟩

abbrev Matrix (K : Type) (r s : Nat) := Fin r → Fin s → K

structure Parabolic (K : Type) (r s : Nat) where
  left : Matrix K r r
  ext : Matrix K r s
  right : Matrix K s s

variable {K : Type} [Zero K] [One K] [Add K] [Mul K] {r s n : Nat}

def total : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + total (n := n) (fun i => f i.succ)

def product (A : Matrix K r n) (B : Matrix K n s) : Matrix K r s :=
  fun i j => total fun k => A i k * B k j

def mul (X Y : Parabolic K r s) : Parabolic K r s :=
  ⟨product X.left Y.left,
    fun i j => product X.left Y.ext i j + product X.ext Y.right i j,
    product X.right Y.right⟩

def tr (A : Matrix K n n) := total fun i => A i i
def trace (X : Parabolic K r s) := tr X.left + tr X.right

def Radical (X : Parabolic K r s) := ∀ Y, trace (mul X Y) = 0

def Strict (X : Parabolic K r s) :=
  (∀ i j, X.left i j = 0) ∧ (∀ i j, X.right i j = 0)

omit [One K] in
theorem trace_product (X Y : Parabolic K r s) :
    trace (mul X Y) = tr (product X.left Y.left) + tr (product X.right Y.right) := rfl

variable (L : TraceLaws K)
include L

theorem total_zero (f : Fin n → K) (h : ∀ i, f i = 0) : total f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, h, L.zeroAdd]; exact ih _ (fun i => h i.succ)

theorem total_single (f : Fin n → K) (i : Fin n) (h : ∀ j, j ≠ i → f j = 0) :
    total f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i h
    · intro hz
      rw [total, total_zero L _ (fun j => hz j.succ (Fin.succ_ne_zero _)), L.addZero]
    · intro hk
      rw [total, hk 0 (Ne.symm (Fin.succ_ne_zero _)), L.zeroAdd]
      exact ih _ k (fun j hj => hk j.succ (fun e => hj (Fin.succ_inj.mp e)))

omit L in
def unitAt (i j : Fin n) : Matrix K n n :=
  fun u v => if u = i ∧ v = j then 1 else 0

theorem trace_unit (A : Matrix K n n) (i j : Fin n) :
    tr (product A (unitAt j i)) = A i j := by
  unfold tr product
  rw [total_single L _ i]
  · rw [total_single L _ j]
    · simp [unitAt, L.mulOne]
    · intro k hk
      simp [unitAt, hk, L.mulZero]
  · intro k hk
    apply total_zero L
    intro l
    simp [unitAt, hk, L.mulZero]

theorem trace_right_zero (A : Matrix K n n) :
    tr (product A (fun _ _ => 0)) = 0 :=
  total_zero L _ (fun _ => total_zero L _ (fun _ => L.mulZero _))

theorem trace_left_zero (A B : Matrix K n n) (h : ∀ i j, A i j = 0) :
    tr (product A B) = 0 := by
  apply total_zero L
  intro i
  apply total_zero L
  intro k
  rw [h, L.zeroMul]

/-- Every nonzero diagonal entry can be detected with a transposed matrix unit. -/
theorem exact_trace_radical (X : Parabolic K r s) : Radical X ↔ Strict X := by
  constructor
  · intro h
    constructor
    · intro i j
      have e := h ⟨unitAt j i, fun _ _ => 0, fun _ _ => 0⟩
      simpa only [trace_product, trace_unit L, trace_right_zero L, L.addZero] using e
    · intro i j
      have e := h ⟨fun _ _ => 0, fun _ _ => 0, unitAt j i⟩
      simpa only [trace_product, trace_unit L, trace_right_zero L, L.zeroAdd] using e
  · intro h Y
    rw [trace_product, trace_left_zero L _ _ h.1, trace_left_zero L _ _ h.2, L.zeroAdd]

omit L in
theorem ring_trace_radical {R : Type} [Lean.Grind.CommRing R] (X : Parabolic R r s) :
    Radical X ↔ Strict X := exact_trace_radical (ring_laws R) X

omit L in
theorem trace_dual_blind {R : Type} [Lean.Grind.CommRing R] (A : Matrix R r r)
    (D : Matrix R s s) (B C : Matrix R r s) :
    (fun Y => trace (mul ⟨A,B,D⟩ Y)) = (fun Y => trace (mul ⟨A,C,D⟩ Y)) := rfl

omit L in
theorem nonzero_radical (r s : Nat) :
    ∃ X : Parabolic Rat (r+1) (s+1), Radical X ∧ X.ext 0 0 ≠ 0 := by
  refine ⟨⟨fun _ _ => 0,fun _ _ => 1,fun _ _ => 0⟩,?_,by change (1 : Rat) ≠ 0; decide⟩
  exact (exact_trace_radical rational_laws _).mpr ⟨fun _ _ => rfl,fun _ _ => rfl⟩

end Block
end ShtukaExtVisibility
