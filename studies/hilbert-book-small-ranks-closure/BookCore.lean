import Init

namespace SmallBook

/-- Vectors and matrices are read only on their indicated finite prefixes. -/
abbrev Vec := Nat → Int
abbrev Mat := Nat → Vec

def total : Nat → Vec → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

def norm (r : Nat) (x : Vec) := total r fun j => x j ^ 2
def dot (r : Nat) (a x : Vec) := total r fun j => a j * x j

def Rows (n r : Nat) (D : Int) (A : Mat) : Prop :=
  ∀ i, i < n → (∀ j, j < r → 0 ≤ A i j) ∧ norm r (A i) ≤ D^2

def energy (n r : Nat) (A : Mat) (x : Vec) (t : Int) :=
  total n fun i => (dot r (A i) x - t)^2

/-- The uniform unit margin survives clearing denominators and taking limits. -/
def Uniform (e : Int) (n r : Nat) (D : Int) (A : Mat) : Prop :=
  ∃ L : Int, 0 < L ∧ ∀ (x : Vec) (t : Int),
    L*(2*D^2*norm r x + e*t^2) + norm r x + t^2 ≤ L*energy n r A x t

def Strict (e : Int) (n r : Nat) (D : Int) (A : Mat) : Prop :=
  ∀ (x : Vec) (t : Int), 0 < norm r x + t^2 →
    2*D^2*norm r x + e*t^2 < energy n r A x t

def Possible (e : Int) (r n : Nat) : Prop :=
  ∃ (D : Int) (A : Mat), 0 < D ∧ Rows n r D A ∧ Strict e n r D A

/-- Existence with a uniform margin and minimality even against competitors
satisfying only strict inequalities on integer vectors. -/
def Sharp (e : Int) (r n : Nat) : Prop :=
  (∃ (D : Int) (A : Mat), 0 < D ∧ Rows n r D A ∧ Uniform e n r D A) ∧
  ∀ k, Possible e r k → n ≤ k

theorem uniform_strict {e D : Int} {n r : Nat} {A : Mat}
    (h : Uniform e n r D A) : Strict e n r D A := by
  intro x t hx
  obtain ⟨L, hL, hh⟩ := h
  have := hh x t
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hL)
  grind

theorem total_mono {n : Nat} {f g : Vec} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem total_congr {n : Nat} {f g : Vec} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g :=
  Int.le_antisymm (total_mono fun i hi => by have := h i hi; omega)
    (total_mono fun i hi => by have := h i hi; omega)

theorem total_const (n : Nat) (c : Int) : total n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Int.natCast_succ]; grind

theorem total_add (n : Nat) (f g : Vec) :
    total n (fun j => f j + g j) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind

theorem total_mul (n : Nat) (c : Int) (f : Vec) :
    total n (fun j => c * f j) = c * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; grind

theorem norm_nn (n : Nat) (x : Vec) : 0 ≤ norm n x := by
  have h : total n (fun _ => 0) ≤ norm n x := total_mono fun _ _ => Int.sq_nonneg _
  simpa [total_const] using h

theorem up {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : a^2 ≤ b^2 := by
  have := Int.mul_le_mul h h ha (by omega)
  grind

theorem scale {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : a*c ≤ b*c :=
  Int.mul_le_mul_of_nonneg_right h hc

theorem cauchy (n : Nat) (x : Vec) : (total n x)^2 ≤ n * norm n x := by
  have aux (m : Nat) (b c : Int) :
      0 ≤ b^2*norm m x - 2*b*c*total m x + m*c^2 := by
    induction m with
    | zero => simp [total, norm]
    | succ m ih =>
      have := Int.sq_nonneg (b*x m-c)
      unfold norm at *
      simp only [total, Int.natCast_succ]
      grind
  cases n with
  | zero => simp [total]
  | succ n =>
    apply Int.le_of_mul_le_mul_left (a := ((n+1:Nat):Int)) _ (by omega)
    have := aux (n+1) (n+1 : Nat) (total (n+1) x)
    grind

def axis (j : Nat) (k : Int) : Vec := fun i => if i = j then k else 0

theorem pick (r j : Nat) (f : Vec) (z : Int) (hz : ∀ i, i < r → f i =
    if i = j then z else 0) : total r f = if j < r then z else 0 := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [total, ih fun i hi => hz i (by omega), hz r (by omega)]
    split <;> split <;> split <;> omega

theorem dot_axis (r j : Nat) (x : Vec) (k : Int) (hj : j < r) :
    dot r x (axis j k) = x j * k := by
  unfold dot
  rw [pick r j _ (x j*k), ite_eq_left hj]
  intro i _
  by_cases h : i = j <;> simp [axis, h]

theorem norm_axis (r j : Nat) (k : Int) (hj : j < r) : norm r (axis j k) = k^2 := by
  unfold norm
  rw [pick r j _ (k^2), ite_eq_left hj]
  intro i _
  by_cases h : i = j <;> simp [axis, h]

end SmallBook
