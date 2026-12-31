import Cancellation.Chart

namespace Cancellation.Order

/-- The synthesis map generates the cone. Its left and right inverses
    allow an explicit coordinate separator for every failed membership. -/
def cone {V I : Type} (synthesis : (I → Rat) → V) (v : V) :=
  ∃ a, (∀ i, 0 ≤ a i) ∧ synthesis a = v

theorem separation {V I : Type} (synthesis : (I → Rat) → V) (analysis : V → I → Rat)
    (left : ∀ a, analysis (synthesis a) = a) (right : ∀ v, synthesis (analysis v) = v)
    (x : V) : cone synthesis x ↔ ∀ i, 0 ≤ analysis x i := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    rw [left]
    exact ha
  · intro h
    exact ⟨_, h, right x⟩

def generate (a : Bool → Rat) := (a false + a true, 2*a true)
def coordinates (x : Rat × Rat) (i : Bool) := if i then x.2/2 else x.1-x.2/2

theorem oblique (x : Rat × Rat) : cone generate x ↔ ∀ i, 0 ≤ coordinates x i := by
  apply separation
  · intro a
    funext i
    cases i <;> simp [generate, coordinates] <;> grind
  · intro v
    apply Prod.ext <;> simp [generate, coordinates] <;> grind

/-- Strict dual testing implies membership. A failed bound has a separating
    coordinate even on this non-orthogonal generating system. -/
theorem rel_of_forall_lt (x : Rat × Rat) (h : ∀ i, -coordinates x i < 0) :
    cone generate x := by
  apply (oblique x).mpr
  intro i
  have := h i
  grind

theorem missingTest : 0 < coordinates (1,3) true ∧ ¬ cone generate (1,3) := by
  rw [oblique]
  constructor
  · simp [coordinates]
    grind
  · intro h
    have := h false
    simp [coordinates] at this
    grind

/-- The abstract diagonal argument uses no metric or linear structure. -/
theorem diagonal {I : Type} (table : I → I → Bool) :
    ∀ i, (fun j => !(table j j)) ≠ table i := by
  intro i h
  have e : (!(table i i)) = table i i := congrFun h i
  cases h' : table i i <;> simp [h'] at e

end Cancellation.Order

namespace Cancellation.Valuation

def search (p : Nat) (x : Int) : Nat → Nat
  | 0 => 0
  | k+1 => if (p : Int)^(k+1) ∣ x then k+1 else search p x k

theorem searchSpec (p : Nat) (x : Int) (n k : Nat) :
    k ≤ search p x n ↔ k ≤ n ∧ (p : Int)^k ∣ x := by
  induction n with
  | zero =>
    cases k <;> simp [search]
  | succ n ih =>
    rw [search]
    split
    · rename_i h
      constructor
      · intro hk
        have hd := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hk)
        rw [Int.natCast_pow, Int.natCast_pow] at hd
        exact ⟨hk, Int.dvd_trans hd h⟩
      · exact And.left
    · rename_i h
      rw [ih]
      by_cases he : k = n+1
      · subst k
        simp [h]
      · have heq : k ≤ n ↔ k ≤ n + 1 := by omega
        rw [heq]

def depth (p : Nat) (x : Int) := search p x x.natAbs

theorem threshold (p : Nat) (hp : 2 ≤ p) (x : Int) (hx : x ≠ 0) (k : Nat) :
    k ≤ depth p x ↔ (p : Int)^k ∣ x := by
  unfold depth
  rw [searchSpec]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hd
  have := Nat.pow_le_pow_left hp k
  have := Nat.lt_two_pow_self (n := k)
  omega

def size (p : Nat) (x : Int) : Rat := if x = 0 then 0 else (↑(p ^ depth p x) : Rat)⁻¹

theorem invPos (a : Rat) (ha : 0 < a) : 0 < a⁻¹ := by
  have he := Rat.mul_inv_cancel a (by grind)
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ -a⁻¹ by grind)
  grind

theorem sizePos (p : Nat) (hp : 2 ≤ p) (x : Int) (hx : x ≠ 0) : 0 < size p x := by
  simp only [size, hx, ↓reduceIte]
  exact invPos _ (Rat.natCast_pos.mpr (Nat.pow_pos (by omega)))

theorem reverseOrder (p : Nat) (hp : 2 ≤ p) (x y : Int) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : depth p x ≤ depth p y) : size p y ≤ size p x := by
  have hb := sizePos p hp y hy
  have hle := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show p > 0 by omega) h)
  have he : (↑(p ^ depth p y) : Rat) * size p y = 1 := by
    simp only [size, hy, ↓reduceIte]
    exact Rat.mul_inv_cancel _ (by have := Rat.natCast_pos.mpr
                                    (Nat.pow_pos (n := depth p y) (show 0 < p by omega)); grind)
  have hf : (↑(p ^ depth p x) : Rat) * size p x = 1 := by
    simp only [size, hx, ↓reduceIte]
    exact Rat.mul_inv_cancel _ (by have := Rat.natCast_pos.mpr
                                    (Nat.pow_pos (n := depth p x) (show 0 < p by omega)); grind)
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr
    (Nat.pow_pos (n := depth p x) (show 0 < p by omega)))
  rw [hf, ← he]
  exact Rat.mul_le_mul_of_nonneg_right hle (by grind)

theorem strongTriangle (p : Nat) (hp : 2 ≤ p) (x y : Int) :
    size p (x+y) ≤ max (size p x) (size p y) := by
  rw [Rat.max_def]
  by_cases hx : x = 0
  · rw [hx, Int.zero_add]
    split <;> grind
  by_cases hy : y = 0
  · rw [hy, Int.add_zero]
    split <;> grind
  by_cases hs : x+y = 0
  · have := sizePos p hp x hx
    rw [hs, show size p 0 = 0 by simp [size]]
    split <;> grind
  let k := min (depth p x) (depth p y)
  have h : k ≤ depth p (x+y) := (threshold p hp _ hs k).mpr
    (Int.dvd_add ((threshold p hp _ hx k).mp (Nat.min_le_left _ _))
      ((threshold p hp _ hy k).mp (Nat.min_le_right _ _)))
  unfold k at h
  rw [Nat.min_def] at h
  split at h
  · have := reverseOrder p hp x _ hx hs h
    split <;> grind
  · have := reverseOrder p hp y _ hy hs h
    split <;> grind

/-- Primality in the divisibility form needed for denominator independence. -/
def prime (p : Nat) := 2 ≤ p ∧ ∀ a b : Int, (p : Int) ∣ a*b → (p : Int) ∣ a ∨ (p : Int) ∣ b

theorem primeTwo : prime 2 := by
  refine ⟨by decide, ?_⟩
  intro a b h
  change (2 : Int) ∣ a*b at h
  change (2 : Int) ∣ a ∨ (2 : Int) ∣ b
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha,hb] at h <;> omega

theorem primitive (p : Nat) (hp : 2 ≤ p) (x : Int) (hx : x ≠ 0) :
    ∃ a, x = (p : Int) ^ depth p x * a ∧ ¬ (p : Int) ∣ a := by
  obtain ⟨a,ha⟩ := (threshold p hp x hx (depth p x)).mp (Nat.le_refl _)
  refine ⟨a,ha,?_⟩
  rintro ⟨b,hb⟩
  have h := (threshold p hp x hx (depth p x+1)).mpr
    ⟨b, by rw [Int.pow_succ, Int.mul_assoc, ← hb, ← ha]⟩
  omega

theorem depthMul (p : Nat) (hp : prime p) (x y : Int) (hx : x ≠ 0) (hy : y ≠ 0) :
    depth p (x*y) = depth p x + depth p y := by
  obtain ⟨a,ha,na⟩ := primitive p hp.1 x hx
  obtain ⟨b,hb,nb⟩ := primitive p hp.1 y hy
  let k := depth p x + depth p y
  have h : x*y = (p : Int)^k * (a*b) := by
    unfold k
    rw [Int.pow_add]
    calc
      x*y = ((p : Int)^depth p x*a)*((p : Int)^depth p y*b) := by congr 1
      _ = _ := by grind
  have hxy := Int.mul_ne_zero hx hy
  have hl := (threshold p hp.1 _ hxy k).mpr ⟨_,h⟩
  have hu : ¬ k+1 ≤ depth p (x*y) := by
    intro hn
    have hd := (threshold p hp.1 _ hxy _).mp hn
    have hne : (p : Int)^k ≠ 0 := Int.pow_ne_zero (by have := hp.1; omega)
    rw [h, Int.pow_succ, Int.mul_dvd_mul_iff_left hne] at hd
    exact (hp.2 a b hd).elim na nb
  change _ = k
  omega

theorem sizeMul (p : Nat) (hp : prime p) (x y : Int) :
    size p (x*y) = size p x * size p y := by
  by_cases hx : x = 0
  · simp [size, hx]
  by_cases hy : y = 0
  · simp [size, hy]
  simp only [size, Int.mul_ne_zero hx hy, hx, hy, ↓reduceIte, depthMul p hp x y hx hy,
    Nat.pow_add, Rat.natCast_mul]
  grind

def norm (p : Nat) (x : Rat) := size p x.num / size p x.den

theorem clear (p : Nat) (hp : prime p) (a : Int) (b : Nat) (hb : b ≠ 0) :
    norm p (mkRat a b) * size p b = size p a := by
  cases he : mkRat a b with
  | mk' n d hd hr =>
    obtain ⟨m,_,hn,hb'⟩ := Rat.mkRat_num_den hb he
    change (size p n / size p d) * size p b = _
    rw [hn,hb', Int.natCast_mul, sizeMul p hp, sizeMul p hp, ← Rat.mul_assoc,
        Rat.div_mul_cancel (by have := sizePos p hp.1 d (by omega); grind)]

theorem rationalStrongTriangle (p : Nat) (hp : prime p) (x y : Rat) :
    norm p (x+y) ≤ max (norm p x) (norm p y) := by
  have cx : norm p x * size p x.den = size p x.num :=
    Rat.div_mul_cancel (by have := sizePos p hp.1 x.den (by have := x.den_nz; omega); grind)
  have cy : norm p y * size p y.den = size p y.num :=
    Rat.div_mul_cancel (by have := sizePos p hp.1 y.den (by have := y.den_nz; omega); grind)
  have hd := Nat.mul_ne_zero x.den_nz y.den_nz
  have pos := sizePos p hp.1 (x.den*y.den : Nat) (by omega)
  let a := x.num * (y.den : Int)
  let b := y.num * (x.den : Int)
  have e : norm p (x+y)*size p (x.den*y.den : Nat) = size p (a+b) := by
    rw [Rat.add_def']
    exact clear p hp _ _ hd
  have ea : norm p x * size p (x.den*y.den : Nat) = size p a := by
    unfold a
    rw [Int.natCast_mul, sizeMul p hp, sizeMul p hp, ← Rat.mul_assoc, cx]
  have eb : norm p y * size p (x.den*y.den : Nat) = size p b := by
    unfold b
    rw [Nat.mul_comm, Int.natCast_mul, sizeMul p hp, sizeMul p hp, ← Rat.mul_assoc, cy]
  have h := strongTriangle p hp.1 a b
  rw [← e, ← ea, ← eb, Rat.max_def] at h
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [Rat.max_def]
  split <;> rename_i hle
  · have := Rat.mul_le_mul_of_nonneg_right hle (show 0 ≤ size p (x.den*y.den : Nat) by grind)
    split at h <;> grind
  · have := Rat.mul_le_mul_of_nonneg_right (show norm p y ≤ norm p x by grind)
      (show 0 ≤ size p (x.den*y.den : Nat) by grind)
    split at h <;> grind

end Cancellation.Valuation

namespace Cancellation.Order.Dual

abbrev Plane := Rat × Rat

/-- Positive linear tests on the generators (1,0), (1,2), normalized at
    their sum. Positivity here is specified only on the two generators. -/
structure Test where
  f : Plane → Rat
  add : ∀ x y : Plane, f (x.1+y.1, x.2+y.2) = f x + f y
  scale : ∀ (a : Rat) (x : Plane), f (a*x.1, a*x.2) = a * f x
  left : 0 ≤ f (1,0)
  right : 0 ≤ f (1,2)
  unit : f (2,2) = 1

def witness (i : Bool) : Test where
  f := fun x => coordinates x i
  add := by intro x y; cases i <;> simp [coordinates] <;> grind
  scale := by intro a x; cases i <;> simp [coordinates] <;> grind
  left := by cases i <;> simp [coordinates] <;> grind
  right := by cases i <;> simp [coordinates] <;> grind
  unit := by cases i <;> simp [coordinates] <;> grind

theorem expansion (F : Test) (a : Bool → Rat) :
    F.f (generate a) = a false * F.f (1,0) + a true * F.f (1,2) := by
  rw [← F.scale, ← F.scale, ← F.add]
  apply congrArg F.f
  apply Prod.ext <;> simp [generate] <;> grind

theorem allTests (x : Plane) : cone generate x ↔ ∀ F : Test, 0 ≤ F.f x := by
  constructor
  · rintro ⟨a,h,rfl⟩ F
    rw [expansion]
    exact Rat.add_nonneg (Rat.mul_nonneg (h false) F.left) (Rat.mul_nonneg (h true) F.right)
  · intro h
    exact (oblique x).mpr fun i => h (witness i)

/-- Compare the given vector to a scalar multiple of the order unit.
    The order relation on the right is defined by primal coefficients. -/
theorem rel_of_forall_lt (x : Plane) (b : Rat) (h : ∀ F : Test, F.f x < b) :
    cone generate (2*b - x.1, 2*b - x.2) := by
  apply (allTests _).mpr
  intro F
  have he := F.add (2*b - x.1, 2*b - x.2) x
  have hu := F.scale b (2,2)
  change F.f (b*2,b*2) = b * F.f (2,2) at hu
  rw [F.unit] at hu
  change F.f (2*b - x.1 + x.1, 2*b - x.2 + x.2) = _ at he
  rw [show 2*b - x.1 + x.1 = b*2 by grind, show 2*b - x.2 + x.2 = b*2 by grind, hu] at he
  have := h F
  grind

theorem strictExample : ∀ F : Test, F.f (2,2) < 2 := by
  intro F
  rw [F.unit]
  grind

end Cancellation.Order.Dual
