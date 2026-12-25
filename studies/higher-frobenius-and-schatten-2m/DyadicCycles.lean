import Trace

/-! Rectangular trace Hölder by contracting adjacent pairs. -/
namespace Cycle

theorem mul_assoc (b c : Nat) (A B C : Mat) :
    matMul c (matMul b A B) C = matMul b A (matMul c B C) := by
  funext i j
  simp only [matMul, ← sum_mul_right, ← sum_mul_left, Int.mul_assoc]
  exact sum_swap _ _ _

theorem trans_mul (b : Nat) (A B : Mat) :
    matTrans (matMul b A B) = matMul b (matTrans B) (matTrans A) := by
  funext i j
  apply sum_congr
  intro t _
  exact Int.mul_comm _ _

def gram (a : Nat) (A : Mat) := matMul a (matTrans A) A

theorem gram_sym (a : Nat) (A : Mat) : matTrans (gram a A) = gram a A :=
  trans_mul _ _ _

/-- The exponent is 2^h, including the first power at h = 0. -/
def squareIter (n : Nat) : Nat → Mat → Mat
  | 0, A => A
  | h+1, A => let X := squareIter n h A; matMul n X X

theorem square_step (n h : Nat) (A : Mat) :
    squareIter n h (matMul n A A) = squareIter n (h+1) A := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change matMul n (squareIter n h _) (squareIter n h _) =
      matMul n (squareIter n (h+1) A) (squareIter n (h+1) A)
    rw [ih]

theorem square_sym (n h : Nat) {A : Mat} (ha : matTrans A = A) :
    matTrans (squareIter n h A) = squareIter n h A := by
  induction h with
  | zero => exact ha
  | succ h ih => simp only [squareIter, trans_mul, ih]

theorem trace_rotate (a b h : Nat) (A B : Mat) :
    matTrace a (squareIter a h (matMul b A B)) =
    matTrace b (squareIter b h (matMul a B A)) := by
  have factor : ∃ C, squareIter a h (matMul b A B) = matMul b A C ∧
      squareIter b h (matMul a B A) = matMul a C A := by
    induction h with
    | zero => exact ⟨B, rfl, rfl⟩
    | succ h ih =>
      obtain ⟨C,h₁,h₂⟩ := ih
      exact ⟨matMul a C (matMul b A C), by simp only [squareIter,h₁,mul_assoc],
        by simp only [squareIter,h₂,mul_assoc]⟩
  obtain ⟨C,h₁,h₂⟩ := factor
  rw [h₁,h₂,trace_mul_comm]

/-- S_{2^(h+1)} of an a by b matrix. -/
def moment (h a b : Nat) (A : Mat) : Int := matTrace b (squareIter b h (gram a A))

theorem moment_flip (h a b : Nat) (A : Mat) :
    moment h a b A = moment h b a (matTrans A) := trace_rotate b a h (matTrans A) A

theorem moment_zero (a b : Nat) (A : Mat) :
    moment 0 a b A = frobNormSq a b A := by
  rw [moment_flip]
  rfl

theorem moment_gram (h a b : Nat) (A : Mat) :
    moment h b b (gram a A) = moment (h+1) a b A := by
  unfold moment
  rw [show gram b (gram a A) = matMul b (gram a A) (gram a A) from
    congrArg (fun X => matMul b X (gram a A)) (gram_sym a A), square_step]

theorem moment_nn (h a b : Nat) (A : Mat) : 0 ≤ moment h a b A := by
  induction h generalizing a b A with
  | zero => rw [moment_zero]; exact frobNormSq_nonneg _ _ _
  | succ h ih => rw [← moment_gram]; exact ih _ _ _

theorem product_moment (h a b c : Nat) (A B : Mat) :
    moment h a c (matMul b A B) =
    matTrace b (squareIter b h (matMul b (gram a A) (gram c (matTrans B)))) := by
  unfold moment gram
  rw [trans_mul, mul_assoc, ← mul_assoc a b, trace_rotate]
  rw [mul_assoc]; rfl

theorem pow_mono {x y : Int} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih h hx (Int.pow_nonneg (by omega))

theorem sq_strict {x y : Int} (hx : 0 ≤ x) (h : x < y) : x*x < y*y := by
  have h₁ := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h) hx
  have h₂ := Int.mul_lt_mul_of_pos_right h (by omega : 0 < y)
  omega

theorem dyadic_reflect {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (d : Nat) :
    x^(2^d) ≤ y^(2^d) ↔ x ≤ y := by
  refine ⟨?_, fun h => pow_mono hx h _⟩
  induction d with
  | zero => simp [Int.pow_succ]
  | succ d ih =>
    simp only [Nat.pow_succ, Int.pow_mul, show ∀ t : Int, t^2 = t*t by
      intro t; simp [Int.pow_succ]]
    intro h
    apply ih
    by_cases hh : y^(2^d) < x^(2^d)
    · exact False.elim (Int.not_lt.mpr h (sq_strict (Int.pow_nonneg hy) hh))
    · omega

/-- Outer dimensions are supplied at use. Each fork records the common inner dimension.
The final edge label is a scalar weight, ignored by matrix multiplication. -/
inductive Chain : Nat → Type where
  | edge (A : Mat) (w : Int := 1) : Chain 0
  | fork {d : Nat} (L : Chain d) (k : Nat) (R : Chain d) : Chain (d+1)

open Chain

def compose : {d : Nat} → Chain d → Mat
  | _, .edge A _ => A
  | _, .fork L k R => matMul k (compose L) (compose R)

abbrev Label := Nat → Nat → Mat → Int → Int

def fold (op : Int → Int → Int) (f : Label) : {d : Nat} → Nat → Nat → Chain d → Int
  | _, a, b, .edge A w => f a b A w
  | _, a, b, .fork L k R => op (fold op f a k L) (fold op f k b R)

def cost (h : Nat) : Label := fun a b A _ => moment h a b A

abbrev mass (h : Nat) {d : Nat} (a b : Nat) (T : Chain d) := fold (· * ·) (cost h) a b T

theorem mass_nn (h : Nat) {d : Nat} (a b : Nat) (T : Chain d) : 0 ≤ mass h a b T := by
  induction T generalizing a b with
  | edge A w => exact moment_nn h a b A
  | fork L k R il ir => exact Int.mul_nonneg (il a k) (ir k b)

def alternating (n : Nat) (X Y : Mat) : (h : Nat) → Chain (h+1)
  | 0 => fork (edge X 1) n (edge Y 1)
  | h+1 => fork (alternating n X Y h) n (alternating n X Y h)

theorem alternating_product (n h : Nat) (X Y : Mat) :
    compose (alternating n X Y h) = squareIter n h (matMul n X Y) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [alternating, compose, ih, squareIter]

theorem alternating_mass (n j h : Nat) (X Y : Mat) :
    mass j n n (alternating n X Y h) = (moment j n n X * moment j n n Y)^(2^h) := by
  induction h with
  | zero => simp [mass, alternating, fold, cost, Int.pow_succ]
  | succ h ih =>
    change mass j n n (alternating n X Y h) * mass j n n (alternating n X Y h) = _
    rw [ih, Nat.pow_succ, Int.pow_mul]
    simp [Int.pow_succ]

def contract : {d : Nat} → Chain (d+1) → Chain d
  | 0, .fork L k R => edge (matMul k (compose L) (compose R)) 1
  | _+1, .fork L k R => fork (contract L) k (contract R)

theorem contract_product {d : Nat} (T : Chain (d+1)) :
    compose (contract T) = compose T := by
  induction d with
  | zero => cases T; rfl
  | succ d ih => cases T; simp only [contract, compose, ih]

def Holder (h : Nat) := ∀ n (T : Chain (h+1)),
  (matTrace n (compose T)) ^ (2^(h+1)) ≤ mass h n n T

def twins (h a b c : Nat) (A B : Mat) : Chain (h+1) :=
  alternating b (gram a A) (gram c (matTrans B)) h

theorem twins_data (h a b c : Nat) (A B : Mat) :
    matTrace b (compose (twins h a b c A B)) = moment h a c (matMul b A B) ∧
    mass h b b (twins h a b c A B) = (moment (h+1) a b A * moment (h+1) b c B)^(2^h) := by
  unfold twins
  rw [alternating_product, alternating_mass, moment_gram, moment_gram,
    ← moment_flip (h+1) b c B, product_moment]
  exact ⟨rfl, rfl⟩

theorem double_power (x : Int) (h : Nat) :
    x ^ (2^(h+1)) = x ^ (2^h) * x ^ (2^h) := by
  rw [Nat.pow_succ, Int.pow_mul]
  simp [Int.pow_succ]

theorem even_nn (x : Int) (h : Nat) : 0 ≤ x^(2^(h+1)) := by
  rw [double_power]; exact sq_nonneg _

theorem pair_step {h : Nat} (ih : Holder h) (a b c : Nat) (A B : Mat) :
    moment h a c (matMul b A B)^2 ≤ moment (h+1) a b A * moment (h+1) b c B := by
  have H := ih b (twins h a b c A B)
  obtain ⟨u,v⟩ := twins_data h a b c A B
  rw [u,v,Nat.pow_succ,Nat.mul_comm (2^h),Int.pow_mul] at H
  exact (dyadic_reflect (Int.pow_nonneg (moment_nn _ _ _ _))
    (Int.mul_nonneg (moment_nn _ _ _ _) (moment_nn _ _ _ _)) h).mp H

theorem contract_bound {h d : Nat} (ih : Holder h) (a b : Nat) (T : Chain (d+1)) :
    mass h a b (contract T)^2 ≤ mass (h+1) a b T := by
  induction d generalizing a b with
  | zero =>
    cases T with
    | fork L k R => cases L; cases R; exact pair_step ih _ _ _ _ _
  | succ d ind =>
    cases T with
    | fork L k R =>
      change (mass h a k (contract L) * mass h k b (contract R))^2 ≤
        mass (h+1) a k L * mass (h+1) k b R
      rw [Int.mul_pow]
      exact Int.mul_le_mul (ind a k L) (ind k b R) (Int.pow_nonneg (mass_nn ..)) (mass_nn ..)

theorem two_edges (a b : Nat) (A B : Mat) :
    (matTrace a (matMul b A B))^2 ≤ moment 0 a b A * moment 0 b a B := by
  rw [trace_mul_eq_frobInner_trans, moment_flip 0 b a B, moment_zero, moment_zero]
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using frob_cauchy_schwarz a b A (matTrans B)

theorem holder (h : Nat) : Holder h := by
  induction h with
  | zero =>
    intro n T
    cases T with
    | fork L k R => cases L; cases R; exact two_edges _ _ _ _
  | succ h ih =>
    intro n T
    have H := ih n (contract T)
    rw [contract_product] at H
    rw [Nat.pow_succ _ (h+1), Int.pow_mul]
    exact Int.le_trans (pow_mono (even_nn _ h) H 2) (contract_bound ih n n T)

theorem schatten_product (h a b c : Nat) (A B : Mat) :
    moment h a c (matMul b A B)^2 ≤ moment (h+1) a b A * moment (h+1) b c B :=
  pair_step (holder h) a b c A B

theorem dyadic_cycle (h n : Nat) (T : Chain (h+1)) :
    (matTrace n (compose T))^(2^(h+1)) ≤ mass h n n T := holder h n T

theorem sum_zero_iff {n : Nat} {f : Nat → Int} (hf : ∀ i, i < n → 0 ≤ f i) :
    sum n f = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have h := fun i (hi : i < n) => hf i (by omega)
    have := sum_nonneg h
    have := hf n (by omega)
    rw [sum_succ]
    constructor
    · intro e i hi
      by_cases u : i = n
      · subst i; omega
      · exact (ih h).mp (by omega) i (by omega)
    · intro H
      rw [(ih h).mpr (fun i hi => H i (by omega)), H n (by omega)]
      rfl

def aligned (a b : Nat) (A B : Mat) :=
  ∀ i, i < a → ∀ j, j < b → ∀ u, u < a → ∀ v, v < b →
    A i j * B v u = A u v * B j i

theorem aligned_iff (a b : Nat) (A B : Mat) :
    (matTrace a (matMul b A B))^2 = moment 0 a b A * moment 0 b a B ↔ aligned a b A B := by
  rw [trace_mul_eq_frobInner_trans, moment_flip 0 b a B, moment_zero, moment_zero]
  have hz : ∀ x y : Int, (x-y)*(x-y) = 0 ↔ x = y := by
    intro x y
    rw [Int.mul_eq_zero]; omega
  have H := lagrange a b A (matTrans B)
  have He := congrArg (fun t : Int => t = 0) H
  simp only [sum_zero_iff (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))),
    sum_zero_iff (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))),
    sum_zero_iff (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)),
    sum_zero_iff (fun _ _ => sq_nonneg _), hz] at He
  unfold aligned
  change aligned a b A B = _ at He
  unfold aligned at He
  rw [He]
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  omega


/-- Every bottom pair must pass the shorter alternating Gram test. -/
def checkPairs (h : Nat) (P : Nat → Chain (h+1) → Prop) :
    {d : Nat} → Nat → Nat → Chain (d+1) → Prop
  | 0, a, b, .fork L k R => P k (twins h a k b (compose L) (compose R))
  | _+1, a, b, .fork L k R => checkPairs h P a k L ∧ checkPairs h P k b R

/-- A recursive equality test using only zero moments and two by two minors at the leaves. -/
def tight : (h n : Nat) → Chain (h+1) → Prop
  | 0, n, .fork L k R => aligned n k (compose L) (compose R)
  | h+1, n, T => mass (h+1) n n T = 0 ∨
      (tight h n (contract T) ∧ checkPairs h (tight h) n n T)

theorem reflect_eq {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Nat) :
    x^(2^h) = y^(2^h) ↔ x = y := by
  constructor
  · intro H
    exact Int.le_antisymm ((dyadic_reflect hx hy h).mp (Int.le_of_eq H))
      ((dyadic_reflect hy hx h).mp (Int.le_of_eq H.symm))
  · intro H; rw [H]

theorem factor_eq {x y u v : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ u) (hv : y ≤ v) (hn : u*v ≠ 0) :
    x*y = u*v ↔ x = u ∧ y = v := by
  rw [Ne, Int.mul_eq_zero] at hn
  constructor
  · intro he
    have h₁ := Int.mul_le_mul_of_nonneg_left hv hx
    have h₂ := Int.mul_le_mul_of_nonneg_right hu hy
    constructor
    · by_cases h : x < u
      · have := Int.mul_lt_mul_of_pos_right h (by omega : 0 < v); omega
      · omega
    · by_cases h : y < v
      · have := Int.mul_lt_mul_of_pos_left h (by omega : 0 < u); omega
      · omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem contract_eq {h d : Nat}
    (ih : ∀ n (T : Chain (h+1)), (matTrace n (compose T))^(2^(h+1)) = mass h n n T ↔ tight h n T)
    (a b : Nat) (T : Chain (d+1)) (hn : mass (h+1) a b T ≠ 0) :
    mass h a b (contract T)^2 = mass (h+1) a b T ↔ checkPairs h (tight h) a b T := by
  induction d generalizing a b with
  | zero =>
    cases T with
    | fork L k R =>
      cases L with
      | edge A w =>
        cases R with
        | edge B z =>
          have H := ih k (twins h a k b A B)
          obtain ⟨u,v⟩ := twins_data h a k b A B
          rw [u,v,Nat.pow_succ,Nat.mul_comm (2^h),Int.pow_mul,
            reflect_eq (Int.pow_nonneg (moment_nn ..))
              (Int.mul_nonneg (moment_nn ..) (moment_nn ..))] at H
          exact H
  | succ d ind =>
    cases T with
    | fork L k R =>
      change mass (h+1) a k L * mass (h+1) k b R ≠ 0 at hn
      change (mass h a k (contract L) * mass h k b (contract R))^2 =
        mass (h+1) a k L * mass (h+1) k b R ↔ _
      rw [Int.mul_pow, factor_eq (Int.pow_nonneg (mass_nn ..)) (Int.pow_nonneg (mass_nn ..))
        (contract_bound (holder h) a k L) (contract_bound (holder h) k b R) hn]
      rw [Ne, Int.mul_eq_zero] at hn
      rw [ind a k L (fun e => hn (.inl e)), ind k b R (fun e => hn (.inr e))]
      rfl

theorem cycle_equality (h n : Nat) (T : Chain (h+1)) :
    (matTrace n (compose T))^(2^(h+1)) = mass h n n T ↔ tight h n T := by
  induction h generalizing n with
  | zero =>
    cases T with
    | fork L k R => cases L; cases R; exact aligned_iff _ _ _ _
  | succ h ih =>
    have H := holder (h+1) n T
    have z := even_nn (matTrace n (compose T)) (h+1)
    rw [tight]
    by_cases hn : mass (h+1) n n T = 0
    · exact iff_of_true (by omega) (.inl hn)
    rw [or_iff_right hn, ← ih, contract_product, ← contract_eq ih n n T hn,
      Nat.pow_succ _ (h+1), Int.pow_mul]
    have h₁ := holder h n (contract T)
    rw [contract_product] at h₁
    have h₂ := contract_bound (holder h) n n T
    have h₃ := pow_mono (even_nn _ h) h₁ 2
    have key : ∀ x y : Int, 0 ≤ x → 0 ≤ y → (x^2 = y^2 ↔ x = y) :=
      fun _ _ x y => reflect_eq x y 1
    constructor
    · intro e
      exact ⟨(key _ _ (even_nn ..) (mass_nn ..)).mp (by omega), by omega⟩
    · rintro ⟨he,hc⟩
      rw [he,hc]

end Cycle
