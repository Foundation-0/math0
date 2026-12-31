import MomentBounds

namespace Cycle

/-- Equal sums of sibling blocks down to the leaves, equivalently all leaf labels agree. -/
def uniform (f : Label) : {d : Nat} → Nat → Nat → Chain d → Prop
  | _, _, _, .edge _ _ => True
  | _, a, b, .fork L k R =>
    fold (· + ·) f a k L = fold (· + ·) f k b R ∧ uniform f a k L ∧ uniform f k b R

theorem eq_factors {x y u v : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ u) (hv : y ≤ v) :
    x*y = u*v ↔ u*v = 0 ∨ (x = u ∧ y = v) := by
  by_cases hn : u*v = 0
  · have := Int.mul_le_mul hu hv hy (by omega)
    have := Int.mul_nonneg hx hy
    exact iff_of_true (by omega) (.inl hn)
  · rw [or_iff_right hn]
    exact factor_eq hx hy hu hv hn

theorem equal_step (d : Nat) {P Q x y : Int} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : P ≤ x^(2^d)) (hr : Q ≤ y^(2^d)) :
    P*Q*4^(2^d) = (x+y)^(2^(d+1)) ↔ x = y ∧ P = x^(2^d) ∧ Q = y^(2^d) := by
  rw [double_power,← Int.mul_pow]
  have hc : 0 < (4:Int)^(2^d) := by
    have h := pow_mono (x := 1) (y := 4) (by decide) (by decide) (2^d)
    rw [Int.one_pow] at h
    omega
  have hab : 0 ≤ x*y*4 := Int.mul_nonneg (Int.mul_nonneg hx hy) (by decide)
  have h₁ : P*Q*4^(2^d) ≤ (x*y*4)^(2^d) := by
    rw [Int.mul_pow, Int.mul_pow]
    exact Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul hl hr hq (Int.pow_nonneg hx)) (by omega)
  have h₂ := pow_mono hab (show x*y*4 ≤ (x+y)*(x+y) by have := sq_nonneg (x-y); grind) (2^d)
  constructor
  · intro H
    have e := (reflect_eq hab (sq_nonneg (x+y)) d).mp
      (show (x*y*4)^(2^d) = ((x+y)*(x+y))^(2^d) by omega)
    have ex : x = y := by
      have h : (x-y)*(x-y) = 0 := by grind
      rw [Int.mul_eq_zero] at h; omega
    have ee : P*Q*4^(2^d) = (x*y*4)^(2^d) := by omega
    rw [Int.mul_pow, Int.mul_pow] at ee
    have ef := Int.eq_of_mul_eq_mul_right (by omega : (4:Int)^(2^d) ≠ 0) ee
    refine ⟨ex,?_⟩
    rcases (eq_factors hp hq hl hr).mp ef with h | h
    · rw [Int.mul_eq_zero] at h
      subst y; omega
    · exact h
  · rintro ⟨e,ep,eq⟩
    rw [ep,eq,← Int.mul_pow,← Int.mul_pow,show x*y*4 = (x+y)*(x+y) by grind]

theorem amgm_equality {f : Label} (hf : Positive f) {d : Nat} (a b : Nat) (T : Chain d) :
    count d ^ (2^d) * fold (· * ·) f a b T = (fold (· + ·) f a b T)^(2^d) ↔
      uniform f a b T := by
  induction T generalizing a b with
  | edge A w => simp [count,fold,uniform,Int.pow_succ]
  | @fork d L k R il ir =>
    have h := Int.pow_nonneg (Int.le_of_lt (count_pos d)) (m := 2^d)
    obtain ⟨hx,hp⟩ := fold_nn hf a k L
    obtain ⟨hy,hq⟩ := fold_nn hf k b R
    rw [fold,fold,split_scale,equal_step d (Int.mul_nonneg h hp) (Int.mul_nonneg h hq)
      hx hy (amgm hf a k L) (amgm hf k b R),il,ir]
    rfl

theorem weighted_equality (h n : Nat) (T : Chain (h+1)) (f : Label) (hf : Positive f)
    (t : Int) (ht : 0 ≤ t) (hp : t^(2^(h+1)) ≤ fold (· * ·) f n n T) :
    count (h+1) * (t * ((matTrace n (compose T)).natAbs : Int)) =
      fold (· + ·) (weighted f (cost h)) n n T ↔
    uniform (weighted f (cost h)) n n T ∧
      (fold (· * ·) f n n T * mass h n n T = 0 ∨
        t^(2^(h+1)) = fold (· * ·) f n n T ∧ tight h n T) := by
  have hw : Positive (weighted f (cost h)) :=
    fun a b A w => Int.mul_nonneg (hf a b A w) (moment_nn h a b A)
  have hn := Int.le_of_lt (count_pos (h+1))
  rw [← reflect_eq (Int.mul_nonneg hn (Int.mul_nonneg ht (by omega)))
    (fold_nn hw n n T).1 (h+1),Int.mul_pow,Int.mul_pow,abs_even,
    ← amgm_equality hw,fold_weighted,← cycle_equality,← eq_factors
    (Int.pow_nonneg ht) (even_nn ..) hp (holder h n T)]
  have h₁ := Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul hp (holder h n T) (even_nn ..) (fold_nn hf n n T).2)
    (Int.pow_nonneg hn (m := 2^(h+1)))
  have h₂ := amgm hw n n T
  rw [fold_weighted] at h₂
  constructor
  · intro e
    have hc : count (h+1)^(2^(h+1)) ≠ 0 := by
      have hpos := count_pos (h+1)
      have hc := pow_mono (x := 1) (by decide) (show 1 ≤ count (h+1) by omega) (2^(h+1))
      rw [Int.one_pow] at hc; omega
    unfold mass at *
    exact ⟨by omega,Int.eq_of_mul_eq_mul_left hc (by omega)⟩
  · rintro ⟨h₃,h₄⟩
    rw [h₄]; exact h₃

def nonnegative : {d : Nat} → Nat → Nat → Chain d → Prop
  | _, a, b, .edge A _ => ∀ i, i < a → ∀ j, j < b → 0 ≤ A i j
  | _, a, b, .fork L k R => nonnegative a k L ∧ nonnegative k b R

theorem nonnegative_product {d a b : Nat} {T : Chain d} (h : nonnegative a b T) :
    ∀ i, i < a → ∀ j, j < b → 0 ≤ compose T i j := by
  induction T generalizing a b with
  | edge A w => exact h
  | fork L k R il ir =>
    intro i hi j hj
    exact sum_nonneg (fun t ht => Int.mul_nonneg (il h.1 i hi t ht) (ir h.2 t ht j hj))

theorem nonnegative_trace {d n : Nat} {T : Chain d} (h : nonnegative n n T) :
    0 ≤ matTrace n (compose T) :=
  sum_nonneg (fun i hi => nonnegative_product h i hi i hi)

/-- Even Gram factors need not have nonnegative product trace. -/
theorem signed_gram :
    let A : Mat := fun _ j => if j = 0 then 1 else 0
    let B : Mat := fun _ _ => 1
    let C : Mat := fun _ j => if j = 0 then 1 else -2
    let T := Chain.fork (.fork (.edge A 1) 2 (.edge B 1)) 2 (.fork (.edge C 1) 2 (.edge A 1))
    matTrace 2 (compose (factorise T)) = -1 := by
  decide +kernel

end Cycle
