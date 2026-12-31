import DyadicCycles

namespace Cycle
open Chain

def count (d : Nat) : Int := 2^d

theorem count_pos (d : Nat) : 0 < count d := by
  induction d with
  | zero => decide
  | succ d ih => unfold count at *; rw [Int.pow_succ]; omega

def Positive (f : Label) := ∀ a b A w, 0 ≤ f a b A w

theorem fold_nn {f : Label} (hf : Positive f) {d : Nat} (a b : Nat) (T : Chain d) :
    0 ≤ fold (· + ·) f a b T ∧ 0 ≤ fold (· * ·) f a b T := by
  induction T generalizing a b with
  | edge A w => exact ⟨hf ..,hf ..⟩
  | fork L k R il ir =>
    exact ⟨Int.add_nonneg (il a k).1 (ir k b).1, Int.mul_nonneg (il a k).2 (ir k b).2⟩

theorem split_scale (d : Nat) (x y : Int) :
    count (d+1) ^ (2^(d+1)) * (x*y) =
    (count d ^ (2^d) * x) * (count d ^ (2^d) * y) * 4^(2^d) := by
  rw [double_power, show count (d+1) = count d * 2 from Int.pow_succ _ _,
    Int.mul_pow, show (4:Int) = 2*2 by decide, Int.mul_pow]
  grind

theorem amgm {f : Label} (hf : Positive f) {d : Nat} (a b : Nat) (T : Chain d) :
    count d ^ (2^d) * fold (· * ·) f a b T ≤ (fold (· + ·) f a b T)^(2^d) := by
  induction T generalizing a b with
  | edge A w => simp [count, fold, Int.pow_succ]
  | @fork d L k R il ir =>
    let x := fold (· + ·) f a k L
    let y := fold (· + ·) f k b R
    obtain ⟨hx,_⟩ := fold_nn hf a k L
    obtain ⟨hy,hp⟩ := fold_nn hf k b R
    have hxy : 0 ≤ x*y*4 := Int.mul_nonneg (Int.mul_nonneg hx hy) (by decide)
    have h₁ : x*y*4 ≤ (x+y)*(x+y) := by have := sq_nonneg (x-y); grind
    have h₂ := pow_mono hxy h₁ (2^d)
    rw [Int.mul_pow,Int.mul_pow,Int.mul_pow] at h₂
    rw [fold,fold,split_scale,double_power]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul (il a k) (ir k b)
        (Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt (count_pos d))) hp)
        (Int.pow_nonneg hx)) (Int.pow_nonneg (by decide))) h₂

def weighted (f g : Label) : Label := fun a b A w => f a b A w * g a b A w

theorem fold_weighted (f g : Label) {d : Nat} (a b : Nat) (T : Chain d) :
    fold (· * ·) (weighted f g) a b T =
      fold (· * ·) f a b T * fold (· * ·) g a b T := by
  induction T generalizing a b with
  | edge A w => rfl
  | fork L k R il ir => simp only [fold,il,ir]; grind

theorem abs_even (x : Int) (h : Nat) : (x.natAbs : Int)^(2^(h+1)) = x^(2^(h+1)) := by
  rw [Nat.pow_succ, Nat.mul_comm, Int.pow_mul, Int.pow_mul]
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,← Int.natCast_mul,Int.natAbs_mul_self]

/-- Clearing denominators allows arbitrary nonnegative rational weights. -/
theorem weighted_cycle (h n : Nat) (T : Chain (h+1)) (f : Label) (hf : Positive f)
    (t : Int) (ht : 0 ≤ t) (hp : t^(2^(h+1)) ≤ fold (· * ·) f n n T) :
    count (h+1) * (t * ((matTrace n (compose T)).natAbs : Int)) ≤
      fold (· + ·) (weighted f (cost h)) n n T := by
  have hw : Positive (weighted f (cost h)) :=
    fun a b A w => Int.mul_nonneg (hf a b A w) (moment_nn h a b A)
  have H := amgm hw n n T
  rw [fold_weighted] at H
  have hn := Int.le_of_lt (count_pos (h+1))
  apply (dyadic_reflect (Int.mul_nonneg hn (Int.mul_nonneg ht (by omega)))
    (fold_nn hw n n T).1 (h+1)).mp
  rw [Int.mul_pow,Int.mul_pow,abs_even]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul hp (holder h n T) (even_nn ..) (fold_nn hf n n T).2)
    (Int.pow_nonneg hn)) H

theorem unit_product {d : Nat} (a b : Nat) (T : Chain d) :
    fold (· * ·) (fun _ _ _ _ => 1) a b T = 1 := by
  induction T generalizing a b with
  | edge A w => rfl
  | fork L k R il ir => simp [fold,il,ir]

theorem cycle_amgm (h n : Nat) (T : Chain (h+1)) :
    count (h+1) * ((matTrace n (compose T)).natAbs : Int) ≤ fold (· + ·) (cost h) n n T := by
  have H := weighted_cycle h n T (fun _ _ _ _ => 1) (fun _ _ _ _ => (by decide : (0:Int) ≤ 1)) 1
    (by decide) (by rw [unit_product]; simp [Int.one_pow])
  rw [show weighted (fun _ _ _ _ => 1) (cost h) = cost h by
    funext a b A w; exact Int.one_mul _, Int.one_mul] at H
  exact H

/-- Each square edge of order n is replaced by AᵀA. Its label is the row count of A. -/
def factorise {d : Nat} (T : Chain d) : Chain d :=
  match T with
  | .edge A w => edge (gram w.natAbs A) w
  | .fork L k R => fork (factorise L) k (factorise R)

def squareChain (n : Nat) : {d : Nat} → Chain d → Prop
  | _, .edge _ _ => True
  | _, .fork L k R => k = n ∧ squareChain n L ∧ squareChain n R

def gramCost (h : Nat) : Label := fun _ b A w => moment (h+1) w.natAbs b A

theorem factor_fold (h n : Nat) {d : Nat} (T : Chain d) (hs : squareChain n T)
    (op : Int → Int → Int) :
    fold op (cost h) n n (factorise T) = fold op (gramCost h) n n T := by
  induction T with
  | edge A w => exact moment_gram ..
  | fork L k R il ir =>
    obtain ⟨rfl,hl,hr⟩ := hs
    simp only [factorise,fold,il hl,ir hr]

theorem symmetric_factorised (h n : Nat) (T : Chain (h+1)) (hs : squareChain n T) :
    (matTrace n (compose (factorise T)))^(2^(h+1)) ≤ fold (· * ·) (gramCost h) n n T ∧
    count (h+1) * ((matTrace n (compose (factorise T))).natAbs : Int) ≤
      fold (· + ·) (gramCost h) n n T := by
  rw [← factor_fold h n T hs, ← factor_fold h n T hs]
  exact ⟨holder h n _, cycle_amgm h n _⟩


theorem alternating_sharp (h n : Nat) (A : Mat) :
    let T := alternating n (matTrans A) A h
    matTrace n (compose T) = moment h n n A ∧
    (matTrace n (compose T))^(2^(h+1)) = mass h n n T ∧
    fold (· + ·) (cost h) n n T = count (h+1) * moment h n n A := by
  have H : ∀ j, fold (· + ·) (cost h) n n (alternating n (matTrans A) A j) =
      count (j+1) * moment h n n A := by
    intro j
    induction j with
    | zero =>
      simp only [alternating,fold,cost,← moment_flip h n n A,count,Int.pow_succ,Int.pow_zero]
      grind
    | succ j ih =>
      rw [alternating,fold,ih, show count (j+1+1) = count (j+1)*2 from Int.pow_succ ..]
      grind
  refine ⟨by rw [alternating_product]; rfl, ?_, H h⟩
  rw [alternating_product, alternating_mass, ← moment_flip h n n A,
    Nat.pow_succ, Nat.mul_comm, Int.pow_mul]
  change ((moment h n n A)^2)^(2^h) = _
  simp [Int.pow_succ]

def eye : Mat := fun i j => if i = j then 1 else 0

theorem eye_inner (n : Nat) (A : Mat) : frobInner n n eye A = matTrace n A := by
  apply sum_congr
  intro i hi
  suffices ∀ k, i < k → sum k (fun j => eye i j * A i j) = A i i from this n hi
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sum_succ]
    by_cases e : i = k
    · subst k
      rw [sum_congr (g := fun _ => 0) (fun j hj => by simp [eye,show i ≠ j by omega]),
        sum_const_zero]
      simp [eye]
    · rw [ih (by omega)]; simp [eye,e]

theorem trace_step (n : Nat) {A : Mat} (ha : matTrans A = A) :
    matTrace n A * matTrace n A ≤ (n:Int) * matTrace n (matMul n A A) := by
  have H := frob_cauchy_schwarz n n eye A
  rw [eye_inner, frobNormSq,eye_inner, show matTrace n eye = (n:Int) by
    simp [matTrace, eye, sum_const], ← moment_zero, moment, squareIter, gram, ha] at H
  exact H

/-- The normalisation n^(2^d-1) is attained by the identity. -/
theorem trace_floor (n d : Nat) {A : Mat} (ha : matTrans A = A) (ht : 0 ≤ matTrace n A) :
    (matTrace n A)^(2^d) ≤ (n:Int)^(2^d-1) * matTrace n (squareIter n d A) := by
  induction d with
  | zero => simp [squareIter,Int.pow_succ]
  | succ d ih =>
    have h₁ := pow_mono (Int.pow_nonneg ht) ih 2
    have h₂ := Int.mul_le_mul_of_nonneg_left (trace_step n (square_sym n d ha))
      (Int.pow_nonneg (Int.natCast_nonneg n) (m := (2^d-1)*2))
    have he : 2^(d+1)-1 = (2^d-1)*2+1 := by
      have h : 0 < 2^d := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
    rw [Int.mul_pow, ← Int.pow_mul (a := (n:Int))] at h₁
    rw [he,Int.pow_succ, Nat.pow_succ,Int.pow_mul,squareIter,Int.mul_assoc]
    apply Int.le_trans h₁
    simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using h₂

def centred (n : Nat) (A : Mat) : Mat := fun i j => (n:Int) * A i j - sum n (fun u => A u j)

theorem centred_moment_floor (n r d : Nat) (A : Mat) :
    (frobNormSq n r (centred n A))^(2^d) ≤ (r:Int)^(2^d-1)*moment d n r (centred n A) := by
  rw [← moment_zero]
  exact trace_floor r d (gram_sym _ _) (moment_nn 0 n r _)

def split (t : Int) : Mat := fun i j => if i = j then 1+t else 1-t

def octagon (t : Int) : Chain 3 :=
  let X := split t
  fork (alternating 2 X X 1) 2 (fork (alternating 2 X X 0) 2
    (fork (edge X 1) 2 (edge (split (-t)) 1)))

theorem balanced_split (t : Int) :
    (∀ i, i < 2 → sum 2 (split t i) = 2) ∧
    (∀ j, j < 2 → sum 2 (fun i => split t i j) = 2) := by
  constructor <;> intro i hi <;> have : i = 0 ∨ i = 1 := by omega
  all_goals rcases this with rfl|rfl <;> simp [sum,split] <;> omega

theorem octagon_boundary :
    matTrace 2 (compose (octagon 1)) = 0 ∧ matTrace 2 (compose (octagon 2)) = -65280 := by
  decide +kernel

end Cycle
