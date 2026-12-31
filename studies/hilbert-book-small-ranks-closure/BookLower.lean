import BookCore

namespace SmallBook
set_option maxHeartbeats 1000000

private theorem nonnegative_sum (r : Nat) (x : Vec) (h : ∀ j, j < r → 0 ≤ x j) :
    0 ≤ total r x ∧ norm r x ≤ (total r x)^2 := by
  induction r with
  | zero => simp [norm, total]
  | succ r ih =>
    obtain ⟨hp, hq⟩ := ih fun j hj => h j (by omega)
    have hx := h r (by omega)
    have := Int.mul_nonneg hp hx
    unfold norm at *
    simp only [total]
    constructor <;> grind

/-- Integer chord enclosing a nonnegative row with sum S and squared norm Q. -/
theorem chord {r : Nat} {D u v : Int} (x : Vec)
    (hx : ∀ j, j < r → 0 ≤ x j) (hq : norm r x ≤ D^2)
    (hd : 0 < D) (hu : 0 < u) (hv : 0 < v) (hs : v^2*r ≤ u^2) :
    u*norm r x + v*(total r x)^2 ≤ (u+v)*D*total r x := by
  obtain ⟨hp, hh⟩ := nonnegative_sum r x hx
  by_cases h : total r x ≤ D
  · have := scale hh (Int.le_of_lt hu)
    have := scale (scale h hp) (show 0 ≤ u+v by omega)
    grind
  · have cap : v*total r x ≤ u*D := by
      have hc := scale (cauchy r x) (Int.sq_nonneg v)
      have hc' := scale hs (norm_nn r x)
      have hc'' := scale hq (Int.sq_nonneg u)
      apply Int.le_of_not_gt
      intro bad
      have hz := Int.mul_pos
        (show 0 < v*total r x-u*D by omega)
        (show 0 < v*total r x+u*D by have := Int.mul_pos hu hd; omega)
      grind
    have := scale hq (Int.le_of_lt hu)
    have := Int.mul_nonneg (show 0 ≤ total r x-D by omega)
      (show 0 ≤ u*D-v*total r x by omega)
    grind

/-- Per-row upper bound, in units of D², on the weighted sum of tests. -/
def cost (r a u v K L : Int) := K^2*(a-u) + r*(a+v*r)*L^2

private theorem expand (r : Nat) (x : Vec) (K t : Int) :
    total r (fun j => (x j*K-t)^2) =
      K^2*norm r x - 2*K*t*total r x + r*t^2 := by
  unfold norm
  induction r with
  | zero => simp [total]
  | succ r ih => simp only [total, Int.natCast_succ]; grind

private theorem row_cost (r : Nat) (x : Vec) (D u v a K L : Int)
    (hx : ∀ j, j < r → 0 ≤ x j) (hq : norm r x ≤ D^2)
    (hd : 0 < D) (hu : 0 < u) (hv : 0 < v) (hs : v^2*r ≤ u^2) (ha : u ≤ a)
    (hK : K*(u+v) = 2*L*(a+v*r)) :
    a*total r (fun j => (x j*K-L*D)^2) + v*(total r x*K-r*L*D)^2 ≤
      cost r a u v K L*D^2 := by
  rw [expand]
  unfold cost
  have := scale (chord x hx hq hd hu hv hs) (Int.sq_nonneg K)
  have := scale (scale hq (show 0 ≤ a-u by omega)) (Int.sq_nonneg K)
  have eq := congrArg (fun w => w*K*D*total r x) hK
  grind

private theorem exchange (n r : Nat) (f : Mat) :
    total n (fun i => total r (f i)) = total r (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total, total_const]
  | succ n ih =>
    simp only [total, ih]
    exact (total_add _ _ _).symm

private theorem constant_test (r : Nat) (x : Vec) (K : Int) :
    dot r x (fun _ => K) = total r x*K := by
  unfold dot
  induction r with
  | zero => simp [total]
  | succ r ih => simp only [total]; grind

/-- A dual certificate rules out every row count at most b. -/
theorem exclude (e : Int) (r b : Nat) (u v a K L : Int)
    (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) (hs : v^2*r ≤ u^2) (ha : u ≤ a)
    (hk : 0 < K) (hK : K*(u+v) = 2*L*(a+v*r))
    (hb : b*cost r a u v K L ≤ 2*r*(a+v)*K^2 + e*r*(a+v*r)*L^2)
    {n : Nat} (feas : Possible e r n) : b < n := by
  obtain ⟨D,A,hd,rows,strict⟩ := feas
  -- Use K times each axis at shift LD, and K times the diagonal at shift rLD.
  let f : Mat := fun i j => (A i j*K-L*D)^2
  let g : Vec := fun i => (total r (A i)*K-r*L*D)^2
  have hkk : 0 < K^2 := by have := Int.mul_pos hk hk; grind
  have ht : r*(2*D^2*K^2 + e*(L*D)^2) ≤ total n (fun i => total r (f i)) := by
    rw [exchange, ← total_const]
    apply total_mono
    intro j hj
    have h := strict (axis j K) (L*D) (by
      rw [norm_axis r j K hj]; have := Int.sq_nonneg (L*D); omega)
    rw [norm_axis r j K hj] at h
    apply Int.le_trans (Int.le_of_lt h)
    apply total_mono
    intro i _
    dsimp [f]
    rw [dot_axis r j _ K hj]
    exact Int.le_refl _
  have hj : 2*D^2*(r*K^2) + e*(r*L*D)^2 < total n g := by
    have hn : norm r (fun _ => K) = r*K^2 := total_const _ _
    have h := strict (fun _ => K) (r*L*D) (by
      rw [hn]; have := Int.mul_pos (show 0 < (r:Int) by omega) hkk
      have := Int.sq_nonneg ((r:Int)*L*D); omega)
    rw [hn] at h
    simpa only [energy, constant_test, g] using h
  have rowsum : total n (fun i => a*total r (f i) + v*g i) ≤
      total n (fun _ => cost r a u v K L*D^2) :=
    total_mono fun i hi =>
      row_cost r (A i) D u v a K L (rows i hi).1 (rows i hi).2 hd hu hv hs ha hK
  rw [total_add, total_mul, total_mul, total_const] at rowsum
  have hc : 0 ≤ cost r a u v K L := by
    have hp := Int.mul_nonneg (Int.natCast_nonneg r) (show 0 ≤ a+v*r by
      have := Int.mul_nonneg (Int.le_of_lt hv) (Int.natCast_nonneg r); omega)
    exact Int.add_nonneg (Int.mul_nonneg (Int.sq_nonneg K) (by omega))
      (Int.mul_nonneg hp (Int.sq_nonneg L))
  apply Nat.lt_of_not_ge
  intro bad
  have bnd := scale (Int.le_trans (scale (Int.ofNat_le.mpr bad) hc) hb) (Int.sq_nonneg D)
  have left := scale ht (show 0 ≤ a by omega)
  have right := Int.mul_lt_mul_of_pos_left hj hv
  grind

end SmallBook
